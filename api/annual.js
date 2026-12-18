'use strict';
const {createHmac,randomBytes,timingSafeEqual,createDecipheriv} = require('node:crypto');
const {gunzipSync} = require('node:zlib');
const {isIP} = require('node:net');
const origin = 'https://www.despairjasper.com';
const lockSeconds = 300;
const mac = (key,value) => createHmac('sha256',Buffer.from(key,'base64')).update(value).digest();
const random = () => randomBytes(32).toString('hex');
const statusHeaders = {
  'Cache-Control':'private, no-store, max-age=0', 'CDN-Cache-Control':'no-store',
  'Vercel-CDN-Cache-Control':'no-store', 'X-Robots-Tag':'noindex, nofollow, noarchive, nosnippet',
  'Referrer-Policy':'no-referrer','X-Content-Type-Options':'nosniff','X-Frame-Options':'DENY',
  'Cross-Origin-Resource-Policy':'same-origin','Cross-Origin-Opener-Policy':'same-origin'
};
// The 90 s challenge is signed to avoid a storage write for each page view.
// Store only consumed challenges, short-lived grant hashes and failure counts.
function issueToken(who,key) {
  const header = (Date.now()+90000).toString(16).padStart(12,'0') + randomBytes(10).toString('hex');
  return header + mac(key,`challenge:${who}:${header}`).subarray(0,16).toString('hex');
}
function privateStore(config) {
  const {get,put,BlobPreconditionFailedError} = require('@vercel/blob');
  const read = async pathname => {
    const result = await get(pathname,{access:'private',useCache:false,abortSignal:AbortSignal.timeout(8000)});
    if (result?.statusCode!==200 || !result.blob.etag) throw Error('Storage unavailable');
    return {text:await new Response(result.stream).text(),etag:result.blob.etag};
  };
  const digest=value=>mac(config.key,'grant:'+value).toString('hex');
  async function decide(who,op,challenge='',ticket='') {
    const shard = `state/${who[0]}.json`;
    const expires = parseInt(challenge.slice(0,12),16);
    if (op==='valid' || op==='wrong') {
      const signature=mac(config.key,`challenge:${who}:${challenge.slice(0,32)}`).subarray(0,16);
      if (!timingSafeEqual(signature,Buffer.from(challenge.slice(32),'hex'))) return -2;
    }
    for (let attempt=0;attempt<5;attempt++) {
      const {text,etag}=await read(shard);
      const all=JSON.parse(text), now=Date.now();
      for (const [id,record] of Object.entries(all)) {
        if(record.until<=now) {record.count=0;record.until=0;}
        for (const map of [record.used,record.grants]) {
          for (const [k,t] of Object.entries(map)) if(t<=now) delete map[k];
        }
        if(!record.count && !Object.keys(record.used).length && !Object.keys(record.grants).length) delete all[id];
      }
      const entry=all[who]??={count:0,until:0,used:{},grants:{}};
      if (entry.count>=5) return Math.ceil((entry.until-now)/1000);
      if (op==='issue' || op==='status') return 0;
      let code=0;
      if (op==='take') {
        const id=digest(ticket);
        if(!entry.grants[id]) return -2;
        delete entry.grants[id];
      } else {
        if (!(expires>now) || entry.used[challenge]) return -2;
        entry.used[challenge]=expires;
        if(op==='valid') {
          entry.count=entry.until=0; entry.grants[digest(ticket)]=now+45000;
        } else {
          code=++entry.count>=5 ? lockSeconds : -1;
          entry.until=now+(code>0?lockSeconds:86400)*1000;
        }
      }
      try {
        await put(shard,JSON.stringify(all),{access:'private',ifMatch:etag,allowOverwrite:true,
          addRandomSuffix:false,contentType:'application/json',abortSignal:AbortSignal.timeout(8000)});
        return code;
      } catch (e) {
        if (!(e instanceof BlobPreconditionFailedError)) throw e;
      }
    }
    throw Error('Retry later');
  }
  return {decide,take:async (who,ticket)=>(await decide(who,'take','',ticket))===0,
    read:async ()=>(await read(config.snapshot)).text};
}
function unseal(record,key) {
  const {payload,hashes} = JSON.parse(record);
  const bytes = Buffer.from(payload,'base64');
  const aes = createDecipheriv('aes-256-gcm',Buffer.from(key,'base64'),bytes.subarray(0,12));
  aes.setAuthTag(bytes.subarray(-16));
  const data = Buffer.concat([aes.update(bytes.subarray(12,-16)),aes.final()]);
  if (!/^('sha256-[a-zA-Z0-9+/]{43}=' ?)+$/.test(hashes)) throw Error();
  return {hashes,data};
}
async function proof(req) {
  if (req.body !== undefined) return Buffer.isBuffer(req.body) ? req.body : Buffer.alloc(0);
  const chunks=[]; let size=0;
  for await (const b of req) {size+=b.length; if(size>32) return Buffer.alloc(0); chunks.push(b);}
  return Buffer.concat(chunks);
}
function gateway(config,store,site=origin) {
  const local = site !== origin;
  const cookie = local ? 'snow_preview' : '__Host-snow';
  const flags = `; HttpOnly; SameSite=Strict; Path=${local?'/annual-report':'/'}${local?'':'; Secure'}`;
  return async function handle(req,res) {
    const h=req.headers;
    const send = (status,headers={},body='') => {res.writeHead(status,{...statusHeaders,...headers}); res.end(body);};
    const locked = seconds => send(429,{'Retry-After':String(seconds)});
    try {
      if (h.host!==new URL(site).host || (!local && h['x-forwarded-proto']!=='https') || req.url.includes('?')) return send(404);
      const ip = local ? req.socket.remoteAddress : h['x-vercel-forwarded-for'];
      if (!isIP(ip)) return send(503);
      // Share the counter across temporary IPv6 addresses within one /64.
      const source = isIP(ip)===6 ? new URL('http://['+ip+']/').hostname.slice(1,-1) : ip;
      const halves = source.split('::');
      const groups = halves.map(h=>h?h.split(':'):[]);
      const identity = groups.length===2 ? groups[0].concat(Array(8-groups[0].length-groups[1].length).fill('0'),groups[1]) : groups[0];
      const who = mac(config.key,'source:'+identity.slice(0,4).join(':')).toString('hex');
      if (req.method==='GET' && ['challenge','status'].includes(h['x-snow'])) {
        const issue = h['x-snow']==='challenge';
        const token = issueToken(who,config.key);
        const wait = await store.decide(who,issue?'issue':'status',token);
        if (wait>0) return locked(wait);
        if (wait!==0) return send(503);
        return issue ? send(200,{'Content-Type':'application/json'},JSON.stringify({salt:config.salt,rounds:600000,token})) : send(204);
      }
      if (req.method==='POST') {
        if (h.origin!==site || h['content-type']!=='application/octet-stream' || !/^[a-f0-9]{64}$/.test(h['x-challenge']||'')) return send(403);
        const challenge = h['x-challenge'];
        const bytes = await proof(req);
        const valid = bytes.length===32 && timingSafeEqual(bytes,mac(config.auth,challenge));
        const ticket = random();
        const result = await store.decide(who,valid?'valid':'wrong',challenge,ticket);
        if (result>0) return locked(result);
        if (!valid || result!==0) return send(403);
        return send(204,{'Set-Cookie':`${cookie}=${ticket}; Max-Age=45${flags}`});
      }
      if (req.method!=='GET') return send(405);
      const ticket = (h.cookie||'').split(/;\s*/).find(v=>v.startsWith(cookie+'='))?.slice(cookie.length+1);
      if (!/^[a-f0-9]{64}$/.test(ticket||'') || !await store.take(who,ticket)) {
        return send(303,{Location:/^zh/i.test(h['accept-language']||'')?'/zh-cn/p/snow/#snow-gate':'/p/snow/#snow-gate'});
      }
      const {hashes,data} = unseal(await store.read(),config.key);
      const gzip = /\bgzip\b/.test(h['accept-encoding']||'');
      return send(200,{'Content-Type':'text/html; charset=utf-8',...(gzip?{'Content-Encoding':'gzip'}:{}),
        'Set-Cookie':`${cookie}=; Max-Age=0${flags}`,
        'Content-Security-Policy':`default-src 'none'; script-src ${hashes}; style-src 'unsafe-inline'; img-src data: blob:; frame-ancestors 'none'; base-uri 'none'; form-action 'none'`},gzip?data:gunzipSync(data));
    } catch { if (!res.headersSent) send(503); else res.end(); }
  };
}
module.exports = async (req,res) => {
  try {
    const config=JSON.parse(process.env.SNOW_GATE);
    if (process.env.VERCEL_ENV!=='production' || !config.snapshot || !config.key || !config.salt || !config.auth) throw Error();
    return await gateway(config,privateStore(config))(req,res);
  } catch { res.writeHead(503,statusHeaders); res.end(); }
};
module.exports.gateway = gateway;
