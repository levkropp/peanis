// Direct DAG transport is separate from legacy JSON proof transport.
// No mathematical checking here; the only success path for check-dag-packed
// is the compiled pure direct-checker command with the external task.
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';import {join} from 'node:path';
import {spawn} from 'node:child_process';
import {encodeFile} from './direct-dag-codec.mjs';
import {pack,unpack,sha256,requireSHA,readBounded,writeExclusiveAtomic,MAX_RAW,MAX_PACKED} from './compressed-proof-codec.mjs';
const [exe,cmd,...args]=process.argv.slice(2);
function checkPC4(b){if(b.length<5||!b.subarray(0,4).equals(Buffer.from([80,67,52,0]))||b[4]!==1)throw Error('expected relative-special PC4 v1 packet');}
async function directPacked(src,task,expected,limits){requireSHA(expected);const data=unpack(readBounded(src,MAX_PACKED),expected);checkPC4(data);
 const dir=mkdtempSync(join(tmpdir(),'peanis-direct-dag-'));let child,started=false,pendingSignal=null,statusCode=2;
 const signals=['SIGINT','SIGTERM'];const forward=s=>{pendingSignal=s;if(started&&child&&!child.killed)child.kill(s);};const handlers=signals.map(s=>[s,()=>forward(s)]);for(const [s,f] of handlers)process.on(s,f);
 try{const packet=join(dir,'certificate.pc4');writeFileSync(packet,data,{flag:'wx',mode:0o600});const status=await new Promise((resolve,reject)=>{const argv=['check-dag',packet,task,...(limits?[limits]:[])];child=spawn(exe,argv,{stdio:['ignore','inherit','inherit'],shell:false});child.once('spawn',()=>{started=true;if(pendingSignal)forward(pendingSignal);});child.once('error',reject);child.once('close',(code,signal)=>resolve({code,signal}));});statusCode=status.code??2;}
 catch(e){if(!started)throw e;process.stderr.write('direct DAG child failure: '+String(e.message??e)+'\n');statusCode=2;}
 finally{for(const [s,f] of handlers)process.off(s,f);try{rmSync(dir,{recursive:true,force:true});}catch(e){if(!started)throw e;process.stderr.write('direct DAG cleanup failure: '+String(e.message??e)+'\n');statusCode=2;}}
 return statusCode;
}
try{if(!exe||!cmd)throw Error('missing direct DAG command');
 if(cmd==='encode-dag'&&args.length===2)console.log(JSON.stringify(encodeFile(...args)));
 else if(cmd==='dag-compress'&&(args.length===2||args.length===3)){const [src,dst,mode='brotli']=args,raw=readBounded(src,MAX_RAW);checkPC4(raw);const wire=pack(raw,mode);writeExclusiveAtomic(dst,wire);console.log(JSON.stringify({ok:true,storageFormat:'peanis/compressed-proof/v1',payloadFormat:'peanis/direct-dag/pc4-relative-special/v1',packetSHA256:sha256(raw),packedSHA256:sha256(wire),packetBytes:raw.length,packedBytes:wire.length,codec:wire[9]===0?'deflate':'brotli'}));}
 else if(cmd==='check-dag-packed'&&(args.length===3||args.length===4))process.exitCode=await directPacked(...args);
 else throw Error('usage: encode-dag REPLAY OUT; dag-compress PC4 OUT [auto|raw|brotli]; check-dag-packed PACK TASK PC4_SHA256 [LIMITS]');}
catch(e){console.log(JSON.stringify({ok:false,kernel:false,engine:'direct-dag-runtime',error:String(e.message??e)}));process.exitCode=2;}
