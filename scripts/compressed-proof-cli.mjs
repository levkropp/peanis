// Internal subprocess launched by actual Peanis Main; no alternate mathematical checker.
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {join} from 'node:path';import {tmpdir} from 'node:os';import {spawn} from 'node:child_process';
import {pack,unpack,metadata,requireSHA,readBounded,writeExclusiveAtomic,MAX_RAW,MAX_PACKED} from './compressed-proof-codec.mjs';
const [exe,cmd,...args]=process.argv.slice(2);
function error(reason){process.stdout.write(JSON.stringify({ok:false,error:String(reason)})+'\n');process.exitCode=2;}
async function verify(command,wirePath,task,expected){requireSHA(expected);const raw=unpack(readBounded(wirePath,MAX_PACKED),expected);const d=mkdtempSync(join(tmpdir(),'peanis-compressed-proof-'));let child,started=false,statusCode=2,pendingSignal=null;const signals=['SIGINT','SIGTERM'];const forward=s=>{pendingSignal=s;if(started&&child&&!child.killed)child.kill(s);};const handlers=signals.map(s=>[s,()=>forward(s)]);for(const [s,f] of handlers)process.on(s,f);try{const proof=join(d,'proof.json');writeFileSync(proof,raw,{flag:'wx',mode:0o600});
 // Keep the old task path, exact decoded bytes, child command and entire stdout/stderr. No shell.
 const status=await new Promise((resolve,reject)=>{child=spawn(exe,[command,proof,task],{stdio:['ignore','inherit','inherit'],shell:false});child.once('spawn',()=>{started=true;if(pendingSignal)forward(pendingSignal);});child.once('error',reject);child.once('close',(code,signal)=>resolve({code,signal}));});
 statusCode=status.code??2;
 }catch(e){if(!started)throw e;process.stderr.write('compressed proof child failure: '+String(e.message??e)+'\n');statusCode=2;}
 finally{for(const [s,f] of handlers)process.off(s,f);try{rmSync(d,{recursive:true,force:true});}catch(e){if(!started)throw e;process.stderr.write('compressed proof cleanup failure: '+String(e.message??e)+'\n');statusCode=2;}}
 return statusCode;}

try{if(!exe||!cmd)throw Error('missing compressed transport command');if(cmd==='compressed-pack'&&(args.length===2||args.length===3)){const [src,dst,mode='auto']=args;const raw=readBounded(src,MAX_RAW),wire=pack(raw,mode);writeExclusiveAtomic(dst,wire);console.log(JSON.stringify(metadata(raw,wire)));}
 else if(cmd==='compressed-unpack'&&args.length===3){const [src,dst,expected]=args;requireSHA(expected);const wire=readBounded(src,MAX_PACKED),raw=unpack(wire,expected);writeExclusiveAtomic(dst,raw);console.log(JSON.stringify(metadata(raw,wire)));}
 else if(['verify-compressed','verify-emit-checked-compressed','check-compressed'].includes(cmd)&&args.length===3){const [src,task,expected]=args;const command=cmd.slice(0,-'-compressed'.length);process.exitCode=await verify(command,src,task,expected);}
 else throw Error('usage: compressed-pack PROOF OUT [auto|raw|brotli]; compressed-unpack PACK OUT PROOF_SHA256; check-compressed|verify-compressed|verify-emit-checked-compressed PACK TASK PROOF_SHA256');}catch(e){error(e.message??e);}
