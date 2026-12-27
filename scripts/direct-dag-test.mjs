// New actual binary CLI integration gate; requires official Lake build.
// Existing transport/stock receipt tests remain independent and unchanged.
import assert from 'node:assert/strict';import fs from 'node:fs';import path from 'node:path';import os from 'node:os';import {spawnSync} from 'node:child_process';import {fileURLToPath} from 'node:url';
import {sha256} from './compressed-proof-codec.mjs';import {encodeReplay} from './direct-dag-codec.mjs';
const root=new URL('../',import.meta.url);const exe=fileURLToPath(new URL('.lake/build/bin/'+(process.platform==='win32'?'peanis.exe':'peanis'),root));
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'peanis-direct-dag-test-'));const file=(name,bytes)=>{const p=path.join(dir,name);fs.writeFileSync(p,bytes,{flag:'wx'});return p;};
const invoke=(args,expected)=>{const p=spawnSync(exe,args,{cwd:new URL(root),encoding:null,maxBuffer:64<<20,timeout:240000});assert.equal(p.status,expected,String(p.error??'')+p.stdout?.toString()+p.stderr?.toString());return p.stdout;};const json=(args,expected)=>JSON.parse(invoke(args,expected));
try{const task=file('task.json','["pa",["=",0,0],"?"]'),proof=file('proof.json','["pa",["=",0,0],"rfl"]');const replay=file('Replay.lean',invoke(['emit-checked',proof,task],0));
 const raw=path.join(dir,'certificate.pc4'),encoded=json(['encode-dag',replay,raw],0);assert.equal(encoded.encoderTrust,'untrusted');assert.equal(encoded.packetSHA256,sha256(fs.readFileSync(raw)));assert.deepEqual(encodeReplay(fs.readFileSync(replay)),fs.readFileSync(raw));const raw2=path.join(dir,'same.pc4');json(['encode-dag',replay,raw2],0);assert.deepEqual(fs.readFileSync(raw),fs.readFileSync(raw2));json(['encode-dag',replay,raw],2);
 const good=json(['check-dag',raw,task],0);assert.equal(good.ok,true);assert.equal(good.kernel,false);assert.equal(good.taskPinned,true);assert.equal(good.engine,'direct-dag-runtime');assert.ok(good.exactMemoKeys>0);
 const packed=path.join(dir,'certificate.pnc'),packedInfo=json(['dag-compress',raw,packed],0);assert.equal(packedInfo.packetSHA256,encoded.packetSHA256);assert.equal(packedInfo.packedSHA256,sha256(fs.readFileSync(packed)));assert.deepEqual(json(['check-dag-packed',packed,task,encoded.packetSHA256],0),good);
 const wrongTask=file('wrongTask.json','["pa",["=",1,1],"?"]'),wrongTheory=file('wrongTheory.json','["aca0",["=",0,0],"?"]'),freeTask=file('freeTask.json','["pa",["=",["v",0],0],"?"]'),malformedTask=file('malformedTask.json','[invalid'),wrongShape=file('wrongShape.json','["pa",["=",0,0],"rfl"]');
 assert.equal(json(['check-dag',raw,wrongTask],1).ok,false);assert.equal(json(['check-dag-packed',packed,wrongTask,encoded.packetSHA256],1).ok,false);
 for(const t of [wrongTheory,freeTask,malformedTask,wrongShape])assert.equal(json(['check-dag',raw,t],2).ok,false);
 const wrongHash='0'.repeat(64);assert.equal(json(['check-dag-packed',packed,task,wrongHash],2).ok,false);
 for(const [name,data] of [['truncated',fs.readFileSync(raw).subarray(0,-1)],['trailing',Buffer.concat([fs.readFileSync(raw),Buffer.from([0])])],['magic',Buffer.concat([Buffer.from('NOPE'),fs.readFileSync(raw).subarray(4)])],['mode',Buffer.concat([fs.readFileSync(raw).subarray(0,4),Buffer.from([127]),fs.readFileSync(raw).subarray(5)])]]){const p=file(name+'.pc4',data);assert.equal(json(['check-dag',p,task],1).ok,false);}
 // Known well-formed row syntax under incompatible exact ordered contexts.
 const forged=file('forged.pc4',Buffer.from([80,67,52,0,1,1,4,4,3,1,1,0,6,0,2,0,0,2,1,0,0,2,0,2,0,1,0,0]));
 // This authentic shared fixture is accepted against its intended A, not AA.
 assert.equal(json(['check-dag',forged,task],0).ok,true);assert.equal(json(['check-dag',forged,wrongTask],1).ok,false);
 const forward=file('self.pc4',Buffer.from([80,67,52,0,1,1,2,1,0,1,1,0,6,0,2,0]));assert.equal(json(['check-dag',forward,task],1).ok,false);
 const lim=(a=64*1024*1024,d=1000000,e=2000000,h=1000000,j=1000000)=>['peanis/direct-dag-limits/v1',a,1000000,1000000,d,e,8192,1000000,h,100000,j,2*1024*1024,1024,1000000];
 const valid=file('limits.json',JSON.stringify(lim()));assert.deepEqual(json(['check-dag',raw,task,valid],0),good);
 const one=file('limit1.json',JSON.stringify(lim(64*1024*1024,1,1)));assert.equal(json(['check-dag',forged,task,one],1).ok,false);
 const zero=file('limit0.json',JSON.stringify(lim(0)));assert.equal(json(['check-dag',raw,task,zero],2).ok,false);
 const huge=file('limitHuge.json',JSON.stringify(lim(64*1024*1024+1)));assert.equal(json(['check-dag',raw,task,huge],2).ok,false);
 const small=file('limitSmall.json',JSON.stringify(lim(1)));assert.equal(json(['check-dag',raw,task,small],2).ok,false);
 // Legacy JSON transport remains a distinct command/schema.
 assert.equal(json(['check',proof,task],0).ok,true);
 const oldP=path.join(dir,'old.pnc');const oldInfo=json(['compressed-pack',proof,oldP],0);assert.deepEqual(json(['check-compressed',oldP,task,oldInfo.proofSHA256],0),json(['check',proof,task],0));
 console.log('direct DAG CLI actual stock-built runtime positive, negative, task pin, bounds, packed/raw and deterministic encoder checks PASS');
}finally{fs.rmSync(dir,{recursive:true,force:true});}
