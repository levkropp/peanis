// Untrusted deterministic encoder for genuine V3 primitive sharing tables.
// It never evaluates a proof, invokes Lean, or expands the primitive proof tree.
// The direct checker independently validates every accepted root judgment.
import {readBounded,writeExclusiveAtomic,sha256,MAX_RAW} from './compressed-proof-codec.mjs';
const MAX_ROWS=1000000, MAX_TABLE=64*1024*1024;
function requireThat(ok,msg){if(!ok)throw Error('direct DAG: '+msg);}
function integer(s){requireThat(/^(0|[1-9][0-9]*)$/.test(s),'invalid nonnegative integer');const n=Number(s);requireThat(Number.isSafeInteger(n)&&n<=MAX_ROWS,'row/variable bound');return n;}
const term={v:1,z:0,s:1,'+':2,'*':2},form={bot:0,'=':2,imp:2,all:1},law={refl:1,inj:2,nz:1,add0:1,addS:2,mul0:1,mulS:2};
const proof={hyp:[],law:['l'],intro:['p'],mp:['f','p','p'],dne:['p'],gen:['p'],spec:['f','t','p'],subst:['f','t','t','p','p'],ind:['f']};
const termTag={v:0,z:1,s:2,'+':3,'*':4},formTag={bot:0,'=':1,imp:2,all:3};
const lawTag=Object.fromEntries(Object.keys(law).map((x,i)=>[x,i])),proofTag=Object.fromEntries(Object.keys(proof).map((x,i)=>[x,i]));
function own(o,k){return Object.hasOwn(o,k);}
class Pool{constructor(){this.rows=[];this.index=new Map();}add(row){const k=JSON.stringify(row);if(!this.index.has(k)){requireThat(this.rows.length<MAX_ROWS,'pool limit');this.index.set(k,this.rows.length);this.rows.push(row);}return this.index.get(k);}}
function parseTable(table,pools){requireThat(typeof table==='string'&&table.length&&table.length<=MAX_TABLE,'table bound');const local=[];for(const line of table.split('\n')){if(!line.trim())continue;requireThat(local.length<MAX_ROWS,'sharing row bound');const [op,...args]=line.trim().split(/\s+/);const ref=(j,k)=>{const n=integer(j);requireThat(n<local.length,'non-backward sharing entry');const [kind,id]=local[n];requireThat(kind===k,'cross-pool reference type');return id;};let row;
 if(own(term,op)){requireThat(args.length===term[op],'term arity');const ids=op==='v'?[integer(args[0].startsWith('n')?args[0].slice(1):'')]:args.map(a=>ref(a,'t'));row=['t',pools.t.add([op,...ids])];}
 else if(own(form,op)){requireThat(args.length===form[op],'form arity');row=['f',pools.f.add([op,...args.map(a=>ref(a,op==='='?'t':'f'))])];}
 else if(own(law,op)){requireThat(args.length===law[op],'law arity');row=['l',[op,...args.map(a=>ref(a,'t'))]];}
 else if(own(proof,op)){requireThat(args.length===proof[op].length,'proof arity');row=['p',pools.p.add([op,...args.map((a,i)=>ref(a,proof[op][i]))])];}
 else throw Error('direct DAG: unsupported primitive row');local.push(row);}
 requireThat(local.length>0,'empty sharing table');return local.at(-1);}
function encodeRows(p,root,target){const bytes=[];function v(n){requireThat(Number.isSafeInteger(n)&&n>=0,'varint range');while(n>=128){bytes.push(n%128+128);n=Math.floor(n/128);}bytes.push(n);requireThat(bytes.length<=MAX_RAW,'encoded byte limit');}
 function back(i,x){requireThat(x>=0&&x<i,'non-backward pool entry');v(i-x-1);}
 const prev={f:0,t:0,p:0};function delta(k,x){const d=x-prev[k];prev[k]=x;v(d>=0?2*d:-2*d-1);}
 bytes.push(80,67,52,0);for(const x of [1,p.t.rows.length,p.f.rows.length,p.p.rows.length,root,target])v(x);
 p.t.rows.forEach(([op,...a],i)=>{if(op==='s'&&a[0]+1===i){v(5);return;}if((op==='+'||op==='*')&&a[0]===a[1]){v(op==='+'?6:7);back(i,a[0]);return;}v(termTag[op]);for(const x of a){if(op==='v')v(x);else back(i,x);}});
 p.f.rows.forEach(([op,...a],i)=>{if(op==='all'&&a[0]+1===i){v(4);return;}if(op==='imp'&&a[1]===0){v(5);back(i,a[0]);return;}if(op==='='&&a[0]===a[1]){v(6);delta('f',a[0]);return;}v(formTag[op]);for(const x of a){if(op==='=')delta('f',x);else back(i,x);}});
 p.p.rows.forEach(([op,...a],i)=>{v(proofTag[op]);if(op==='law'){const [l,...ts]=a[0];v(lawTag[l]);for(const x of ts)delta('t',x);return;}for(let j=0;j<a.length;j++){const k=proof[op][j],x=a[j];if(k==='p')back(i,x);else delta(k==='t'?'t':'p',x);}});
 return Buffer.from(bytes);}
export function encodeReplay(raw){requireThat(Buffer.isBuffer(raw)&&raw.length<=MAX_TABLE,'source byte bound');const text=new TextDecoder('utf-8',{fatal:true}).decode(raw);const exact=(pat)=>{const matches=[...text.matchAll(pat)];requireThat(matches.length===1,'expected one primitive table definition');return matches[0][1].replace(/\\n/g,'\n');};
 const t=exact(/def target : Peanis\.Form :=\s*peanis_table% "([^"]+)"/g),d=exact(/def certificate : Peanis\.Proof :=\s*peanis_table% "([^"]+)"/g);
 const p={t:new Pool(),f:new Pool(),p:new Pool()};p.t.add(['z']);p.f.add(['bot']);const [tk,target]=parseTable(t,p),[dk,root]=parseTable(d,p);requireThat(tk==='f'&&dk==='p','wrong table roots');return encodeRows(p,root,target);}
export function encodeFile(src,dst){const raw=readBounded(src,MAX_TABLE);const data=encodeReplay(raw);writeExclusiveAtomic(dst,data);return {ok:true,format:'peanis/direct-dag/pc4-relative-special/v1',sourceSHA256:sha256(raw),packetSHA256:sha256(data),packetBytes:data.length,encoderTrust:'untrusted'};}
