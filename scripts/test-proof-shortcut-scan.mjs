import assert from 'node:assert/strict';import {readFileSync} from 'node:fs';import {createHash} from 'node:crypto';import {proofShortcut} from './proof-shortcut-scan.mjs';
const pinned=readFileSync(new URL('../Tests/Direct.lean',import.meta.url),'utf8').replaceAll('\r\n','\n');
const literal='        unless deps.all (fun n => n == ``propext || n == ``Quot.sound || n == ``Classical.choice) do';
const constructed='        unless deps.all (fun n => n == ``propext || n == ``Quot.sound || n == Name.str `Classical "choice") do';
assert.equal(pinned.split('\n').filter(x=>x===constructed).length,1,'current main assertion changed');
const tagged=pinned.split('\n').map(x=>x===constructed?literal:x).join('\n');
const hash=x=>createHash('sha256').update(x,'utf8').digest('hex');
assert.equal(hash(pinned),'dd28a86abaaacfa91d3d02dc59d970a7beb8a37457903e4dfc42421f7a8caa0b');
assert.equal(hash(tagged),'b2215dab74ee4eb71d4382189169e4c29818fbbaea7d57d3fe824cf218111155');
for(const reviewed of [pinned,tagged]){
  assert.equal(proofShortcut('Tests/Direct.lean',reviewed),null);
  assert.equal(proofShortcut('Tests\\Direct.lean',reviewed.replaceAll('\n','\r\n')),null);
  for(const bad of ['\ntheorem hidden := Classical.choice','\nsorry','\nunsafe def foo := 0','\naxiom hidden : False','\nby native_decide']){
    assert.ok(proofShortcut('Peanis/Other.lean',bad));
    assert.throws(()=>proofShortcut('Tests/Direct.lean',reviewed+bad),/review required/);
  }
  assert.throws(()=>proofShortcut('Tests/Direct.lean',reviewed.replace('``Quot.sound','``propext')),/review required/);
  assert.throws(()=>proofShortcut('Tests/Direct.lean',reviewed+reviewed),/review required/);
}
assert.match(proofShortcut('Tests/Another.lean',tagged)[0],/Classical\.choice/);
assert.match(proofShortcut('Tests/Another.lean',pinned+'\ntheorem hidden := Classical.choice')[0],/Classical\.choice/);
console.log('Both exact pinned metaprogram assertion forms and extra/missing/other-path forbidden reference rejection PASS');
