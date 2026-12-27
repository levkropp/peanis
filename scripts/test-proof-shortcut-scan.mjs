import assert from 'node:assert/strict';import {readFileSync} from 'node:fs';import {proofShortcut} from './proof-shortcut-scan.mjs';
const pinned=readFileSync(new URL('../Tests/Direct.lean',import.meta.url),'utf8');
assert.equal(proofShortcut('Tests/Direct.lean',pinned),null);
assert.equal(proofShortcut('Tests\\Direct.lean',pinned.replaceAll('\n','\r\n')),null);
assert.match(proofShortcut('Tests/Another.lean',pinned)[0],/Classical\.choice/);
for(const bad of ['\ntheorem hidden := Classical.choice','\nsorry','\nunsafe def foo := 0','\naxiom hidden : False','\nby native_decide']){
  assert.ok(proofShortcut('Peanis/Other.lean',bad));
  assert.throws(()=>proofShortcut('Tests/Direct.lean',pinned+bad),/review required/);
}
assert.throws(()=>proofShortcut('Tests/Direct.lean',pinned.replace('``Classical.choice','``propext')),/review required/);
assert.throws(()=>proofShortcut('Tests/Direct.lean',pinned+pinned),/review required/);
console.log('Exact pinned metaprogram assertion scanner exception and extra/missing/other-path forbidden reference rejection PASS');
