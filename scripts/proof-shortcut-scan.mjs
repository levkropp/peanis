// The original V3 release scanner matched its own untrusted-metaprogram
// axiom whitelist assertion. Only the byte-pinned, reviewed existing test
// assertion below is excluded. All other forbidden references still fail;
// any change to that entire pinned test requires an explicit review.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
const forbidden=/\b(?:sorryAx|sorry|admit|native_decide|ofReduceBool|ofReduceNat)\b|Classical\.choice|^\s*(?:axiom|unsafe)\b/m;
const exactPath='Tests/Direct.lean';
const exactSHA='b2215dab74ee4eb71d4382189169e4c29818fbbaea7d57d3fe824cf218111155';
const exactAssertion='        unless deps.all (fun n => n == ``propext || n == ``Quot.sound || n == ``Classical.choice) do';
export function proofShortcut(p,source){
  let text=source.replaceAll('\r\n','\n');
  if(p.replaceAll('\\','/')===exactPath){
    assert.equal(createHash('sha256').update(text,'utf8').digest('hex'),exactSHA,'Pinned reviewed metaprogram whitelist test changed; review required');
    const lines=text.split('\n');assert.equal(lines.filter(x=>x===exactAssertion).length,1,'Pinned assertion missing/duplicate');
    // It is an assertion about names in the untrusted generator's theorem
    // dependency audit, not an axiom used as a proof. No other text removed.
    text=lines.map(x=>x===exactAssertion?'':x).join('\n');
  }
  return text.match(forbidden);
}
