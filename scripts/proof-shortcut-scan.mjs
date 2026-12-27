// Reviewed V3 release and current main have two exact equivalent spellings of
// the same untrusted-metaprogram axiom whitelist assertion. Only the full
// path-and-source-pinned assertion is permitted; all other matches fail, and
// any edit to either complete test requires explicit review.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
const forbidden=/\b(?:sorryAx|sorry|admit|native_decide|ofReduceBool|ofReduceNat)\b|Classical\.choice|^\s*(?:axiom|unsafe)\b/m;
const exactPath='Tests/Direct.lean';
const reviewed=new Map([
  ['b2215dab74ee4eb71d4382189169e4c29818fbbaea7d57d3fe824cf218111155',{
    assertion:'        unless deps.all (fun n => n == ``propext || n == ``Quot.sound || n == ``Classical.choice) do',
    removeLiteralWhitelist:true}],
  ['dd28a86abaaacfa91d3d02dc59d970a7beb8a37457903e4dfc42421f7a8caa0b',{
    assertion:'        unless deps.all (fun n => n == ``propext || n == ``Quot.sound || n == Name.str `Classical "choice") do',
    removeLiteralWhitelist:false}]
]);
export function proofShortcut(p,source){
  let text=source.replaceAll('\r\n','\n');
  if(p.replaceAll('\\','/')===exactPath){
    const pin=reviewed.get(createHash('sha256').update(text,'utf8').digest('hex'));
    assert.ok(pin,'Pinned reviewed metaprogram whitelist test changed; review required');
    const lines=text.split('\n');assert.equal(lines.filter(x=>x===pin.assertion).length,1,'Pinned assertion missing/duplicate');
    // The tagged V3 literal is a name in an audit whitelist, not an axiom
    // reference as a proof. The current-main Name.str spelling contains no
    // forbidden token, so scan its entire unchanged source without removal.
    if(pin.removeLiteralWhitelist)text=lines.map(x=>x===pin.assertion?'':x).join('\n');
  }
  return text.match(forbidden);
}
