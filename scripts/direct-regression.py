#!/usr/bin/env python3
"""Optional stock-direct CLI regression; no external proof packages.
Build peanis first. Additional real PA fixtures: --case LABEL PROOF TASK.
All subprocesses use fresh CLI processes, with direct stock caps in the CLI.
"""
import argparse,json,os,pathlib,subprocess,tempfile,time
root=pathlib.Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--case",action="append",nargs=3,default=[],metavar=("LABEL","PROOF","TASK"))
parser.add_argument("--output",type=pathlib.Path)
opts=parser.parse_args()
out=(opts.output or pathlib.Path(tempfile.mkdtemp(prefix="peanis-direct-regression-"))).resolve()
out.mkdir(parents=True,exist_ok=True)
bin=root/".lake"/"build"/"bin"/("peanis.exe" if os.name=="nt" else "peanis")
env=os.environ.copy()
def task_for(src,label):
 x=json.loads(pathlib.Path(src).read_text(encoding="utf-8-sig"));x[2]="?"
 p=out/(label+"-task.json");p.write_text(json.dumps(x,separators=(",",":")),encoding="utf-8");return p
def fixture(name,content):
 p=out/name;p.write_text(json.dumps(content,separators=(",",":")),encoding="utf-8");return p
small=root/"Examples"/"induction.json";st=task_for(small,"small")
library=root/"Examples"/"library.json";lt=task_for(library,"library")
estimate=root/"Examples"/"rational_error.json";et=task_for(estimate,"estimate")
aca=fixture("aca.json",["aca0",["=",0,0],"rfl"]);at=task_for(aca,"aca")
malformed=out/"malformed.json";malformed.write_text('["pa",',encoding="utf-8")
cases=[
 ("small",["verify-direct",small,st],0,"direct-stock"),
 ("library",["verify-direct",library,lt],0,"direct-stock"),
 *[(label,["verify-direct",pathlib.Path(proof).resolve(),pathlib.Path(task).resolve()],0,"direct-stock") for label,proof,task in opts.case],
 ("estimate",["verify-direct",estimate,et],0,"legacy-stock-fallback"),
 ("aca",["verify-direct",aca,at],0,"legacy-stock-fallback"),
 ("hole",["verify-direct",st,st],1,None),
 ("cross-target",["verify-direct",library,st],1,None),
 ("malformed",["verify-direct",malformed,st],1,None),
 ("missing-task",["verify-direct",small],1,None),
 ("legacy-small",["verify",small,st],0,None)]
summary=[]
for label,args,exit_expect,engine_expect in cases:
 t=time.monotonic();p=subprocess.run([str(bin),*map(str,args)],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=120)
 ms=round((time.monotonic()-t)*1000)
 (out/(label+".stdout.json")).write_bytes(p.stdout); (out/(label+".stderr")).write_bytes(p.stderr)
 try:j=json.loads(p.stdout)
 except ValueError:j={}
 ok=p.returncode==exit_expect and (engine_expect is None or j.get("engine")==engine_expect)
 if engine_expect:
  ok=ok and j.get("kernel")==True and j.get("ok")==True
  if engine_expect=="direct-stock":
   ok=ok and j.get("receiptSchema")=="peanis/direct-pa/v1" and j.get("verifiedBool")==False
   ok=ok and all(f"'Replay.{n}' does not depend on any axioms" in j.get("stdout","") for n in ["directProof","paProof","paSound","paConsistent","exportedNegative","exported"])
  else: ok=ok and j.get("receiptSchema")=="peanis/legacy/v0" and j.get("verifiedBool")==True
 row=dict(case=label,exit=p.returncode,engine=j.get("engine"),schema=j.get("receiptSchema"),verifiedBool=j.get("verifiedBool"),ok=j.get("ok"),error=j.get("error"),ms=ms,passed=ok)
 summary.append(row);print(json.dumps(row),flush=True)
(out/"summary.json").write_text(json.dumps(summary,indent=2),encoding="utf-8")
print("logs:",out)
if not all(x["passed"] for x in summary): raise SystemExit(1)