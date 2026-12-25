import json, os, pathlib, subprocess, sys, time
root=pathlib.Path.cwd()
out=root/"checked-fixtures"
out.mkdir(exist_ok=True)
binary=root/".lake"/"build"/"bin"/("peanis.exe" if os.name=="nt" else "peanis")
medium=pathlib.Path(sys.argv[1])
large=pathlib.Path(sys.argv[2])
def task_for(src,label):
 x=json.loads(src.read_text(encoding="utf-8-sig"));x[2]="?";p=out/(label+"-task.json");p.write_text(json.dumps(x,separators=(",",":")),encoding="utf-8");return p
def fixture(name,data):
 p=out/name;p.write_text(json.dumps(data,separators=(",",":")),encoding="utf-8");return p
small=root/"Examples"/"induction.json";smallTask=task_for(small,"small")
lib=root/"Examples"/"library.json";libTask=task_for(lib,"library")
rat=root/"Examples"/"rational_error.json";ratTask=task_for(rat,"rational")
aca=fixture("aca.json",["aca0",["=",0,0],"rfl"]);acaTask=task_for(aca,"aca")
bad=out/"malformed.json";bad.write_text('["pa",',encoding="utf-8")
cases=[
 ("small-forced",["verify-checked",small,smallTask],0,"certificate-stock"),
 ("small-hybrid",["verify-fast",small,smallTask],0,"legacy-stock-small"),
 ("library-forced",["verify-checked",lib,libTask],0,"certificate-stock"),
 ("medium-hybrid",["verify-fast",medium/"proof.json",medium/"task.json"],0,"certificate-stock"),
 ("large-hybrid",["verify-fast",large/"proof.json",large/"task.json"],0,"certificate-stock"),
 ("estimate-fallback",["verify-fast",rat,ratTask],0,"legacy-stock-fallback"),
 ("aca-fallback",["verify-checked",aca,acaTask],0,"legacy-stock-fallback"),
 ("hole",["verify-checked",smallTask,smallTask],1,None),
 ("cross-target",["verify-fast",lib,smallTask],1,None),
 ("malformed",["verify-fast",bad,smallTask],1,None),
 ("missing-task",["verify-fast",small],1,None),
 ("legacy-small",["verify",small,smallTask],0,None)]
rows=[]
names=["verified","paProof","paSound","paConsistent","exportedNegative","exported"]
expected=[f"'Replay.{n}' does not depend on any axioms" for n in names]
def run(args):
 t=time.monotonic();p=subprocess.run([str(binary),*map(str,args)],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=150)
 return p,round((time.monotonic()-t)*1000)
for label,args,rc,engine in cases:
 p,ms=run(args)
 (out/(label+".stdout.json")).write_bytes(p.stdout);(out/(label+".stderr")).write_bytes(p.stderr)
 try: j=json.loads(p.stdout)
 except Exception: j={}
 ok=p.returncode==rc and (engine is None or j.get("engine")==engine)
 if engine:
  ok=ok and j.get("ok") is True and j.get("kernel") is True and j.get("verifiedBool") is True and j.get("taskPinned") is True
  if engine=="certificate-stock":
   ok=ok and j.get("receiptSchema")=="peanis/checked-pa/v1" and j.get("emitCommand")=="emit-checked" and j.get("verificationSource")=="linked-stock-v1"
   ok=ok and j.get("stdout","").splitlines()==expected and not j.get("stderr")
  else: ok=ok and j.get("receiptSchema")=="peanis/legacy/v0" and j.get("emitCommand")=="emit"
 row=dict(case=label,exit=p.returncode,engine=j.get("engine"),schema=j.get("receiptSchema"),verifiedBool=j.get("verifiedBool"),ms=ms,error=j.get("error"),passed=ok)
 rows.append(row);print(row,flush=True)
 if not ok:
  print("FAILURE",str(j.get("checkedFailure",j))[:3500],flush=True)
  (out/"summary.json").write_text(json.dumps(rows,indent=2),encoding="utf-8");raise SystemExit(1)
# Existing and new small hybrid emit source remain byte-for-byte equal.
old,_=run(["emit",small,smallTask]); hybrid,_=run(["emit-fast",small,smallTask])
assert old.returncode==hybrid.returncode==0 and old.stdout==hybrid.stdout
for label,src,task in [("small",small,smallTask),("medium",medium/"proof.json",medium/"task.json")]:
 emitted,_=run(["emit-checked",src,task]);assert emitted.returncode==0 and b"peanis/checked-pa/v1" in emitted.stdout
 source=out/(label+"-standalone.lean");source.write_bytes(emitted.stdout)
 t=time.monotonic();p=subprocess.run(["lean","+leanprover/lean4:v4.33.1","-M","4096","-T","10000000",str(source)],cwd=out,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=150)
 (out/(label+"-standalone.log")).write_bytes(p.stdout+p.stderr)
 assert p.returncode==0 and p.stdout.decode().splitlines()==expected and not p.stderr,(label,p.stdout[-2000:],p.stderr[-2000:])
 print(label,"standalone exact six outputs",round((time.monotonic()-t)*1000),"ms",flush=True)
(out/"summary.json").write_text(json.dumps(rows,indent=2),encoding="utf-8")
print("all hybrid/forced/exact-receipt and adversarial tests passed",flush=True)
