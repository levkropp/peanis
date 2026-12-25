import pathlib,json,subprocess,os,hashlib,re,time
import argparse,tempfile
root=pathlib.Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser(description="Stock exact old/direct theorem and constructor-table comparison")
parser.add_argument("--case",action="append",nargs=3,default=[],metavar=("LABEL","PROOF","TASK"))
parser.add_argument("--output",type=pathlib.Path)
opts=parser.parse_args()
fixtures=(opts.output or pathlib.Path(tempfile.mkdtemp(prefix="peanis-direct-exact-"))).resolve()
fixtures.mkdir(parents=True,exist_ok=True)
bin=root/".lake"/"build"/"bin"/("peanis.exe" if os.name=="nt" else "peanis")
env=os.environ.copy()
small=root/"Examples"/"induction.json"
task=json.loads(small.read_text(encoding="utf-8-sig"));task[2]="?"
smalltask=fixtures/"small-task.json";smalltask.write_text(json.dumps(task,separators=(",",":")),encoding="utf-8")
cases=[("small",small,smalltask),*[(l,pathlib.Path(p).resolve(),pathlib.Path(t).resolve()) for l,p,t in opts.case]]
pattern=re.compile(r'(def target : Peanis\.Form :=\n  peanis_table% "[^"]*"\nnoncomputable def certificate : Peanis\.Proof :=\n  peanis_table% "[^"]*")')
def command(args,cwd,logs,env,capped=True):
 t=time.monotonic();p=subprocess.run([str(x) for x in args],cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=120)
 (cwd/(logs+".stdout")).write_bytes(p.stdout);(cwd/(logs+".stderr")).write_bytes(p.stderr)
 if p.returncode:raise RuntimeError((logs,p.returncode,p.stdout[-3000:],p.stderr[-3000:]))
 return p.stdout,round((time.monotonic()-t)*1000)
summary=[]
for label,proof,task in cases:
 d=fixtures/("compare-"+label);d.mkdir(exist_ok=True)
 legacy,_=command([bin,"emit",proof,task],root, str(d/"emit-old"),env)
 direct,_=command([bin,"emit-direct",proof,task],root, str(d/"emit-new"),env)
 l=legacy.decode().replace("\r\n","\n");n=direct.decode().replace("\r\n","\n")
 (d/"LegacyStandalone.lean").write_text(l,encoding="utf-8");(d/"DirectStandalone.lean").write_text(n,encoding="utf-8")
 lt=pattern.search(l);nt=pattern.search(n);assert lt and nt and lt.group(1)==nt.group(1)
 pin=hashlib.sha256(lt.group(1).encode()).hexdigest()
 assert "theorem verified :" in l and "theorem verified :" not in n and "peanis/direct-pa/v1" in n
 def suffix(s,ns):
  i=s.index("namespace Replay\n");q=s[i:].replace("namespace Replay\n",f"namespace {ns}\n").replace("end Replay\n",f"end {ns}\n").replace("`Replay.directProof",f"`{ns}.directProof")
  return "import Peanis.Export\nimport Peanis.Direct\n"+q
 legacy_add="""
namespace ReplayOld
open Peanis
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Env) : Holds ρ target := accept_sound verified ρ
theorem paConsistent : ¬ Derives .pa [] .bot := consistent .pa
end ReplayOld
"""
 (d/"Legacy.lean").write_text(suffix(l,"ReplayOld")+legacy_add,encoding="utf-8")
 (d/"Direct.lean").write_text(suffix(n,"ReplayNew"),encoding="utf-8")
 cmp="""import Legacy
import Direct
open Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option Elab.async false
namespace Exact
run_cmd do
  for s in ["paProof","paSound","paConsistent","exportedNegative","exported"] do
    let old := Name.str (Name.str .anonymous "ReplayOld") s
    let new := Name.str (Name.str .anonymous "ReplayNew") s
    let out := Name.str (Name.str .anonymous "Exact") s
    let env ← getEnv
    let some oi := env.find? old | throwError "old theorem missing {old}"
    let v := Expr.const new []
    let .ok ty := Kernel.check env {} v | throwError "stock check failed {new}"
    let .ok true := Kernel.isDefEq env {} ty oi.type | throwError "stock type mismatch {s}"
    Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=out,levelParams:=[],type:=oi.type,value:=v})
    unless (← collectAxioms out).isEmpty do throwError "nonzero axiom {s}"
    logInfo m!"exact stock type and zero axioms {s}"
end Exact
"""
 (d/"Compare.lean").write_text(cmp,encoding="utf-8")
 e=env.copy();e["LEAN_PATH"]=os.pathsep.join([str(d),str(root/".lake"/"build"/"lib"/"lean")]);e["LEAN_SRC_PATH"]=""
 old,oldms=command(["lean","+leanprover/lean4:v4.33.1","-M","4096","-T","10000000","-o","Legacy.olean","Legacy.lean"],d,"old",e)
 new,newms=command(["lean","+leanprover/lean4:v4.33.1","-M","4096","-T","10000000","-o","Direct.olean","Direct.lean"],d,"new",e)
 audit,auditms=command(["lean","+leanprover/lean4:v4.33.1","-M","4096","-T","10000000","Compare.lean"],d,"audit",e)
 a=audit.decode();assert a.count("exact stock type and zero axioms")==5,a
 summary.append(dict(case=label,identicalTargetCertificateSHA256=pin,old_ms=oldms,new_ms=newms,exact_audit_ms=auditms,exactOutputs=5))
 print(summary[-1],flush=True)
(fixtures/"exact-summary.json").write_text(json.dumps(summary,indent=2),encoding="utf-8")