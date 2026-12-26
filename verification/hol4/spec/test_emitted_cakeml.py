#!/usr/bin/env python3
"""Optional diagnostic against an independently built HOL-derived CakeML program.
The executable is not authenticated by this script and its native machine
correctness is not claimed. The exact bytes and complete host receipt are tested.
"""
import hashlib
from pathlib import Path
import subprocess
import sys

if len(sys.argv) != 2:
    raise SystemExit("usage: test_emitted_cakeml.py PATH_TO_GENERIC_APPLICATION")
exe=Path(sys.argv[1]).resolve()
d=Path(__file__).resolve().parent.parent/"fixtures/encoder"
a=(d/"reflexivity.authority").read_bytes()
b=(d/"reflexivity.proof").read_bytes()
z=(d/"zero_add.authority").read_bytes()
q=(d/"zero_add.proof").read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
print("executable_sha256="+sha(exe.read_bytes()))
for name,auth,proof,expected in [
    ("existing-reflexivity",a,b,True),
    ("existing-zero-add-induction",z,q,True),
    ("valid-wrong-target",a,q,False),
    ("valid-wrong-proof",z,b,False),
    ("truncated-proof",z,q[:-1],False),
    ("leading-zero-header",z,q.replace(b"M12-CONSTRUCTOR-1 182",b"M12-CONSTRUCTOR-1 0182"),False),
]:
    inp=auth+proof
    want=(b"ACCEPT-PA-AUTH-1\n"+inp+b"END-PA-ACCEPT-1\n") if expected else b"REJECT-PA-1\n"
    out=subprocess.run([exe],input=inp,capture_output=True,timeout=15)
    assert out.returncode==0 and out.stdout==want and not out.stderr, (name,out.returncode,out.stdout[:100],out.stderr)
    print(f"{name}: {'ACCEPT' if expected else 'REJECT'} auth={sha(auth)} proof={sha(proof)} receipt={sha(out.stdout)}")
print("PASS complete host record diagnostics")
