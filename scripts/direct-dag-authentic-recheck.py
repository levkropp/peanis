#!/usr/bin/env python3
"""Recheck the durable seven exact original PA tasks and unchanged PC4/PNC bytes.
No source replay, tree reconstruction, or new encoder claim after restoration.
The immutable unversioned native encoder comparison is separately archived.
"""
import json,hashlib,os,pathlib,time,subprocess
P=pathlib.Path; root=P.cwd(); prior=root/'integration-authentic'; out=root/'integration-v004-authentic';out.mkdir(exist_ok=False)
exe=str(root/'.lake/build/bin/peanis'); records=json.loads((prior/'report.json').read_text()); outrows=[]
sha=lambda b:hashlib.sha256(b).hexdigest()
def call(label,args):
    mem=int(next(x.split()[1] for x in open('/proc/meminfo') if x.startswith('MemAvailable:')))
    if mem<8388608:raise RuntimeError('memory guard '+str(mem))
    t=time.monotonic();p=subprocess.Popen([exe,*map(str,args)],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    try:
        while True:
            pid,status,usage=os.wait4(p.pid,os.WNOHANG)
            if pid:break
            if time.monotonic()-t>90:p.kill();pid,status,usage=os.wait4(p.pid,0);break
            time.sleep(.025)
        p.returncode=os.waitstatus_to_exitcode(status);stdout=p.stdout.read();stderr=p.stderr.read()
    finally:p.stdout.close();p.stderr.close()
    (out/(label+'.stdout')).write_bytes(stdout);(out/(label+'.stderr')).write_bytes(stderr)
    return dict(exit=p.returncode,wall_ms=round((time.monotonic()-t)*1000),peak_rss_kib=usage.ru_maxrss,stdoutSHA256=sha(stdout),stderrSHA256=sha(stderr),report=json.loads(stdout) if stdout else None)
v=call('version',['version']);assert v['exit']==0 and v['report']=={'name':'peanis','version':'0.0.4','lean':'4.33.1','ok':True}
limits=prior/'large-limits.json'; assert limits.is_file()
for rec in records:
    i=rec['sample'];task=prior/f'task-{i}.json';pc4=prior/f'packet-{i}.pc4';pnc=prior/f'packet-{i}.pnc';assert sha(task.read_bytes())==rec['taskSHA256'];assert sha(pc4.read_bytes())==rec['packetSHA256'];assert sha(pnc.read_bytes())==rec['packedSHA256']
    default=call(f'{i}-default',['check-dag',pc4,task]);assert default['exit']==rec['default']['exit'] and default['report']==rec['default']['report']
    large=call(f'{i}-large',['check-dag',pc4,task,limits]) if rec['large'] else None
    if large:assert large['exit']==rec['large']['exit'] and large['report']==rec['large']['report']
    packed=call(f'{i}-packed',['check-dag-packed',pnc,task,rec['packetSHA256'],*([limits] if large else [])]);assert packed['exit']==0 and packed['report']==rec['packed']['report']==(large or default)['report']
    row={k:rec[k]for k in ['sample','taskSHA256','packetSHA256','packedSHA256','replaySHA256','rawProofSHA256']};row.update(default=default,large=large,packed=packed);outrows.append(row);(out/'report.json').write_text(json.dumps(outrows,indent=2)+'\n');print(i,'versioned raw/packed same exact reports',flush=True)
