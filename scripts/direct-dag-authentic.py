#!/usr/bin/env python3
"""Actual compiled CLI checks against separately pinned task.json, no old proof expansion."""
import json,hashlib,os,pathlib,time,subprocess
P=pathlib.Path; base=P.cwd(); out=base/'integration-authentic';out.mkdir(exist_ok=False)
exe=str(base/'.lake/build/bin/peanis'); old=base.parent/'peanis-v004-dag-design'; samples=json.loads((old/'benchmark-results.json').read_text());rows=[]
sha=lambda b:hashlib.sha256(b).hexdigest()
limit=['peanis/direct-dag-limits/v1',64*1024*1024,1000000,1000000,1000000,2000000,8192,1000000,32000000,100000,32000000,2*1024*1024,1024,1000000]
limits=out/'large-limits.json';limits.write_text(json.dumps(limit)+'\n')
def call(label,args):
    mem=int(next(x.split()[1] for x in open('/proc/meminfo') if x.startswith('MemAvailable:')))
    if mem<8388608:raise RuntimeError('memory guard '+str(mem))
    t=time.monotonic();p=subprocess.Popen([exe,*map(str,args)],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    try:
        # Each output is one small JSON report, so pipe buffers cannot stall valid cases.
        while True:
            pid,status,usage=os.wait4(p.pid,os.WNOHANG)
            if pid:break
            if time.monotonic()-t>90:p.kill();pid,status,usage=os.wait4(p.pid,0);break
            time.sleep(.025)
        p.returncode=os.waitstatus_to_exitcode(status)
        stdout=p.stdout.read();stderr=p.stderr.read()
    finally:p.stdout.close();p.stderr.close()
    (out/(label+'.stdout')).write_bytes(stdout);(out/(label+'.stderr')).write_bytes(stderr)
    obj=json.loads(stdout) if stdout else None
    return dict(exit=p.returncode,wall_ms=round((time.monotonic()-t)*1000),peak_rss_kib=usage.ru_maxrss,stdoutSHA256=sha(stdout),stderrSHA256=sha(stderr),report=obj)
for i,s in enumerate(samples):
    proof=(old/s['path']).resolve();task=proof.parent/'task.json';replay=proof.parent/'Replay.lean';data=task.read_bytes();assert sha(replay.read_bytes())==s['replay_sha256'];assert sha(proof.read_bytes())==s['proof_json_sha256']
    taskcopy=out/f'task-{i}.json';taskcopy.write_bytes(data);packet=out/f'packet-{i}.pc4'
    rec=dict(sample=i,task=str(task),taskSHA256=sha(data),replaySHA256=sha(replay.read_bytes()),rawProofSHA256=sha(proof.read_bytes()))
    rec['encode']=call(f'{i}-encode',['encode-dag',replay,packet]);assert rec['encode']['exit']==0
    raw=packet.read_bytes();assert raw==(old/f'actual-{i}.pc4').read_bytes();rec['packetSHA256']=sha(raw)
    rec['default']=call(f'{i}-default',['check-dag',packet,taskcopy]);assert rec['default']['exit'] in (0,1)
    args=['check-dag',packet,taskcopy,limits]; rec['large']=call(f'{i}-large',args) if rec['default']['exit'] else None
    accepted=rec['large'] or rec['default'];assert accepted['exit']==0 and accepted['report']['ok'] and accepted['report']['taskPinned'] and accepted['report']['kernel'] is False
    packed=out/f'packet-{i}.pnc';rec['compress']=call(f'{i}-compress',['dag-compress',packet,packed,'brotli']);assert rec['compress']['exit']==0
    rec['packed']=call(f'{i}-packed',['check-dag-packed',packed,taskcopy,rec['packetSHA256'],*([limits] if rec['large'] else [])]);assert rec['packed']['exit']==0 and rec['packed']['report']==accepted['report']
    rec['packedSHA256']=sha(packed.read_bytes());rows.append(rec);(out/'report.json').write_text(json.dumps(rows,indent=2)+'\n');print(i,'accepted',accepted['wall_ms'],'ms default',rec['default']['exit'],'packed',rec['packed']['wall_ms'],'ms',flush=True)
