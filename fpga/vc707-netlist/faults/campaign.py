import json, subprocess, sys, re
base = open('mini.fasm').read().split('\n'); out = open(sys.argv[2], 'a')
for k, l in enumerate(open(sys.argv[1])):
    m = json.loads(l); f = base[:]; f[m['line']] = m['new']; open('m.fasm', 'w').write('\n'.join(f))
    r = subprocess.run(['bash', 'lvs.sh', 'm.fasm', 'mw'], capture_output=True, text=True).stdout.strip()
    m['result'] = r; m['caught'] = not re.search(r'rc 0 \d+ proved, 0 differ, 0 unknown', r)
    try: m['diff'] = [x.strip() for x in open('mw/lvs.log') if 'DIFFER' in x or 'differ' in x and ', 0 differ' not in x][:4]
    except Exception: pass
    out.write(json.dumps(m) + '\n'); out.flush()
