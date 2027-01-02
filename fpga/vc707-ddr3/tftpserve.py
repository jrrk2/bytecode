#!/usr/bin/env python3
"""tftpserve.py [directory] [port] : a read-only TFTP server for the board's loader (io/netboot.ml asks on port 6969).  No sudo, no installation.
At the board's prompt:  tftp(N,0)hol.img   with N the last number of this machine's address on 192.168.1.x.
It serves plain files of that one directory, and "vm.img" (what the loader asks for by itself) if there is one.  Ctrl-C stops it."""
import os, socket, struct, sys, threading
D = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "."); PORT = int(sys.argv[2]) if len(sys.argv) > 2 else 6969

def send(name, peer):
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); s.bind(("", 0)); s.settimeout(1.0)
    path = os.path.join(D, name)
    if os.path.basename(name) != name or not os.path.isfile(path):
        print(f"{peer[0]}: {name}: no such file here"); s.sendto(struct.pack("!HH", 5, 1) + b"file not found\0", peer); return
    d = open(path, "rb").read(); n = len(d) // 512 + 1; print(f"{peer[0]}: {name}, {len(d)} bytes")
    for b in range(1, n + 1):
        p = struct.pack("!HH", 3, b & 0xFFFF) + d[(b - 1) * 512:b * 512]
        for _ in range(10):
            s.sendto(p, peer)
            try:
                while True:
                    r, a = s.recvfrom(600)
                    if a[0] == peer[0] and len(r) >= 4 and struct.unpack("!HH", r[:4]) == (4, b & 0xFFFF): break
                break
            except socket.timeout: continue
        else: print(f"{peer[0]}: {name}: no answer at block {b} of {n}"); return
    print(f"{peer[0]}: {name}: sent")

u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); u.bind(("", PORT))
print(f"serving {D} on UDP port {PORT}:", " ".join(sorted(f for f in os.listdir(D) if f.endswith(".img"))) or "(no .img files)", flush=True)
try:
    while True:
        r, a = u.recvfrom(600)
        if len(r) > 4 and r[:2] == b"\0\1": threading.Thread(target=send, args=(r[2:].split(b"\0")[0].decode("latin1"), a), daemon=True).start()
except KeyboardInterrupt: pass
