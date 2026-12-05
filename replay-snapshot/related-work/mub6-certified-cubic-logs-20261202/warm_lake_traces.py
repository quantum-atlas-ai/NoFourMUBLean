"""Read a bounded, physically ordered portion of the currently mapped Lean dependencies."""
import concurrent.futures,fcntl,os,re,struct,sys,time
from pathlib import Path
from collections import defaultdict
import subprocess
roots=[]
for v in sys.argv[1:]:
 base=Path(v)
 roots.append(base/'.lake/build/lib/lean')
 pkg=base/'.lake/packages'
 if pkg.is_dir():roots.extend(p/'.lake/build/lib/lean' for p in pkg.iterdir())
paths=[]
for base in dict.fromkeys(roots):
 if base.is_dir():
  for path,dirs,names in os.walk(base):
   paths.extend(os.path.join(path,n) for n in names if n.endswith('.trace'))
charge=0
def locate(f):
 try:fd=os.open(f,os.O_RDONLY)
 except FileNotFoundError:return (0,0,0,None)
 try:
  st=os.fstat(fd);buf=bytearray(88)
  struct.pack_into('=QQIIII',buf,0,0,2**64-1,0,0,1,0)
  try:
   fcntl.ioctl(fd,0xC020660B,buf,True);lba=struct.unpack_from('=Q',buf,40)[0]
  except OSError:lba=0
  return (st.st_dev,lba or st.st_ino,st.st_size,f)
 finally:os.close(fd)
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
 entries=sorted(e for e in pool.map(locate,paths) if e[3] is not None)
print('warming',len(entries),'Lake trace files, bytes',sum(e[2] for e in entries),flush=True)
def read(e):
 _,_,n,f=e
 with open(f,'rb',buffering=0) as h:
  os.posix_fadvise(h.fileno(),0,0,os.POSIX_FADV_SEQUENTIAL)
  while h.read(256*1024):pass
 return n
start=time.monotonic();total=0
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
 for i in range(0,len(entries),16):
  total+=sum(pool.map(read,entries[i:i+16]))
  lag=total/(32*1024**2)-(time.monotonic()-start)
  if lag>0:time.sleep(min(lag,3))
print('staged',total,'bytes in',round(time.monotonic()-start,1),'seconds',flush=True)
