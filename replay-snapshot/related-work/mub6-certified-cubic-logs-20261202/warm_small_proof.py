"""Read a bounded, physically ordered portion of the currently mapped Lean dependencies."""
import concurrent.futures,fcntl,os,re,struct,sys,time
from pathlib import Path
from collections import defaultdict
pid=int(sys.argv[1]); budget=int(sys.argv[2])*1024**2
items=defaultdict(lambda:[0,0]); current=None
for line in Path(f'/proc/{pid}/smaps').read_text().splitlines():
 if re.match('^[0-9a-f]+-',line):
  cols=line.split(maxsplit=5)
  current=cols[5] if len(cols)>5 and cols[5].startswith('/home/agony/') and cols[5].endswith(('.olean','.olean.private','.olean.server','.ir','.ir.sig','.olean.sig','.olean.private.sig','.olean.server.sig')) else None
 elif current:
  if line.startswith('Size:'):items[current][0]+=1024*int(line.split()[1])
  elif line.startswith('Rss:'):items[current][1]+=1024*int(line.split()[1])
paths=[];charge=0
for f,(size,rss) in sorted(items.items(),key=lambda p:p[1][0]-p[1][1],reverse=True):
 if rss*2>=size or size<4096 or size>65536:continue
 if charge+size>budget:continue
 paths.append(f);charge+=size
 if charge>budget-4096 or len(paths)>=60000:break
def locate(f):
 fd=os.open(f,os.O_RDONLY)
 try:
  st=os.fstat(fd);buf=bytearray(88)
  struct.pack_into('=QQIIII',buf,0,0,2**64-1,0,0,1,0)
  try:
   fcntl.ioctl(fd,0xC020660B,buf,True);lba=struct.unpack_from('=Q',buf,40)[0]
  except OSError:lba=0
  return (st.st_dev,lba or st.st_ino,st.st_size,f)
 finally:os.close(fd)
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
 entries=sorted(pool.map(locate,paths))
print('warming',len(entries),'mapped files, bytes',charge,flush=True)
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
