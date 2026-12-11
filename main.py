import os
def rep(l,n):
 r=1;s=l;t=l*n
 while s<t:r|=r<<s;s+=s
 return r
def cap(it,W,tv):
 l=tv.bit_length()+2;R=rep(l,W+1);H=R<<l-1;F=(1<<l*(W+1))-1;d=0;m=l-1
 for w,v in it:
  b=(d+v*R)<<w*l;t=((b|H)-d)&H;d=(d^((d^b)&(t-(t>>m))))&F
 return d>>l*W&((1<<l)-1)
def val(it,W,tv,mw):
 l=((W+mw).bit_length()+9)//8*8;R=rep(l,tv+1);H=R<<l-1;F=(1<<l*(tv+1))-1
 I=W+1;d=I*R^I;lo={};m=l-1;lim=l*(tv+9)
 for w,v in it:
  b=((d+w*R)<<v*l)|(lo.get(v) or lo.setdefault(v,I*rep(l,v)&((1<<v*l)-1)))
  t=((d|H)-b)&H;d^=(d^b)&(t-(t>>m))
  if d.bit_length()>lim:d&=F
 d&=F;k=l//8;raw=d.to_bytes(k*(tv+1),'little')
 for v in range(tv,-1,-1):
  if int.from_bytes(raw[v*k:v*k+k],'little')<=W:return v
 return 0
def bnb(it,W,cp=6000):
 it=sorted(it,key=lambda p:p[1]/p[0],reverse=True);n=len(it);pw=[0]*(n+1);pv=[0]*(n+1)
 for i,(w,v) in enumerate(it):pw[i+1]=pw[i]+w;pv[i+1]=pv[i]+v
 cv=cw=0
 for w,v in it:
  if cw+w<=W:cw+=w;cv+=v
 best=max(cv,max(v for w,v in it))
 from _bisect import bisect_right as br
 st=[(0,0,0)];nd=0
 while st:
  i,cw,cv=st.pop();nd+=1
  if nd>cp:return -1
  if cv>best:best=cv
  if i>=n:continue
  room=W-cw;j=br(pw,pw[i]+room,i+1,n+1)-1;bd=cv+pv[j]-pv[i]
  if j<n:bd+=(room-pw[j]+pw[i])*it[j][1]/it[j][0]
  if bd<=best+1e-9:continue
  st.append((i+1,cw,cv));w,v=it[i]
  if cw+w<=W:st.append((i+1,cw+w,cv+v))
 return best
def mitm(it,W,tv):
 h=len(it)//2;vb=tv.bit_length();vm=(1<<vb)-1;L=[0];R=[0]
 for w,v in it[:h]:
  d=w<<vb|v;L+=[s+d for s in L if (s>>vb)+w<=W]
 for w,v in it[h:]:
  d=w<<vb|v;R+=[s+d for s in R if (s>>vb)+w<=W]
 R.sort();rw=[];rv=[];mv=-1
 for s in R:
  v=s&vm
  if v>mv:mv=v;rw.append(s>>vb);rv.append(v)
 from _bisect import bisect_right as br
 return max((s&vm)+rv[br(rw,W-(s>>vb))-1] for s in L)
def solve(ws,vs,W):
 if sum(ws)<=W:return sum(vs)
 it=[(w,v) for w,v in zip(ws,vs) if w<=W and v]
 if not it:return 0
 tw=tv=0
 for w,v in it:tw+=w;tv+=v
 if tw<=W:return tv
 n=len(it)
 if W<=4000 and n>4*W+64:
  g={}
  for w,v in it:g.setdefault(w,[]).append(v)
  it=[]
  for w,a in g.items():
   k=W//w
   if len(a)>k:a.sort(reverse=True);del a[k:]
   it+=[(w,v) for v in a]
  n=len(it);tv=sum(v for w,v in it)
 lc=tv.bit_length()+2;cc=n*W*lc;vc=n*tv*56
 if min(cc,vc)>1200000 and n<=300:
  a=tv/tw
  if max(abs(v-a*w) for w,v in it)>0.5*tv/n:
   r=bnb(it,W)
   if r>=0:return r
  if n<=34:return mitm(it,W,tv)
 if cc<=vc and W*lc<=4000000:return cap(it,W,tv)
 if tv*64<=4000000:return val(it,W,tv,max(w for w,v in it))
 r=bnb(it,W,20000)
 return r if r>=0 else cap(it,W,tv) if cc<=vc else val(it,W,tv,max(w for w,v in it))
name=os.listdir('/input')[0]
a=list(map(int,open('/input/'+name,'rb').read().split()));o=[];i=1
for _ in range(a[0]):
 n=a[i];W=a[i+1];i+=2;o.append(str(solve(a[i:i+2*n:2],a[i+1:i+2*n:2],W)));i+=2*n
fd=os.open('/output/'+name[:-3]+'.out',os.O_WRONLY|os.O_CREAT|os.O_TRUNC,0o644)
os.write(fd,('\n'.join(o)+'\n').encode());os._exit(0)
