# pair.py BASE a b HOURS LIMIT : all choices of 20-a unused U labels and 20-b unused Z labels of a two-sided cell. Random open choice, lazy solve (../one), proof trimmed, replayed with es7.py; the cited occupancy units close every choice that has them.
# Base with counts: a random part of the missing labels is fixed as missing, labels used in every open choice below are fixed as used, the rest is free. The size of the part adapts to the time spent.
# a==b: reversal exchanges the sides, so the transposed choice closes too. Records NAME/closed.jsonl; a piece over the limit goes to NAME/hard.txt and is tried again with a longer limit at the end.
import sys,os,itertools,random,subprocess,time,json,threading,numpy as np
B,a,b,H,LIM=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]); NW=int(os.environ.get('NW','4')); D=B+'_run/'; os.makedirs(D,exist_ok=True); END=time.time()+H*3600
occ=[int(l.split()[1]) for l in open(B+'.cnf.map') if l.startswith('occ')][:40]; O=[occ[2:20],occ[22:40]]
P=[list(itertools.combinations(range(18),20-x)) for x in (a,b)]; mk=[np.array([sum(1<<i for i in m) for m in p]) for p in P]; op=np.ones((len(P[0]),len(P[1])),bool); full=(1<<18)-1
lock=threading.Lock(); g=random.Random(int(os.environ.get('SEED','1'))); hard={}; busy=set()
def cover(m,u): # m,u: per side masks of cited missing / used
    h=[((mk[s]&m[s])==m[s])&((mk[s]&u[s])==0) for s in (0,1)]; n0=int(op.sum()) if a==b else 0; x=np.ix_(h[0],h[1]); n=int(op[x].sum()); op[x]=False
    if a==b: x=np.ix_(h[1],h[0]); n+=int(op[x].sum()); op[x]=False
    return n
if os.path.exists(D+'closed.jsonl'):
    for l in open(D+'closed.jsonl'): r=json.loads(l); cover(r['miss'],r['used'])
if os.path.exists(D+'hard.txt'):
    for l in open(D+'hard.txt'): i,j,t=map(int,l.split()); hard[i,j]=t
pool=set(int(x) for x in open(D+'pool')) if os.path.exists(D+'pool') else {1}
left=int(op.sum())
from math import comb
ST0=1; st={d:[0.0,0.0] for d in range(0,29)} # d dropped -> [choices closed, seconds] (faded)
if os.path.exists(D+'st.json'): st={int(k):v for k,v in json.load(open(D+'st.json')).items()}
cur=[int(os.environ.get('D0','3'))]
def pick():
    with lock:
        for z in range(4000):
            i,j=g.randrange(op.shape[0]),g.randrange(op.shape[1])
            if op[i,j] and (i,j) not in busy: break
        else:
            R=np.flatnonzero(op.any(1))
            if len(R)==0: return None
            for _ in range(200):
                i=int(R[g.randrange(len(R))]); k=np.flatnonzero(op[i]); j=int(k[g.randrange(len(k))])
                if (i,j) not in busy: break
            else: return None
        ms=[(s,x) for s,m in ((0,P[0][i]),(1,P[1][j])) for x in m]; lvl=hard.get((i,j),99); d=max(0,min(int(os.environ.get('DMAX','99')),len(ms),lvl-1,cur[0]+g.choice([-1,0,0,1]))); busy.add((i,j)); best=None
        for dr in (g.sample(list(itertools.combinations(ms,d)),min(25 if op.size<2e7 else 6,comb(len(ms),d)))):
            mm=[sum(1<<x for s2,x in ms if s2==s and (s2,x) not in dr) for s in (0,1)]; h=[np.flatnonzero((mk[s]&mm[s])==mm[s]) for s in (0,1)]; sub=op[np.ix_(h[0],h[1])]; v=int(sub.sum())
            if best is None or v>best[0]: best=(v,set(dr),h,sub)
        v,dr,h,sub=best; ro=mk[0][h[0][sub.any(1)]]; co=mk[1][h[1][sub.any(0)]]; un=[int(np.bitwise_or.reduce(ro)),int(np.bitwise_or.reduce(co))]
        U=[-O[s][x] for s,x in ms if (s,x) not in dr]+[O[s][x] for s in (0,1) for x in range(18) if not un[s]>>x&1] # labels used in every open choice below: fixed as used
        return i,j,(LIM if d else 10*LIM),U,d,v
def learn(d,new,s,ok):
    for x in st: st[x][0]*=.995; st[x][1]*=.995
    st[d][0]+=new; st[d][1]+=s
    q=[(st[x][0]/st[x][1],x) for x in st if st[x][1]>20]
    if q: cur[0]=max(q)[1]
def work(w):
    global left
    z=subprocess.Popen(['../one',B+'.cnf'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True)
    while time.time()<END and not os.path.exists(D+'stop'):
        t=pick()
        if t is None:
            if not op.any(): break
            time.sleep(5); continue
        i,j,lim,U,d,pot=t; t0=time.time(); n=f'{D}t{w}'
        with lock: open(n+'.pool','w').write('\n'.join(map(str,sorted(pool)))+'\n')
        z.stdin.write(' '.join(map(str,[n,n+'.pool',lim]+U))+'\n'); z.stdin.flush(); r=z.stdout.readline().split(); s=time.time()-t0; new=0
        if r[1]=='UNSAT':
            keep=[int(x) for x in r[2].split(',')[1:]] if len(r[2])>1 else []; q=json.loads(subprocess.run([sys.executable,'../../../../es7.py','replay',n+'.cnf',n+'.lrat'],capture_output=True,text=True).stdout.strip().splitlines()[-1])
            assert q['unsat_verified'] is True and set(keep)<=set(U); core=list(map(int,open(n+'.ids'))); ks=set(keep)
            m=[sum(1<<x for x in range(18) if -O[s][x] in ks) for s in (0,1)]; u=[sum(1<<x for x in range(18) if O[s][x] in ks) for s in (0,1)]
            with lock: pool.update(core); new=cover(m,u); left=int(op.sum()); open(D+'closed.jsonl','a').write(json.dumps(dict(i=i,j=j,miss=m,used=u,units=keep,steps=q['derived_clauses'],sha=q['cnf_sha256'],core=len(core),s=round(s,1),new=new))+'\n')
        elif r[1]=='SAT-FULL' and d==0:
            with lock: open('SATFULL.txt','a').write(f'{B} {i} {j}\n')
        with lock:
            busy.discard((i,j))
            learn(d,new,s,r[1]=='UNSAT')
            if r[1]!='UNSAT': hard[i,j]=d; open(D+'hard.txt','a').write(f'{i} {j} {d}\n')
            open(D+'log.txt','a').write(f"{time.strftime('%H:%M:%S')} {i} {j} {r[1]} {s:.0f}s d {d} pot {pot} units {len(r[2].split(','))-1} core {r[6]} new {new} left {left} hard {len(hard)} pool {len(pool)}\n")
            if g.random()<2: open(D+'pool.new','w').write('\n'.join(map(str,sorted(pool)))+'\n'); os.replace(D+'pool.new',D+'pool'); json.dump(st,open(D+'st.json','w'))
T=[threading.Thread(target=work,args=(w,)) for w in range(NW)]; [x.start() for x in T]; [x.join() for x in T]; print(B,'end, left',int(op.sum()))
