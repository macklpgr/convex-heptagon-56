# pair.py BASE a b HOURS LIMIT : all choices of 20-a unused U labels and 20-b unused Z labels of a two-sided cell. Random open choice, lazy solve (../one), proof trimmed, replayed with es7.py; the cited occupancy units close every choice that has them.
# Base with counts: a random part of the missing labels is fixed as missing, labels used in every open choice below are fixed as used, the rest is free. The size of the part adapts to the time spent.
# a==b: reversal exchanges the sides, so the transposed choice closes too. Records NAME/closed.jsonl; a piece over the limit goes to NAME/hard.txt and is tried again with a longer limit at the end.
import sys,os,itertools,random,subprocess,time,json,threading,numpy as np
B,a,b,H,LIM=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]); NW=int(os.environ.get('NW','4')); D=B+'_run/'; os.makedirs(D,exist_ok=True); END=time.time()+H*3600
occ=[int(l.split()[1]) for l in open(B+'.cnf.map') if l.startswith('occ')][:40]; O=[occ[2:20],occ[22:40]]
P=[list(itertools.combinations(range(18),20-x)) for x in (a,b)]; mk=[np.array([sum(1<<i for i in m) for m in p]) for p in P]; op=np.ones((len(P[0]),len(P[1])),bool); full=(1<<18)-1
lock=threading.Lock(); g=random.Random(int(os.environ.get('SEED','1'))); hard={}; busy={}
def cover(m,u): # m,u: per side masks of cited missing / used
    h=[((mk[s]&m[s])==m[s])&((mk[s]&u[s])==0) for s in (0,1)]; n0=int(op.sum()) if a==b else 0; x=np.ix_(h[0],h[1]); n=int(op[x].sum()); op[x]=False
    if a==b: x=np.ix_(h[1],h[0]); n+=int(op[x].sum()); op[x]=False
    return n
if os.path.exists(D+'closed.jsonl'):
    for l in open(D+'closed.jsonl'): r=json.loads(l); cover(r['miss'],r['used'])
pool=set(int(x) for x in open(D+'pool')) if os.path.exists(D+'pool') else {1}
left=int(op.sum())
from math import comb
ST0=1; st={d:[0.0,0.0] for d in range(0,29)} # d dropped -> [choices closed, seconds] (faded)
if os.path.exists(D+'st.json'): st={int(k):v for k,v in json.load(open(D+'st.json')).items()}
cur=[int(os.environ.get('D0','3'))]
BT=np.array([[1<<x for x in m] for m in P[0]],dtype=np.int64); KEEP=[8-int(x) for x in os.environ.get('DS','5').split(',')]; tm={}
def pick(): # exact greedy: the set of unused labels contained in most open choices (not already aimed at by a running job), per second of running mean time
    with lock:
        o2=op.copy()
        for f in busy.values():
            h=[((mk[s]&f[0][s])==f[0][s])&((mk[s]&f[1][s])==0) for s in (0,1)]; o2[np.ix_(h[0],h[1])]=False; o2[np.ix_(h[1],h[0])]=False
        I,J=np.nonzero(o2)
        if len(I)==0: return None
        BB=np.concatenate([BT[I],BT[J]<<18],1); best=None
        for kp in KEEP:
            k=np.concatenate([BB[:,list(c)].sum(1) for c in itertools.combinations(range(8),kp)]); u,c=np.unique(k,return_counts=True); ok=np.array([(int(x) not in hard) for x in u[np.argsort(-c)[:50]]]); 
            if not ok.any(): continue
            z=np.argsort(-c)[:50][ok][0]; t=tm.get(8-kp,{4:130,3:28,2:12,1:4}.get(8-kp,4)); v=c[z]/t
            if best is None or v>best[0]: best=(v,int(u[z]),8-kp,int(c[z]))
        v,key,d,pot=best; mm=[key&full,key>>18]; h=[(mk[s]&mm[s])==mm[s] for s in (0,1)]; x=o2[np.ix_(h[0],h[1])]; un=[int(np.bitwise_or.reduce(mk[0][h[0]][x.any(1)])),int(np.bitwise_or.reduce(mk[1][h[1]][x.any(0)]))]
        us=[full&~un[s] for s in (0,1)]; busy[key]=(mm,us)
        U=[-O[s][x] for s in (0,1) for x in range(18) if mm[s]>>x&1]+[O[s][x] for s in (0,1) for x in range(18) if us[s]>>x&1]
        return key,0,(LIM if d else 10*LIM),U,d,pot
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
            with lock: pool.update(core); new=cover(m,u); left=int(op.sum()); open(D+'closed.jsonl','a').write(json.dumps(dict(i=i,j=j,g=1,miss=m,used=u,units=keep,steps=q['derived_clauses'],sha=q['cnf_sha256'],core=len(core),s=round(s,1),new=new))+'\n')
        elif r[1]=='SAT-FULL' and d==0:
            with lock: open('SATFULL.txt','a').write(f'{B} {i} {j}\n')
        with lock:
            busy.pop(i,None); tm[d]=s if d not in tm else .85*tm[d]+.15*s
            learn(d,new,s,r[1]=='UNSAT')
            if r[1]!='UNSAT': hard[i]=d; open(D+'hard2.txt','a').write(f'{i} {j} {d}\n')
            open(D+'log.txt','a').write(f"{time.strftime('%H:%M:%S')} {i} {j} {r[1]} {s:.0f}s d {d} pot {pot} units {len(r[2].split(','))-1} core {r[6]} new {new} left {left} hard {len(hard)} pool {len(pool)}\n")
            if g.random()<2: open(D+'pool.new','w').write('\n'.join(map(str,sorted(pool)))+'\n'); os.replace(D+'pool.new',D+'pool'); json.dump(st,open(D+'st.json','w'))
T=[threading.Thread(target=work,args=(w,)) for w in range(NW)]; [x.start() for x in T]; [x.join() for x in T]; print(B,'end, left',int(op.sum()))
