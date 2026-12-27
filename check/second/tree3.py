# tree3.py HOURS LIMIT LIST.json : tree2 but in the order of a list.  weight 41, own encoding, digits DIG in order. One incremental solve per piece (one.cpp), proof trimmed to the needed clauses, steps and units, then replayed with es7.py.
# A piece over the limit is cut in 8 by the signs of 4220 4320 4330, again by 4210 4310 4300 if needed.
import sys,os,itertools,random,subprocess,time,json,threading,numpy as np
H,LIM=float(sys.argv[1]),int(sys.argv[2]); NW=int(os.environ.get('NW','4')); D='w41/'; END=time.time()+H*3600; CUT=[(40,43,44),(39,42,41),(38,37,36)]
occ={t.split()[2]:int(t.split()[1]) for t in open('b41.cnf.map') if t.startswith('occ')}
L=sorted([a for a in occ if a[0]<'4' and a[3]=='0'],key=lambda s:(sum(map(int,s)),s))[2:]; assert len(L)==18; O=[occ[x] for x in L[::-1]]
P=list(itertools.combinations(range(18),6)); N=len(P); lock=threading.Lock()
lm=np.array([sum(1<<i for i in m) for m in P]); lu=np.array([sum(1<<i for i in range(m[-1]+1) if i not in m) for m in P]); open_=np.ones(N,bool); sub={}; busy=set(); hard=[]
def cover(a,b):
    h=((lm&a)==a)&((lu&b)==b); n=int((open_&h).sum()); open_[h]=False; return n
def full(p,pre):  # all parts below pre closed?
    s=sub.get(p,set()); return pre in s or (len(pre)<3 and any(len(x)>len(pre) and x[:len(pre)]==pre for x in s) and all(full(p,pre+(c,)) for c in range(8)))
def done(r):
    if r.get('part'):
        p=r['pos']; sub.setdefault(p,set()).add(tuple(r['part']))
        if full(p,()): n=int(open_[p]); open_[p]=False; return n
        return 0
    return cover(r['miss'],r['used'])
if os.path.exists(D+'closed.jsonl'):
    for l in open(D+'closed.jsonl'): done(json.loads(l))
if os.path.exists(D+'hard.txt'): hard=[(int(l.split()[0]),tuple(map(int,l.split()[1:]))) for l in open(D+'hard.txt')]
was=set(hard); todo=[]
for p,pre in hard: todo+=[(p,pre+(c,)) for c in range(8)]
hard=[t for t in todo if t not in was and t[1] not in sub.get(t[0],set())]
pool=set(int(x) for x in open('pool41')); ORDER=json.load(open(sys.argv[3])); INL=set(ORDER); g=random.Random(7)
def pick():
    with lock:
        for p in ORDER:
            if open_[p] and p not in busy and (p,()) not in was: busy.add(p); return p,()
        while any(t[0] in INL for t in hard):
            t=next(t for t in hard if t[0] in INL); hard.remove(t)
            if open_[t[0]]: return t
        return None
def work(w):
    z=subprocess.Popen(['./one','b41.cnf'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True); idle=0
    while time.time()<END and not os.path.exists(D+'stop'):
        t=pick()
        if t is None:
            idle+=1
            if idle>120: break
            time.sleep(10); continue
        idle=0; p,pre=t; k=P[p]; t0=time.time(); U=[-O[i] if i in k else O[i] for i in range(k[-1]+1)]
        X=[(1 if c>>(2-j)&1 else -1)*CUT[d][j] for d,c in enumerate(pre) for j in range(3)]; n=f'{D}t{w}'
        with lock: open(n+'.pool','w').write('\n'.join(map(str,sorted({1}|pool)))+'\n')
        z.stdin.write(' '.join(map(str,[n,n+'.pool',LIM if len(pre)<2 else 4*LIM]+U+X))+'\n'); z.stdin.flush(); a=z.stdout.readline().split(); s=time.time()-t0
        if a[1]=='UNSAT':
            keep=[int(x) for x in a[2].split(',')[1:]]; j=json.loads(subprocess.run([sys.executable,'../../../es7.py','replay',n+'.cnf',n+'.lrat'],capture_output=True,text=True).stdout.strip().splitlines()[-1])
            assert j['unsat_verified'] is True and set(keep)<=set(U+X); core=list(map(int,open(n+'.ids')))
            q=[x for x in keep if abs(x) in (36,37,38,39,40,41,42,43,44)]
            r=dict(pos=p,node=k,miss=sum(1<<i for i in range(18) if -O[i] in keep),used=sum(1<<i for i in range(18) if O[i] in keep),units=keep,steps=j['derived_clauses'],sha=j['cnf_sha256'],core=len(core),s=round(time.time()-t0,1))
            if q: r['part']=pre
            with lock: pool.update(core); r['new']=done(r); open(D+'closed.jsonl','a').write(json.dumps(r)+'\n')
        elif a[1]=='SAT-FULL':
            with lock: open(D+'SATFULL.txt','a').write(f'{p} {pre}\n')
        with lock:
            busy.discard(p)
            if a[1]!='UNSAT':
                was.add((p,pre)); open(D+'hard.txt','a').write(' '.join(map(str,(p,)+pre))+'\n')
                if len(pre)<3: hard.extend((p,pre+(c,)) for c in range(8))
            I=np.flatnonzero(open_); open(D+'log.txt','a').write(f"{time.strftime('%H:%M:%S')} {p} {pre} {a[1]} {s:.0f}s own {sum(int(open_[x]) for x in ORDER)} open {len(I)} hard {len(hard)} pool {len(pool)}\n")
            if a[1]=='UNSAT': open('pool41.new','w').write('\n'.join(map(str,sorted(pool)))+'\n'); os.replace('pool41.new','pool41')
T=[threading.Thread(target=work,args=(w,)) for w in range(NW)]; [x.start() for x in T]; [x.join() for x in T]; print('end',int(open_.sum()))
