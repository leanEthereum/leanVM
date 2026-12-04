import re,sys
src=open(sys.argv[1]).read()
src=re.sub(r'\]\s*def c\d+ \(L : Link\) : Lcmd \(Op Reg\) Reg :=\s*\[',',',src)
body=src[src.index('LinstrR.'):]
body=body[:body.index('LinstrR.Lret')+12] if False else body
parts=re.split(r',?\s*LinstrR\.',body)[1:]
REG={1:'ra',2:'sp',8:'s0',9:'s1',0:'zero',3:'gp',4:'tp'}
for i in range(18,28): REG[i]='s%d'%(i-16)
for i in range(10,18): REG[i]='a%d'%(i-10)
for i in (5,6,7): REG[i]='t%d'%(i-5)
for i in range(28,32): REG[i]='t%d'%(i-25)
def tok(s): return re.findall(r'\(|\)|"[^"]*"|[^\s()]+',s)
def parse(ts,i=0):
    out=[]
    while i<len(ts):
        t=ts[i]
        if t=='(':
            sub,i=parse(ts,i+1); out.append(sub)
        elif t==')': return out,i+1
        else: out.append(t); i+=1
    return out,i
OPS={'add':'+','sub':'-','and':'&','or':'|','xor':'^','shl':'<<','shr':'>>u','sar':'>>s','mul':'*'}
def ev(x):
    if isinstance(x,str):
        m=re.match(r'Reg\.x(\d+)$',x)
        if m: return REG[int(m.group(1))]
        m=re.match(r'0x0*([0-9a-f]*)#64$',x)
        if m: return '0x'+(m.group(1) or '0')
        return x
    if not x: return '()'
    h=x[0]
    if h=='Expr.reg' or h=='LOperand.reg': return ev(x[1][0] if isinstance(x[1],list) else x[1]) if not isinstance(x[1],list) or len(x[1])==1 else ev(x[1])
    if h in('Expr.imm','LOperand.imm'): return ev(x[1])
    if h=='Expr.bin':
        op=x[1][0].split('.')[-1] if isinstance(x[1],list) else x[1]
        a,b=ev(x[2]),ev(x[3])
        if op=='add' and a=='0x0': return b
        return '(%s %s %s)'%(a,OPS.get(op,op),b)
    if h=='LOperand.cmp': return '%s %s %s'%(ev(x[2]),x[1].strip('"'),ev(x[3]))
    if len(x)==1: return ev(x[0])
    return ' '.join(ev(y) for y in x)
lab=None
for p in parts:
    p=' '.join(p.split()).rstrip(',]').strip()
    k,_,v=p.partition(' ')
    if k=='Llabel': lab=v.split()[-1]; continue
    if k=='Lcall':
        m=re.search(r'\[L\.([\w«»]+)\.idx\]',v); print('%s: call %s'%(lab,m.group(1) if m else v)); continue
    if k=='Lret': print('%s: ret'%lab); continue
    t,_=parse(tok(v))
    if k=='Lopn':
        o=t[0]; name=o[0].replace('Op.','')
        if name=='set': print('%s: %s := %s'%(lab,ev(o[1]),ev(o[2])))
        elif name=='load': print('%s: %s := load%s%s [%s]'%(lab,ev(o[1]),ev(o[2]).replace('Width.b',''),'s' if o[3]=='true' else '',ev(o[4])))
        elif name=='store': print('%s: store%s [%s] := %s'%(lab,ev(o[1]).replace('Width.b',''),ev(o[2]),ev(o[3])))
        else: print('%s: %s'%(lab,' '.join(map(ev,o))))
    elif k=='Lcond': print('%s: if %s goto %s'%(lab,ev(t[0]),t[1]))
    elif k=='Lgoto': print('%s: goto %s'%(lab,' '.join(map(ev,t))))
    else: print(lab,k,v)
