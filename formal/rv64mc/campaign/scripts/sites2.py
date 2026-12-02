# sites2.py NAME [GEN]: every call site of the link field NAME (`L.<NAME>.idx`) in the templates of Rv64mc/GEN
# (default Gen; GenF for the faithful image), with the instructions that last set a0 to a2 before it. Run from
# formal/rv64mc.
import re,sys,glob
target=sys.argv[1]
GEN=sys.argv[2] if len(sys.argv)>2 else 'Gen'
def short(x):
    for a,b in [('LinstrR.',''),('Expr.',''),('BinOp.',''),('Reg.',''),('Op.',''),('0x000000000000','0x'),
                ('LOperand.','')]:
        x=x.replace(a,b)
    return x
for f in sorted(glob.glob('Rv64mc/%s/Tmpl/**/*.lean'%GEN,recursive=True)):
    lines=[l.strip() for l in open(f) if 'Linstr' in l]
    ins=[l for l in lines if 'Llabel' not in l]
    for k,l in enumerate(ins):
        if ('L.%s.idx'%target) in l and ('Lcall' in l or 'Ltail' in l):
            out={}
            for r in ['x10','x11','x12']:
                for q in range(k-1,max(-1,k-40),-1):
                    x=ins[q]
                    if re.search(r'Op\.(set|load) \(Reg\.%s\)'%r, x) or 'Lcall' in x:
                        out[r]=short(x)[:110] if 'Lcall' not in x else 'CALL '+short(x)[-40:]
                        break
            print(f.split('Tmpl/')[1].replace('.lean',''),k, 'tail' if 'Ltail' in l else '')
            for r in ['x10','x11','x12']: print('   ',r,out.get(r,'?'))
