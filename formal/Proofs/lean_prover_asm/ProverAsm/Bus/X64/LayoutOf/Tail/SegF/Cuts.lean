module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Cuts
public import ProverAsm.Runtime.X64.ReserveVerifier
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.Walk
public import Elf.X64.Sym.Cfg.CallFast
import ProverAsm.Heavy

/-!
# `layout_of`, directives 763 to 1047: the cuts of the filter

The filter of the columns 0 to 209 has no input: which column it finds next depends only on the place where it starts.
So each push has a walk of its own, with numbers in all registers but the buffer's address and capacity. The code tests
32 columns at one time while 32 are left, then one at a time.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Filter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Known
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Body (sgW)
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (ky liveC shut)
open ProverAsm.Runtime.X64.ReserveVerifier (reserveSym)

@[expose] public section

/-- The constants that the filter reads, in regions 8 to 21. -/
def cs : List (Label × Nat) := [(".LCPI327_6", 32), (".LCPI327_7", 32), (".LCPI327_8", 32), (".LCPI327_9", 32),
  (".LCPI327_10", 32), (".LCPI327_11", 32), (".LCPI327_12", 32), (".LCPI327_13", 32), (".LCPI327_14", 8),
  (".LCPI327_15", 8), (".LCPI327_16", 8), (".LCPI327_17", 8), (".LCPI327_18", 32), (".LCPI327_19", 8)]

/-- Their words. -/
def csW : List Write := ((List.range 8).flatMap fun r ↦ (List.range 4).map fun j ↦
    ⟨8 + r, 8 * j, 8, .lit (28 - 4 * r + j)⟩) ++
  [⟨16, 0, 8, .lit 0x8000000000000049⟩, ⟨17, 0, 8, .lit 0x8000000000000056⟩, ⟨18, 0, 8, .lit 0xffffffffffffff4d⟩,
    ⟨19, 0, 8, .lit 0x7fffffffffffffa8⟩, ⟨20, 0, 8, .lit 0x191a1b1c1d1e1f20⟩, ⟨20, 8, 8, .lit 0x1112131415161718⟩,
    ⟨20, 16, 8, .lit 0x090a0b0c0d0e0f10⟩, ⟨20, 24, 8, .lit 0x0102030405060708⟩, ⟨21, 0, 8, .lit 32⟩]

/-- The four broadcast constants on the stack. -/
def bcW : List Write := (List.range 4).flatMap fun j ↦ [sp (528 + 8 * j) (.lit 0x8000000000000049),
  sp (384 + 8 * j) (.lit 0x8000000000000056), sp (176 + 8 * j) (.lit 0xffffffffffffff4d),
  sp (816 + 8 * j) (.lit 0x7fffffffffffffa8)]

def ws0 : List Write := wsS ++ sgW ++ csW

def rgS : List (Reg64 × Sym) := [(.r12, .var 90), (.r13, .lit 210)]

/-- The start, before and after the constants are known. -/
def a0 : Cut2 := mkT cs bdA 763 768 [] rgS [] (wsS ++ sgW)
def a1 : Cut2 := { a0 with words := a0.words ++ csW }

/-- After the `malloc` of the buffer, ghost 97, and after its test. -/
def a2 : Cut2 := mkT cs bdA 768 2021 [] ((.rax, .var 97) :: rgS) [] ws0
def a3 : Cut2 := mkT cs bdA 770 0 [] ((.rax, .var 97) :: rgS) [] ws0
def a4 : Cut2 := mkT cs bdA 770 0 [(97, 32)] ((.rax, .ptr 22 0) :: rgS) [] ws0

/-- The frame of the loop, with `n` columns in the buffer; its address, the word at 24, is apart. -/
def wsN (n : Nat) : List Write := ws0 ++ bcW ++ [sp 16 (.var 98), sp 32 (.lit n)]
def wsL (n : Nat) : List Write := wsN n ++ [sp 24 (.var 97)]

def rgL (i : Nat) : List (Reg64 × Sym) := [(.rbx, .ptr 0 24), (.r12, .var 90), (.r13, .lit 210),
  (.r14, .lit (ky i + 1))]

/-- Before the search for column `i + 1`: column `i` is the last one in the buffer, ghost 97 of capacity 98. -/
def sC (i : Nat) : Cut2 := mkT cs bdA 803 794 [] ((.rax, .var 97) :: (.r15, .lit (i + 1)) :: rgL i) [] (wsL (i + 1))

/-- After the growth of the buffer, for column `i + 1`. -/
def gC (i : Nat) : Cut2 :=
  mkT cs bdA 794 0 [] ((.rbp, .lit (i + 1)) :: (.r15, .lit (ky (i + 1))) :: rgL (i + 1)) [] (wsL (i + 1))

/-- Before the push of column `i + 1`; then with its place open. -/
def pC (i : Nat) : Cut2 := mkT cs bdA 796 0 []
  ((.rax, .var 97) :: (.rsi, .lit (i + 1)) :: (.r15, .lit (ky (i + 1))) :: rgL (i + 1)) [] (wsL (i + 1))
def q0 (i : Nat) : Cut2 := mkT cs bdA 796 0 [(99, 8)]
  ((.rsi, .lit (i + 1)) :: (.r15, .lit (ky (i + 1))) :: rgL (i + 1)) [] (wsN (i + 1))

/-- The buffer's address, from the open place `n`. -/
def bufS (n : Nat) : Sym := .ptr 22 (-((8 * n : Nat) : Int))
def qC (i : Nat) : Cut2 := { q0 i with
  regs := (.rax, bufS (i + 1)) :: (q0 i).regs
  words := (q0 i).words ++ [sp 24 (bufS (i + 1))] }

/-- After the last push. -/
def rgE : List (Reg64 × Sym) := [(.r12, .var 90), (.r13, .lit 210), (.r15, .lit 108)]
def wsE : List Write := wsS ++ [sp 16 (.var 98), sp 24 (.var 97)]
def eC : Cut2 := mkT cs bdA 1024 0 [] rgE [] wsE

/-- After the push of column `i + 1`. -/
def nx (i : Nat) : Cut2 := if i < 106 then sC (i + 1) else eC

/-! ## The sizes -/

/-- The constants are not necessary any more. -/
def b0 : Cut2 := mkT [] bdA 1024 1032 [] rgE [] wsE

def rgF : List (Reg64 × Sym) := [(.rax, .var 92), (.rbp, .var 97), (.r12, .var 90), (.r13, .lit 210), (.r15, .lit 108)]
def wsG : List Write := wsS ++ [sp 304 (.var 98)]

/-- After the `malloc` of the sizes, ghost 92, and after its test. -/
def b1 : Cut2 := mkT [] bdA 1032 2026 [] rgF [] wsG
def b2 : Cut2 := mkT [] bdA 1034 0 [] rgF [] wsG

/-- The frame without the address of the sizes of all columns, at 8. -/
def wsO : List Write := wsS.filter (fun w ↦ decide (w.off ≠ 16)) ++ [sp 304 (.var 98)]

/-- The columns, the sizes of all columns and the new block are open: regions 8, 9, 10. -/
def b3 : Cut2 := mkT [] bdA 1034 0 [(97, 864), (90, 1680), (92, 864)] [(.rax, .ptr 10 0), (.rbp, .ptr 8 0),
  (.r12, .ptr 9 0), (.r13, .lit 210), (.r15, .lit 108)] [] wsO
def idW : List Write := (List.range 108).map fun i ↦ ⟨8, 8 * i, 8, .lit (ky i)⟩
def kpW : List Write := (List.range 210).map fun c ↦ ⟨9, 8 * c, 8, .var (400 + c)⟩
def b4 : Cut2 := { b3 with words := b3.words ++ (sp 8 (.ptr 9 0) :: (idW ++ kpW)) }

/-- The sizes of the stacked columns. -/
def szW : List Write := (List.range 108).map fun i ↦ ⟨10, 8 * i, 8, .var (400 + ky i)⟩

/-- The jumps of the filter, a hint for the walks. -/
def jF : List (Nat × Nat) := [(765, 1016), (769, 2017), (776, 1024), (787, 803), (802, 1024), (808, 812), (810, 961),
  (946, 983), (958, 828), (960, 1022), (963, 976), (970, 976), (973, 961), (974, 1022), (980, 796), (981, 788),
  (1002, 1009), (1007, 796), (1008, 788), (1014, 796), (1015, 788), (1021, 1047), (1033, 2022), (1040, 1998),
  (1045, 1037)]

/-! ## The checks -/

/-! The first argument `jt` of a check is the table of the jumps. -/

/-- The bytes of a constant in the program's file. -/
def tabOf (l : Label) : Option (Label × List UInt8) :=
  ProverAsm.Contract.Prove.EntryImage.layoutImage.tables.find? fun t ↦ decide (t.1 = l)

def cstCk (cs : List (Label × Nat)) : Bool := cs.all fun q ↦ match tabOf q.1 with
  | some t => decide (0 < q.2 ∧ t.2.length = q.2)
  | none => false

def cstW (cs : List (Label × Nat)) (A : Cut2) (w : Write) : Bool :=
  decide (8 ≤ w.r ∧ w.n = 8) && match cs[w.r - 8]?, w.v with
  | some q, .lit v => (match tabOf q.1 with
    | some t => (List.range 8).all fun i ↦ decide (t.2[w.off + i]? = some (Sym.byteOf (BitVec.ofNat 64 v) i))
    | none => false) && decide (A.S.labels.lookup q.1 = some w.r)
  | _, _ => false

/-- `eCk` and `kCk` by one search for each word, with `nb` fixed regions. -/
def eN (nb : Nat) (σs : List (Nat × Sym)) (A B : Cut2) (Sy : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOkF 18 σs A B nb Sy lim && edgeCk 912 nb [1] A B σs nb lim

noncomputable def kN (nb : Nat) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2) (Sy : SState)
    (lim clim : List (Nat × Nat × Nat)) : Bool :=
  callOkX 18 [] res resM A B B.rs.length Sy lim clim && callCk 912 nb [1] A B [] res resM Sy lim clim

/-- The walk to the `malloc` of `sz` bytes, whose result is ghost `j`. -/
noncomputable def malCk (jt : List (Nat × Nat)) (nb : Nat) (A B : Cut2) (j sz : Nat) : Bool :=
  match run code jt [] A.i A.S with
  | some [⟨_, Sy, .call l i⟩] => decide (l = "malloc" ∧ i = B.i ∧ A.ret = B.i ∧ Sy.reg .rdi = some (.lit sz)) &&
      kN nb [(.rax, j)] [] A B Sy A.dirty []
  | _ => false

/-- A leaf after it: the block is not null, or the code stops. -/
def nulS (nb : Nat) (B C : Cut2) (j : Nat) (lf : Leaf) : Bool :=
  match lf.stop with
  | .call l i => decide (l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ i = B.ret ∧ lf.S.reg .rdi = some (.lit 8))
  | .at i => decide (i = C.i) && lf.conds.any (fun c ↦ decide (c = liveC j)) && eN nb [] B C lf.S B.dirty
  | _ => false

def nulCk (jt : List (Nat × Nat)) (nb : Nat) (B C : Cut2) (j : Nat) : Bool :=
  match run code jt [C.i] B.i B.S with
  | some lv => lv.all (nulS nb B C j)
  | none => false

/-- A walk, all leaves at the cut `B` with a state that meets `f`. -/
def toCk (jt : List (Nat × Nat)) (nb : Nat) (ns : List Nat) (σs : List (Nat × Sym)) (A B : Cut2) (f : SState → Bool) :
    Bool :=
  match run code jt ns A.i A.S with
  | some lv => lv.all fun lf ↦ match lf.stop with
    | .at i => decide (i = B.i) && f lf.S && eN nb σs A B lf.S A.dirty
    | _ => false
  | none => false

/-- A walk, all leaves at the cut `B`, where the words `kp` are known. -/
def oneCk (jt : List (Nat × Nat)) (nb : Nat) (ns : List Nat) (σs : List (Nat × Sym)) (A B : Cut2) (kp : List Write) :
    Bool :=
  toCk jt nb ns σs A B fun Sy ↦ kp.all (wordOkF 18 [] A.toCut A.toCut Sy)

/-- The walk to a call of `l` with the arguments `args`. Its other leaves have a condition of `dead`. -/
noncomputable def calCk (jt : List (Nat × Nat)) (nb : Nat) (ns : List Nat) (A B : Cut2) (l : Label)
    (args : List (Reg64 × Sym)) (res : List (Reg64 × Nat)) (resM clim : List (Nat × Nat × Nat))
    (dead : List (SBool × Bool)) : Bool :=
  decide (A.ret = B.i) && match run code jt ns A.i A.S with
  | some lv => lv.all fun lf ↦ match lf.stop with
    | .call l' i => decide (l' = l ∧ i = B.i) && args.all (fun q ↦ decide (lf.S.reg q.1 = some q.2)) &&
        kN nb res resM A B lf.S A.dirty clim
    | .at _ => lf.conds.any fun c ↦ dead.contains c
    | _ => false
  | none => false

/-- The buffer has a place for column `i + 1`. -/
def roomC (i : Nat) (v : Bool) : SBool × Bool := (.not (.cmp .eq .W64 (.lit (i + 1)) (.var 98)), v)

/-- The leaf of the search for column `i + 1`: at the push, or at the growth of the buffer. -/
noncomputable def findS (i : Nat) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at j => decide (j = 796) && lf.conds.any (fun c ↦ decide (c = roomC i true)) &&
      eN 22 [] (sC i) (pC i) lf.S (sC i).dirty
  | .call l j => decide (l = reserveSym ∧ j = 794) && lf.conds.any (fun c ↦ decide (c = roomC i false)) &&
      [(.rdi, .ptr 0 24), (.rsi, .lit (i + 1)), (.rdx, .lit 1), (.rcx, .lit 8)].all
        (fun q : Reg64 × Sym ↦ decide (lf.S.reg q.1 = some q.2)) &&
      [sp 16 (.var 98), sp 24 (.var 97)].all (wordOkF 18 [] (sC i).toCut (sC i).toCut lf.S) &&
      kN 22 [] [(0, 24, 98), (0, 32, 97)] (sC i) (gC i) lf.S (sC i).dirty [(0, 24, 40)]
  | _ => false

noncomputable def findCk (i : Nat) : Bool :=
  match runX code jF [796] 803 (sC i).S with
  | some lv => lv.all (findS i)
  | none => false

/-- The checks of the push of column `i + 1`. -/
def pushCk (i : Nat) : Bool :=
  oneCk jF 22 [796] [] (gC i) (pC i) [] && stFree (some 99) (pC i).S && eN 22 [] (pC i) (q0 i) (pC i).S [] &&
    oneCk jF 22 [803, 1024] [(97, bufS (i + 1))] (qC i) (nx i) [⟨22, 0, 8, .lit (ky (i + 1))⟩]

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Filter
