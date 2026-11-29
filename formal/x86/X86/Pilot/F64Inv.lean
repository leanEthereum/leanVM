module

public import X86.Pilot.XmulXAt
public import X86.Code.F.Inv
public meta import X86.Code.F.Inv
public meta import X86.Sym
public meta import X86.Sym.Facts

/-!
# Pilot: `gf2_64::F64::inv`, an addition chain

`F64::inv(self) = self^(2^64 - 2)` by Itoh-Tsujii (`crates/stable_prover/primitives/src/field/gf2_64.rs`): `t = [x; 9]`,
step `i` of `STEPS` making `t[i + 1] = t[i]^(2^n) t[k]`, then `t[8]` squared. `t` lives in the red zone (RSP - 72),
`STEPS` is read-only data. The walks are cut at both loops' heads, so no term nests more than two products: one walk
per step to the squarings' head and one from there to the next step (the step's `(n, k)` literals from the table), one
walk for a squaring.
-/

namespace X86.Pilot.F64Inv

open X86.Sym X86.Code.F.Inv X86.Pilot.ReduceMap
open X86.Pilot.XmulXAt (pS redX redT redX_eval redT_eval mulF64 prod_lane0 prod_lane1)

@[expose] public section

/-- `STEPS`' label. -/
def tL : Label := ".Lanon.eb238ffa0a3f8e19f3894eb52715bb01.0"

/-- `STEPS`: squarings `n`, then the product with `t[k]`. -/
def steps : List (Nat × Nat) := [(1, 0), (1, 0), (3, 2), (6, 3), (12, 4), (24, 5), (12, 4), (3, 2)]
def stN (i : Nat) : Nat := (steps.getD i (0, 0)).1
def stK (i : Nat) : Nat := (steps.getD i (0, 0)).2

/-- `STEPS`' words, as the walks know them (region 1). -/
def known : List Write := (steps.zipIdx.map fun ((n, k), i) => [⟨1, 16 * i, 8, .lit n⟩, ⟨1, 16 * i + 8, 8, .lit k⟩]).flatten

/-- `STEPS`' bytes: each `(u32, usize)` a word each, the `u32` zero-padded. -/
def stepBytes : List UInt8 := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
  6, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
  12, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0,
  24, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0,
  12, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0,
  3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]

theorem stepBytes_length : stepBytes.length = 128 := by decide +kernel

theorem known_ok : knownOk 1 stepBytes known = true := by decide +kernel

/-- The red zone's `t` and the return address (region 0), `STEPS` (region 1). -/
def SE : SState := (init [80, 128] [(.rsp, .ptr 0 72)] [(tL, 1)]).withKnownList known
/-- At step `i`. -/
def SO (i : Nat) : SState :=
  (init [80, 128] [(.rsp, .ptr 0 72), (.rax, .lit (16 * i)), (.rcx, .lit i)] [(tL, 1)]).withKnownList known
/-- At a squaring. -/
def SQ : SState := init [80] [(.rsp, .ptr 0 72)]

sym_walk wE := run code jumps [12] 0 SE
def wO (i : Nat) : Option (List Leaf) := run code jumps [17] 12 (SO i)
sym_walk wQ := run code jumps [17, 40] 17 SQ
def wP (i : Nat) : Option (List Leaf) := run code jumps [12] 40 (SO i)

/-- The reduction's `v`, the shifts by 63 and 61 the other way round. -/
def vS2 (hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 hi (.lit 60)) hi)
    (.bin .xor .W64 (.bin .shr .W64 hi (.lit 63)) (.bin .shr .W64 hi (.lit 61)))
def redX2 (lo hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shl .W64 (vS2 hi) (.lit 4)) (.bin .mul .W64 (vS2 hi) (.lit 8)))
    (.bin .xor .W64 (.bin .add .W64 (vS2 hi) (vS2 hi)) lo)) (vS2 hi)
/-- The step's product, as the binary computes it. -/
def redT2 (a b : Sym) : Sym := redX2 (.vlane (pS a b) 0) (.vlane (pS a b) 1)

theorem wE_ok : (wE.S0.reg .rax == some (.lit 0) && wE.S0.reg .rcx == some (.lit 0) &&
    wE.S0.reg .rdx == some (.reg .rdi) && wE.S0.reg .rsp == some (.ptr 0 72) && csOk wE.S0 &&
    (List.range 9).all (fun j => loadSym wE.S0.mem 0 (8 * j) 8 == .reg .rdi) && writesWithin wE.S0 [(0, 0, 72)] &&
    wE.S0.regions == [80, 128]) = true := by decide +kernel

/-- Step `i`'s walk to the squarings: the count `n` in ESI. -/
def oOk (i : Nat) : Bool :=
  match wO i with
  | some [lf] => lf.stop == .at 17 && lf.S.reg .rsi == some (.lit (stN i)) && lf.S.reg .rax == some (.lit (16 * i)) &&
      lf.S.reg .rcx == some (.lit i) && lf.S.reg .rdx == some (.reg .rdx) && lf.S.reg .rsp == some (.ptr 0 72) &&
      csOk lf.S && lf.S.mem == []
  | _ => false

theorem o_ok : ∀ i < 8, oOk i = true := by decide +kernel

theorem wQ_ok : (wQ.S0.reg .rdx == some (redT (.reg .rdx) (.reg .rdx)) &&
    wQ.S0.reg .rsi == some (.bin .sub .W32 (.reg .rsi) (.lit 1)) && wQ.S0.reg .rax == some (.reg .rax) &&
    wQ.S0.reg .rcx == some (.reg .rcx) && wQ.S0.reg .rsp == some (.ptr 0 72) && csOk wQ.S0 && wQ.S0.mem == []) = true := by
  decide +kernel

/-- `t[i + 1]`, as the binary computes it. -/
def nextS (i : Nat) : Sym := redT2 (.reg .rdx) (.load 0 (8 * stK i) 8)

/-- Step `i`'s product: the next step's head, or after the last the square returned. -/
def pOk (i : Nat) : Bool :=
  match wP i with
  | some [lf] =>
    (if i < 7 then
      lf.stop == .at 12 && lf.S.reg .rax == some (.lit (16 * (i + 1))) && lf.S.reg .rcx == some (.lit (i + 1)) &&
        lf.S.reg .rdx == some (nextS i) && lf.S.reg .rsp == some (.ptr 0 72)
    else
      lf.stop == .ret (.load 0 72 8) && lf.S.reg .rax == some (redT (nextS i) (nextS i)) &&
        lf.S.reg .rsp == some (.ptr 0 80)) &&
    csOk lf.S && loadSym lf.S.mem 0 (8 * (i + 1)) 8 == nextS i && writesWithin lf.S [(0, 8 * (i + 1), 8 * (i + 1) + 8)] &&
      lf.S.regions == [80, 128]
  | _ => false

theorem p_ok : ∀ i < 8, pOk i = true := by decide +kernel

theorem redX2_eval [Labels] (E : Env) (lo hi : Sym) : (redX2 lo hi).eval E = red64 (lo.eval E) (hi.eval E) := by
  have hu : ∀ (x : BitVec 64) (n : Nat), x.ushiftRight n = x >>> n := fun _ _ => rfl
  simp only [redX2, vS2, Sym.eval, BinOp.apply, low_W64, ext_W64,
    show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl, show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 63) = 63 from rfl, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, hu]
  rw [add_self_shl, show BitVec.ofNat 64 8 = 8#64 from rfl, mul8_shl,
    show ∀ h : BitVec 64, h >>> 60 ^^^ h ^^^ (h >>> 63 ^^^ h >>> 61) = h ^^^ (h >>> 63 ^^^ h >>> 61 ^^^ h >>> 60) from
      fun _ => by ac_rfl]
  simp only [red64]
  ac_rfl

theorem redT2_eval [Labels] (E : Env) (a b : Sym) : (redT2 a b).eval E = mulF64 (a.eval E) (b.eval E) := by
  rw [redT2, redX2_eval, prod_lane0, prod_lane1]
  rfl

theorem stK_le : ∀ i < 8, stK i ≤ i := by decide
theorem stN_pos : ∀ i < 8, 1 ≤ stN i ∧ stN i ≤ 24 := by decide

/-- ESI's count down, at most 24. -/
theorem sub32_eq : ∀ j < 25, 1 ≤ j →
    BinOp.apply .sub .W32 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j - 1) := by decide +kernel
theorem cond32 : ∀ j < 25, 1 ≤ j →
    CmpOp.apply .eq .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      (j == 1) := by decide +kernel

/-! ## The model -/

/-- `x.square()`. -/
def sq (a : BitVec 64) : BitVec 64 := mulF64 a a

/-- `n` squarings. -/
def sqN : Nat → BitVec 64 → BitVec 64
  | 0, a => a
  | n + 1, a => sq (sqN n a)

/-- `t[..i + 1]` after `i` steps. -/
def tsOf (x : BitVec 64) : Nat → List (BitVec 64)
  | 0 => [x]
  | i + 1 => tsOf x i ++ [mulF64 (sqN (stN i) ((tsOf x i).getD i 0)) ((tsOf x i).getD (stK i) 0)]

/-- `x.inv()`. -/
def invM (x : BitVec 64) : BitVec 64 := sq ((tsOf x 8).getD 8 0)

theorem tsOf_len (x : BitVec 64) : ∀ i, (tsOf x i).length = i + 1
  | 0 => rfl
  | i + 1 => by rw [tsOf, List.length_append, tsOf_len x i]; rfl

theorem tsOf_keep (x : BitVec 64) {i j : Nat} (h : j ≤ i) : (tsOf x (i + 1)).getD j 0 = (tsOf x i).getD j 0 := by
  rw [tsOf, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [tsOf_len]; omega),
    ← List.getD_eq_getElem?_getD]

theorem tsOf_last (x : BitVec 64) (i : Nat) :
    (tsOf x (i + 1)).getD (i + 1) 0 = mulF64 (sqN (stN i) ((tsOf x i).getD i 0)) ((tsOf x i).getD (stK i) 0) := by
  rw [tsOf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [tsOf_len]; exact Nat.le_refl _), tsOf_len]
  simp

/-- `t[j]` after `i` steps. -/
def tv (x : BitVec 64) (i j : Nat) : BitVec 64 := if j ≤ i then (tsOf x i).getD j 0 else x

theorem mapped_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) : Mapped d a bs.length :=
  fun i hi => by rw [h i hi]; rfl

section
variable [Host]

def T : BitVec 64 := (Labels.label tL).toBitVec
def xOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- `t`'s slots, the red zone below RSP. -/
def Fk (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 72

omit [Host] in
theorem fk_add (m : MachineData) : Fk m + BitVec.ofNat 64 72 = rspOf m := BitVec.sub_add_cancel _ _

/-- The precondition: the red zone and the return address data memory, not wrapping; `STEPS`' bytes, apart. -/
structure Pre (m : MachineData) : Prop where
  kMap : Mapped m.dmem (Fk m) 80
  kNw : NoWrap (Fk m) 80
  tAt : BytesAt m.dmem T stepBytes
  tNw : NoWrap T 128
  tk : Apart T 128 (Fk m) 80

/-- The postcondition: the inverse; every byte but the red zone's kept; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = invM (xOf m) ∧ SameOutside m.dmem m'.dmem (InRange (Fk m) 72) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every loop point keeps, `i` steps done. -/
structure Fx (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  rax : d.regs.get64 .rax = BitVec.ofNat 64 (16 * i)
  rcx : d.regs.get64 .rcx = BitVec.ofNat 64 i
  rsp : rspOf d = rspOf m
  stk : ∀ j < 9, word d.dmem (Fk m + BitVec.ofNat 64 (8 * j)) = tv (xOf m) i j
  ret : word d.dmem (Fk m + BitVec.ofNat 64 72) = word m.dmem (rspOf m)
  tab : BytesAt d.dmem T stepBytes
  cs : ∀ r, calleeSaved r = true → d.regs.get64 r = m.regs.get64 r
  df : d.df = m.df
  frame : SameOutside m.dmem d.dmem (InRange (Fk m) 72)
  kept : Kept m.dmem d.dmem

/-- At the steps' head. -/
structure Head (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 12)
  lt : i < 8
  fx : Fx m i st.data
  rdx : st.data.regs.get64 .rdx = (tsOf (xOf m) i).getD i 0

/-- At the squarings' head, `j` left. -/
structure QH (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 17)
  lt : i < 8
  j1 : 1 ≤ j
  jn : j ≤ stN i
  fx : Fx m i st.data
  rdx : st.data.regs.get64 .rdx = sqN (stN i - j) ((tsOf (xOf m) i).getD i 0)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 j

/-- Past the squarings. -/
structure Mid (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 40)
  lt : i < 8
  fx : Fx m i st.data
  rdx : st.data.regs.get64 .rdx = sqN (stN i) ((tsOf (xOf m) i).getD i 0)

/-- The environments: `t` and `STEPS`; `t` alone. -/
abbrev EO (m d : MachineData) : Env := Env.ofMachine d [(Fk m, 80), (T, 128)] (fun _ => 0) 0
abbrev EQ (m d : MachineData) : Env := Env.ofMachine d [(Fk m, 80)] (fun _ => 0) 0

theorem wfO {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (ht : BytesAt d.dmem T stepBytes) :
    (EO m d).WF := by
  have hm := mapped_of_bytes ht
  rw [stepBytes_length] at hm
  exact Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, ⟨hm, hpre.tNw⟩, trivial⟩ (by simp [hpre.tk.symm])

theorem wfQ {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) : (EQ m d).WF :=
  Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem matchO {m d : MachineData} {i : Nat} (hF : Fx m i d) : Match (EO m d) (SO i) d := by
  have h0 : Match (EO m d) (init [80, 128] [(.rsp, .ptr 0 72), (.rax, .lit (16 * i)), (.rcx, .lit i)] [(tL, 1)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((eval_ptr rfl 72).trans (fk_add m)).symm, hF.rax, hF.rcx, trivial⟩
      ⟨rfl, trivial⟩ trivial trivial
  exact h0.withKnownTable (r := 1) (by rw [Env.base_eq (b := T) (n := 128) rfl]; exact hF.tab) known_ok

theorem matchQ {m d : MachineData} {i : Nat} (hF : Fx m i d) : Match (EQ m d) SQ d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hF.rsp.trans ((eval_ptr rfl 72).trans (fk_add m)).symm, trivial⟩ trivial trivial trivial

theorem fx_keep {m d d' : MachineData} {i : Nat} (hF : Fx m i d) (hax : d'.regs.get64 .rax = d.regs.get64 .rax)
    (hcx : d'.regs.get64 .rcx = d.regs.get64 .rcx) (hsp : rspOf d' = rspOf d) (hd : d'.dmem = d.dmem)
    (hcs : ∀ r, calleeSaved r = true → d'.regs.get64 r = d.regs.get64 r) (hdf : d'.df = d.df) : Fx m i d' :=
  ⟨hax.trans hF.rax, hcx.trans hF.rcx, hsp.trans hF.rsp, fun j hj => by rw [hd]; exact hF.stk j hj,
    by rw [hd]; exact hF.ret, hd ▸ hF.tab, fun r hr => (hcs r hr).trans (hF.cs r hr), hdf.trans hF.df, hd ▸ hF.frame,
    hd ▸ hF.kept⟩

/-- **A step's start**: the count `n` read; the squarings' head with `n` left. -/
theorem stepO {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : Head k m i st) : Eventually (step1 Host.exe) (QH k m i (stN i)) st := by
  have hi := hH.lt
  have h := o_ok i hi
  unfold oOk at h
  split at h
  next lf hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hsi⟩, hax⟩, hcx⟩, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := h
    have hwf := wfO hpre hH.fx.kept hH.fx.tab
    refine walk_then hp hlf hwf ⟨by show Stop.RetOk _ k lf.stop; rw [hstop]; trivial, trivial⟩ hH.pc (matchO hH.fx)
      ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
    rw [hstop] at hpc'
    obtain ⟨h1, -⟩ := stN_pos i hi
    refine ⟨hpc', hi, h1, Nat.le_refl _, fx_keep hH.fx ((hm'.regs .rax _ hax).trans hH.fx.rax.symm)
      ((hm'.regs .rcx _ hcx).trans hH.fx.rcx.symm)
      ((hm'.regs .rsp _ hsp).trans (((eval_ptr rfl 72).trans (fk_add m)).trans hH.fx.rsp.symm))
      (Match.dmem_eq hm' hwf hmem) (hm'.calleeSaved hcs) hm'.df, ?_, (hm'.regs .rsi _ hsi).trans rfl⟩
    rw [hm'.regs .rdx _ hdx, Nat.sub_self]
    exact hH.rdx
  next => exact absurd h Bool.false_ne_true

/-- **A squaring**: the head with one fewer left, or past the squarings. -/
theorem stepQ {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState)
    (hH : QH k m i j st) :
    Eventually (step1 Host.exe) (fun st' => QH k m i (j - 1) st' ∨ Mid k m i st') st := by
  have hi := hH.lt
  have hj1 := hH.j1
  have hjn := hH.jn
  obtain ⟨-, h24⟩ := stN_pos i hi
  have hwf := wfQ hpre hH.fx.kept
  have hok := wQ_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdx, hsi⟩, hax⟩, hcx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  have keep : ∀ st' : MachineState, Match (EQ m st.data) wQ.S0 st'.data → Fx m i st'.data := fun st' hm' =>
    fx_keep hH.fx (hm'.regs .rax _ hax) (hm'.regs .rcx _ hcx)
      ((hm'.regs .rsp _ hsp).trans (((eval_ptr rfl 72).trans (fk_add m)).trans hH.fx.rsp.symm))
      (Match.dmem_eq hm' hwf hmem) (hm'.calleeSaved hcs) hm'.df
  have hrdx : ∀ st' : MachineState, Match (EQ m st.data) wQ.S0 st'.data →
      st'.data.regs.get64 .rdx = sqN (stN i - j + 1) ((tsOf (xOf m) i).getD i 0) := fun st' hm' => by
    rw [hm'.regs .rdx _ hdx, redT_eval]
    show mulF64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rdx) = _
    rw [hH.rdx]
    rfl
  have hrsi : ∀ st' : MachineState, Match (EQ m st.data) wQ.S0 st'.data →
      st'.data.regs.get64 .rsi = BitVec.ofNat 64 (j - 1) := fun st' hm' => by
    rw [hm'.regs .rsi _ hsi]
    show BinOp.apply .sub .W32 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
    rw [hH.rsi]
    exact sub32_eq j (by omega) hj1
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W32 (.bin .sub .W32 (.reg .rsi) (.lit 1)) (.lit 0))).eval
      (EQ m st.data) = b → (b = true ↔ j ≠ 1) := by
    intro b hb
    have h : (!(CmpOp.apply .eq .W32 (BinOp.apply .sub .W32 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0))) = b := hb
    rw [hH.rsi, cond32 j (by omega) hj1] at h
    rw [← h]
    simp
  refine walk_then hp wQ hwf (by walk_ret) hH.pc (matchQ hH.fx) ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hne := (hcond _ hc.1).mp rfl
    refine ⟨hpc', hi, by omega, by omega, keep st' hm', ?_, hrsi st' hm'⟩
    rw [hrdx st' hm', show stN i - j + 1 = stN i - (j - 1) by omega]
  · have heq : j = 1 := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    refine ⟨hpc', hi, keep st' hm', ?_⟩
    rw [hrdx st' hm', heq, Nat.sub_add_cancel (by omega)]

/-- The squarings, to their end. -/
theorem squarings {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState)
    (hH : QH k m i j st) : Eventually (step1 Host.exe) (Mid k m i) st :=
  Sym.loop (Q := Mid k m i) (fun n st => ∃ j, n = j ∧ QH k m i j st)
    (fun _ st ⟨j, hn, hQ⟩ => Eventually.mono (stepQ hp hpre st hQ) fun st' h =>
      h.elim (fun hq => .inr ⟨j - 1, by have := hQ.j1; omega, j - 1, rfl, hq⟩) .inl) ⟨j, rfl, hH⟩

/-- `t[i + 1]`'s value. -/
theorem next_eval {m d : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 8) (hF : Fx m i d)
    (hdx : d.regs.get64 .rdx = sqN (stN i) ((tsOf (xOf m) i).getD i 0)) :
    (nextS i).eval (EO m d) = (tsOf (xOf m) (i + 1)).getD (i + 1) 0 := by
  have hk := stK_le i hi
  rw [nextS, redT2_eval, tsOf_last]
  show mulF64 (d.regs.get64 .rdx) ((EO m d).load 0 (8 * stK i) 8) = _
  rw [hdx, load_eq (r := 0) rfl (hpre.kMap.of_kept hF.kept) (by omega), hF.stk _ (by omega), tv]
  simp only [hk, ↓reduceIte]

/-- **A step's product**: `t[i + 1]` stored; the next step's head, or after the last the square returned. -/
theorem stepP {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : Mid k m i st) : Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ Head k m (i + 1) st') st := by
  have hi := hH.lt
  have k0 := hpre.kNw
  have t0 := hpre.tNw
  have tk := hpre.tk
  unfold NoWrap at k0 t0
  unfold Apart at tk
  have hwf := wfO hpre hH.fx.kept hH.fx.tab
  have hn := next_eval hpre hi hH.fx hH.rdx
  have h := p_ok i hi
  unfold pOk at h
  split at h
  next lf hlf =>
    -- What the store leaves, for either case.
    have after : ∀ st' : MachineState, Match (EO m st.data) lf.S st'.data →
        loadSym lf.S.mem 0 (8 * (i + 1)) 8 = nextS i → writesWithin lf.S [(0, 8 * (i + 1), 8 * (i + 1) + 8)] = true →
        lf.S.regions = [80, 128] →
        (∀ j < 9, word st'.data.dmem (Fk m + BitVec.ofNat 64 (8 * j)) = tv (xOf m) (i + 1) j) ∧
        word st'.data.dmem (Fk m + BitVec.ofNat 64 72) = word m.dmem (rspOf m) ∧ BytesAt st'.data.dmem T stepBytes ∧
        SameOutside m.dmem st'.data.dmem (InRange (Fk m) 72) ∧ Kept m.dmem st'.data.dmem := by
      intro st' hm' hls hww hrg
      have hf : SameOutside st.data.dmem st'.data.dmem (InRange (Fk m + BitVec.ofNat 64 (8 * (i + 1))) 8) := by
        have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 80) (lo := 8 * (i + 1)) (hi := 8 * (i + 1) + 8) rfl
          (by unfold NoWrap; omega) (by simp)
        rwa [Nat.add_sub_cancel_left] at h
      refine ⟨fun j hj => ?_, ?_, hH.fx.tab.of_sameOutside hf fun t ht => ?_, (hH.fx.frame.trans hf).mono fun p h => ?_,
        hH.fx.kept.trans (hm'.kept hwf)⟩
      · by_cases hji : j = i + 1
        · subst hji
          rw [hm'.word hwf (r := 0) (sz := 80) (by rw [hrg]; rfl) rfl (by omega), hls, hn, tv]
          simp
        · rw [hf.word fun t ht => by range_omega, hH.fx.stk j hj]
          unfold tv
          by_cases hj' : j ≤ i
          · simp only [hj', ↓reduceIte, show j ≤ i + 1 by omega, tsOf_keep _ hj']
          · simp only [hj', ↓reduceIte, show ¬j ≤ i + 1 by omega]
      · rw [hf.word fun t ht => by range_omega]
        exact hH.fx.ret
      · rw [stepBytes_length] at ht
        range_omega
      · rcases h with h | h
        · exact h
        · exact h.widen (by omega) (hpre.kNw.mono (by omega)) (by decide)
    by_cases h7 : i < 7
    · simp only [h7, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hstop, hax⟩, hcx⟩, hdx⟩, hsp⟩, hcs⟩, hls⟩, hww⟩, hrg⟩ := h
      refine walk_then hp hlf hwf ⟨by show Stop.RetOk _ k lf.stop; rw [hstop]; trivial, trivial⟩ hH.pc (matchO hH.fx)
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inr ?_), trivial⟩
      rw [hstop] at hpc'
      obtain ⟨hstk, hret, htab, hfr, hkept⟩ := after st' hm' hls hww hrg
      refine ⟨hpc', by omega, ⟨(hm'.regs .rax _ hax).trans rfl, (hm'.regs .rcx _ hcx).trans rfl,
        (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 72).trans (fk_add m)), hstk, hret, htab,
        fun r hr => (hm'.calleeSaved hcs r hr).trans (hH.fx.cs r hr), hm'.df.trans hH.fx.df, hfr, hkept⟩, ?_⟩
      rw [hm'.regs .rdx _ hdx, hn]
    · obtain rfl : i = 7 := by omega
      simp only [h7, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hstop, hax⟩, hsp⟩, hcs⟩, hls⟩, hww⟩, hrg⟩ := h
      refine walk_then hp hlf hwf ⟨by show Stop.RetOk _ k lf.stop; rw [hstop]; trivial, trivial⟩ hH.pc (matchO hH.fx)
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inl ?_), trivial⟩
      rw [hstop] at hpc'
      obtain ⟨-, -, -, hfr, hkept⟩ := after st' hm' hls hww hrg
      have hpc'' : st'.pc = Int64.ofBitVec ((EO m st.data).load 0 72 8) := hpc'
      refine ⟨?_, (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 80).trans
        (by rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add])), ?_, hfr,
        fun r hr => (hm'.calleeSaved hcs r hr).trans (hH.fx.cs r hr), hkept, hm'.df.trans hH.fx.df⟩
      · rw [hpc'', load_eq (r := 0) rfl (hpre.kMap.of_kept hH.fx.kept) (by decide), hH.fx.ret]
        rfl
      · rw [hm'.regs .rax _ hax, redT_eval, hn]
        rfl
  next => exact absurd h Bool.false_ne_true

/-- A step: its squarings and product. -/
theorem stepH {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : Head k m i st) : Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ Head k m (i + 1) st') st :=
  Eventually.bind (stepO hp hpre st hH) fun st1 h1 =>
    Eventually.bind (squarings hp hpre st1 h1) fun st2 h2 => stepP hp hpre st2 h2

/-- **The contract**: placed anywhere, `inv` returns the Itoh-Tsujii chain's result. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have k0 := hpre.kNw
  have t0 := hpre.tNw
  have tk := hpre.tk
  unfold NoWrap at k0 t0
  unfold Apart at tk
  have hwf := wfO hpre (Kept.refl _) hpre.tAt
  have hm : Match (EO m m) SE m := by
    have h0 : Match (EO m m) (init [80, 128] [(.rsp, .ptr 0 72)] [(tL, 1)]) m :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 72).trans (fk_add m)).symm, trivial⟩ ⟨rfl, trivial⟩
        trivial trivial
    exact h0.withKnownTable (r := 1) (by rw [Env.base_eq (b := T) (n := 128) rfl]; exact hpre.tAt) known_ok
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hax, hcx⟩, hdx⟩, hsp⟩, hcs⟩, hall⟩, hww⟩, hrg⟩ := hok
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf : SameOutside m.dmem st1.data.dmem (InRange (Fk m) 72) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 80) (lo := 0) (hi := 72) rfl (hpre.kNw.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hH : Head k m 0 st1 := by
    refine ⟨hpc1, by decide, ⟨(hm1.regs .rax _ hax).trans rfl, (hm1.regs .rcx _ hcx).trans rfl,
      (hm1.regs .rsp _ hsp).trans ((eval_ptr rfl 72).trans (fk_add m)), fun j hj => ?_, ?_,
      hpre.tAt.of_sameOutside hf fun t ht => ?_, hm1.calleeSaved hcs, hm1.df, hf, hm1.kept hwf⟩,
      (hm1.regs .rdx _ hdx).trans rfl⟩
    · rw [hm1.word hwf (r := 0) (sz := 80) (by rw [hrg]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hall j (List.mem_range.mpr hj)), tv]
      by_cases h0 : j ≤ 0
      · obtain rfl : j = 0 := by omega
        rfl
      · simp only [h0, ↓reduceIte]
        rfl
    · rw [hf.word fun t ht => by range_omega, fk_add]
    · rw [stepBytes_length] at ht
      range_omega
  exact Sym.loop (Q := Ret m) (fun n st => ∃ i, n = 8 - i ∧ Head k m i st)
    (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (stepH hp hpre st hH) fun st' h =>
      h.elim .inl fun hH' => .inr ⟨8 - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
    ⟨0, rfl, hH⟩

end

end

end X86.Pilot.F64Inv
