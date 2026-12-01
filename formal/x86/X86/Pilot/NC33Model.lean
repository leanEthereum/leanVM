module

public import X86.Pilot.NC33Walks
public import X86.Pilot.WhirRow
public import X86.Pilot.WhirRow8
public import X86.Pilot.XmulXAtF128
public import X86.Pilot.MulUnreduced
public import X86.Pilot.MbuFrame
public import X86.Pilot.AccReduce
public import X86.Spec.CallStep

/-!
# `Lanes::fold`'s pool task: the model, the contract, the entry and the exit

`Lanes::fold` (`crates/stable_prover/pcs/src/whir_lanes.rs`) writes chunk `k` of the folded lanes, eight coefficients
from `c` of pair `m` (`(m, c) = (8 k / stride, 8 k % stride)`): `alpha F + beta X F` reduced, plus `G`, where `F`, `G`
are lanes `2 m`, `2 m + 1` (`row`) and `X F` is `x_at` at each index. The closure at RDI holds `&stride`, `&self`,
`&alpha`, `&beta` and the output's base; the task runs chunks `s..e` (RSI, RDX). `self` is `Lanes::Stack` (word 0 is
`-1`: `F64` words at 16, their count at 24, the lane length at 32) or `Lanes::Folded` (`F128` coefficients at 8, their
count at 16, the stride at 32).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.XmulXAt (hAt xAt tz mulF64)
open X86.Pilot.XmulXAtF128 (hAt2 xAt2)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-! ## The model -/

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Closure word `o`: `&stride`, `&self`, `&alpha`, `&beta`, the output. -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
def spP (m : MachineData) : BitVec 64 := cw m 0
def lnP (m : MachineData) : BitVec 64 := cw m 8
def alP (m : MachineData) : BitVec 64 := cw m 16
def beP (m : MachineData) : BitVec 64 := cw m 24
def outP (m : MachineData) : BitVec 64 := cw m 32
/-- The stride of the output's lanes. -/
def Sw (m : MachineData) : BitVec 64 := word m.dmem (spP m)
def Sn (m : MachineData) : Nat := (Sw m).toNat
/-- Word `o` of `self`. -/
def lw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (lnP m + BitVec.ofNat 64 o)
/-- `self` is `Lanes::Stack`. -/
def stk (m : MachineData) : Bool := lw m 0 == BitVec.ofNat 64 18446744073709551615
/-- Chunk `i`'s pair and first coefficient. -/
def mI (m : MachineData) (i : Nat) : Nat := 8 * i / Sn m
def cI (m : MachineData) (i : Nat) : Nat := 8 * i % Sn m

/-- `row`'s range `l * n .. (l + 1) * n` reversed or past the length `vl`, as the binary computes it. -/
def bad (vl n l : BitVec 64) : Bool := ((l + 1) * n).ult (l * n) || vl.ult ((l + 1) * n)
/-- `row(v, n, l)` over `F128` and over `F64`: the slice's address and length. -/
def rowA (v vl n l : BitVec 64) : BitVec 64 × BitVec 64 := if bad vl n l then (8, 0) else (v + (l * n) <<< 4, n)
def row8A (v vl n l : BitVec 64) : BitVec 64 × BitVec 64 := if bad vl n l then (8, 0) else (v + l * n * 8, n)

/-- Element `e` of an `F128x8` at `a`: its two limbs. -/
def pr (d : DataMem) (a : BitVec 64) (e : Nat) : BitVec 64 × BitVec 64 :=
  (word d (a + BitVec.ofNat 64 (16 * e)), word d (a + BitVec.ofNat 64 (16 * e + 8)))
def pick (p : BitVec 64 × BitVec 64) (c : Nat) : BitVec 64 := if c = 0 then p.1 else p.2

/-- `(alpha f + beta x).reduce() + g` over `F128`, limb `c`: unreduced Karatsuba products, `reduce`. -/
def fold128 (a b f x g : BitVec 64 × BitVec 64) (c : Nat) : BitVec 64 :=
  red64 ((kar c a.1 a.2 f.1 f.2).extractLsb' 0 64 ^^^ (kar c b.1 b.2 x.1 x.2).extractLsb' 0 64)
    ((kar c a.1 a.2 f.1 f.2).extractLsb' 64 64 ^^^ (kar c b.1 b.2 x.1 x.2).extractLsb' 64 64) ^^^ pick g c
/-- The same with `f`, `x`, `g` in `F64` (`mul_base_unreduced`, `F128::from(g)`). -/
def fold64 (a b : BitVec 64 × BitVec 64) (f x g : BitVec 64) (c : Nat) : BitVec 64 :=
  red64 ((BitVec.clmul (pick a c) f).extractLsb' 0 64 ^^^ (BitVec.clmul (pick b c) x).extractLsb' 0 64)
    ((BitVec.clmul (pick a c) f).extractLsb' 64 64 ^^^ (BitVec.clmul (pick b c) x).extractLsb' 64 64) ^^^
    (if c = 0 then g else 0)

section
variable [XHostV]

/-- `x_at`'s table. -/
abbrev XT : BitVec 64 := XmulXAt.T

/-- Lanes `2 m` and `2 m + 1` of chunk `i`: `Folded`'s, `Stack`'s. -/
def fl (m : MachineData) (i : Nat) : BitVec 64 × BitVec 64 :=
  rowA (lw m 8) (lw m 16) (lw m 32) (BitVec.ofNat 64 (2 * mI m i))
def gl (m : MachineData) (i : Nat) : BitVec 64 × BitVec 64 :=
  rowA (lw m 8) (lw m 16) (lw m 32) (BitVec.ofNat 64 (2 * mI m i + 1))
def fl8 (m : MachineData) (i : Nat) : BitVec 64 × BitVec 64 :=
  row8A (lw m 16) (lw m 24) (lw m 32) (BitVec.ofNat 64 (2 * mI m i))
def gl8 (m : MachineData) (i : Nat) : BitVec 64 × BitVec 64 :=
  row8A (lw m 16) (lw m 24) (lw m 32) (BitVec.ofNat 64 (2 * mI m i + 1))

/-- Coefficient `e` of chunk `i`: `F`, `X F`, `G` over `F128`, and over `F64`. -/
def fE (m : MachineData) (i e : Nat) : BitVec 64 × BitVec 64 := hAt2 m.dmem (fl m i).1 (fl m i).2.toNat (cI m i + e)
def xE (m : MachineData) (i e : Nat) : BitVec 64 × BitVec 64 :=
  xAt2 m.dmem (fl m i).1 (fl m i).2.toNat XT (BitVec.ofNat 64 (cI m i + e))
def gE (m : MachineData) (i e : Nat) : BitVec 64 × BitVec 64 := hAt2 m.dmem (gl m i).1 (gl m i).2.toNat (cI m i + e)
def f8 (m : MachineData) (i e : Nat) : BitVec 64 := hAt m.dmem (fl8 m i).1 (fl8 m i).2.toNat (cI m i + e)
def x8 (m : MachineData) (i e : Nat) : BitVec 64 :=
  xAt m.dmem (fl8 m i).1 (fl8 m i).2.toNat XT (BitVec.ofNat 64 (cI m i + e))
def g8 (m : MachineData) (i e : Nat) : BitVec 64 := hAt m.dmem (gl8 m i).1 (gl8 m i).2.toNat (cI m i + e)

/-- Limb `c` of coefficient `e` of chunk `i`. -/
def outV (m : MachineData) (i e c : Nat) : BitVec 64 :=
  if stk m then fold64 (pr m.dmem (alP m) e) (pr m.dmem (beP m) e) (f8 m i e) (x8 m i e) (g8 m i e) c
  else fold128 (pr m.dmem (alP m) e) (pr m.dmem (beP m) e) (fE m i e) (xE m i e) (gE m i e) c

/-! ## The stack -/

def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- The frame: 1280 bytes below the aligned area, the callees' frames included. -/
def Fb (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 1280
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1368

/-- Chunk `i` of the output. -/
def outE (m : MachineData) (i : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (128 * i)
/-- The task's chunks of the output, the `self` buffer read. -/
def oA (m : MachineData) : BitVec 64 := outE m (sOf m)
def oN (m : MachineData) : Nat := 128 * (eOf m - sOf m)
def vP (m : MachineData) : BitVec 64 := if stk m then lw m 16 else lw m 8
def vN (m : MachineData) : Nat := if stk m then 8 * (lw m 24).toNat else 16 * (lw m 16).toNat

/-- Written by chunks `s .. i` and the stack. -/
def Wr (m : MachineData) (i : Nat) (p : BitVec 64) : Prop :=
  InRange (oA m) (128 * (i - sOf m)) p ∨ InRange (T m) 1368 p

/-- Chunks `s .. i` done. -/
def Done (m : MachineData) (d : DataMem) (i : Nat) : Prop :=
  ∀ i', sOf m ≤ i' → i' < i → ∀ e < 8, ∀ c < 2,
    word d (outE m i' + BitVec.ofNat 64 (16 * e + 8 * c)) = outV m i' e c

/-- The precondition: `8 e` fits a word and the stride is a nonzero multiple of eight (as `Lanes::fold` makes it);
the stack (1368 bytes below the return address), the closure, `stride`, `self`, `alpha`, `beta` (32-byte aligned), the
task's chunks, `self`'s buffer, `x_at`'s and `reduce`'s tables data memory, apart where read and written, not
wrapping; `x_at`'s table not in the first eight bytes (an empty lane's address is 8). -/
structure Pre (m : MachineData) : Prop where
  eB : 8 * eOf m < 2 ^ 64
  sNz : Sn m ≠ 0
  s8 : Sn m % 8 = 0
  kLo : 1376 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 1376
  kNw : NoWrap (T m) 1376
  cMap : Mapped m.dmem (clOf m) 40
  cNw : NoWrap (clOf m) 40
  cK : Apart (clOf m) 40 (T m) 1376
  pMap : Mapped m.dmem (spP m) 8
  pNw : NoWrap (spP m) 8
  pK : Apart (spP m) 8 (T m) 1376
  pL : Apart (spP m) 8 (lnP m) 40
  lMap : Mapped m.dmem (lnP m) 40
  lNw : NoWrap (lnP m) 40
  lK : Apart (lnP m) 40 (T m) 1376
  aMap : Mapped m.dmem (alP m) 128
  aNw : NoWrap (alP m) 128
  aK : Apart (alP m) 128 (T m) 1376
  aAl : (alP m).toNat % 32 = 0
  bMap : Mapped m.dmem (beP m) 128
  bNw : NoWrap (beP m) 128
  bK : Apart (beP m) 128 (T m) 1376
  bAl : (beP m).toNat % 32 = 0
  oMap : Mapped m.dmem (oA m) (oN m)
  oNw : NoWrap (oA m) (oN m)
  oK : Apart (oA m) (oN m) (T m) 1376
  oC : Apart (oA m) (oN m) (clOf m) 40
  oP : Apart (oA m) (oN m) (spP m) 8
  oL : Apart (oA m) (oN m) (lnP m) 40
  oAl : Apart (oA m) (oN m) (alP m) 128
  oB : Apart (oA m) (oN m) (beP m) 128
  oV : Apart (oA m) (oN m) (vP m) (vN m)
  oX : Apart (oA m) (oN m) XT 1536
  oR : Apart (oA m) (oN m) AccReduce.T 16
  vMap : Mapped m.dmem (vP m) (vN m)
  vNw : NoWrap (vP m) (vN m)
  vK : Apart (vP m) (vN m) (T m) 1376
  vX : Apart (vP m) (vN m) XT 1536
  xMap : Mapped m.dmem XT 1536
  xNw : NoWrap XT 1536
  xK : Apart XT 1536 (T m) 1376
  x8 : 8 ≤ XT.toNat
  rMap : Mapped m.dmem AccReduce.T 16
  rNw : NoWrap AccReduce.T 16
  rK : Apart AccReduce.T 16 (T m) 1376
  r0 : word m.dmem AccReduce.T = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  r1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1

/-- The postcondition: chunk `i`'s limb `c` of coefficient `e` is `outV`; nothing written but the task's chunks and
the stack below the return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  Done m m'.dmem (eOf m) ∧ SameOutside m.dmem m'.dmem (Wr m (eOf m)) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point after the prologue keeps: RBP, the saves, the return address. -/
structure Fix (m : MachineData) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  sv : ∀ i < 6, word st.data.dmem (SA m + BitVec.ofNat 64 (8 * i)) =
    m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)
  ret : word st.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem

/-- The frame's constants. -/
structure Cst (m : MachineData) (st : MachineState) : Prop where
  c160 : word st.data.dmem (Fb m + BitVec.ofNat 64 160) = beP m
  c168 : word st.data.dmem (Fb m + BitVec.ofNat 64 168) = alP m
  c176 : word st.data.dmem (Fb m + BitVec.ofNat 64 176) = lnP m
  c192 : word st.data.dmem (Fb m + BitVec.ofNat 64 192) = outP m
  c200 : word st.data.dmem (Fb m + BitVec.ofNat 64 200) = spP m
  c208 : word st.data.dmem (Fb m + BitVec.ofNat 64 208) = m.regs.get64 .rdx

/-- What every point of chunk `i` keeps: the above, `i` at 184, the chunks before done, nothing else written. -/
structure Bs (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  ge : sOf m ≤ i
  lt : i < eOf m
  fix : Fix m st
  cst : Cst m st
  w184 : word st.data.dmem (Fb m + BitVec.ofNat 64 184) = BitVec.ofNat 64 i
  done : Done m st.data.dmem i
  frame : SameOutside m.dmem st.data.dmem (Wr m i)

/-- At a chunk's head. -/
structure H23 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 23)
  ge : sOf m ≤ i
  lt : i < eOf m
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i
  r8 : st.data.regs.get64 .r8 = lnP m
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 128
  fix : Fix m st
  cst : Cst m st
  done : Done m st.data.dmem i
  frame : SameOutside m.dmem st.data.dmem (Wr m i)

/-- At the exit. -/
structure EX (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 285)
  fix : Fix m st
  done : Done m st.data.dmem (eOf m)
  frame : SameOutside m.dmem st.data.dmem (Wr m (eOf m))

/-! ## Geometry -/

omit [XHostV] in
theorem geo {m : MachineData} (h : 1376 ≤ (rspOf m).toNat) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (Fb m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 1280 ∧
      (T m).toNat = (rspOf m).toNat - 1368 := by
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_, by unfold T; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩
  unfold Fb
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

omit [XHostV] in
theorem keepW {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hX : ∀ p, X p → p.toNat < a.toNat ∨ a.toNat + 8 ≤ p.toNat) :
    word d' a = word d a :=
  hf.word fun i hi h => by
    have := hX _ h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega

omit [XHostV] in
theorem frR [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {st' : MachineState}
    (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st'.data) (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hr : R[r]? = some (b, sz)) (hl : ∀ p ∈ lim, p.1 = r) :
    SameOutside d.dmem st'.data.dmem
      (fun q => ∃ p ∈ lim, b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => ⟨p, hp, by
    simp only [Env.ofMachine_regions] at hbq
    rw [hl p hp, hr] at hbq
    cases hbq
    exact ⟨h1, h2⟩⟩

omit [XHostV] in
theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The places of the frame, the saves and the stack. -/
theorem gp {m : MachineData} (hpre : Pre m) :
    (Fb m).toNat % 32 = 0 ∧ (T m).toNat < (Fb m).toNat ∧ (Fb m).toNat + 1280 ≤ (SA m).toNat ∧
      (SA m).toNat + 48 = (rspOf m).toNat ∧ (T m).toNat + 1368 = (rspOf m).toNat ∧ (T m).toNat + 1376 ≤ 2 ^ 64 ∧
      8 ≤ (T m).toNat := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  omega

theorem fb_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 1280) :
    (Fb m + BitVec.ofNat 64 o).toNat = (Fb m).toNat + o := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := gp hpre
  rw [toNat_add_ofNat _ _ (by omega)]

theorem mapF {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (Fb m) 1280 ∧ NoWrap (Fb m) 1280 := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := gp hpre
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk, by unfold NoWrap; omega⟩

/-- A frame word kept by a step whose writes miss it. -/
theorem keepF {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {o : Nat} (ho : o + 8 ≤ 1280)
    (hX : ∀ p, X p → p.toNat < (Fb m).toNat + o ∨ (Fb m).toNat + o + 8 ≤ p.toNat) :
    word d' (Fb m + BitVec.ofNat 64 o) = word d (Fb m + BitVec.ofNat 64 o) := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := gp hpre
  have hg := fb_add hpre (o := o) (by omega)
  exact keepW hf (by omega) fun p hp => by rw [hg]; exact hX p hp

/-- Bytes `lo .. hi` of the frame. -/
def FR (m : MachineData) (lo hi : Nat) (p : BitVec 64) : Prop :=
  (Fb m).toNat + lo ≤ p.toNat ∧ p.toNat < (Fb m).toNat + hi

theorem fr_of_in {m : MachineData} (hpre : Pre m) {lo n : Nat} (h : lo + n ≤ 1280) {p : BitVec 64}
    (hp : InRange (Fb m + BitVec.ofNat 64 lo) n p) : FR m lo (lo + n) p := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := gp hpre
  rw [inRange_add_iff (by omega)] at hp
  exact ⟨hp.1, by omega⟩

omit [XHostV] in
/-- Chunk `i`'s limb, from the task's first chunk. -/
theorem outE_nat {m : MachineData} {i : Nat} (h : sOf m ≤ i) {e c : Nat} :
    outE m i + BitVec.ofNat 64 (16 * e + 8 * c) = oA m + BitVec.ofNat 64 (128 * (i - sOf m) + 16 * e + 8 * c) := by
  unfold oA outE
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2
  omega

/-- A step that writes only the frame outside the constants (`160 .. 216`) keeps what every point keeps. -/
theorem bs_keep {m : MachineData} (hpre : Pre m) {i : Nat} {st st' : MachineState} (hB : Bs m i st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → FR m 0 160 p ∨ FR m 216 1280 p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Bs m i st' := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := gp hpre
  have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) =
      word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]
      rcases hX p hp with h | h <;> unfold FR at h <;> omega
  have hc : ∀ o, 160 ≤ o → o + 8 ≤ 216 → word st'.data.dmem (Fb m + BitVec.ofNat 64 o) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1' h2' => keepF hpre hf (by omega) fun p hp => by
    rcases hX p hp with h | h <;> unfold FR at h <;> omega
  have hfr : SameOutside m.dmem st'.data.dmem (Wr m i) := (hB.frame.trans hf).mono fun p h => h.elim id fun h => by
    refine .inr ?_
    unfold InRange
    have hp := hX p h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; rcases hp with h | h <;> unfold FR at h <;> omega)]
    rcases hp with h | h <;> unfold FR at h <;> omega
  have hd : Done m st'.data.dmem i := fun i' h1' h2' e he c hc' => by
    have hlt := hB.lt
    have o0 := hpre.oNw
    have oK := hpre.oK
    unfold NoWrap at o0
    unfold Apart at oK
    unfold oN at o0 oK
    have hoe := outE_nat (m := m) h1' (e := e) (c := c)
    have hn : (outE m i' + BitVec.ofNat 64 (16 * e + 8 * c)).toNat =
        (oA m).toNat + (128 * (i' - sOf m) + 16 * e + 8 * c) := by
      rw [hoe, toNat_add_ofNat _ _ (by omega)]
    rw [keepW hf (by omega) fun p hp => by rw [hn]; rcases hX p hp with h | h <;> unfold FR at h <;> omega]
    exact hB.done i' h1' h2' e he c hc'
  exact ⟨hB.ge, hB.lt, ⟨hrbp.trans hB.fix.rbp, fun j hj => (hw _ (by omega)).trans (hB.fix.sv j hj),
    (hw 48 (by decide)).trans hB.fix.ret, hdf.trans hB.fix.df, hB.fix.kept.trans hk⟩,
    ⟨(hc 160 (by decide) (by decide)).trans hB.cst.c160, (hc 168 (by decide) (by decide)).trans hB.cst.c168,
      (hc 176 (by decide) (by decide)).trans hB.cst.c176, (hc 192 (by decide) (by decide)).trans hB.cst.c192,
      (hc 200 (by decide) (by decide)).trans hB.cst.c200, (hc 208 (by decide) (by decide)).trans hB.cst.c208⟩,
    (hc 184 (by decide) (by decide)).trans hB.w184, hd, hfr⟩

/-- The frame's environment and its match, RSP 128 into the frame. -/
theorem envF {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem)
    (hsp : rspOf st.data = Fb m + BitVec.ofNat 64 128) (ret : BitVec 64) :
    (Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) ret).WF ∧
      Match (Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) ret) SF st.data ∧
      ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) ret) =
        word st.data.dmem (Fb m + BitVec.ofNat 64 o) := by
  obtain ⟨hga, _, _, _, _, _, _⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapF hpre hk
  refine ⟨Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _), ?_,
    fun o ho => load_eq (r := 0) rfl hmG ho⟩
  have h0 : Match (Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) ret) (init [1280] [(.rsp, .ptr 0 128)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 128).symm, trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; omega)

/-- **The exit**: the saves popped, the return. -/
theorem exit {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EX k m st) :
    Eventually (stepX) (Ret m) st := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := gp hpre
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX0 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wXt_ok with hsp hsv hmem
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  refine walk_then hp wXt hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hreg : ∀ i < 6, st'.data.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) =
      m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi =>
    (hm'.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega)))).trans
      ((hld _ (by omega)).trans (hX.fix.sv i hi))
  refine ⟨?_, ?_, ⟨hd ▸ hX.done, hd ▸ hX.frame, fun q hq => ?_, hd ▸ hX.fix.kept, hm'.df.trans hX.fix.df⟩⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval E) := hpc'
    rw [hpc0, hld 48 (by decide), hX.fix.ret]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 0) (sz := 56) rfl 56).trans ?_
    rw [← sa48 m, BitVec.add_assoc]
    rfl
  · have hc : q = .rbx ∨ q = .r12 ∨ q = .r13 ∨ q = .r14 ∨ q = .r15 ∨ q = .rbp := by
      cases q <;> simp_all [calleeSaved]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hreg 0 (by decide)
    · exact hreg 1 (by decide)
    · exact hreg 2 (by decide)
    · exact hreg 3 (by decide)
    · exact hreg 4 (by decide)
    · exact hreg 5 (by decide)

/-- Before any chunk, nothing is done. -/
theorem done_zero {m : MachineData} {d : DataMem} {i : Nat} (h : i ≤ sOf m) : Done m d i := by
  intro i' h1 h2
  omega

/-- **The prologue**: the pushes, the aligned frame, the closure's words; the first chunk's head, or the exit. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => H23 k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hga, g1, g2, g3, g4, g5, _⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (b := SA m) (n' := 56) (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hk1' hsv1 hww1 hrg1
  refine walk_then hp wE hwf0 (by walk_ret) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf0 hww1 (r := 0) (b := SA m) (sz := 56) rfl (by decide)
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 0, 48)], (SA m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (SA m).toNat + q.2.2) →
      (SA m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 48 := by
    rintro p ⟨q, hq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    simp only at h1 h2
    omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrsp1 : rspOf st1.data = Fb m + BitVec.ofNat 64 128 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 1152) = _
    rw [show (Sym.ptr 0 0).eval E0 = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold Fb
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    have := and_m32 (SA m)
    generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a at this ⊢
    omega
  have hkr : ∀ q ∈ [Reg64.rdi, .rsi, .rdx], st1.data.regs.get64 q = m.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk1' q hq))
  have hrdi1 : st1.data.regs.get64 .rdi = clOf m := hkr .rdi (by simp)
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hkr .rsi (by simp)
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := hkr .rdx (by simp)
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  have kC := hpre.cK
  have c0 := hpre.cNw
  unfold Apart at kC
  unfold NoWrap at c0
  have hcl1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (clOf m + BitVec.ofNat 64 o) = cw m o :=
    fun o ho => keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨hmG, hnG⟩ := mapF hpre hk1
  let EP := Env.ofMachine st1.data [(Fb m, 1280), (clOf m, 40)] (fun _ => 0) 0
  have a1 : Apart (Fb m) 1280 (clOf m) 40 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hpre.cMap.of_kept hk1, hpre.cNw⟩, trivial⟩ (by simp [EP, a1])
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EP = cw m o :=
    fun o ho => (load_eq (r := 1) rfl (hpre.cMap.of_kept hk1) ho).trans (hcl1 o ho)
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [1280, 40] [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 128).symm,
        hrdi1.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; omega)
  have hrg : ∀ p : BitVec 64, (∃ q ∈ [(0, 0, 48)], (SA m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (SA m).toNat + q.2.2) →
      InRange (T m) 1368 p := fun p hp => by
    have := hX1 p hp
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  have hgT : ∀ p : BitVec 64, (Fb m).toNat ≤ p.toNat → p.toNat < (Fb m).toNat + 1280 →
      InRange (T m) 1368 p := by
    intro p h1 h2
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  -- The saves and the return address, past the frame's writes.
  have hsave : ∀ (st' : MachineState) (X : BitVec 64 → Prop), SameOutside st1.data.dmem st'.data.dmem X →
      (∀ p, X p → (Fb m).toNat ≤ p.toNat ∧ p.toNat < (Fb m).toNat + 1280) →
      st'.data.regs.get64 .rbp = st1.data.regs.get64 .rbp → st'.data.df = st1.data.df →
      Kept st1.data.dmem st'.data.dmem → Fix m st' := by
    intro st' X hf hX hb hdf hk
    have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) =
        word st1.data.dmem (SA m + BitVec.ofNat 64 o) :=
      fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
        have := hX p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
    refine ⟨hb.trans hrbp1, fun i hi => ?_, ?_, hdf.trans hm1.df, hk1.trans hk⟩
    · rw [hw _ (by omega), hm1.word hwf0 (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp; omega))]
      rfl
    · rw [hw 48 (by decide), keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
        have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega, sa48]
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval EP = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hrsi1, show (Sym.reg .rdx).eval EP = _ from hrdx1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp wP hwfP (by walk_ret) hpc1 hmP ⟨fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inr ?_),
    fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inl ?_), trivial⟩
  · -- An empty range.
    ok_split wP_0 with hsp0 hbp0 hww0 hrg0
    have hes := (hcond _ hc2.1).mp rfl
    have hf2 := frR hm2 hwfP hww0 (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 208, 216)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (Fb m).toNat + q.2.2) → (Fb m).toNat ≤ p.toNat ∧ p.toNat < (Fb m).toNat + 1280 := by
      rintro p ⟨q, hq, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h1 h2
      omega
    exact ⟨hpc2, hsave st2 _ hf2 hX (hm2.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hbp0 .rbp (by simp))))
      hm2.df (hm2.kept hwfP), done_zero hes,
      (hf1.trans hf2).mono fun p h => .inr (h.elim (hrg p) fun h' => hgT p (hX p h').1 (hX p h').2)⟩
  · -- The first chunk's head.
    ok_split wP_1 with hsp1' hkp h8 h160 h168 h176 h192 h200 h208 hww1' hrg1'
    have hlt : sOf m < eOf m := by
      have := hcond _ hc2.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf2 := frR hm2 hwfP hww1' (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 160, 216)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (Fb m).toNat + q.2.2) → (Fb m).toNat ≤ p.toNat ∧ p.toNat < (Fb m).toNat + 1280 := by
      rintro p ⟨q, hq, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h1 h2
      omega
    have hw : ∀ o, o + 8 ≤ 1280 → word st2.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm2.word hwfP (r := 0) (sz := 1280) (by rw [hrg1']; rfl) rfl ho
    have hk2 : ∀ q ∈ [Reg64.rbp, .rsi], st2.data.regs.get64 q = st1.data.regs.get64 q := fun q hq =>
      hm2.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    refine ⟨hpc2, Nat.le_refl _, hlt, (hk2 .rsi (by simp)).trans (hrsi1.trans (toN _)),
      (hm2.regs .r8 _ h8).trans (hl1 8 (by decide)), (hm2.regs .rsp _ hsp1').trans (eval_ptr rfl 128),
      hsave st2 _ hf2 hX (hk2 .rbp (by simp)) hm2.df (hm2.kept hwfP), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      done_zero (Nat.le_refl _), ?_⟩
    · rw [hw 160 (by decide), h160]; exact hl1 24 (by decide)
    · rw [hw 168 (by decide), h168]; exact hl1 16 (by decide)
    · rw [hw 176 (by decide), h176]; exact hl1 8 (by decide)
    · rw [hw 192 (by decide), h192]; exact hl1 32 (by decide)
    · rw [hw 200 (by decide), h200]; exact hl1 0 (by decide)
    · rw [hw 208 (by decide), h208]; exact hrdx1
    · exact (hf1.trans hf2).mono fun p h => .inr (h.elim (hrg p) fun h' => hgT p (hX p h').1 (hX p h').2)

end

end

end X86.Pilot.NC33Model
