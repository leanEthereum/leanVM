module

public import X86.Pilot.FoldDispWalks
public import X86.Pilot.FoldDispFam
public import X86.Pilot.LanesCount
public import X86.Pilot.TransposeProgPre

/-!
# `Lanes::fold` (`Fold`): the contract

`Lanes::fold(&self, ch)` (`crates/stable_prover/pcs/src/whir_lanes.rs`), the result at RDI, `self` at RSI, `ch` at
RDX (`alpha` at 0, `beta` at 16): `alpha` and `beta` broadcast into the frame; `n_pairs = count - count / 2`
(`Lanes::count`); `len` the variant's (at 32 for `Stack`, 24 for `Folded`), `stride = (len + 1).next_multiple_of(8)`;
a trap when `16 n_pairs stride` exceeds `isize::MAX - 7`; a buffer of `n_pairs stride` coefficients from `__rust_alloc`
(the dangling 8 when empty), its chunks of 8 by `dispatch` over `New_call_33`, then `Folded { coefs, len + 1, stride }`.
-/

namespace X86.Pilot.FoldDisp

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldDispWalks X86.Pilot.FoldDispVal
open X86.Pilot.TransposeProg (nat_mask shlK shrK ofNatT)

@[expose] public section

/-- The arguments: the result's place, `self`, `ch`. -/
def outS (m : MachineData) : BitVec 64 := reg m .rdi
def selfE (m : MachineData) : BitVec 64 := reg m .rsi
def chE (m : MachineData) : BitVec 64 := reg m .rdx
/-- `self`'s word `o`. -/
def lwE (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (selfE m + BitVec.ofNat 64 o)
/-- `self.count()`, as `Lanes::count` returns it. -/
def cntV (m : MachineData) : BitVec 64 :=
  (if lwE m 0 = BitVec.allOnes 64 then lwE m 24 else lwE m 16) / lwE m 32
/-- `n_pairs`, `len`, `stride`, the coefficients, the chunks. -/
def np (m : MachineData) : Nat := (cntV m).toNat - (cntV m).toNat / 2
def ln (m : MachineData) : Nat := (if stkv (lwE m) then lwE m 32 else lwE m 24).toNat
def strd (m : MachineData) : Nat := 8 * (ln m / 8) + 8
def tot (m : MachineData) : Nat := strd m * np m
def chunks (m : MachineData) : Nat := tot m / 8
/-- `alpha`, `beta`. -/
def alE (m : MachineData) : BitVec 64 × BitVec 64 := (word m.dmem (chE m), word m.dmem (chE m + BitVec.ofNat 64 8))
def beE (m : MachineData) : BitVec 64 × BitVec 64 :=
  (word m.dmem (chE m + BitVec.ofNat 64 16), word m.dmem (chE m + BitVec.ofNat 64 24))

/-- The result's buffer. -/
def ptrO (m m' : MachineData) : BitVec 64 := word m'.dmem (outS m + BitVec.ofNat 64 8)

/-- The saves' base, RSP - 48; region 0's base after the prologue, 384 below the aligned RSP + 352. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def B (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 384
/-- The frame below the return address at the calls (RSP at a callee's entry `B + 24`). -/
def fr (m : MachineData) : Nat := (rspOf m).toNat - ((B m).toNat + 24)

/-- The saves' words and the return address. -/
def wsS (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, reg m .rbx), (8, reg m .r12), (16, reg m .r13), (24, reg m .r14), (32, reg m .r15), (40, reg m .rbp),
    (48, word m.dmem (rspOf m))]
/-- The frame's words after the broadcast: the result's place, `alpha`'s and `beta`'s copies. -/
def wsA (m : MachineData) : List (Nat × BitVec 64) :=
  (56, outS m) :: ((List.range 16).map fun j => (64 + 8 * j, if j % 2 = 0 then (alE m).1 else (alE m).2)) ++
    ((List.range 16).map fun j => (192 + 8 * j, if j % 2 = 0 then (beE m).1 else (beE m).2))
/-- With `stride`. -/
def wsB (m : MachineData) : List (Nat × BitVec 64) := (48, BitVec.ofNat 64 (strd m)) :: wsA m

section
variable [AllocModel] [XHostV]

/-- The stack: `Z D` bytes below RSP, `dispatch`'s `D + 1376` under the frame (`__rust_alloc`'s fits). -/
def Z (D : Nat) : Nat := stack + D + 1824
def K (D : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (Z D)

/-- The precondition: the stack data memory, not wrapping, apart from the registry, aligned as at a call; the
result's 40 bytes, `self`, its lane buffer, `ch`, `x_at`'s and `reduce`'s tables data memory, not wrapping, apart
from the stack (and but `ch` from the registry), the buffer from `x_at`'s table; `reduce`'s constants; a nonzero
divisor in `self` (`Lanes::count` panics otherwise), `len < 2 ^ 60` and `16 n_pairs stride ≤ isize::MAX - 7` (the Rust
panics or overflows otherwise); the task's label below `2 ^ 32` (`movl`); DF clear. -/
structure Pre (D : Nat) (m : MachineData) : Prop where
  sp : Z D ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (K D m) (Z D + 8)
  wNw : NoWrap (K D m) (Z D + 8)
  wG : Apart (K D m) (Z D + 8) base size
  oMap : Mapped m.dmem (outS m) 40
  oNw : NoWrap (outS m) 40
  oW : Apart (outS m) 40 (K D m) (Z D + 8)
  oG : Apart (outS m) 40 base size
  lMap : Mapped m.dmem (selfE m) 40
  lNw : NoWrap (selfE m) 40
  lW : Apart (selfE m) 40 (K D m) (Z D + 8)
  lG : Apart (selfE m) 40 base size
  cMap : Mapped m.dmem (chE m) 32
  cNw : NoWrap (chE m) 32
  cW : Apart (chE m) 32 (K D m) (Z D + 8)
  vMap : Mapped m.dmem (vPv (lwE m)) (vNv (lwE m))
  vNw : NoWrap (vPv (lwE m)) (vNv (lwE m))
  vW : Apart (vPv (lwE m)) (vNv (lwE m)) (K D m) (Z D + 8)
  vG : Apart (vPv (lwE m)) (vNv (lwE m)) base size
  vX : Apart (vPv (lwE m)) (vNv (lwE m)) NC33Model.XT 1536
  xMap : Mapped m.dmem NC33Model.XT 1536
  xNw : NoWrap NC33Model.XT 1536
  xW : Apart NC33Model.XT 1536 (K D m) (Z D + 8)
  xG : Apart NC33Model.XT 1536 base size
  x8 : 8 ≤ NC33Model.XT.toNat
  rMap : Mapped m.dmem AccReduce.T 16
  rNw : NoWrap AccReduce.T 16
  rW : Apart AccReduce.T 16 (K D m) (Z D + 8)
  rG : Apart AccReduce.T 16 base size
  r0 : word m.dmem AccReduce.T = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  r1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  nz : lwE m 32 ≠ 0
  lnB : ln m < 2 ^ 60
  cap : 16 * tot m ≤ 9223372036854775800
  df : m.df = false
  z32 : (Labels.label taskL).toBitVec.toNat < 2 ^ 32

/-- The postcondition: `Folded { coefs: Vec { cap, ptr, len }, len + 1, stride }` at the result, `cap` and `len` the
`n_pairs stride` coefficients, `ptr` (for a nonzero size) fresh and live, else 8; chunk `i`'s limb `c` of coefficient
`e` as the Rust's (`val`); the registry kept but at the buffer; every byte outside the result, the registry and the
stack that was data memory as it was; the callee-saved registers and the data memory kept. -/
def Post (D : Nat) (m m' : MachineData) : Prop :=
  word m'.dmem (outS m) = BitVec.ofNat 64 (tot m) ∧
    word m'.dmem (outS m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (tot m) ∧
    word m'.dmem (outS m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (ln m + 1) ∧
    word m'.dmem (outS m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (strd m) ∧
    (tot m ≠ 0 → ptrO m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (ptrO m m') (16 * tot m) ∧
      live m'.dmem (ptrO m m') = some (16 * tot m)) ∧
    (tot m = 0 → ptrO m m' = 8#64) ∧
    (∀ i < chunks m, ∀ e < 8, ∀ c < 2,
      word m'.dmem (ptrO m m' + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 (16 * e + 8 * c)) =
        val m.dmem (lwE m) (strd m) (alE m) (beE m) i e c) ∧
    (∀ q, q ≠ ptrO m m' → live m'.dmem q = live m.dmem q) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outS m) 40 q ∨ InRange base size q ∨ InRange (K D m) (Z D) q ∨
      m.dmem.get? q = none) ∧ Saved m m'

def Ret (D : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post D m st.data

/-- `r15` at the join: the chunks for a nonzero size, else zero. -/
def cp (m : MachineData) : Nat := if tot m = 0 then 0 else chunks m

/-- At the join (63), the buffer `p` in RAX. -/
structure At63 (D k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 63)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 32
  rax : reg st.data .rax = p
  rbx : reg st.data .rbx = BitVec.ofNat 64 (ln m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (chunks m)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (tot m)
  r14 : reg st.data .r14 = selfE m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (cp m)
  rbp : reg st.data .rbp = SA m + BitVec.ofNat 64 40
  cfS : CallFrame m (SA m) (wsS m) st.data
  cfF : CallFrame m (B m) (wsB m) st.data
  own : tot m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem st.data.dmem p (16 * tot m) ∧ live st.data.dmem p = some (16 * tot m)
  p8 : tot m = 0 → p = 8#64
  lv : ∀ q, q ≠ p → live st.data.dmem q = live m.dmem q
  f : SameOutside m.dmem st.data.dmem (fun q => InRange base size q ∨ InRange (K D m) (Z D) q ∨
    m.dmem.get? q = none)

/-! ## Numbers -/

/-- The numbers the precondition bounds. -/
structure Nums (D : Nat) (m : MachineData) : Prop where
  zR : Z D ≤ (rspOf m).toNat
  r8 : (rspOf m).toNat + 8 ≤ 2 ^ 64
  kN : (K D m).toNat = (rspOf m).toNat - Z D
  saN : (SA m).toNat = (rspOf m).toNat - 48
  bN : (B m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 384
  bLo : (rspOf m).toNat ≤ (B m).toNat + 463
  bHi : (B m).toNat + 432 ≤ (rspOf m).toNat
  b32 : (B m).toNat % 32 = 0
  frN : fr m = (rspOf m).toNat - ((B m).toNat + 24)
  st8 : 8 ≤ strd m
  s8 : strd m % 8 = 0
  ct : 8 * chunks m = tot m
  tb : 16 * tot m ≤ 9223372036854775800
  lnb : ln m < 2 ^ 60

theorem nums {D : Nat} {m : MachineData} (h : Pre D m) : Nums D m := by
  have hz := h.sp
  have hw := h.wNw
  have hc := h.cap
  have hl := h.lnB
  unfold NoWrap at hw
  have kN : (K D m).toNat = (rspOf m).toNat - Z D := toNat_below hz
  have saN : (SA m).toNat = (rspOf m).toNat - 48 := toNat_below (by unfold Z at hz; omega)
  have ha := and_m32 (SA m)
  rw [saN] at ha
  have bN : (B m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 384 := by
    unfold B
    rw [toNat_below (by rw [ha]; unfold Z at hz; omega), ha]
  have h32 := Nat.div_add_mod ((rspOf m).toNat - 48) 32
  have hm32 := Nat.mod_lt ((rspOf m).toNat - 48) (show 0 < 32 by decide)
  rw [kN] at hw
  refine ⟨hz, by unfold Z at hw; omega, kN, saN, bN, by unfold Z at hz; omega, by unfold Z at hz; omega, ?_, rfl,
    by unfold strd; omega, by unfold strd; omega, ?_, hc, hl⟩
  · rw [bN]; unfold Z at hz; omega
  · have e : tot m = 8 * ((ln m / 8 + 1) * np m) := by
      unfold tot strd
      rw [show 8 * (ln m / 8) + 8 = 8 * (ln m / 8 + 1) by omega, Nat.mul_assoc]
    unfold chunks
    rw [e]
    omega

/-- A range within the stack: data memory, not wrapping, apart from the registry, the result, `self`, `ch`, the
lane buffer and the tables. -/
theorem sub {D : Nat} {m : MachineData} (h : Pre D m) {b : BitVec 64} {n : Nat} (h1 : (K D m).toNat ≤ b.toNat)
    (h2 : b.toNat + n ≤ (K D m).toNat + (Z D + 8)) :
    Mapped m.dmem b n ∧ NoWrap b n ∧ Apart b n base size ∧ Apart b n (outS m) 40 ∧ Apart b n (selfE m) 40 ∧
      Apart b n (chE m) 32 ∧ Apart b n (vPv (lwE m)) (vNv (lwE m)) ∧ Apart b n NC33Model.XT 1536 ∧
      Apart b n AccReduce.T 16 := by
  have hw := h.wNw
  have hg := h.wG
  have ho := h.oW
  have hl := h.lW
  have hc := h.cW
  have hv := h.vW
  have hx := h.xW
  have hr := h.rW
  unfold NoWrap at hw ⊢
  unfold Apart at hg ho hl hc hv hx hr ⊢
  exact ⟨mapped_sub h.wMap h.wNw h1 h2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

/-- `__rust_alloc`'s stack, called with RSP `B + 24`. -/
theorem stk {D : Nat} {m : MachineData} (h : Pre D m) : RStk (fr m) m := by
  have hN := nums h
  have hz := hN.zR
  have kN := hN.kN
  have bL := hN.bLo
  have bH := hN.bHi
  have frN := hN.frN
  have hW : (WR (fr m) m).toNat = (rspOf m).toNat - (stack + 32 + fr m) :=
    toNat_below (by unfold Z at hz; omega)
  obtain ⟨m1, n1, g1, -⟩ := sub h (b := WR (fr m) m) (n := stack + 40 + fr m) (by rw [hW, kN]; unfold Z; omega)
    (by rw [hW, kN]; unfold Z; omega)
  exact ⟨by unfold Z at hz; omega, m1, n1, g1, h.df⟩

/-- Region 0 after the prologue, and the saves. -/
theorem reg0 {D : Nat} {m : MachineData} (h : Pre D m) :
    Mapped m.dmem (B m) 384 ∧ NoWrap (B m) 384 ∧ Apart (B m) 384 base size ∧ Apart (B m) 384 (outS m) 40 ∧
      Apart (B m) 384 (selfE m) 40 ∧ Apart (B m) 384 (chE m) 32 ∧
      Apart (B m) 384 (vPv (lwE m)) (vNv (lwE m)) ∧ Apart (B m) 384 NC33Model.XT 1536 ∧
      Apart (B m) 384 AccReduce.T 16 := by
  have hN := nums h
  have hz := hN.zR
  have kN := hN.kN
  have bL := hN.bLo
  have bH := hN.bHi
  exact sub h (by rw [kN]; unfold Z at hz ⊢; omega) (by rw [kN]; unfold Z at hz ⊢; omega)

theorem regS {D : Nat} {m : MachineData} (h : Pre D m) :
    Mapped m.dmem (SA m) 56 ∧ NoWrap (SA m) 56 ∧ Apart (SA m) 56 base size ∧ Apart (SA m) 56 (outS m) 40 ∧
      Apart (SA m) 56 (selfE m) 40 ∧ Apart (SA m) 56 (chE m) 32 ∧
      Apart (SA m) 56 (vPv (lwE m)) (vNv (lwE m)) ∧ Apart (SA m) 56 NC33Model.XT 1536 ∧
      Apart (SA m) 56 AccReduce.T 16 := by
  have hN := nums h
  have hz := hN.zR
  have kN := hN.kN
  have saN := hN.saN
  exact sub h (by rw [kN, saN]; unfold Z at hz ⊢; omega) (by rw [kN, saN]; unfold Z at hz ⊢; omega)

omit [AllocModel] [XHostV] in
theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := below_add _ _

/-! ## Frames kept -/

omit [AllocModel] [XHostV] in
/-- A frame whose words lie in its first `N` bytes, kept by writes that miss them. -/
theorem cf_keep {m d d' : MachineData} {Bs : BitVec 64} {ws : List (Nat × BitVec 64)} {N : Nat}
    (h : CallFrame m Bs ws d) (hn : NoWrap Bs N) (hws : ∀ w ∈ ws, w.1 + 8 ≤ N) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ p, X p → ¬ InRange Bs N p) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) : CallFrame m Bs ws d' :=
  h.keep hf (fun w hw j hj hx ↦ hX _ hx (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact DispatchKit.inRange_self hn (by have := hws w hw; omega))) hdf hk

omit [AllocModel] [XHostV] in
theorem wsS_le {m : MachineData} : ∀ w ∈ wsS m, w.1 + 8 ≤ 56 := by
  have h : (wsS m).all (fun w ↦ decide (w.1 + 8 ≤ 56)) = true := rfl
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

omit [AllocModel] [XHostV] in
theorem wsB_le {m : MachineData} : ∀ w ∈ wsB m, 48 ≤ w.1 ∧ w.1 + 8 ≤ 320 := by
  have h : (wsB m).all (fun w ↦ decide (48 ≤ w.1 ∧ w.1 + 8 ≤ 320)) = true := rfl
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

end

end

end X86.Pilot.FoldDisp
