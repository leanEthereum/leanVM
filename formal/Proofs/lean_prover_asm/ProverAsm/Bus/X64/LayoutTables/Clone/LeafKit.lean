module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Copy
public import ProverAsm.Bus.X64.LayoutTables.Col.Alloc
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit

/-!
# `clone_subtree`: a leaf's copy

The leaf loop's state at key `i` (`Pl`): the copy so far a leaf at ghost 20 holding the source's
first `i` keys. A leaf's walk writes the leaf's words (`word16_of_bytes` its length) and reads the
source's (`src_word`, `src_len`); its ranges on the frame and the result are none of the copy's
(`lim_not_built`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (usize_wrote load_usize load_word)

set_option Elab.async false

@[expose] public section

/-- At `ll i`: the source a leaf (height `0`) with a key `i`; the copy so far the leaf at ghost 20,
holding the source's first `i` keys. -/
def Pl [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) (n : Node)
    (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ h = 0 ∧ i < (keysOf n).length ∧ ∃ σ ks,
    Built rt σ0 m0 σ d 0 (.mk (g 20) ks []) [] ∧ ks.map (·.2) = ((keysOf n).take i).map (·.2)

/-- A word of two bytes from its bytes. -/
theorem word16_of_bytes {d : DataMem} {a : BitVec 64} {v : Nat} (hv : v < 2 ^ 16)
    (h : ∀ t < 2, d.get? (a + BitVec.ofNat 64 t) = some (byteOf (BitVec.ofNat 64 v) t)) :
    WordAt d a 2 v := by
  refine ⟨fun t ht => by rw [h t ht]; rfl, ?_⟩
  unfold wordOf
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h 0 (by decide),
    h 1 (by decide), Option.getD_some, byteOf, BitVec.toNat_ofNat, UInt8.toNat_ofNat']
  omega

/-- **A two-byte word a leaf wrote**: the literal `v` at `o` of region `r`. -/
theorem word16_wrote [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {r : Nat} {b : BitVec 64} {n o v : Nat} (hb : env.regions[r]? = some (b, n)) (hoff : o + 2 ≤ n)
    (hv : v < 2 ^ 16) (hw : ∀ t < 2, findWrite r (o + t) Sy.mem = some (.lit v, t)) :
    WordAt m.dmem (off b o) 2 v :=
  word16_of_bytes hv fun t ht => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (o + t) (by omega)]
    unfold memByte
    rw [hw t ht]
    rfl

/-- `cmpw $0` of a value below `2^16`. -/
theorem cmp_eq16_zero {v : Nat} (hv : v < 2 ^ 16) :
    CmpOp.apply .eq .W16 (BitVec.ofNat 64 v) (BitVec.ofNat 64 0) = decide (v = 0) := by
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h : v = 0
  · subst h; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- Ranges on the frame (below the return address) or the result. -/
def LimFR (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 192)) || (q.1 == 1 && decide (q.2.2 ≤ 24))

/-- **A byte of a range on the frame or the result** was data memory at the entry and not the
runtime's: none of the copy's. -/
theorem lim_not_built (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true)
    {lim : List (Nat × Nat × Nat)} (hl : LimFR lim = true) {d : MachineData} {a : BitVec 64}
    (ha : InLim (c.envAt k g d) lim a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨h17, h5, -⟩ := base0 hA hc
  have hlo := rsp_sub (x := rspOf m0) (n := 192) (by omega)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  simp only [LimFR, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hl
  rcases hl q hq with ⟨hq0, hqs⟩ | ⟨hq1, hqs⟩
  · rw [hq0, region_get hc (by decide)] at hb
    simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h17, hlo] at h1 h2
    obtain ⟨hm, ho, -⟩ := frame_ok hC (a := a) (by omega) (by omega)
    exact ⟨hm, ho⟩
  · rw [hq1, region_get hc (by decide)] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5] at h1 h2
    have hnw := ((pre_parts hpre).2.2.2.2.2.2.2.2.2.1 _ List.mem_cons_self).1.1
    unfold NoWrap at hnw
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := a) (n := 24) (by omega) (by omega)
    exact ⟨(res_mine hpre hS hi).1, (res_mine hpre hS hi).2.1⟩

/-- The source's region at a cut: region 4, the source node. -/
theorem src_region (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st)
    (hpre : ClonePre rt S σ0 h par n m0) {sz : Nat} (h4 : c.rs[4]? = some (4, sz)) {d : MachineData} :
    (c.envAt k g d).regions[4]? = some (n.addr, sz) := by
  show (c.regions g)[4]? = _
  rw [Cut.regions_get, h4]
  simp only [Option.map_some]
  rw [show g 4 = n.addr from (hA.fixed.regs .rsi).trans (pre_parts hpre).2.2.2.1]

/-- **A word of the source a cut loads**: the source's memory is the entry's. -/
theorem src_word (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st)
    (hpre : ClonePre rt S σ0 h par n m0) {sz : Nat} (h4 : c.rs[4]? = some (4, sz)) {o v : Nat}
    (hu : UsizeAt st.data.dmem (off n.addr o) v) : (c.envAt k g st.data).load 4 o 8 = BitVec.ofNat 64 v :=
  load_usize (by rw [Env.base_eq (src_region hA hpre h4)]; exact hu)

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
