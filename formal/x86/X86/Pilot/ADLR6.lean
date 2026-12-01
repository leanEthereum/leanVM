module

public import X86.Pilot.ADLR5
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s low rounds: the steps (326 to 333, 333 to 326) and `lowRoundOk`

`step326`: a low round's walk and `round` (`RdZ`), to `A333`. `step333`: the loop's foot before the tenth round, back
to 326. Past the tenth round the walk from 333 starts the rows (`RowsOk`, the interface's remaining step).
-/

namespace X86.Pilot.ADLR

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

/-- The low rounds' loop test: the count less one against zero. -/
theorem c333 [Labels] (E : Env) {c : Nat} (hc : 1 ≤ c) (hc' : c < 2 ^ 64) (h15 : E.regs .r15 = BitVec.ofNat 64 c)
    {b : Bool} (h : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0))).eval E = b) :
    b = !decide (c = 1) := by
  have hs : BinOp.apply .sub .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (c - 1) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  simp only [SBool.eval, Sym.eval, h15, hs, eqN, BitVec.toNat_ofNat] at h
  rw [← h]
  congr 1
  exact decide_eq_decide.mpr (by omega)

theorem lowW_len (g : V) (I : In) (lam : V) : (lowW g I lam).length = I.sums.length := by simp [lowW]

theorem rlo_len' (g : V) (I : In) (n j : Nat) : (rlo g I n j).1.length = 2 * j ∧ (rlo g I n j).2.1.length = j ∧
    (rlo g I n j).2.2.2.1.length = I.sums.length / 2 ^ j ∧ (rlo g I n j).2.2.2.2.length = I.sums.length / 2 ^ j := by
  obtain ⟨h1, h2, h3, h4⟩ := rounds_len g j (gl I n).1 I.sums (lowW g I (gl I n).2)
  rw [lowW_len] at h4
  exact ⟨h1, h2, h3, h4⟩

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **After a low round's `round`** (333): R15 the count before the round. -/
structure A333 (k K : Nat) (m : MachineData) (n j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 333)
  rd : RdL K m n (j + 1) st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  lt : j < 10
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (10 - j)
  rbx : st.data.regs.get64 .rbx = fa m 488
  r14 : st.data.regs.get64 .r14 = fa m 232
  r12 : st.data.regs.get64 .r12 = fa m 56
  r13 : st.data.regs.get64 .r13 = fa m 104
  rbp : st.data.regs.get64 .rbp = sv m

/-- The walk to `round` writes the return slot only: `Heap` and the vectors kept. -/
theorem walkL (hpre : Pre K Kc m) {d d' : DataMem} (hH : Heap K m d (hs3 m) [])
    (hf1 : SameOutside d d' (InLim m [(0, 0, 8)])) (hk1 : Kept d d') :
    Heap K m d' (hs3 m) [] ∧ ∀ v ∈ hs3 m, vecV d' v = vecV d v := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hvn := hpre.sNw
  unfold NoWrap at hvn
  have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  unfold Apart at aSW
  have hhd : ∀ v ∈ hs3 m, ∀ i < 24, ¬InLim m [(0, 0, 8)] (v + BitVec.ofNat 64 i) := fun v hv i hi hx => by
    have := hlim _ hx
    simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rw [toNat_add_ofNat _ _ (by omega)] at this; omega
    all_goals rw [faI_nat hpre (by omega)] at this; omega
  exact ⟨heap_lo hpre hH hf1 (fun q h => ⟨by have := hlim q h; omega, by have := hlim q h; omega⟩) hhd hk1,
    fun v hv => vecV_keep hf1 (hhd v hv) fun i hi hx => by
      obtain ⟨-, -, hout⟩ := elem_ok hpre hH hv hi
      have := hlim _ hx; omega⟩

end

end

end X86.Pilot.ADLR
