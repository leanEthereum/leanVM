module

public import X86.Pilot.ConstraintsProveAccum1
import all X86.Pilot.ConstraintsProveWalksD
import all X86.Pilot.ConstraintsProveWalksE
import all X86.Pilot.ConstraintsProveWalksU
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: a table's message accumulated, 413 to 463

Walk `w413u`: on the table's first round (frame 80 is `-1`) `u` gains `weight·(p0 + zeta·(p0 + p1))` (`field::mul`
twice, `w444`, `w451u`); otherwise straight to 463.
-/

namespace X86.Pilot.ConstraintsProveAccum2

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveAccumDefs X86.Pilot.ConstraintsProveAccum1 X86.Pilot.ConstraintsProveWalksU
open X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.ConstraintsProveWalksD (S413)
open X86.Pilot.ConstraintsProveWalksE (S444 w444)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

theorem xorB (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem eqB (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  cases h : (x == y) <;> simp_all

theorem pair_lohi (v : V) : pair (FieldPowers.hi v) (FieldPowers.lo v) = v := FieldPowers.pair_split v

theorem pair_x (a b : V) : pair (FieldPowers.hi a ^^^ FieldPowers.hi b) (FieldPowers.lo a ^^^ FieldPowers.lo b) =
    a ^^^ b := by
  rw [pair_xor', pair_lohi, pair_lohi]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

def lim0 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 88, 96), (0, 112, 120)]

/-- **At 463** from the walks' writes (`lim0`) and the registers. -/
theorem fin463 {k : Nat} (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat} {s : RS} {t : Nat} {st : MachineState}
    (h : A413 k K m tp j s t st) {d5 : MachineData} {pc5 : Int64} (hpc : pc5 = Host.addrOf (k + 463))
    (hf : SameOutside st.data.dmem d5.dmem (Xof m lim0)) (hk : Kept st.data.dmem d5.dmem)
    (hdf : d5.df = st.data.df) (hsp : rspOf d5 = G m) (hbp : reg d5 .rbp = reg st.data .rbp)
    (hregs : [reg d5 .rax, reg d5 .rcx, reg d5 .rdx, reg d5 .r10, reg d5 .rdi, reg d5 .r8, reg d5 .r15,
      reg d5 .r13, reg d5 .r12, reg d5 .rsi, reg d5 .r14, reg d5 .rbx] =
    [FieldPowers.hi (accOf m j s (t + 1)).2.2, FieldPowers.lo (accOf m j s (t + 1)).2.2,
      FieldPowers.lo (s.tabs.getD t tab0).air.form.constant, FieldPowers.hi (s.tabs.getD t tab0).air.form.constant,
      FieldPowers.lo ((sumsOf m j s t).1 ^^^ (s.tabs.getD t tab0).air.form.constant),
      FieldPowers.hi ((sumsOf m j s t).1 ^^^ (s.tabs.getD t tab0).air.form.constant),
      FieldPowers.lo (sumsOf m j s t).2.1, FieldPowers.hi (sumsOf m j s t).2.1,
      FieldPowers.lo (s.tabs.getD t tab0).weight, FieldPowers.hi (s.tabs.getD t tab0).weight,
      FieldPowers.lo (accOf m j s t).1.1, tp + BitVec.ofNat 64 (72 * nA m)]) :
    A463 k K m tp j s t ⟨d5, pc5⟩ := by
  have hB := h.bd
  have hL : ∀ q, Xof m lim0 q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  have hps : psAt m d5.dmem = psAt m st.data.dmem :=
    StackOpenPs.psOf_congr fun q hq => hf q fun hx => hB.psSt q hq (hL q hx)
  refine ⟨hpc, body_lo hpre hB hf hL hk hdf hsp (hbp.trans hB.rbp), h.lt, h.tl, h.joins, hregs,
    wordsAt_miss hpre h.ws hf (os := osA) rfl (by decide), wordsAt_miss hpre h.wm hf (os := osM) rfl (by decide),
    wordsAt_miss hpre h.wq hf (os := [640, 152]) rfl (by decide),
    inRounds_walk hpre h.rd (fun _ hr => pow_dvd8 hr) (by decide) hf hk hB.psSt, ?_⟩
  show Cont _ _ _ (psAt m d5.dmem)
  rw [hps]; exact h.cont

end

end

end X86.Pilot.ConstraintsProveAccum2
