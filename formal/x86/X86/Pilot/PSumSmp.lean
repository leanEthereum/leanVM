module

public import X86.Pilot.PSumCoef
public import X86.Pilot.PSumHead
public meta import X86.Code.F.Sumcheck_product_sumcheck_79cce789
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the challenge (167 to 169)

`w167` (`ps` to RDI, the call), then `sample` by its contract: it writes the prover state's first 232 bytes and its
window below the return slot (`X3`); the challenge held or drawn (`StackOpenHead.sample_runs2`) is the model's next
move, `Mv.sampleE`.
-/

namespace X86.Pilot.PSumSmp

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumChunk X86.Pilot.PSumStep X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck_79cce789
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (InAny blkR ImgByte)

@[expose] public section

theorem rcImg : ((X86.Code.image.find KeccakF.rcL).map fun p => usizes p.1) = some 192 := by decide +kernel

/-- `sample` with nothing held leaves the count at zero, a held challenge leaves it. -/
theorem runs_sample_n {s s' : PS} {c : V} (h : Runs Mv.sampleE s c s') : s'.t.n = s.t.n ∨ s'.t.n = 0 := by
  cases h with
  | sampleHeld hg h => cases h; exact .inl rfl
  | sampleNew hg h => cases h; exact .inr rfl

section
variable [AllocModel] [XHostV]

/-- A byte of the stack misses the prover state. -/
theorem stk_notPs {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : InRange (Stack m).1 (Stack m).2 q) :
    ¬InRange (psP m) 256 q := fun h => by
  have := ps_out hpre (m := m) (i := (q - psP m).toNat) h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  exact this hq

/-- A frame byte lies in the stack. -/
theorem fa_stack {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 216) :
    InRange (Stack m).1 (Stack m).2 (B m + BitVec.ofNat 64 o) := by
  rw [stack_iff hpre, fa_nat hpre ho]
  obtain ⟨hsp, -, -, -, -, -, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  omega

/-- A part of the stack, mapped. -/
theorem stack_part {m : MachineData} (hpre : Pre m) {d : DataMem} (hst : Mapped d (Stack m).1 (Stack m).2)
    {a : BitVec 64} {n : Nat} (h1 : (Stack m).1.toNat ≤ a.toNat) (h2 : a.toNat + n ≤ (Stack m).1.toNat + (Stack m).2) :
    Mapped d a n := by
  have hN := hpre.sN
  unfold NoWrap at hN
  have ha : a = (Stack m).1 + BitVec.ofNat 64 (a.toNat - (Stack m).1.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [ha]
  exact hst.shift (by omega)

/-- The prover state through writes outside its first 232 bytes' complement: from its parts. -/
theorem psAt_keep' {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} (hX : InStk m X 0) {d d' : DataMem}
    (hfr : SameOutside m.dmem d (Wr m)) (hfr' : SameOutside m.dmem d' (Wr m)) {vs : List (BitVec 64)}
    (hm : Mem m d vs) (hs : sV m ∈ vs) (hf : SameOutside d d' X) : psAt m d' = psAt m d := by
  refine StackOpenHead.psOf_eq (fun q hq => hf q (hX.out' ?_ fun h => by unfold InRange at h; omega)) ?_
    ((mk_fr hpre hfr').trans (mk_fr hpre hfr).symm)
  · have hnw := ps_nw hpre
    unfold NoWrap at hnw
    have hq' := hq
    unfold InRange at hq'
    have := ps_out hpre (m := m) (i := (q - psP m).toNat) (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · exact stream_keep hf hm.ps.stream (fun i hi => by rw [at_add]; exact hX.ps hpre (by omega) (by omega))
      (hX.blk hpre hm hs)

end

end

end X86.Pilot.PSumSmp
