module

public import X86.Pilot.StackOpenHead118x
public import X86.Pilot.GrindNDefs

/-!
# `stack_open::open`'s head: `grind(13)`'s precondition at its call (`pre118`)

`GrindN.Pre KG`: its window (`Stk 248` below the return address) inside the precondition's stack for `K ≥ 208`; the
prover state as at the entry (`ps118`: the state's 280 bytes are `PsBytes`, kept by every step before); the stream's
block one of `PsBlocks`, apart from the stack and the state (`Pre.stkX`, `Pre.psX`); the round constants from the image.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The state's 280 bytes at the call are the entry's. -/
theorem ps118 {C : Callees} {K k : Nat} {m : MachineData} (hpre : Pre C K m) {st : MachineState}
    (a : At118 C K k m (clN m + 1) st) {d : MachineData} (c : C118 K m st d) :
    ∀ q, InRange (psP m) 280 q → d.dmem.get? q = m.dmem.get? q :=
  fun q hq => (c.fr q (fun h => inStk_ps hpre h hq)).trans (a.fx.psb q (.inl hq))

/-- The stream's header at the call is the entry's. -/
theorem hdr118 {C : Callees} {K k : Nat} {m : MachineData} (hpre : Pre C K m) {st : MachineState}
    (a : At118 C K k m (clN m + 1) st) {d : MachineData} (c : C118 K m st d) :
    ptrAt d.dmem (at' (psP m) 232) = ptrAt m.dmem (at' (psP m) 232) ∧
      lenAt d.dmem (at' (psP m) 232) = lenAt m.dmem (at' (psP m) 232) ∧
      capAt d.dmem (at' (psP m) 232) = capAt m.dmem (at' (psP m) 232) := by
  have h280 := ps118 hpre a c
  obtain ⟨hp, hl⟩ := hdr_in (a := psP m) (o := 232) (by decide) h280
  exact ⟨hp, hl, by unfold capAt; rw [word_in (a := psP m) (o := 232) (by decide) h280]⟩

theorem vOf118 {K : Nat} {m : MachineData} {st : MachineState} {d : MachineData} (c : C118 K m st d) :
    AddScalar.vOf d = at' (psP m) 232 := by
  unfold AddScalar.vOf AddScalar.selfOf; rw [c.rdi]

/-- **`grind(13)`'s precondition** at the call, `216 ≤ KG ≤ K + 8`. -/
theorem pre118 {C : Callees} {K k : Nat} {m : MachineData} (hpre : Pre C K m) {KG : Nat} (hKG : 216 ≤ KG)
    (hK : KG ≤ K + 8) {st : MachineState}
    (a : At118 C K k m (clN m + 1) st) {d : MachineData} (c : C118 K m st d) : GrindN.Pre KG d := by
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  have hsel : AddScalar.selfOf d = psP m := c.rdi
  have hal := hpre.al
  have hv := vOf118 c
  have hd : (rspOf d).toNat = (rspOf m).toNat - 5424 := by
    rw [c.rsp, toNat_add_ofNat _ _ (by omega), hG]; omega
  have hW : (W (KG + 32) d).toNat = (rspOf m).toNat - 5424 - (stack + (KG + 32)) := by
    unfold W; rw [toNat_below (by omega), hd]
  obtain ⟨wM, wN, wG⟩ := stackPartE hpre (b := W (KG + 32) d) (n := stack + (KG + 32) + 8) (by omega) (by omega)
  have hWS : ∀ q, InRange (W (KG + 32) d) (stack + KG + 40) q → InRange (Stack K m).1 (Stack K m).2 q :=
    fun q h => stack_in hpre (b := W (KG + 32) d) (n := stack + KG + 40) (by omega) (by omega) h
  have hk := c.cf.kept
  have h280 := ps118 hpre a c
  obtain ⟨ep, el, ec⟩ := hdr118 hpre a c
  have hpS := hpre.psS
  have hpN := hpre.psN
  unfold Apart at hpS
  rw [hS1, hS2] at hpS
  unfold NoWrap at hpN
  have hro : RO K m (KeccakF.tbl KeccakF.rcL) 192 := hpre.ro .rc trivial
  obtain ⟨-, rN, rS, -, rP⟩ := hro
  have rS' := rS
  unfold Apart at rS'
  rw [hS1, hS2] at rS'
  have hSn : NoWrap (Stack K m).1 (Stack K m).2 := stack_nw' hpre
  have hpsOk : PSOk d.dmem (psP m) := psOk_stk hpre c.fr c.kp a.fx.bd.psOk
  have hl : KeccakF.rcBytes.length = 192 := by decide +kernel
  have hw0 : word d.dmem (psP m) = 0 := by
    have := word_in (a := psP m) (o := 0) (by decide) h280
    simp only [at', BitVec.add_zero] at this
    rw [this]; exact hpre.ground
  have hcap : AddScalar.capM d = capAt m.dmem (at' (psP m) 232) := by unfold AddScalar.capM; rw [hv, ec]
  have hptr : AddScalar.ptrM d = ptrAt m.dmem (at' (psP m) 232) := by unfold AddScalar.ptrM; rw [hv, ep]
  have hlen : AddScalar.lenM d = lenAt m.dmem (at' (psP m) 232) := by unfold AddScalar.lenM; rw [hv, el]
  have hblkP : ∀ q, InRange (ptrAt m.dmem (at' (psP m) 232)) (capAt m.dmem (at' (psP m) 232) * 16) q →
      PsBlocks m q := fun q h => .inl (by rwa [Nat.mul_comm] at h)
  refine ⟨?_, ?_, hKG, ⟨by omega, wM.of_kept hk, wN, wG, c.cf.df.trans hpre.stk.df⟩, by omega, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold GrindN.bitsOf; rw [c.rsi]; decide
  · unfold GrindN.bitsOf; rw [c.rsi]; decide
  · rw [hsel]; exact hw0
  · show (word d.dmem (AddScalar.selfOf d + BitVec.ofNat 64 224)).toNat ≤ 4
    rw [hsel]
    have := word_in (a := psP m) (o := 224) (by decide) h280
    simp only [at'] at this
    rw [this]
    exact hpre.n4
  · rw [hsel]; exact ((psME hpre).mono (by decide)).of_kept hk
  · rw [hsel]; exact hpre.psN.mono (by decide)
  · rw [hsel]; exact hpre.psG.mono (by decide) (Nat.le_refl _)
  · rw [hsel]; unfold Apart; rw [hW]; omega
  · rw [hv]; exact hpsOk.stream
  · intro h0'
    rw [hcap, hptr] at *
    exact apart_nb (by omega) (by omega) fun q h1 h2 => (hpre.stkX q (hWS q h2)).2 (hblkP q h1)
  · intro h0'
    rw [hcap, hptr, hsel] at *
    exact apart_nb (by omega) (by decide) fun q h1 h2 =>
      (hpre.psX q (inR_shift (o := 0) (by rwa [BitVec.add_zero]) (by decide))).2 (hblkP q h1)
  · refine (rc_at hpre a.fx.bd).of_sameOutside c.fr fun i hi hs => ?_
    exact not_inRange_of_apart rS rN hSn (hl ▸ hi) (inStk_stack hpre hs)
  · exact rN
  · rw [hsel]; exact rP.mono (Nat.le_refl _) (by decide)
  · unfold Apart; rw [hW]; omega
  · rw [hlen, hcap]; exact hpre.fit

end

end

end X86.Pilot.StackOpenHead
