module

public import X86.Pilot.StackOpenBasis400Terms

/-!
# `stack_open::open`'s basis: the ringless terms through writes outside them

`terms_keepY`: writes to bytes none at the base or of the entry's data memory (the stack), outside the patterns'
block and their claims' blocks, the terms' header and the registry kept: the same terms, owned, the patterns' blocks
still fresh.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenPs

@[expose] public section

section
variable [AllocModel]

/-- **The ringless terms through writes outside them.** -/
theorem terms_keepY {m : MachineData} {d0 d d' : DataMem} {a : BitVec 64} {t : Terms} {Y : BitVec 64 → Prop}
    (ht : TermsAt d a t) (ho : TermsOwn m d a) (hpf : PatsFresh d0 d a) (hold : ClOld d0 d a) (hr0 : t.rings = [])
    (hY : SameOutside d d' Y)
    (hYs : ∀ q, Y q → (d0.get? q = none ∨ ((mE m).dmem.get? q).isSome) ∧ ¬InBlk d (at' a 24) 1048 q ∧
      ∀ p < lenAt d (at' a 24), ¬InBlk d (patV d a p) 8 q)
    (hA : ∀ q, InRange a 80 q → d'.get? q = d.get? q) (hk : Kept d d') (hl : ∀ q, live d' q = live d q) :
    TermsAt d' a t ∧ TermsOwn m d' a ∧ PatsFresh d0 d' a := by
  have kO : ∀ q, (d0.get? q).isSome → (mE m).dmem.get? q = none → d'.get? q = d.get? q := fun q hs hn =>
    hY q fun hy => by
      rcases (hYs q hy).1 with h | h
      · rw [h] at hs; exact absurd hs (by decide)
      · rw [hn] at h; exact absurd h (by decide)
  have kPB : ∀ q, InBlk d (at' a 24) 1048 q → d'.get? q = d.get? q := fun q hq => hY q fun hy => (hYs q hy).2.1 hq
  have kCB : ∀ p < lenAt d (at' a 24), ∀ q, InBlk d (patV d a p) 8 q → d'.get? q = d.get? q :=
    fun p hp q hq => hY q fun hy => (hYs q hy).2.2 p hp hq
  have h24 : ∀ q, InRange (at' a 24) 24 q → d'.get? q = d.get? q := fun q hq =>
    hA q (inR_shift (o := 24) hq (by decide))
  obtain ⟨-, hpP, hlP⟩ := hdr3 h24
  have hpv : ∀ p, patV d' a p = patV d a p := fun p => by unfold patV; rw [hpP]
  have hpl := ho.pats.vec.le
  have hpB : ∀ p < lenAt d (at' a 24), ∀ q, InRange (patV d a p) 1048 q → d'.get? q = d.get? q := fun p hp q hq =>
    kPB q (inR_shift (o := 1048 * p) (by unfold patV at hq; exact hq) (by
      have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ capAt d (at' a 24) by omega); omega))
  have z0 : ∀ x : BitVec 64, at' x 0 = x := fun x => BitVec.add_zero _
  have hnP : lenAt d (at' a 24) = t.patterns.length := ht.np
  have pat : ∀ p < t.patterns.length,
      (vecW d' (patV d' a p)).map BitVec.toNat = (t.patterns.getD p ⟨[], []⟩).claims ∧
        esAt d' (at' (patV d' a p) 24) 64 = (t.patterns.getD p ⟨[], []⟩).pi := fun p hp => by
    have hp' : p < lenAt d (at' a 24) := by omega
    rw [hpv]
    obtain ⟨q1, q2⟩ := ht.pat p hp
    have oP : OwnV m d (patV d a p) 8 := ho.patCl p hp'
    exact pat_keep ⟨q1, q2⟩ (hpB p hp') fun q hq => kCB p hp' q (inR_mono hq (by have := oP.vec.le; omega))
  have patCl : ∀ p < lenAt d' (at' a 24), OwnV m d' (patV d' a p) 8 := fun p hp => by
    rw [hlP] at hp
    rw [hpv]
    exact (ho.patCl p hp).keepK (fun q hq => hpB p hp q (inR_mono hq (by decide))) hl hk
  obtain ⟨hT, hO⟩ := terms_mk (t' := t) ht ho hold hr0 rfl rfl hr0
    (fun q hq => hA q (inR_mono hq (by decide)))
    (fun q hq => hA q (inR_shift (a := a) (o := 48) (m := 32) hq (by decide)))
    (fun q hq => kO q (hold.cl q hq) (ho.claims.blk hq).2.1)
    (fun c hc q hq => kO q (hold.gam c hc q hq) ((ho.gamma c hc).blk hq).2.1)
    (fun q _ => hl q) (fun q _ h => hk q h) (by rw [hlP, hnP]) (ho.pats.keepK h24 hl hk) pat patCl
  exact ⟨hT, hO, hpf.keep ho.pats.vec h24 kPB⟩

end

end

end X86.Pilot.StackOpenBasis
