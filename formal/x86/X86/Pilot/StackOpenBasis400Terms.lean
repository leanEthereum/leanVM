module

public import X86.Pilot.StackOpenBasis400Kit

/-!
# `stack_open::open`'s basis: the ringless terms through a change of their patterns

`terms_mk`: `TermsAt` and `TermsOwn` of new terms with the same claims, from the claims' bytes kept (their header,
blocks and `gamma`s, data memory at `d0`), the rings' header and `lane_vars` kept, and the new patterns given.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenPs

@[expose] public section

theorem getD_mapIdx_lt {α : Type} {l : List α} {f : Nat → α → α} {p : Nat} (h : p < l.length) (d : α) :
    (l.mapIdx f).getD p d = f p (l.getD p d) := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The terms with `c` pushed on pattern `j`'s claims. -/
def pushCl (t : Terms) (j c : Nat) : Terms :=
  { t with patterns := t.patterns.mapIdx fun i p => if i = j then { p with claims := p.claims ++ [c] } else p }

section
variable [AllocModel]

/-- **New ringless terms with the same claims**: their header's claims and rings parts and `lane_vars` kept, the
claims' blocks and `gamma`s kept, the patterns given. -/
theorem terms_mk {m : MachineData} {d0 d d' : DataMem} {a : BitVec 64} {t t' : Terms} (ht : TermsAt d a t)
    (ho : TermsOwn m d a) (hold : ClOld d0 d a) (hr0 : t.rings = []) (hlv : t'.laneVars = t.laneVars)
    (hcl : t'.claims = t.claims)
    (hr0' : t'.rings = []) (hC : ∀ q, InRange a 24 q → d'.get? q = d.get? q)
    (hR : ∀ q, InRange (at' a 48) 32 q → d'.get? q = d.get? q)
    (hcb : ∀ q, InBlk d a 40 q → d'.get? q = d.get? q)
    (hg : ∀ c < lenAt d a, ∀ q, InBlk d (at' (ptrAt d a) (40 * c)) 16 q → d'.get? q = d.get? q)
    (hl : ∀ q, (d0.get? q).isSome → live d' q = live d q)
    (hk : ∀ q, (d0.get? q).isSome → (d.get? q).isSome → (d'.get? q).isSome)
    (np : lenAt d' (at' a 24) = t'.patterns.length) (pats : OwnV m d' (at' a 24) 1048)
    (pat : ∀ p < t'.patterns.length,
      (vecW d' (patV d' a p)).map BitVec.toNat = (t'.patterns.getD p ⟨[], []⟩).claims ∧
        esAt d' (at' (patV d' a p) 24) 64 = (t'.patterns.getD p ⟨[], []⟩).pi)
    (patCl : ∀ p < lenAt d' (at' a 24), OwnV m d' (patV d' a p) 8) : TermsAt d' a t' ∧ TermsOwn m d' a := by
  obtain ⟨-, pc, lc⟩ := hdr3 hC
  have hR24 : ∀ q, InRange (at' a 48) 24 q → d'.get? q = d.get? q := fun q hq => hR q (inR_mono hq (by decide))
  obtain ⟨-, -, lr⟩ := hdr3 hR24
  have hnr : lenAt d (at' a 48) = 0 := by rw [ht.nr, hr0]; rfl
  have hcl' := ho.claims.vec.le
  have hcB : ∀ c < lenAt d a, ∀ q, InRange (at' (ptrAt d a) (40 * c)) 40 q → d'.get? q = d.get? q :=
    fun c hc q hq => hcb q (inR_shift (o := 40 * c) hq (by
      have := Nat.mul_le_mul_left 40 (show c + 1 ≤ capAt d a by omega); omega))
  have gK : ∀ c < lenAt d a, OwnV m d' (at' (ptrAt d a) (40 * c)) 16 := fun c hc =>
    (ho.gamma c hc).keepH (fun q hq => hcB c hc q (inR_mono hq (by decide)))
      (fun h0 => hl _ (hold.gam c hc _ ((ho.gamma c hc).self (by decide) h0)))
      fun _ q hq => hk q (hold.gam c hc q hq) ((ho.gamma c hc).blk hq).1
  refine ⟨⟨?_, by rw [lc, hcl]; exact ht.nc, np, by rw [lr, hr0']; exact hnr, fun c hc => ?_, fun p hp => pat p hp,
    fun b hb => by rw [hr0'] at hb; exact absurd hb (Nat.not_lt_zero _)⟩,
    ⟨ho.claims.keepH hC (fun h0 => hl _ (hold.cl _ (ho.claims.self (by decide) h0)))
      (fun _ q hq => hk q (hold.cl q hq) (ho.claims.blk hq).1), fun c hc => ?_, pats, patCl,
      ho.rings.keepH hR24 (fun h0 => hl _ (hold.rg _ (ho.rings.self (by decide) h0)))
        (fun _ q hq => hk q (hold.rg q hq) (ho.rings.blk hq).1), fun b hb => ?_,
      fun b hb => ?_, fun b hb => ?_⟩⟩
  · have e := word_in (a := at' a 48) (o := 24) (by decide) hR
    rw [at2] at e
    rw [e, hlv]; exact ht.lv
  · rw [hcl] at hc ⊢
    have hc' : c < lenAt d a := by rw [ht.nc]; exact hc
    obtain ⟨g1, g2, g3⟩ := ht.claim c hc
    simp only
    rw [pc]
    refine ⟨(vecE_keep (ho.gamma c hc').vec (fun q hq => hcB c hc' q (inR_mono hq (by decide)))
      fun q hq => hg c hc' q hq).trans g1, ?_, ?_⟩
    · rw [word_in (o := 24) (by decide) (n := 40) (hcB c hc')]; exact g2
    · rw [word_in (o := 32) (by decide) (n := 40) (hcB c hc')]; exact g3
  · rw [lc] at hc; rw [pc]; exact gK c hc
  · rw [lr, hnr] at hb; exact absurd hb (Nat.not_lt_zero _)
  · rw [lr, hnr] at hb; exact absurd hb (Nat.not_lt_zero _)
  · rw [lr, hnr] at hb; exact absurd hb (Nat.not_lt_zero _)

end

end

end X86.Pilot.StackOpenBasis
