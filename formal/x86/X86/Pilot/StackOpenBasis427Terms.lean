module

public import X86.Pilot.StackOpenBasis415Defs
public import X86.Pilot.StackOpenBasis400Terms

/-!
# `stack_open::open`'s basis: the new pattern `⟨pi, [c]⟩` written, in memory

`pat_new`: with room in the patterns' block, pattern `L`'s 1048 bytes written (the header `{1, P, 1}` and `pi`), the
count `L + 1`, and stack writes: the terms with the pattern appended, owned (its claims' block the fresh `P`), the
patterns' blocks still fresh.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenPs

@[expose] public section

theorem getD_app_lt {α : Type} {l r : List α} {p : Nat} (h : p < l.length) (d : α) :
    (l ++ r).getD p d = l.getD p d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_len {α : Type} {l : List α} {x d : α} : (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

section
variable [AllocModel]

/-- **The new pattern written.** -/
theorem pat_new {m : MachineData} {d0 d d' : DataMem} {a P : BitVec 64} {t : Terms} {c : Nat} {pi : List V}
    {S : BitVec 64 → Prop} {L : Nat} (ht : TermsAt d a t) (ho : TermsOwn m d a) (hpf : PatsFresh d0 d a)
    (hold : ClOld d0 d a) (hr0 : t.rings = []) (hL : lenAt d (at' a 24) = L)
    (hroom : lenAt d (at' a 24) < capAt d (at' a 24))
    (np : NewP m d0 d a P) (hc : c < 2 ^ 64) (hcw : word d P = BitVec.ofNat 64 c)
    (hS : ∀ q, S q → ((mE m).dmem.get? q).isSome)
    (hY : SameOutside d d' fun q => InRange (patV d a L) 1048 q ∨ S q)
    (hC : ∀ q, InRange a 40 q → d'.get? q = d.get? q) (hR : ∀ q, InRange (at' a 48) 32 q → d'.get? q = d.get? q)
    (hlen : lenAt d' (at' a 24) = L + 1) (hk : Kept d d') (hl : ∀ q, live d' q = live d q)
    (h0 : word d' (patV d a L) = 1#64)
    (h8 : word d' (at' (patV d a L) 8) = P)
    (h16 : word d' (at' (patV d a L) 16) = 1#64)
    (hpi : esAt d' (at' (patV d a L) 24) 64 = pi) :
    TermsAt d' a { t with patterns := t.patterns ++ [⟨pi, [c]⟩] } ∧ TermsOwn m d' a ∧ PatsFresh d0 d' a := by
  subst hL
  have hnP : lenAt d (at' a 24) = t.patterns.length := ht.np
  have hcP : capAt d (at' a 24) ≠ 0 := by omega
  obtain ⟨-, -, -, pN, -, -⟩ := ho.pats.vec.own hcP
  unfold NoWrap at pN
  have hpb : ∀ p ≤ lenAt d (at' a 24), 1048 * p + 1048 ≤ capAt d (at' a 24) * 1048 := fun p hp => by
    have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ capAt d (at' a 24) by omega); omega
  have inP : ∀ p ≤ lenAt d (at' a 24), ∀ q, InRange (patV d a p) 1048 q →
      InBlk d (at' a 24) 1048 q ∧ (ptrAt d (at' a 24)).toNat + 1048 * p ≤ q.toNat ∧
        q.toNat < (ptrAt d (at' a 24)).toNat + 1048 * p + 1048 := fun p hp q hq => by
    unfold patV at hq
    exact ⟨inR_shift (o := 1048 * p) hq (hpb p hp),
      (inR_at (N := capAt d (at' a 24) * 1048) pN (by decide) (hpb p hp)).mp hq⟩
  -- the bytes the step keeps
  have kO : ∀ q, (mE m).dmem.get? q = none → ¬InRange (patV d a (lenAt d (at' a 24))) 1048 q →
      d'.get? q = d.get? q := fun q h1 h2 => hY q fun hy => by
    rcases hy with hy | hy
    · exact h2 hy
    · have := hS q hy; rw [h1] at this; exact absurd this (by decide)
  have kOut : ∀ q, (mE m).dmem.get? q = none → ¬InBlk d (at' a 24) 1048 q → d'.get? q = d.get? q :=
    fun q h1 h2 => kO q h1 fun h => h2 (inP _ (Nat.le_refl _) q h).1
  have kPr : ∀ p < lenAt d (at' a 24), ∀ q, InRange (patV d a p) 1048 q → d'.get? q = d.get? q :=
    fun p hp q hq => by
      obtain ⟨hb, h1, h2⟩ := inP p (by omega) q hq
      refine kO q (ho.pats.blk hb).2.1 fun h => ?_
      obtain ⟨-, h3, h4⟩ := inP _ (Nat.le_refl _) q h
      have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ lenAt d (at' a 24) by omega)
      omega
  have kC : ∀ p < lenAt d (at' a 24), ∀ q, InBlk d (patV d a p) 8 q → d'.get? q = d.get? q := fun p hp q hq =>
    kOut q ((ho.patCl p hp).blk hq).2.1 (hpf.clP p hp q hq)
  have kPP : ∀ q, InRange P 8 q → d'.get? q = d.get? q := fun q hq => kOut q (np.eN q hq) (np.pP q hq)
  have dOld : ∀ q, (d0.get? q).isSome → ¬InBlk d (at' a 24) 1048 q := fun q hs h => by
    rw [hpf.pats q h] at hs; exact absurd hs (by decide)
  -- the headers
  have h24 : ∀ q, InRange (at' a 24) 16 q → d'.get? q = d.get? q := fun q hq =>
    hC q (inR_shift (o := 24) hq (by decide))
  have hwP : word d' (at' a 24) = word d (at' a 24) := by
    have := word_in (a := at' a 24) (o := 0) (by decide) h24
    rwa [show at' (at' a 24) 0 = at' a 24 from BitVec.add_zero _] at this
  have hpP : ptrAt d' (at' a 24) = ptrAt d (at' a 24) := word_in (a := at' a 24) (o := 8) (by decide) h24
  have hpv : ∀ p, patV d' a p = patV d a p := fun p => by unfold patV; rw [hpP]
  have hbl : InBlk d' (at' a 24) 1048 = InBlk d (at' a 24) 1048 := by unfold InBlk capAt; rw [hpP, hwP]
  have z0 : ∀ x : BitVec 64, at' x 0 = x := fun x => BitVec.add_zero _
  have hblp : ∀ p < lenAt d (at' a 24), InBlk d' (patV d' a p) 8 = InBlk d (patV d a p) 8 := fun p hp => by
    have hw := word_in (a := patV d a p) (o := 0) (by decide) (kPr p hp)
    rw [z0] at hw
    have hp8 : ptrAt d' (patV d a p) = ptrAt d (patV d a p) := word_in (a := patV d a p) (o := 8) (by decide) (kPr p hp)
    unfold InBlk capAt; rw [hpv, hw, hp8]
  have hcL : capAt d' (patV d a (lenAt d (at' a 24))) = 1 := by unfold capAt; rw [h0]; rfl
  have hpL : ptrAt d' (patV d a (lenAt d (at' a 24))) = P := h8
  have hlL : lenAt d' (patV d a (lenAt d (at' a 24))) = 1 := by
    show (word d' (at' (patV d a (lenAt d (at' a 24))) 16)).toNat = 1
    rw [h16]; rfl
  have hblL : InBlk d' (patV d' a (lenAt d (at' a 24))) 8 = InRange P 8 := by
    unfold InBlk; rw [hpv, hcL, hpL]
  -- the terms
  have np' : lenAt d' (at' a 24) = (t.patterns ++ [(⟨pi, [c]⟩ : Pattern)]).length := by
    rw [hlen, hnP, List.length_append]; rfl
  have pat : ∀ p < (t.patterns ++ [(⟨pi, [c]⟩ : Pattern)]).length,
      (vecW d' (patV d' a p)).map BitVec.toNat =
          ((t.patterns ++ [(⟨pi, [c]⟩ : Pattern)]).getD p ⟨[], []⟩).claims ∧
        esAt d' (at' (patV d' a p) 24) 64 =
          ((t.patterns ++ [(⟨pi, [c]⟩ : Pattern)]).getD p ⟨[], []⟩).pi := fun p hp => by
    rw [hpv]
    rw [List.length_append] at hp
    by_cases hpl : p < t.patterns.length
    · rw [getD_app_lt hpl]
      have hp' : p < lenAt d (at' a 24) := by omega
      obtain ⟨q1, q2⟩ := ht.pat p hpl
      have oP : OwnV m d (patV d a p) 8 := ho.patCl p hp'
      exact pat_keep ⟨q1, q2⟩ (kPr p hp') fun q hq => kC p hp' q (inR_mono hq (by have := oP.vec.le; omega))
    · obtain rfl : p = lenAt d (at' a 24) := by simp at hp; omega
      rw [hnP, getD_app_len, ← hnP]
      refine ⟨?_, hpi⟩
      change (wsAt d' (ptrAt d' (patV d a _)) (lenAt d' (patV d a _))).map BitVec.toNat = _
      rw [hpL, hlL]
      simp only [wsAt, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero]
      rw [show P + BitVec.ofNat 64 0 = P from BitVec.add_zero _, word_congr fun i hi => kPP _ (inR hi), hcw,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have patCl : ∀ p < lenAt d' (at' a 24), OwnV m d' (patV d' a p) 8 := fun p hp => by
    rw [hlen] at hp
    by_cases hpl : p < lenAt d (at' a 24)
    · rw [hpv]
      exact (ho.patCl p hpl).keepH (fun q hq => kPr p hpl q (inR_mono hq (by decide))) (fun _ => hl _)
        fun _ q hq => hk q ((ho.patCl p hpl).blk hq).1
    · obtain rfl : p = lenAt d (at' a 24) := by omega
      rw [hpv]
      refine ⟨⟨by rw [hcL, hlL]; exact Nat.le_refl 1, by rw [hcL]; decide, fun _ => ?_⟩, fun _ q hq => ?_⟩
      · rw [hcL, hpL]
        refine ⟨np.nz, by rw [hl]; exact np.lv, np.mp.of_kept hk, np.nw, np.ag, ?_⟩
        exact apart_nb (by decide) (by decide) fun q h1 h2 =>
          np.pP q h1 (inP _ (Nat.le_refl _) q (inR_mono h2 (by decide))).1
      · rw [hcL, hpL] at hq; exact np.eN q hq
  have pats : OwnV m d' (at' a 24) 1048 := ho.pats.keepL hwP hpP (by omega) (fun _ => hl _)
    fun _ q hq => hk q (ho.pats.blk hq).1
  obtain ⟨hT, hO⟩ := terms_mk (t' := { t with patterns := t.patterns ++ [(⟨pi, [c]⟩ : Pattern)] }) ht ho hold
    hr0 rfl rfl hr0
    (fun q hq => hC q (inR_mono hq (by decide))) hR
    (fun q hq => kOut q (ho.claims.blk hq).2.1 (dOld q (hold.cl q hq)))
    (fun c' hc' q hq => kOut q ((ho.gamma c' hc').blk hq).2.1 (dOld q (hold.gam c' hc' q hq)))
    (fun q _ => hl q) (fun q _ h => hk q h) np' pats pat patCl
  refine ⟨hT, hO, ⟨fun q hq => hpf.pats q (by rw [← hbl]; exact hq), fun p hp q hq => ?_,
    fun p hp q hq hq' => ?_, fun p hp p' hp' hne q hq hq' => ?_⟩⟩
  · rw [hlen] at hp
    by_cases hpl : p < lenAt d (at' a 24)
    · rw [hblp p hpl] at hq; exact hpf.cl p hpl q hq
    · obtain rfl : p = lenAt d (at' a 24) := by omega
      rw [hblL] at hq; exact np.sN q hq
  · rw [hlen] at hp
    rw [hbl] at hq'
    by_cases hpl : p < lenAt d (at' a 24)
    · rw [hblp p hpl] at hq; exact hpf.clP p hpl q hq hq'
    · obtain rfl : p = lenAt d (at' a 24) := by omega
      rw [hblL] at hq; exact np.pP q hq hq'
  · rw [hlen] at hp hp'
    by_cases hpl : p < lenAt d (at' a 24)
    · rw [hblp p hpl] at hq
      by_cases hpl' : p' < lenAt d (at' a 24)
      · rw [hblp p' hpl'] at hq'; exact hpf.clQ p hpl p' hpl' hne q hq hq'
      · obtain rfl : p' = lenAt d (at' a 24) := by omega
        rw [hblL] at hq'; exact np.pC p hpl q hq' hq
    · obtain rfl : p = lenAt d (at' a 24) := by omega
      have hpl' : p' < lenAt d (at' a 24) := by omega
      rw [hblL] at hq; rw [hblp p' hpl'] at hq'
      exact np.pC p' hpl' q hq hq'

end

end

end X86.Pilot.StackOpenBasis
