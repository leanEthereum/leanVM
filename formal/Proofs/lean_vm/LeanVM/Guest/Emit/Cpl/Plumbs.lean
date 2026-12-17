/-
  LeanVM.Guest.Emit.Cpl.Plumbs

  The plumbing the emitter materializes runs on the honest frame.
-/

module

import LeanVM.Guest.Emit.Cpl.Atom
public import LeanVM.Guest.B2C.Defs
public import LeanVM.Guest.Emit.Cpl.Seg
import LeanVM.Guest.CheckSound
import LeanVM.Parameters.Field
import LeanVM.Guest.TrieFacts
import LeanVM.Core.Value.Tower

/-!
# Plumbing

`StatOk K L fp`: the fixed cells of the completeness data hold their words in the frame at `fp`
(`FrameHolds.stat`). Then a `SET` into a fixed cell that `plumbOk1` checks (`statImm`) holds
(`statImm_sound`), a self frame pointer's cells hold `fp·g^e` (`statFpg_sound`), and every piece
of plumbing `plumbsOk` accepts is a segment of the run (`seg_plumbs`): a pooled constant or power
of `g` its `SET`, a self frame pointer its two `DEREF`s (the header's cell `0` holding a word), a
frame address its product of a written base or address by a cell holding the power of `g` between
them (`emitFa`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

section

variable {κ : ℕ} {X : Ctx} {L : MemoryImage κ} {fp : ℕ} {E : List EInstr} {code : List OffsetInstruction}

/-- The fixed cells hold their words. -/
def StatOk (q : Q) (L : MemoryImage κ) (fp : ℕ) : Prop :=
  ∀ c pc, getF q.stat c = some pc → 2 ≤ c → c < q.fs → L.read (addressOfIndex (fp + c)) = some (pc.word fp)

theorem getF_foldl {α : Type} : ∀ (l : List (ℕ × α)) (t : Trie α) (c : ℕ) (a : α),
    getF (l.foldl (fun t p ↦ setF p.2 indexDepth t p.1) t) c = some a → (c, a) ∈ l ∨ getF t c = some a
  | [], _, _, _, h => Or.inr h
  | p :: l, t, c, a, h => by
      rcases getF_foldl l _ c a h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases Check.getF_setF h with ⟨rfl, rfl⟩ | h
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h

/-- `StatOk` from the plumbing data's fixed cells (`FrameHolds.stat`). -/
theorem statOk_of {P : B2C.Plumb} {q : Q} (hq : q.stat = P.stat.foldl (fun t p ↦ setF p.2 indexDepth t p.1) .nil)
    (h : ∀ p ∈ P.stat, 2 ≤ p.1 → p.1 < q.fs → L.read (addressOfIndex (fp + p.1)) = some (p.2.word fp)) :
    StatOk q L fp := by
  intro c pc hc h2 hf
  rw [hq] at hc
  rcases getF_foldl _ _ c pc hc with hm | hn
  · exact h _ hm h2 hf
  · simp [getF_eq, Trie.get] at hn

theorem statImm_sound {q : Q} (hP : X.pows.Ok) (hS : StatOk q L fp) {c : ℕ} {k : Imm} (h : statImm X q c k = true) :
    L.read (addressOfIndex (fp + c)) = some (immVal X k) := by
  simp only [statImm, CplK.inF, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h2, hf⟩, hk⟩ := h
  split at hk
  · rename_i k0 k1 he
    rw [hS c _ he h2 hf]
    simp only [PC.word]; rw [immOk_sound hP hk]
  · exact absurd hk Bool.false_ne_true

theorem statFpg_sound {q : Q} (hS : StatOk q L fp) {c e : ℕ} (h : statFpg q c e = true) :
    L.read (addressOfIndex (fp + c)) = some (ofK (addressOfIndex (fp + e))) := by
  simp only [statFpg, CplK.inF, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h2, hf⟩, hk⟩ := h
  split at hk
  · rename_i e' he
    rw [hS c _ he h2 hf]
    simp only [PC.word]; rw [Nat.eq_of_beq_eq_true hk]
  · exact absurd hk Bool.false_ne_true

theorem Grows.of_src {a a' b : St} (h : Grows a b) (hp : a'.pc = a.pc) (ho : a'.out = a.out) : Grows a' b := by
  obtain ⟨l, h1, h2⟩ := h
  exact ⟨l, by rw [ho]; exact h1, by rw [hp]; exact h2⟩

theorem gp_mul (a b : ℕ) : ofK (addressOfIndex a) * ofK (addressOfIndex b) = ofK (addressOfIndex (a + b)) := by
  rw [← ofK_mul, gmul]

/-- **A piece of plumbing runs.** -/
theorem seg_plumb1 (hc : CodeOk X E code) {fin : St} (hfin : Sfx E fin) (hnf : NoFail fin)
    {q : Q} (hS : StatOk q L fp) (hhd : ∃ v, L.read (addressOfIndex (fp + 0)) = some v)
    {p : Plumb} (hpk : plumbOk1 X q p = true) {st : St} (hg : Grows (plumb1 X p st) fin) :
    Seg X L fp st (plumb1 X p st) 0 := by
  cases p with
  | const c k0 k1 k2 =>
      simp only [plumb1, setConst, fileUnless, Bool.cond_false] at hg ⊢
      have hv := statImm_sound hc.pows hS hpk
      exact seg_setAvail (seg_put hc (sfx_of (keeps_setAvail _ _ _).grows hg hfin) noJump_set fun _ ↦ by show L.read _ = _; rw [rd_add]; exact hv)
        fun _ o k h ↦ by cases h; exact hv
  | gp c e =>
      simp only [plumb1] at hg ⊢
      have hv := statImm_sound hc.pows hS hpk
      exact seg_setAvail (seg_put hc (sfx_of (keeps_setAvail _ _ _).grows hg hfin) noJump_set fun _ ↦ by show L.read _ = _; rw [rd_add]; exact hv)
        fun _ o k h ↦ by cases h; exact hv
  | selfFp q o =>
      simp only [plumb1] at hg ⊢
      simp only [plumbOk1, Bool.and_eq_true] at hpk
      have hq := statFpg_sound hS hpk.1
      have ho := statFpg_sound hS hpk.2
      rw [Nat.add_zero] at ho
      obtain ⟨v0, hv0⟩ := hhd
      have hg' := Grows.congr hg rfl rfl
      have h1 : Seg X L fp st (freshW q st) 0 := Seg.keeps (keeps_freshW q st) fun h ↦ by rw [freshW_sc]; exact h
      have h2 : Seg X L fp (freshW q st) (put (.deref q 0 0 .fp) (freshW q st)) 0 :=
        seg_put hc (sfx_of (grows_put _ _) hg' hfin) noJump_deref fun _ ↦
          ⟨_, _, by rw [rd_add]; exact hq, Value.ofK_isInK _, by rw [rd_add]; exact hv0,
            by rw [limb_ofK0, gmul, Nat.add_zero]; exact ho⟩
      have h3 : Seg X L fp (put (.deref q 0 0 .fp) (freshW q st))
          (put (.deref q 0 o .cell) (put (.deref q 0 0 .fp) (freshW q st))) 0 :=
        seg_put hc (Sfx.of_grows hg' hfin) noJump_deref fun _ ↦
          ⟨_, _, by rw [rd_add]; exact hq, Value.ofK_isInK _, by rw [rd_add]; exact ho,
            by rw [limb_ofK0, gmul, Nat.add_zero]; exact ho⟩
      have h123 := seg_trans0 ((keeps_freshW q st).grows.trans (grows_put _ _)) (grows_put _ _)
        (seg_trans0 (keeps_freshW q st).grows (grows_put _ _) h1 h2) h3
      intro hs
      obtain ⟨r, s⟩ := h123 hs
      exact ⟨r, ⟨fun _ ↦ ho, s.av, s.addr⟩⟩
  | fa src k p =>
      simp only [plumb1] at hg ⊢
      unfold emitFa at hg ⊢
      rcases hp : getF st.sc.fa p with _ | ⟨base, e, w⟩ <;> simp only [hp] at hg ⊢
      · exact (push_fail_false hg hnf).elim
      · have hg2 : Grows (setAvail p (.mul src k p) (put (.mul src k p) (need _ 19 st))) fin :=
          Grows.of_src hg rfl rfl
        have hn := need_true (((grows_put _ _).trans (keeps_setAvail _ _ _).grows).trans hg2) hnf
        have hq := need_eq (((grows_put _ _).trans (keeps_setAvail _ _ _).grows).trans hg2) hnf
        rw [hq] at hg2 ⊢
        intro hsc
        obtain ⟨hpv, hbh, hbase⟩ := hsc.addr p base e w hp
        have hmul : EHolds X L st.pc (addressOfIndex fp) (.mul src k p) := by
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hn
          rcases hn with ⟨hs, hk⟩ | h2
          · rw [Nat.eq_of_beq_eq_true hs]
            refine ⟨_, _, by rw [rd_add]; exact hbase, by rw [rd_add]; exact holdsGp_sound hc.pows hsc hk, ?_⟩
            rw [rd_add, hpv, gp_mul]
          · split at h2
            · rename_i b' e' w' hsrc
              simp only [Bool.and_eq_true, Nat.blt_eq] at h2
              obtain ⟨⟨⟨-, hb'⟩, hlt⟩, hk⟩ := h2
              obtain ⟨hsv, -, -⟩ := hsc.addr src b' e' w' hsrc
              refine ⟨_, _, by rw [rd_add]; exact hsv, by rw [rd_add]; exact holdsGp_sound hc.pows hsc hk, ?_⟩
              rw [rd_add, hpv, gp_mul, show fp + e' + Nat.sub e e' = fp + e by
                rw [show Nat.sub e e' = e - e' from rfl]; omega]
            · exact absurd h2 Bool.false_ne_true
        obtain ⟨r, s⟩ := seg_setAvail (c := p) (i := .mul src k p) (seg_put (L := L) (fp := fp) hc
          (Sfx.of_grows (keeps_setAvail _ _ _).grows (Sfx.of_grows hg2 hfin)) noJump_mul fun _ ↦ hmul)
          (fun _ o k h ↦ by cases h) hsc
        refine ⟨r, s.self, s.av, fun c b e' w' hc' ↦ ?_⟩
        rcases Check.getF_setF (show getF (setF (base, e, true) indexDepth
            (setAvail p (.mul src k p) (put (.mul src k p) st)).sc.fa p) c = some (b, e', w') from hc') with
          ⟨rfl, he⟩ | hc'
        · cases he; exact ⟨hpv, hbh, hbase⟩
        · exact s.addr c b e' w' hc'

/-- **Plumbing runs.** -/
theorem seg_plumbs (hc : CodeOk X E code) {fin : St} (hfin : Sfx E fin) (hnf : NoFail fin)
    {q : Q} (hS : StatOk q L fp) (hhd : ∃ v, L.read (addressOfIndex (fp + 0)) = some v) :
    ∀ {ps : List Plumb}, plumbsOk X q ps = true → ∀ {st : St}, Grows (plumbs X ps st) fin →
      Seg X L fp st (plumbs X ps st) 0
  | [], _, st, _ => Seg.refl st
  | p :: ps, hpk, st, hg => by
      simp only [plumbsOk, Bool.and_eq_true] at hpk
      have hg1 : Grows (plumb1 X p st) fin := (adv_plumbs X ps _).gr.trans hg
      exact seg_trans0 (adv_plumb1 X p st).gr (adv_plumbs X ps _).gr
        (seg_plumb1 hc hfin hnf hS hhd hpk.1 hg1) (seg_plumbs hc hfin hnf hS hhd hpk.2 hg)

/-- A statement's plumbing and the test of its frame addresses. -/
theorem seg_plumbsS (hc : CodeOk X E code) {fin : St} (hfin : Sfx E fin) (hnf : NoFail fin)
    {q : Q} (hS : StatOk q L fp) (hhd : ∃ v, L.read (addressOfIndex (fp + 0)) = some v)
    {ps : List Plumb} (hpk : plumbsOk X q ps = true) {st : St} (hg : Grows (plumbsS X ps st) fin) :
    Seg X L fp st (plumbsS X ps st) 0 :=
  seg_trans0 (adv_plumbs X ps st).gr (grows_need _ _ _)
    (seg_plumbs hc hfin hnf hS hhd hpk ((grows_need _ _ _).trans hg)) (seg_need hg hnf)

end

end
end LeanVM.Guest.Emit
