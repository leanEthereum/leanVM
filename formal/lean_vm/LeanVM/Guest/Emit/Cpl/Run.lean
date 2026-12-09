/-
  LeanVM.Guest.Emit.Cpl.Run

  The induction on the body along the kernel's walk: every block, statement and `match`'s arms give
  `Concl` on their paths.
-/

module

public import LeanVM.Guest.Emit.Cpl.Match
import LeanVM.Guest.Emit.Cpl.Leaf

/-!
# The walk's induction

`concl_seq`: a statement's `Concl` and the rest of its block's give the block's; `concl_ret`: a
return ends the block's path. `run_blk`, `run_stm`, `run_arms`: by the body's structure, every block's
walk gives `BOk`, every `match`'s arms `AOk`.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

section

variable {j : ℕ} {X : Ctx} {cl : V → ℕ} {q : Q} {fin : St} {σ : Val} {es : List Ev} {vs : List V}

/-- A statement falling through, then the rest of its block. -/
theorem concl_seq {p0 p1 p2 : St × CplK.CS} {pre e1 : List Ev} {o2 : Out} {w1 w2 : Opcode → ℕ}
    (h1 : ConclW j X σ es vs w1 p0 p1 pre (.fall e1)) (h2 : ConclW j X σ es vs w2 p1 p2 (pre ++ e1) o2)
    (a1 : Adv p0.1 p1.1) (a2 : Adv p1.1 p2.1) (ho : o2 ≠ .stuck)
    (hm : ∀ op, Eff p1.2 p1.1 op ≤ Eff p2.2 p2.1 op) (htl : p1.1.tail = true → o2 = .ret [] []) :
    ConclW j X σ es vs (w1 + w2) p0 p2 pre (o2.pre e1) := by
  obtain ⟨-, g1, r1⟩ := h1
  obtain ⟨n2, g2, r2⟩ := h2
  refine ⟨fun e he ↦ ?_, ?_, fun L fp kfps hdr ck M hsc r0 h0 ↦ ?_⟩
  · obtain ⟨e', rfl, rfl⟩ := pre_fall he
    rw [← List.append_assoc]; exact n2 e' rfl
  · rw [pre_evs ho]
    exact g1.append g2 a1.may a2.may
  · obtain ⟨r, c1, hr1, hb1, hd1⟩ := r1 L fp kfps hdr ck M hsc r0 h0
    rcases hd1 with ⟨hd, hk⟩ | ⟨-, hat1, hsc1⟩
    · obtain rfl := htl (hk.resolve_left (by rintro ⟨_, _, h⟩; cases h))
      refine ⟨r, c1, hr1.congrD (by simp [Out.pre, Out.evs]), fun op ↦ ?_, Or.inl ⟨hd, Or.inl ⟨_, _, rfl⟩⟩⟩
      have := hb1 op; have := hm op
      simp only [Out.evs, Out.pre, List.append_nil, Pi.add_apply] at *
      omega
    · obtain ⟨r', c2, hr2, hb2, hd2⟩ := r2 L fp kfps hdr ck M hsc1 r hat1
      refine ⟨r', c1 + c2, (hr1.trans hr2).congrD (by
        rw [pre_evs ho, evDems_append, calls_append, List.length_append]; rfl), fun op ↦ ?_, ?_⟩
      · have := hb1 op; have := hb2 op
        rw [pre_evs ho, ← List.append_assoc]
        simp only [Pi.add_apply, Out.evs] at *
        omega
      · rcases hd2 with ⟨hd, hk⟩ | ⟨⟨e, he⟩, hat2, hsc2⟩
        · exact Or.inl ⟨hd, hk.imp (fun ⟨e, v, h⟩ ↦ ⟨e1 ++ e, v, by rw [h]; rfl⟩) id⟩
        · exact Or.inr ⟨⟨e1 ++ e, by rw [he]; rfl⟩, hat2, hsc2⟩

/-- More weight, the same step. -/
theorem ConclW.mono {p p' : St × CplK.CS} {pre : List Ev} {o : Out} {w w' : Opcode → ℕ}
    (h : ConclW j X σ es vs w p p' pre o) (hw : ∀ op, w op ≤ w' op) : ConclW j X σ es vs w' p p' pre o := by
  obtain ⟨n, g, r⟩ := h
  refine ⟨n, g, fun L fp kfps hdr ck M hsc r0 h0 ↦ ?_⟩
  obtain ⟨r, c, h1, h2, h3⟩ := r L fp kfps hdr ck M hsc r0 h0
  exact ⟨r, c, h1, fun op ↦ by have := h2 op; have := hw op; omega, h3⟩

/-- A statement returning, the rest of its block past the path. -/
theorem concl_ret {p0 p1 p2 : St × CplK.CS} {pre e1 : List Ev} {v1 : List V} {w : Opcode → ℕ}
    (h1 : ConclW j X σ es vs w p0 p1 pre (.ret e1 v1)) (a2 : Adv p1.1 p2.1) (hm : ∀ op, Eff p1.2 p1.1 op ≤ Eff p2.2 p2.1 op) :
    ConclW j X σ es vs w p0 p2 pre (.ret e1 v1) := by
  obtain ⟨-, g1, r1⟩ := h1
  refine ⟨fun e he ↦ (by cases he), g1.mono (MayLe.refl _) a2.may, fun L fp kfps hdr ck M hsc r0 h0 ↦ ?_⟩
  obtain ⟨r, c1, hr1, hb1, hd1⟩ := r1 L fp kfps hdr ck M hsc r0 h0
  rcases hd1 with ⟨hd, -⟩ | ⟨⟨e, he⟩, -⟩
  · exact ⟨r, c1, hr1, fun op ↦ by have := hb1 op; have := hm op; omega, Or.inl ⟨hd, Or.inl ⟨e1, v1, rfl⟩⟩⟩
  · cases he

/-- A statement's `chainOk`, passed: the same offset, scope, cells and chain. -/
theorem chainOk_eq {s : Stmt} {st : St} (hg : Grows (chainOk s st) fin) (hnf : NoFail fin) :
    (chainOk s st).pc = st.pc ∧ (chainOk s st).out = st.out ∧ (chainOk s st).sc = st.sc ∧ (chainOk s st).may = st.may ∧
      (chainOk s st).tbl = st.tbl ∧ (chainOk s st).chain = st.chain := by
  have : ∃ b w st', chainOk s st = need b w st' ∧ st'.pc = st.pc ∧ st'.out = st.out ∧ st'.sc = st.sc ∧
      st'.may = st.may ∧ st'.tbl = st.tbl ∧ st'.chain = st.chain := by
    unfold chainOk; split <;> exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, w, st', he, h1, h2, h3, h4, h5, h6⟩ := this
  rw [he] at hg ⊢
  rw [need_eq hg hnf]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Past `chainOk`, the same `ConclW`. -/
theorem concl_chain {s : Stmt} {st : St} {c : CplK.CS} {p' : St × CplK.CS} {pre : List Ev} {o : Out} {w : Opcode → ℕ}
    (hg : Grows (chainOk s st) fin) (hnf : NoFail fin) (h : ConclW j X σ es vs w (chainOk s st, c) p' pre o) :
    ConclW j X σ es vs w (st, c) p' pre o := by
  obtain ⟨e1, e2, e3, e4, -, e6⟩ := chainOk_eq hg hnf
  obtain ⟨n, g, r⟩ := h
  refine ⟨n, ?_, fun L fp kfps hdr ck M hsc r0 h0 ↦ ?_⟩
  · exact g.mono (fun x hx ↦ by rw [e4]; exact hx) (MayLe.refl _)
  · obtain ⟨rr, c1, h1, h2, h3⟩ := r L fp kfps hdr ck M (by rw [e3]; exact hsc) r0 ((at_congr e1 e6).mpr h0)
    refine ⟨rr, c1, h1, fun op ↦ ?_, h3⟩
    have := h2 op
    have hE : Eff c (chainOk s st) op = Eff c st op := by
      unfold Eff spanC spanAdd; rw [e1, e2]
    dsimp only at this ⊢
    omega

/-- Past `chainOk`, a statement but a `match` starts with no chain pending. -/
theorem chainOk_chain {s : Stmt} {st : St} (hg : Grows (chainOk s st) fin) (hnf : NoFail fin)
    (hs : ∀ x arms, s ≠ .match_ x arms) : (chainOk s st).chain = [] := by
  rw [(chainOk_eq hg hnf).2.2.2.2.2]
  have : ∃ b w st', chainOk s st = need b w st' ∧ (b = true → st.chain = []) := by
    unfold chainOk
    split
    · exact absurd rfl (hs _ _)
    · exact ⟨_, _, _, rfl, fun h ↦ List.isEmpty_iff.mp h⟩
    · exact ⟨_, _, _, rfl, fun h ↦ List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp h).1⟩
  obtain ⟨b, w, st', he, hb⟩ := this
  rw [he] at hg
  exact hb (need_true hg hnf)


set_option quotPrecheck false in
local notation "H" => hooks X cl (coreOf j).params.length q

/-- **A statement's walk `r` gives `ConclW` on its paths**, the separately counted arms `acs` it passes
weighing `cost1`, from a state with no chain pending unless it is a `match`. -/
def SOk (j : ℕ) (X : Ctx) (acs : List (ℕ × List (List ℕ))) (fin : St) (σ : Val) (es : List Ev) (vs : List V)
    (r : St × CplK.CS → St × CplK.CS) (s : Stmt) : Prop :=
  ∀ (st : St) (c : CplK.CS) (pre post : List Ev) (o : Out), walk1 σ s = o → o ≠ .stuck →
    es = pre ++ o.evs ++ post → (∀ e v, o = .ret e v → v = vs ∧ post = []) → Grows c.base st →
    NmOk (coreOf j).params pre c.nm → ((r (st, c)).1.tail = true → calls post = []) →
    ((∀ x arms, s ≠ .match_ x arms) → st.chain = []) →
    Weak (r (st, c)).1 fin → (r (st, c)).2.ok = true → ConclW j X σ es vs (cost1 acs σ s) (st, c) (r (st, c)) pre o

/-- Past a tail call, the block goes on with `ret []`. -/
theorem tail_next (fs : ℕ) {p1 : St × CplK.CS} {ss : List Stmt} (ht : p1.1.tail = true)
    (hW : Weak (walkLH H X cl fs (coreOf j).params.length ss p1).1 fin) (hnf : NoFail fin) :
    ∃ rest, ss = .ret [] :: rest := by
  rw [walkLH_fst] at hW
  rcases ss with _ | ⟨s', ss⟩
  · have hg : Grows (lNil p1.1) fin := hW.gr
    unfold lNil at hg
    simp only [ht, Bool.not_true, Bool.and_false] at hg
    exact (push_fail_false ((adv_need _ _ _).gr.trans hg) hnf).elim
  · have hg : Grows (chainOk s' (forceS p1.1)) fin :=
      ((adv_walkS X cl fs _ s' _).trans (adv_walkL X cl fs _ ss _)).gr.trans hW.gr
    rw [forceS_eq] at hg
    unfold chainOk at hg
    rcases s' with _ | _ | _ | _ | _ | _ | ⟨_ | ⟨v, vs'⟩⟩ <;>
      simp only [ht, Bool.not_true, Bool.and_false] at hg <;>
      first | exact ⟨ss, rfl⟩ | exact (push_fail_false hg hnf).elim

/-- The arms' walk keeps the running companion with no chain pending. -/
theorem walkAH_pend (fs np : ℕ) : ∀ (as : List (List Stmt)) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St)
    (c0 : CplK.CS) (j0 : ℕ) (st : St) (c : CplK.CS), c.pend = 0 →
      (walkAH (hooks X cl np q) X cl fs np as first jn one fpc nx sc0 ent c0 j0 (st, c)).2.pend = 0
  | [], _, _, _, _, _, _, _, _, _, _, _, h => h
  | a :: as, first, jn, one, fpc, nx, sc0, ent, c0, j0, st, c, h => by
    have hO : ∀ sA sJ a', ((hooks X cl np q).armOut sA sJ c0 c a').pend = 0 := fun sA sJ a' ↦ by
      simp only [hooks]; rcases c.ac with _ | ⟨b, bs⟩ <;> simp [h]
    show (aConsH (hooks X cl np q) X cl fs np first jn one fpc nx sc0 ent c0 j0 a as (walkLH _ X cl fs np a)
      (walkAH _ X cl fs np as first jn one fpc nx sc0 ent c0) (st, c)).2.pend = 0
    unfold aConsH
    dsimp only
    cases as.isEmpty
    · exact walkAH_pend fs np as first jn one fpc nx sc0 ent c0 _ _ _ (hO _ _ _)
    · exact hO _ _ _

/-- Past a chained `match`'s arms, a chain is pending: each arm left a target cell (`pendOk`). -/
theorem walkAH_pendPos (fs np : ℕ) : ∀ (as : List (List Stmt)) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope)
    (ent : St) (c0 : CplK.CS) (j0 : ℕ) (st : St) (c : CplK.CS), c.pend ≠ 0 →
      (walkAH (hooks X cl np q) X cl fs np as first jn one fpc nx sc0 ent c0 j0 (st, c)).2.ok = true →
      (walkAH (hooks X cl np q) X cl fs np as first jn one fpc nx sc0 ent c0 j0 (st, c)).2.pend ≠ 0
  | [], _, _, _, _, _, _, _, _, _, _, _, h, _ => h
  | a :: as, first, jn, one, fpc, nx, sc0, ent, c0, j0, st, c, h, hok => by
    have hO : ∀ sA sJ a', ((hooks X cl np q).armOut sA sJ c0 c a').ok = true →
        ((hooks X cl np q).armOut sA sJ c0 c a').pend ≠ 0 := fun sA sJ a' ho ↦ by
      have := pend_two (armOut_pendOk (X := X) (cl := cl) (q := q) ho) h
      rw [armOut_pend]; omega
    have hR : ∀ sA sJ a', (walkAH (hooks X cl np q) X cl fs np as first jn one fpc nx sc0 ent c0 (j0 + 1)
        (sJ, (hooks X cl np q).armOut sA sJ c0 c a')).2.ok = true →
        (walkAH (hooks X cl np q) X cl fs np as first jn one fpc nx sc0 ent c0 (j0 + 1)
          (sJ, (hooks X cl np q).armOut sA sJ c0 c a')).2.pend ≠ 0 := fun sA sJ a' ho ↦ by
      have hb' := (armOut_spec X cl np q sA sJ c0 c a').1
      refine walkAH_pendPos fs np as first jn one fpc nx sc0 ent c0 (j0 + 1) _ _ (hO _ _ _ ?_) ho
      exact (mono_walkAH X cl np q fs as first jn one fpc nx sc0 ent c0 (j0 + 1) sJ _ (by rw [hb']; exact Grows.refl _)
        (by rw [hb'])).1.ok ho
    revert hok
    show (aConsH (hooks X cl np q) X cl fs np first jn one fpc nx sc0 ent c0 j0 a as (walkLH _ X cl fs np a)
      (walkAH _ X cl fs np as first jn one fpc nx sc0 ent c0) (st, c)).2.ok = true → (aConsH (hooks X cl np q) X cl fs np
        first jn one fpc nx sc0 ent c0 j0 a as (walkLH _ X cl fs np a) (walkAH _ X cl fs np as first jn one fpc nx sc0 ent c0)
        (st, c)).2.pend ≠ 0
    unfold aConsH
    dsimp only
    cases as.isEmpty
    · exact hR _ _ _
    · exact hO _ _ _

theorem walk_cons_out (s : Stmt) (ss : List Stmt) : Memory.walk σ (s :: ss) = (walk1 σ s).seq (Memory.walk σ ss) := rfl

variable (S : SEnv j X cl q fin σ es vs)
include S

mutual
theorem run_blk : ∀ (ss : List Stmt), BOk j X q.acs fin σ es vs (walkLH H X cl q.fs (coreOf j).params.length ss) ss
  | [] => by
      intro st c pre post o hw ho hes hret hb hnm hW hok
      have hwo : o = .fall [] := hw.symm
      subst hwo
      have hg : Grows (lNil st) fin := hW.gr
      have hch : st.chain = [] := by
        unfold lNil at hg
        have h45 := (adv_need _ _ _).gr.trans hg
        exact List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp (need_true h45 S.nofail)).1
      have hl : lNil st = st := by
        unfold lNil at hg ⊢
        have h45 := need_eq ((adv_need _ _ _).gr.trans hg) S.nofail
        rw [h45] at hg ⊢
        exact need_eq hg S.nofail
      refine ⟨fun e he ↦ by cases he; rw [List.append_nil]; exact hnm, good_nil rfl,
        fun L fp kfps hdr ck M hsc r0 h0 ↦ ?_⟩
      rw [at_of_chain (p := (st, c)) hch h0]
      refine ⟨reg X fp st.pc, 0, RunT.refl _, fun op ↦ ?_, Or.inr ⟨⟨_, rfl⟩, (at_reg rfl).mpr (by
        show reg X fp st.pc = reg X fp (lNil st).pc; rw [hl]), by show ScOk X L fp (lNil st).sc; rw [hl]; exact hsc⟩⟩
      have := (mono_nil X cl (coreOf j).params.length q c hb).cnt op
      show _ ≤ Eff ((H).nil st c) (lNil st) op + _ + _
      simp only [Pi.zero_apply, Out.evs, List.append_nil, costW]
      omega
  | s :: ss => by
      intro st c pre post o hw ho hes hret hb hnm hW hok
      have e : walkLH H X cl q.fs (coreOf j).params.length (s :: ss) (st, c) =
          walkLH H X cl q.fs (coreOf j).params.length ss
            (walkSH H X cl q.fs (coreOf j).params.length s (chainOk s st, c)) := by
        show walkLH H X cl q.fs (coreOf j).params.length ss
          (walkSH H X cl q.fs (coreOf j).params.length s (chainOk s (forceS st), c)) = _
        rw [forceS_eq]
      rw [e] at hW hok ⊢
      have a0 := adv_chainOk s st
      obtain ⟨m1, a1⟩ := mono_walkSH X cl (coreOf j).params.length q q.fs s (chainOk s st) c (hb.trans a0.gr)
      generalize hp1 : walkSH H X cl q.fs (coreOf j).params.length s (chainOk s st, c) = p1 at m1 a1 hW hok ⊢
      obtain ⟨m2, a2⟩ := mono_walkLH X cl (coreOf j).params.length q q.fs ss p1.1 p1.2 m1.base
      have hW1 : Weak p1.1 fin := Weak.ofAdv a2 hW
      have hok1 : p1.2.ok = true := m2.ok hok
      have hg0 : Grows (chainOk s st) fin := a1.gr.trans hW1.gr
      rw [walk_cons_out] at hw
      refine concl_chain hg0 S.nofail ?_
      rcases h1 : walk1 σ s with e1 | ⟨e1, v1⟩ | _ <;> rw [h1] at hw
      · -- the statement falls through
        have hoss : Memory.walk σ ss ≠ .stuck := fun h ↦ ho (by rw [← hw, h]; rfl)
        have hpost : ∀ e v, Memory.walk σ ss = .ret e v → v = vs ∧ post = [] := fun e v h ↦
          hret _ v (by rw [← hw, h]; rfl)
        have hes' : es = pre ++ e1 ++ ((Memory.walk σ ss).evs ++ post) := by
          rw [hes, ← hw, show (Out.seq (Out.fall e1) (Memory.walk σ ss)) = (Memory.walk σ ss).pre e1 from rfl,
            pre_evs hoss]; simp
        have IH1 := run_stm s (chainOk s st) c pre ((Memory.walk σ ss).evs ++ post) (.fall e1) h1 (by simp)
          (by rw [hes']; simp [Out.evs]) (fun _ _ h ↦ by cases h) (hb.trans a0.gr) hnm (fun ht ↦ by
            rw [hp1] at ht
            obtain ⟨rest, rfl⟩ := tail_next q.fs ht hW S.nofail
            have hr : Memory.walk σ (Stmt.ret [] :: rest) = .ret [] [] := rfl
            rw [hr] at hpost ⊢
            rw [(hpost [] [] rfl).2]; rfl) (chainOk_chain hg0 S.nofail)
          (by rw [hp1]; exact hW1) (by rw [hp1]; exact hok1)
        rw [hp1] at IH1
        have IH2 := run_blk ss p1.1 p1.2 (pre ++ e1) post (Memory.walk σ ss) rfl hoss
          (by rw [hes']; simp) hpost m1.base (IH1.1 e1 rfl) hW hok
        rw [← hw, show costW q.acs σ (s :: ss) = cost1 q.acs σ s + costW q.acs σ ss by simp only [costW]]
        exact concl_seq IH1 IH2 a1 a2 hoss m2.cnt fun ht ↦ by
          obtain ⟨rest, rfl⟩ := tail_next q.fs ht hW S.nofail
          rfl
      · -- the statement returns
        rw [← hw]
        have IH1 := run_stm s (chainOk s st) c pre post (.ret e1 v1) h1 (by simp) (by rw [hes, ← hw]; rfl)
          (fun e v h ↦ hret e v (by rw [← hw, h]; rfl)) (hb.trans a0.gr) hnm
          (fun _ ↦ by rw [(hret e1 v1 (by rw [← hw]; rfl)).2]; rfl) (chainOk_chain hg0 S.nofail)
          (by rw [hp1]; exact hW1) (by rw [hp1]; exact hok1)
        rw [hp1] at IH1
        exact (concl_ret IH1 a2 m2.cnt).mono fun op ↦ by simp only [costW, Pi.add_apply]; omega
      · exact absurd hw.symm ho

theorem run_stm : ∀ (s : Stmt), SOk j X q.acs fin σ es vs (walkSH H X cl q.fs (coreOf j).params.length s) s
  | .atom a => by
      intro st c pre post o hw ho hes hret hb hnm _ hch hW hok
      subst hw
      exact ConclW.of_concl (leaf_atom S a hes hb hnm hW hok) (hch fun _ _ h ↦ by cases h) rfl |>.mono fun _ ↦ Nat.zero_le _
  | .ite cv z n => by
      intro st c pre post o hw ho hes hret hb hnm _ hch hW hok
      exact stm_ite S cv z n _ _ (run_blk z) (run_blk n) (mono_walkLH X cl _ q q.fs z) (mono_walkLH X cl _ q q.fs n)
        (walkLH_end q.fs _ z) (walkLH_end q.fs _ n) (walkLH_endP q.fs _ z) (walkLH_endP q.fs _ n)
        (hch fun _ _ h ↦ by cases h) hw ho hes hret hb hnm hW hok
  | .match_ x arms => by
      intro st c pre post o hw ho hes hret hb hnm _ _ hW hok
      exact stm_match S x arms _ (fun first jn one fpc tJ sc0 ent c0 ↦ (run_arms arms x first jn one fpc tJ sc0 ent c0).1)
        (fun first jn one fpc en2 xn nf rest tJ sc0 ent c0 ↦
          (run_arms arms x first jn one fpc tJ sc0 ent c0).2 en2 xn nf rest)
        (mono_walkAH X cl _ q q.fs arms)
        (fun first jn one fpc nx sc0 ent c0 j0 st c h ↦ by
          show Weak st (walkAH H X cl q.fs (coreOf j).params.length arms first jn one fpc nx sc0 ent c0 j0 (st, c)).1
          rw [walkAH_fst]; exact (adv_walkA X cl q.fs _ arms first jn one fpc nx sc0 ent j0 st h).1)
        (fun first jn one fpc nx sc0 ent c0 j0 st c h ↦ walkAH_pend q.fs _ arms first jn one fpc nx sc0 ent c0 j0 st c h)
        (fun first jn one fpc nx sc0 ent c0 j0 st c h ↦ walkAH_pendPos q.fs _ arms first jn one fpc nx sc0 ent c0 j0 st c h)
        hw ho hes hret hb hnm hW hok
  | .call f args rets => by
      intro st c pre post o hw ho hes hret hb hnm _ hch hW hok
      subst hw
      exact ConclW.of_concl (leaf_call S f args rets hes hb hnm hW hok) (hch fun _ _ h ↦ by cases h) rfl |>.mono fun _ ↦ Nat.zero_le _
  | .callIf cv f args => by
      intro st c pre post o hw ho hes hret hb hnm ht hch hW hok
      subst hw
      exact ConclW.of_concl (leaf_callIf S cv f args hes hb hnm hW hok ht) (hch fun _ _ h ↦ by cases h) rfl |>.mono fun _ ↦ Nat.zero_le _
  | .dispatch x fs' args rets => by
      intro st c pre post o hw ho hes hret hb hnm _ hch hW hok
      obtain ⟨k, fk, hfk, hxk, rfl⟩ := pick_fall fs' 0 hw ho
      exact ConclW.of_concl (leaf_dispatch S x fs' args rets hfk (by simpa using hxk) hes hb hnm hW hok)
        (hch fun _ _ h ↦ by cases h) rfl |>.mono fun _ ↦ Nat.zero_le _
  | .ret vs' => by
      intro st c pre post o hw ho hes hret hb hnm _ hch hW hok
      subst hw
      obtain ⟨rfl, -⟩ := hret [] vs' rfl
      exact ConclW.of_concl (leaf_ret S hb hW hok) (hch fun _ _ h ↦ by cases h) rfl |>.mono fun _ ↦ Nat.zero_le _

theorem run_arms : ∀ (as : List (List Stmt)) (x : V) (first jn one fpc tJ : ℕ) (sc0 : Scope) (ent : St)
    (c0 : CplK.CS), AOk j X cl q fin σ es vs x first jn one fpc [] tJ sc0 ent c0 as
      (fun j0 ↦ walkAH H X cl q.fs (coreOf j).params.length as first jn one fpc [] sc0 ent c0 j0) ∧
    ∀ en2 xn nf rest, AOk j X cl q fin σ es vs x first jn one fpc (en2 :: xn :: nf :: rest) tJ sc0 ent c0 as
      (fun j0 ↦ walkAH H X cl q.fs (coreOf j).params.length as first jn one fpc (en2 :: xn :: nf :: rest) sc0 ent c0 j0)
  | [], x, first, jn, one, fpc, tJ, sc0, ent, c0 =>
      ⟨aOk_nil x first jn one fpc [] tJ sc0 ent c0 _, fun en2 xn nf rest ↦
        aOk_nil x first jn one fpc (en2 :: xn :: nf :: rest) tJ sc0 ent c0 _⟩
  | a :: as, x, first, jn, one, fpc, tJ, sc0, ent, c0 =>
      ⟨arm_cons S x first jn one fpc tJ sc0 ent c0 a as _ _ (run_blk a) (mono_walkLH X cl _ q q.fs a)
        (walkLH_end q.fs _ a) (walkLH_endP q.fs _ a) (run_arms as x first jn one fpc tJ sc0 ent c0).1
        (fun j0 st c hb hpc ↦ mono_walkAH X cl _ q q.fs as first jn one fpc [] sc0 ent c0 j0 st c hb hpc)
        (fun j0 st c h ↦ by
          show Weak st (walkAH H X cl q.fs (coreOf j).params.length as first jn one fpc [] sc0 ent c0 j0 (st, c)).1 ∧
            MayLe ent (walkAH H X cl q.fs (coreOf j).params.length as first jn one fpc [] sc0 ent c0 j0 (st, c)).1
          rw [walkAH_fst]; exact adv_walkA X cl q.fs _ as first jn one fpc [] sc0 ent j0 st h),
       fun en2 xn nf rest ↦ arm_cons_chain S x first jn one fpc en2 xn nf rest tJ sc0 ent c0 a as _ _ (run_blk a)
        (mono_walkLH X cl _ q q.fs a) (walkLH_end q.fs _ a) (walkLH_endP q.fs _ a)
        ((run_arms as x first jn one fpc tJ sc0 ent c0).2 en2 xn nf rest)
        (fun j0 st c hb hpc ↦ mono_walkAH X cl _ q q.fs as first jn one fpc (en2 :: xn :: nf :: rest) sc0 ent c0 j0 st c
          hb hpc)
        (fun j0 st c h ↦ by
          show Weak st (walkAH H X cl q.fs (coreOf j).params.length as first jn one fpc (en2 :: xn :: nf :: rest) sc0 ent
              c0 j0 (st, c)).1 ∧
            MayLe ent (walkAH H X cl q.fs (coreOf j).params.length as first jn one fpc (en2 :: xn :: nf :: rest) sc0 ent
              c0 j0 (st, c)).1
          rw [walkAH_fst]; exact adv_walkA X cl q.fs _ as first jn one fpc (en2 :: xn :: nf :: rest) sc0 ent j0 st h)⟩
end

end

end
end LeanVM.Guest.Emit
