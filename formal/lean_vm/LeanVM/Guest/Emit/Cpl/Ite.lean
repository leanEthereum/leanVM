/-
  LeanVM.Guest.Emit.Cpl.Ite

  An `ite` on its path: the header's jump on the condition, the block it takes, the join.
-/

module

import LeanVM.Guest.Emit.Cpl.Leaf
public import LeanVM.Guest.Emit.Cpl.Step
import LeanVM.Guest.Emit.Cpl.Call
import LeanVM.Guest.Emit.Cpl.Atom
import LeanVM.Parameters.Field

/-!
# Branches

`BOk S r ss`: the walk `r` of block `ss` gives `Concl` on every path through it. `stm_ite`: from its
blocks' (`rz`, `rn`), an `ite`'s. The header `SET bd (pc tB)`, `JUMP c bd fp` falls through into the
zero block on a condition `0` and jumps to the nonzero block (or the join, empty) otherwise; the zero
block ends with `SET ed (pc tJ)`, `JUMP one ed fp` to the join when the nonzero block is not empty.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

section

variable {j : ℕ} {X : Ctx} {cl : V → ℕ} {q : Q} {fin : St} {σ : Val} {es : List Ev} {vs : List V}

set_option quotPrecheck false in
local notation "H" => hooks X cl (coreOf j).params.length q

/-- **A block's walk `r` gives `ConclW` on its paths**, the separately counted arms `acs` it passes
weighing `costW`. -/
def BOk (j : ℕ) (X : Ctx) (acs : List (ℕ × List (List ℕ))) (fin : St) (σ : Val) (es : List Ev) (vs : List V)
    (r : St × CplK.CS → St × CplK.CS) (ss : List Stmt) : Prop :=
  ∀ (st : St) (c : CplK.CS) (pre post : List Ev) (o : Out), Memory.walk σ ss = o → o ≠ .stuck →
    es = pre ++ o.evs ++ post → (∀ e v, o = .ret e v → v = vs ∧ post = []) → Grows c.base st →
    NmOk (coreOf j).params pre c.nm → Weak (r (st, c)).1 fin → (r (st, c)).2.ok = true →
    ConclW j X σ es vs (costW acs σ ss) (st, c) (r (st, c)) pre o

/-- A block's walk ends at its companion's base, past its end's tests. -/
def EndW (r : St × CplK.CS → St × CplK.CS) : Prop := ∀ st c, (r (st, c)).1 = lNil (r (st, c)).2.base

theorem walkLH_end (fs np : ℕ) : ∀ (ss : List Stmt), EndW (walkLH (hooks X cl np q) X cl fs np ss)
  | [], _, _ => rfl
  | _ :: ss, _, _ => walkLH_end fs np ss _ _

/-- A block's walk ends with no chain pending. -/
def EndP (r : St × CplK.CS → St × CplK.CS) : Prop := ∀ st c, (r (st, c)).2.pend = 0

theorem walkLH_endP (fs np : ℕ) : ∀ (ss : List Stmt), EndP (walkLH (hooks X cl np q) X cl fs np ss)
  | [], _, _ => rfl
  | _ :: ss, _, _ => walkLH_endP fs np ss _ _

/-- Past a block's end on the run, its companion's base is at its offset. -/
theorem endW_pc {x : St × CplK.CS} (e : x.1 = lNil x.2.base) (hW : Weak x.1 fin) (hnf : NoFail fin) :
    x.1.pc ≤ x.2.base.pc := by
  have hg : Grows (lNil x.2.base) fin := e ▸ hW.gr
  unfold lNil at hg
  have h1 := need_eq hg hnf
  rw [h1] at hg
  have h2 := need_eq hg hnf
  rw [e]; unfold lNil; rw [h1, h2]

theorem Weak.ofAdv {a b : St} (h : Adv a b) (hb : Weak b fin) : Weak a fin := h.weak.trans hb

theorem pre_evs {o : Out} (h : o ≠ .stuck) (l : List Ev) : (o.pre l).evs = l ++ o.evs := by
  cases o <;> first | rfl | exact absurd rfl h

theorem pre_fall {o : Out} {l e : List Ev} (h : o.pre l = .fall e) : ∃ e', o = .fall e' ∧ e = l ++ e' := by
  cases o with
  | fall e' => exact ⟨e', rfl, (Out.fall.inj h).symm⟩
  | ret _ _ => cases h
  | stuck => cases h

theorem evDems_preInK {κ : ℕ} {L : MemoryImage κ} {fp : ℕ} {Dk : ℕ → List (Registers K → Prop)} {n : ℕ} {o : Out}
    (h : o ≠ .stuck) (cv : V) : evDems L j fp σ Dk n (o.pre [.inK cv]).evs = evDems L j fp σ Dk n o.evs := by
  rw [pre_evs h, List.singleton_append, evDems_inK]

/-- A block's walk does not end past a tail call. -/
theorem endW_tail {x : St × CplK.CS} (e : x.1 = lNil x.2.base) (hW : Weak x.1 fin) (hnf : NoFail fin) :
    x.1.tail = false := by
  have hg : Grows (lNil x.2.base) fin := e ▸ hW.gr
  unfold lNil at hg
  have h1 := need_eq hg hnf
  rw [h1] at hg
  have hb := need_true hg hnf
  have h2 := need_eq hg hnf
  rw [e]; unfold lNil; rw [h1, h2]
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
  exact hb.2

/-- A block's run at the return returns. -/
theorem done_ret {x : St × CplK.CS} (e : x.1 = lNil x.2.base) (hW : Weak x.1 fin) (hnf : NoFail fin) {o : Out}
    (h : (∃ e v, o = .ret e v) ∨ x.1.tail = true) : ∃ e v, o = .ret e v :=
  h.resolve_right (by rw [endW_tail e hW hnf]; decide)

theorem pre_ret {o : Out} (h : ∃ e v, o = .ret e v) (l : List Ev) : ∃ e v, o.pre l = .ret e v := by
  obtain ⟨e, v, rfl⟩ := h
  exact ⟨l ++ e, v, rfl⟩

theorem weak_join2 {sc0 : Scope} {a b : St} (h : Weak (join2 sc0 a b) fin) : Weak b fin :=
  ⟨(Keeps.grows ⟨rfl, rfl⟩).trans h.gr, h.bad, (TblLe.refl b).trans h.tbl⟩

theorem grows_join2 (sc0 : Scope) (a b : St) : Grows b (join2 sc0 a b) := Keeps.grows ⟨rfl, rfl⟩

/-- **An `ite` on its path**, from its blocks'. -/
theorem stm_ite (S : SEnv j X cl q fin σ es vs) (cv : V) (z n : List Stmt) (rz rn : St × CplK.CS → St × CplK.CS)
    (hz : BOk j X q.acs fin σ es vs rz z) (hn : BOk j X q.acs fin σ es vs rn n) (mz : MonoW rz) (mn : MonoW rn)
    (ez : EndW rz) (en : EndW rn) (pz : EndP rz) (pn : EndP rn) {st : St} (hch : st.chain = []) {c : CplK.CS}
    {pre post : List Ev} {o : Out} (hw : walk1 σ (.ite cv z n) = o)
    (ho : o ≠ .stuck) (hes : es = pre ++ o.evs ++ post) (hret : ∀ e v, o = .ret e v → v = vs ∧ post = [])
    (hb : Grows c.base st) (hnm : NmOk (coreOf j).params pre c.nm)
    (hW : Weak (sIteH H X cl q.fs (coreOf j).params.length cv z n rz rn (st, c)).1 fin)
    (hok : (sIteH H X cl q.fs (coreOf j).params.length cv z n rz rn (st, c)).2.ok = true) :
    ConclW j X σ es vs (cost1 q.acs σ (.ite cv z n)) (st, c)
      (sIteH H X cl q.fs (coreOf j).params.length cv z n rz rn (st, c)) pre o := by
  unfold sIteH at hW hok ⊢
  rcases hp : pop st with ⟨s, st0⟩
  rw [hp] at hW hok
  dsimp only at hW hok ⊢
  have hp' := pop_snd hp
  have a1 : Adv st (plumbsS X s.pre st0) := (adv_pop' hp).trans (adv_plumbsS _ _ _)
  generalize hst1 : plumbsS X s.pre st0 = st1 at hW hok a1 ⊢
  revert hW hok
  rcases hcs : s.cells with _ | ⟨bd, _ | ⟨fp, cs⟩⟩ <;> rcases hts : s.tgts with _ | ⟨tB, ts⟩ <;> dsimp only <;>
    intro hW hok <;> try exact (push_fail_false hW.gr S.nofail).elim
  -- the header
  set P1 := put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1) with hP1
  set st2 := put (.jump (cl cv) bd fp) P1 with hst2
  set c2 := (H).iteIn cv st st2 c with hc2
  have a2 : Adv st st2 := a1.trans (((adv_need _ _ _).trans (adv_put _ _)).trans (adv_put _ _))
  have hmc2 : Mono c st c2 (open1 st2) :=
    mono_rebase hb a2.gr (adv_open1 _).gr _ _ fun h ↦ by simp only [Bool.and_eq_true] at h; exact h.1
  have hc2b : Grows c2.base (open1 st2) := hmc2.base
  obtain ⟨mA, aA⟩ := mz (open1 st2) c2 hc2b
  have hc2ok : c2.ok = true → iteOk X cl q s cv = true := fun h ↦ by
    simp only [hc2, hooks, Bool.and_eq_true] at h; rw [hp] at h; exact h.2
  have heff2 : ∀ op, Eff c st op + spanC st st2 op = c2.cnt.f op := fun op ↦ by
    simp only [hc2, hooks, Eff]; rw [spanAdd_f, spanC_trans hb a2.gr]; omega
  have heffO : ∀ op, Eff c2 (open1 st2) op = c2.cnt.f op := fun op ↦ eff_base (le_refl _) op
  have hev : walk1 σ (.ite cv z n) = (if σ cv = 0 then Memory.walk σ z else Memory.walk σ n).pre [.inK cv] := rfl
  rw [hev] at hw
  have hinK : Ev.inK cv ∈ es := by
    rcases ho' : (if σ cv = 0 then Memory.walk σ z else Memory.walk σ n) with e | ⟨e, v⟩ | _ <;> rw [ho'] at hw <;>
      subst hw <;> first | exact absurd rfl ho | (rw [hes]; simp [Out.pre, Out.evs])
  have hnm2 : NmOk (coreOf j).params (pre ++ [.inK cv]) c2.nm := by
    simp only [hc2, hooks]; exact hnm.addN fun v hv ↦ by simp at hv; simp [hv, Ev.uses]
  -- the header's run, on a memory
  have head : ∀ {P : Registers K → Prop} {Dk : ℕ → List (Registers K → Prop)} {κ : ℕ} (L : MemoryImage κ) (fp' : ℕ)
      (kfps : List ℕ) (hdr : Parameters.E × Parameters.E)
      (ck : List (Opcode → ℕ)), MEnv j L fp' σ es vs kfps hdr ck P Dk → ScOk X L fp' st.sc → iteOk X cl q s cv = true →
      Grows P1 fin → ScOk X L fp' st1.sc ∧ RunT guestProgram L P [] (reg X fp' st.pc) (reg X fp' P1.pc) (spanC st P1) ∧
        L.read (addressOfIndex fp' * addressOfIndex bd) = some (ofK (addressOfIndex (X.entry + tB))) ∧
        L.read (addressOfIndex fp' * addressOfIndex fp) = some (ofK (addressOfIndex fp')) ∧
        L.read (addressOfIndex fp' * addressOfIndex (cl cv)) = some (σ cv) ∧ IsInK (σ cv) := by
    intro P Dk κ L fp' kfps hdr ck M hsc hio g1
    simp only [iteOk, Bool.and_eq_true] at hio
    obtain ⟨⟨hpre, hcvok⟩, hcells⟩ := hio
    have hbd : statImm X q bd (.pc tB) = true := by
      rw [hcs, hts] at hcells
      rcases cs with _ | ⟨x, _ | ⟨ed, cs⟩⟩ <;> rcases ts with _ | ⟨tJ, ts⟩ <;> dsimp only at hcells <;>
        first | exact hcells | exact ((Bool.and_eq_true _ _).mp hcells).1
    have hS := statOk_of (L := L) (fp := fp') S.stat fun p hp' h2 hf ↦ M.frame.stat p hp' h2 (S.fs ▸ hf)
    have g0 : Grows st1 fin := ((adv_need _ _ _).trans (adv_put _ _)).gr.trans g1
    have s1 : Seg X L fp' P st st1 0 := by
      rw [← hst1]
      exact seg_trans0 (adv_pop' hp).gr (adv_plumbsS _ _ _).gr
        (Seg.keeps ⟨hp'.1, hp'.2.1⟩ fun h ↦ by rw [hp'.2.2.1]; exact h)
        (seg_plumbsS S.code S.sfx S.nofail hS ⟨_, M.frame.hdr0⟩ hpre (hst1 ▸ g0))
    obtain ⟨r1, hsc1⟩ := s1 hsc (S.ownP M g0)
    have gN : Grows (need (fpOk X st1.sc fp) 30 st1) fin := (adv_put _ _).gr.trans g1
    have hfp := fpOk_sound hsc1 (S.hm M) (need_true gN S.nofail)
    have hbd' := statImm_sound S.code.pows hS hbd
    have s2 := seg_trans0 (P := P) (adv_need _ _ _).gr (adv_put _ _).gr (seg_need gN S.nofail)
      (seg_put (L := L) (fp := fp') S.code (Sfx.of_grows g1 S.sfx) noJump_set fun _ ↦ by
        show L.read _ = _; rw [rd_add']; exact hbd')
    obtain ⟨r2, -⟩ := s2 hsc1 (S.ownP M g1)
    refine ⟨hsc1, ?_, by rw [rd_add']; exact hbd', by rw [rd_add']; exact hfp,
      vread S M (namedOf_mem hinK (by simp [Ev.uses])) hcvok, M.ev _ hinK⟩
    have := (r1.trans r2).congrD (D' := []) rfl
    convert this using 1
    funext op
    simp only [Pi.add_apply]
    exact spanC_trans a1.gr ((adv_need _ _ _).trans (adv_put _ _)).gr op
  have gP1 : ∀ {x : St}, Grows st2 x → Weak x fin → Grows P1 fin := fun h hx ↦ (grows_put _ _).trans (h.trans hx.gr)
  have hsJ : ∀ {x : St}, Grows st2 x → Weak x fin → Sfx fin.out.reverse st2 := fun h hx ↦ Sfx.of_grows (h.trans hx.gr) S.sfx
  have hpcS2 : st2.pc = P1.pc + 1 := put_pc _ _
  have hcalls1 : ∀ l : List Ev, calls (Ev.inK cv :: l) = calls l := fun l ↦ rfl
  -- the zero block's walk
  have pA := pz (open1 st2) c2
  generalize hqA : rz (open1 st2, c2) = qA at mA aA hW hok pA ⊢
  have eA := ez (open1 st2) c2
  rw [hqA] at eA
  rcases n with _ | ⟨n0, n⟩
  · dsimp only [List.isEmpty, Bool.cond_true] at hW hok ⊢
    have hWA : Weak qA.1 fin := Weak.ofAdv ((adv_nest st2 qA.1).trans (adv_need _ _ _)) (weak_join2 hW)
    have gR : Grows qA.1 (join2 st1.sc st2 (need (Nat.beq (nest st2 qA.1).pc tB) 31 (nest st2 qA.1))) :=
      ((adv_nest st2 qA.1).trans (adv_need _ _ _)).gr.trans (grows_join2 _ _ _)
    have hokA : qA.2.ok = true := hok
    have gS2R := (adv_open1 st2).gr.trans (aA.gr.trans gR)
    have hio := hc2ok (mA.ok hokA)
    have hpcA : qA.1.pc = tB := by
      have g31 : Grows (need (Nat.beq (nest st2 qA.1).pc tB) 31 (nest st2 qA.1)) fin := (weak_join2 hW).gr
      exact Nat.eq_of_beq_eq_true (need_true g31 S.nofail)
    have hpcR : (join2 st1.sc st2 (need (Nat.beq (nest st2 qA.1).pc tB) 31 (nest st2 qA.1))).pc = qA.1.pc := by
      have g31 : Grows (need (Nat.beq (nest st2 qA.1).pc tB) 31 (nest st2 qA.1)) fin := (weak_join2 hW).gr
      show (need _ 31 _).pc = _
      rw [need_eq g31 S.nofail]; rfl
    have heffR : ∀ op, Eff qA.2 qA.1 op ≤ Eff ((H).iteEnd1 (nest st2 qA.1) c2 qA.2)
        (join2 st1.sc st2 (need (Nat.beq (nest st2 qA.1).pc tB) 31 (nest st2 qA.1))) op := fun op ↦ by
      have := eff_le mA.base gR op
      unfold Eff at this ⊢
      exact this
    by_cases h0 : σ cv = 0
    · simp only [h0, ↓reduceIte] at hw
      have hoz : Memory.walk σ z ≠ .stuck := fun h ↦ ho (by rw [← hw, h]; rfl)
      have IH := hz (open1 st2) c2 (pre ++ [.inK cv]) post (Memory.walk σ z) rfl hoz
        (by rw [hes, ← hw, pre_evs hoz]; simp) (fun e v h ↦ by
          obtain ⟨-, -⟩ := hret _ v (by rw [← hw, h]; rfl); exact hret _ v (by rw [← hw, h]; rfl))
        hc2b hnm2 (by rw [hqA]; exact hWA) (by rw [hqA]; exact hokA)
      rw [hqA] at IH
      obtain ⟨-, gA, rA⟩ := IH
      subst hw
      refine ⟨fun e he ↦ ?_, ?_, ?_⟩
      · obtain ⟨e', -, rfl⟩ := pre_fall he
        have := hnm2.mono e'
        rwa [List.append_assoc] at this
      · rw [pre_evs hoz]
        show Good j st _ (Ev.inK cv :: (Memory.walk σ z).evs)
        refine (show Good j st _ (Memory.walk σ z).evs from gA.mono (fun x hx ↦ a2.may x hx) ?_)
        exact fun x hx ↦ mayLe_join2_right _ _ _ x (((adv_nest st2 qA.1).trans (adv_need _ _ _)).may x hx)
      · intro P Dk κ L fp' kfps hdr ck M hsc r0 hr0
        rw [at_of_chain (p := (st, c)) hch hr0]
        obtain ⟨hsc1, r1, hbd, hfp, hcv, hK⟩ := head L fp' kfps hdr ck M hsc hio (gP1 gS2R hW)
        rw [h0] at hcv
        have hJ := jumpsTo_fall' (pc := X.entry + P1.pc) hcv hbd hfp
        have rJ := run_jump S.code (hsJ gS2R hW) hJ (S.ownPut M (gS2R.trans hW.gr))
        have gN : Grows (need (fpOk X st1.sc fp) 30 st1) fin := (grows_put _ _).trans (gP1 gS2R hW)
        have hsc2 : ScOk X L fp' (open1 st2).sc := by
          show ScOk X L fp' st2.sc
          rw [hst2, hP1]
          exact (ScOk.put _ (ScOk.put _ (by rw [need_eq gN S.nofail]; exact hsc1)))
        obtain ⟨r, cz, hrz, hbz, hdz⟩ := rA L fp' kfps hdr ck M hsc2 _ ((at_reg rfl).mpr rfl)
        have hreg : reg X fp' (open1 st2).pc = ⟨addressOfIndex (X.entry + P1.pc + 1), addressOfIndex fp'⟩ := by
          show reg X fp' st2.pc = _; rw [hpcS2]; rfl
        rw [hreg, calls_inK] at hrz
        refine ⟨r, _, ((r1.trans rJ).trans hrz).congrD (by rw [evDems_preInK hoz]; rfl), fun op ↦ ?_, ?_⟩
        · have e1 := heff2 op
          have e2 := heffO op
          have e3 := heffR op
          have e4 := hbz op
          have e5 : spanC st st2 op = spanC st P1 op + spanC P1 st2 op :=
            spanC_trans (a1.gr.trans ((adv_need _ _ _).trans (adv_put _ _)).gr) (grows_put _ _) op
          rw [pre_evs hoz]
          rw [show (calls (pre ++ [Ev.inK cv])).length = (calls pre).length by
            rw [calls_append, calls_none rfl, List.append_nil]] at e4
          rw [show pre ++ [Ev.inK cv] ++ (Memory.walk σ z).evs = pre ++ ([Ev.inK cv] ++ (Memory.walk σ z).evs) by simp]
            at e4
          have e6 : spanC P1 (put (.jump (cl cv) bd fp) P1) op = spanC P1 st2 op := rfl
          have ew : cost1 q.acs σ (.ite cv z []) op = costW q.acs σ z op := by simp [cost1, h0]
          dsimp only at e4 ⊢
          simp only [Pi.add_apply]
          omega
        · rcases hdz with hd | ⟨⟨e', he'⟩, hr, hscA⟩
          · exact Or.inl ⟨hd.1, Or.inl (pre_ret (done_ret eA hWA S.nofail hd.2) _)⟩
          · refine Or.inr ⟨⟨_, by rw [he']; rfl⟩, (at_reg rfl).mpr (by rw [hpcR]; exact (at_reg pA).mp hr), hsc1⟩
    · simp only [h0, ↓reduceIte] at hw
      have hwo : o = .fall [.inK cv] := hw.symm
      subst hwo
      refine ⟨fun e he ↦ by cases he; exact hnm2, good_nil rfl, ?_⟩
      intro P Dk κ L fp' kfps hdr ck M hsc r0 hr0
      rw [at_of_chain (p := (st, c)) hch hr0]
      obtain ⟨hsc1, r1, hbd, hfp, hcv, hK⟩ := head L fp' kfps hdr ck M hsc hio (gP1 gS2R hW)
      have hJ := jumpsTo_go (pc := X.entry + P1.pc) h0 hK hcv hbd hfp
      have rJ := run_jump S.code (hsJ gS2R hW) hJ (S.ownPut M (gS2R.trans hW.gr))
      refine ⟨_, _, (r1.trans rJ).congrD rfl, fun op ↦ ?_,
        Or.inr ⟨⟨_, rfl⟩, (at_reg rfl).mpr (by rw [hpcR, hpcA]; rfl), hsc1⟩⟩
      have e1 := heff2 op
      have e2 := heffO op
      have e3 := heffR op
      have e4 := mA.cnt op
      have e5 : spanC st st2 op = spanC st P1 op + spanC P1 st2 op :=
        spanC_trans (a1.gr.trans ((adv_need _ _ _).trans (adv_put _ _)).gr) (grows_put _ _) op
      have e6 : spanC P1 (put (.jump (cl cv) bd fp) P1) op = spanC P1 st2 op := rfl
      have e7 : (calls (pre ++ (Out.fall [Ev.inK cv]).evs)).length = (calls pre).length := by
        rw [show (Out.fall [Ev.inK cv]).evs = [Ev.inK cv] from rfl, calls_append, calls_none rfl, List.append_nil]
      have ew : cost1 q.acs σ (.ite cv z []) op = 0 := by simp [cost1, h0, costW]
      dsimp only at e4 ⊢
      rw [e7]
      simp only [Pi.add_apply]
      omega
  · dsimp only [List.isEmpty, Bool.cond_false] at hW hok ⊢
    revert hW hok
    rcases cs with _ | ⟨ed, _ | ⟨one, cs⟩⟩ <;> rcases ts with _ | ⟨tJ, ts⟩ <;> dsimp only <;>
      intro hW hok <;> try exact (push_fail_false hW.gr S.nofail).elim
    set sA := nest st2 qA.1 with hsA
    set sA' := put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) with hsA'
    set sF := fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA') with hsF
    set cE := (H).iteElse sA sA' c2 qA.2 with hcE
    have gEb : Grows cE.base (open1 sF) := ((adv_need _ _ _).gr.trans (Keeps.grows ⟨rfl, rfl⟩)).trans (adv_open1 _).gr
    obtain ⟨mB, aB⟩ := mn (open1 sF) cE gEb
    have eB := en (open1 sF) cE
    have pB := pn (open1 sF) cE
    generalize hqB : rn (open1 sF, cE) = qB at mB aB eB pB hW hok ⊢
    set X2 := need (Nat.beq (nest sF qB.1).pc tJ) 32 (nest sF qB.1) with hX2
    have aBX : Adv qB.1 X2 := (adv_nest _ _).trans (adv_need _ _ _)
    have hWB : Weak qB.1 fin := Weak.ofAdv aBX (weak_join2 hW)
    have aAA' : Adv qA.1 sA' := (adv_nest _ _).trans ((adv_need _ _ _).trans ((adv_put _ _).trans (adv_put _ _)))
    have wA'F : Weak sA' (open1 sF) := ((adv_need _ _ _).weak.trans (weak_fork _ _ _)).trans (adv_open1 _).weak
    have hWA' : Weak sA' fin := wA'F.trans (Weak.ofAdv aB hWB)
    have hWA : Weak qA.1 fin := Weak.ofAdv aAA' hWA'
    have hokB : qB.2.ok = true := hok
    have hokA : qA.2.ok = true := mB.ok hokB
    have hio := hc2ok (mA.ok hokA)
    have hed : statImm X q ed (.pc tJ) = true := by
      have := hio
      simp only [iteOk, Bool.and_eq_true] at this
      obtain ⟨-, hc⟩ := this
      rw [hcs, hts] at hc
      exact ((Bool.and_eq_true _ _).mp hc).2
    have g31 : Grows (need (Nat.beq sA'.pc tB) 31 sA') fin :=
      (Keeps.grows ⟨rfl, rfl⟩ : Grows _ sF).trans ((adv_open1 _).gr.trans (aB.gr.trans hWB.gr))
    have hpcA' : sA'.pc = tB := Nat.eq_of_beq_eq_true (need_true g31 S.nofail)
    have g32 : Grows X2 fin := (weak_join2 hW).gr
    have hpcB : qB.1.pc = tJ := Nat.eq_of_beq_eq_true (need_true g32 S.nofail)
    have hpcR : (join2 st1.sc sA' X2).pc = qB.1.pc := by
      show X2.pc = _; rw [hX2, need_eq g32 S.nofail]; rfl
    have gS2R : Grows st2 (join2 st1.sc sA' X2) :=
      (adv_open1 st2).gr.trans (aA.gr.trans (aAA'.gr.trans (wA'F.gr.trans (aB.gr.trans (aBX.gr.trans
        (grows_join2 _ _ _))))))
    have heffB : ∀ op, Eff qB.2 qB.1 op ≤ Eff ((H).iteEnd sA sA' c2 qA.2 qB.2) (join2 st1.sc sA' X2) op := fun op ↦ by
      have := eff_le mB.base (aBX.gr.trans (grows_join2 st1.sc sA' X2)) op
      have hm := OpCounts.le_max_right (spanAdd sA sA' qA.2.cnt) qB.2.cnt op
      dsimp only [hooks, Eff] at this ⊢
      omega
    have hpcF : (open1 sF).pc = tB := by
      show (need (Nat.beq sA'.pc tB) 31 sA').pc = tB; rw [need_eq g31 S.nofail, hpcA']
    have hcl1 : (calls (pre ++ [Ev.inK cv])).length = (calls pre).length := by
      rw [calls_append, calls_none rfl, List.append_nil]
    have e5 : ∀ op, spanC st st2 op = spanC st P1 op + spanC P1 st2 op := fun op ↦
      spanC_trans (a1.gr.trans ((adv_need _ _ _).trans (adv_put _ _)).gr) (grows_put _ _) op
    by_cases h0 : σ cv = 0
    · simp only [h0, ↓reduceIte] at hw
      have hoz : Memory.walk σ z ≠ .stuck := fun h ↦ ho (by rw [← hw, h]; rfl)
      have IH := hz (open1 st2) c2 (pre ++ [.inK cv]) post (Memory.walk σ z) rfl hoz
        (by rw [hes, ← hw, pre_evs hoz]; simp) (fun e v h ↦ hret _ v (by rw [← hw, h]; rfl))
        hc2b hnm2 (by rw [hqA]; exact hWA) (by rw [hqA]; exact hokA)
      rw [hqA] at IH
      obtain ⟨-, gA, rA⟩ := IH
      subst hw
      have heffA : ∀ op, Eff qA.2 qA.1 op + spanC sA sA' op ≤
          Eff ((H).iteEnd sA sA' c2 qA.2 qB.2) (join2 st1.sc sA' X2) op := fun op ↦ by
        rw [eff_base (endW_pc eA hWA S.nofail) op]
        refine le_trans ?_ (cnt_le_eff _ _ op)
        have hm := OpCounts.le_max_left (spanAdd sA sA' qA.2.cnt) qB.2.cnt op
        rw [spanAdd_f] at hm
        exact hm
      refine ⟨fun e he ↦ ?_, ?_, ?_⟩
      · obtain ⟨e', -, rfl⟩ := pre_fall he
        have := hnm2.mono e'
        rwa [List.append_assoc] at this
      · rw [pre_evs hoz]
        show Good j st _ (Ev.inK cv :: (Memory.walk σ z).evs)
        exact (show Good j st _ (Memory.walk σ z).evs from gA.mono (fun x hx ↦ a2.may x hx)
          fun x hx ↦ mayLe_join2_left _ _ _ x (aAA'.may x hx))
      · intro P Dk κ L fp' kfps hdr ck M hsc r0 hr0
        rw [at_of_chain (p := (st, c)) hch hr0]
        obtain ⟨hsc1, r1, hbd, hfp, hcv, hK⟩ := head L fp' kfps hdr ck M hsc hio (gP1 gS2R hW)
        rw [h0] at hcv
        have hJ := jumpsTo_fall' (pc := X.entry + P1.pc) hcv hbd hfp
        have rJ := run_jump S.code (hsJ gS2R hW) hJ (S.ownPut M (gS2R.trans hW.gr))
        have gN : Grows (need (fpOk X st1.sc fp) 30 st1) fin := (grows_put _ _).trans (gP1 gS2R hW)
        have hsc2 : ScOk X L fp' (open1 st2).sc := by
          show ScOk X L fp' st2.sc
          rw [hst2, hP1]
          exact (ScOk.put _ (ScOk.put _ (by rw [need_eq gN S.nofail]; exact hsc1)))
        obtain ⟨r, cz, hrz, hbz, hdz⟩ := rA L fp' kfps hdr ck M hsc2 _ ((at_reg rfl).mpr rfl)
        have hreg : reg X fp' (open1 st2).pc = ⟨addressOfIndex (X.entry + P1.pc + 1), addressOfIndex fp'⟩ := by
          show reg X fp' st2.pc = _; rw [hpcS2]; rfl
        rw [hreg, calls_inK] at hrz
        have hb' : ∀ op, Eff c st op + kS ck (calls pre).length op + (spanC st P1 op + spanC P1 st2 op + cz op) ≤
            Eff qA.2 qA.1 op + kS ck (calls (pre ++ (Out.pre [Ev.inK cv] (Memory.walk σ z)).evs)).length op +
              costW q.acs σ z op := fun op ↦ by
          have e1 := heff2 op
          have e2 := heffO op
          have e4 := hbz op
          have e6 := e5 op
          rw [pre_evs hoz, show pre ++ ([Ev.inK cv] ++ (Memory.walk σ z).evs) =
            pre ++ [Ev.inK cv] ++ (Memory.walk σ z).evs by simp]
          rw [hcl1] at e4
          dsimp only at e4
          omega
        have ew : ∀ op, cost1 q.acs σ (.ite cv z (n0 :: n)) op = costW q.acs σ z op := fun op ↦ by
          simp [cost1, h0]
        rcases hdz with hd | ⟨⟨e', he'⟩, hr, hscA⟩
        · refine ⟨r, _, ((r1.trans rJ).trans hrz).congrD (by rw [evDems_preInK hoz]; rfl), fun op ↦ ?_,
          Or.inl ⟨hd.1, Or.inl (pre_ret (done_ret eA hWA S.nofail hd.2) _)⟩⟩
          have := hb' op; have := heffA op; have := ew op
          have e6 : spanC P1 (put (.jump (cl cv) bd fp) P1) op = spanC P1 st2 op := rfl
          dsimp only
          simp only [Pi.add_apply]
          omega
        · have hr := (at_reg pA).mp hr
          subst hr
          have g35 : Grows (need (holds st1.sc one 1) 35 sA) fin :=
            ((adv_put _ _).trans (adv_put _ _)).gr.trans hWA'.gr
          have hone := holds_sound hsc1 (need_true g35 S.nofail)
          rw [imm_one, ← rd_add', ← ofK_one] at hone
          have hed' := statImm_sound S.code.pows (statOk_of (L := L) (fp := fp') S.stat
            fun p hp' h2 hf ↦ M.frame.stat p hp' h2 (S.fs ▸ hf)) hed
          have sSet : Seg X L fp' P sA (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) 0 :=
            seg_trans0 (adv_need _ _ _).gr (adv_put _ _).gr (seg_need g35 S.nofail)
              (seg_put S.code (Sfx.of_grows ((grows_put _ _).trans hWA'.gr) S.sfx) noJump_set fun _ ↦ by
                show L.read _ = _; rw [rd_add']; exact hed')
          obtain ⟨rS, -⟩ := sSet hscA (S.ownP M ((grows_put _ _).trans hWA'.gr))
          have hJ2 := jumpsTo_go (pc := X.entry + (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)).pc)
            (by rw [ofK_one]; exact one_ne_zero) (inK_ofK 1) hone (by rw [rd_add']; exact hed') hfp
          have rJ2 := run_jump S.code (Sfx.of_grows hWA'.gr S.sfx) hJ2 (S.ownPut M hWA'.gr)
          refine ⟨_, _, ((((r1.trans rJ).trans hrz).trans rS).trans rJ2).congrD
            (by rw [evDems_preInK hoz]; simp), fun op ↦ ?_,
            Or.inr ⟨⟨_, by rw [he']; rfl⟩, (at_reg rfl).mpr (by rw [hpcR, hpcB]; rfl), hsc1⟩⟩
          have h1 := hb' op
          have h2 := heffA op
          have h0' := ew op
          have h3 : spanC sA sA' op = spanC sA (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) op +
              spanC (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) sA' op :=
            spanC_trans ((adv_need _ _ _).trans (adv_put _ _)).gr (grows_put _ _) op
          have e6 : spanC P1 (put (.jump (cl cv) bd fp) P1) op = spanC P1 st2 op := rfl
          have e7 : spanC (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) (put (.jump one ed fp)
            (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA))) op =
            spanC (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) sA' op := rfl
          dsimp only
          simp only [Pi.add_apply, Pi.zero_apply]
          omega
    · simp only [h0, ↓reduceIte] at hw
      have hon : Memory.walk σ (n0 :: n) ≠ .stuck := fun h ↦ ho (by rw [← hw, h]; rfl)
      have IH := hn (open1 sF) cE (pre ++ [.inK cv]) post (Memory.walk σ (n0 :: n)) rfl hon
        (by rw [hes, ← hw, pre_evs hon]; simp) (fun e v h ↦ hret _ v (by rw [← hw, h]; rfl))
        gEb hnm2 (by rw [hqB]; exact hWB) (by rw [hqB]; exact hokB)
      rw [hqB] at IH
      obtain ⟨-, gB, rB⟩ := IH
      subst hw
      refine ⟨fun e he ↦ ?_, ?_, ?_⟩
      · obtain ⟨e', -, rfl⟩ := pre_fall he
        have := hnm2.mono e'
        rwa [List.append_assoc] at this
      · rw [pre_evs hon]
        show Good j st _ (Ev.inK cv :: (Memory.walk σ (n0 :: n)).evs)
        exact (show Good j st _ (Memory.walk σ (n0 :: n)).evs from gB.mono (fun x hx ↦ a2.may x hx)
          fun x hx ↦ mayLe_join2_right _ _ _ x (aBX.may x hx))
      · intro P Dk κ L fp' kfps hdr ck M hsc r0 hr0
        rw [at_of_chain (p := (st, c)) hch hr0]
        obtain ⟨hsc1, r1, hbd, hfp, hcv, hK⟩ := head L fp' kfps hdr ck M hsc hio (gP1 gS2R hW)
        have hJ := jumpsTo_go (pc := X.entry + P1.pc) h0 hK hcv hbd hfp
        have rJ := run_jump S.code (hsJ gS2R hW) hJ (S.ownPut M (gS2R.trans hW.gr))
        obtain ⟨r, cn, hrn, hbn, hdn⟩ := rB L fp' kfps hdr ck M hsc1 _ ((at_reg rfl).mpr rfl)
        have hreg : reg X fp' (open1 sF).pc = ⟨addressOfIndex (X.entry + tB), addressOfIndex fp'⟩ := by
          rw [hpcF]; rfl
        rw [hreg, calls_inK] at hrn
        refine ⟨r, _, ((r1.trans rJ).trans hrn).congrD (by rw [evDems_preInK hon]; rfl), fun op ↦ ?_, ?_⟩
        · have e1 := heff2 op
          have e4 := hbn op
          have e6 := e5 op
          have e7 := heffB op
          have e8 : Eff cE (open1 sF) op = c2.cnt.f op := by
            rw [eff_base (by rw [hpcF, ← hpcA']; exact le_refl _) op]; rfl
          rw [pre_evs hon, show pre ++ ([Ev.inK cv] ++ (Memory.walk σ (n0 :: n)).evs) =
            pre ++ [Ev.inK cv] ++ (Memory.walk σ (n0 :: n)).evs by simp]
          rw [hcl1] at e4
          have e9 : spanC P1 (put (.jump (cl cv) bd fp) P1) op = spanC P1 st2 op := rfl
          have ew : cost1 q.acs σ (.ite cv z (n0 :: n)) op = costW q.acs σ (n0 :: n) op := by
            simp [cost1, h0]
          dsimp only at e4 ⊢
          simp only [Pi.add_apply]
          omega
        · rcases hdn with hd | ⟨⟨e', he'⟩, hr, -⟩
          · exact Or.inl ⟨hd.1, Or.inl (pre_ret (done_ret eB hWB S.nofail hd.2) _)⟩
          · exact Or.inr ⟨⟨_, by rw [he']; rfl⟩, (at_reg rfl).mpr (by rw [hpcR]; exact (at_reg pB).mp hr), hsc1⟩

end

end
end LeanVM.Guest.Emit
