/-
  LeanVM.Guest.CoreMode.HeapLocLoop

  A loop helper the lean heap check accepts meets the heap check's interface (`HeapCSpec`).
-/

module

import LeanVM.Guest.CoreMode.HeapLocSound
public import LeanVM.Guest.CoreMode.HeapLocPre
public import LeanVM.Guest.Memory.LoopPath
public import LeanVM.Guest.CoreMode.HeapLocWit
public import LeanVM.Guest.CoreMode.HeapCSpec
import LeanVM.Guest.CoreMode.HeapLocReads
import LeanVM.Guest.CoreMode.HeapLocFact
import LeanVM.Guest.CoreMode.HeapLocSpec
import LeanVM.Guest.CoreMode.HeapCRet
import LeanVM.Parameters.Field
import Mathlib.Tactic.Ring

/-!
# `okLoop` meets `HeapCSpec`

A loop helper's body ends `callIf c f (i' :: ps)` then `ret []`, its termination fact `(counter, end)`
(`okLoop_shape`). Its walk is an accepted body's (`reads_of`, `good_of`, the termination fact at the parameters'
values by `loop_term`); at its `ret`, the items meet each own guarantee point, run, pointer fact and pointer run
(`steps_loopRet`, `LoopNeed`): at the parameters, at the exit slots (`exitSlot`: the end, parameter `1`, replaced by
the next counter `i'`) for one not over the counter, or, a run `[counter, end)` over a base not over the counter, at
its cell at the counter (`ctrC`). On the path (`Res.loop_tail`): not entered, the next counter is the end, so the exit
slots are the parameters; entered, the tail call guarantees each one not over the counter at the parameters, and the
run from the next counter (`loop_post`). `okLoop_spec`: `HeapCSpec`.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq PowTree)

@[expose] public noncomputable section

/-! ## The shape -/

variable {T : Tabs} {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}

/-- **A loop helper's tail as `lpOf` reads it**: the termination fact `(counter, ei)`, the body ending in a
conditional call on `V.n ip` first, then `ret []`. -/
theorem lpOf_spec {ip : ℕ} {ei : CIdx} (h : lpOf f H = some (ip, ei)) :
    H.sig.term = [(.val 0, ei)] ∧ ∃ c g as rest, f.body.reverse = .ret [] :: .callIf c g (V.n ip :: as) :: rest := by
  unfold lpOf at h
  rw [last2_eq] at h
  unfold last2S at h
  split at h
  · rename_i ei' c g i' as ht hb
    obtain ⟨k, hk, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    split at hb
    · rename_i b a rest hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨ht, c, g, as, rest, by rw [hr, vnum_eq hk]⟩
    · cases hb
  · cases h

/-- **The shape of a loop helper `okLoop` accepts**: its parameters `V.n 0 :: prest`, its body without the tail
followed by `callIf c f (V.n ip :: prest)` and `ret []`, its termination fact `(counter, ei)`, at least two parameters
when the end is parameter `1`. -/
theorem okLoop_shape (h : okLoop T pows sigOf f H n ends I = true) :
    ∃ ip ei endc c prest, lpOf f H = some (ip, ei) ∧ endOf ei = some endc ∧
      loopShape f endc = some (loopBody f) ∧ f.params = V.n 0 :: prest ∧
      f.body = loopBody f ++ [.callIf c f.id (V.n ip :: prest), .ret []] ∧ H.sig.term = [(.val 0, ei)] ∧
      (ei = .val 1 → prest ≠ []) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨ip, ei, endc, hlp, hend, hsh⟩, -⟩ := okLoop_parts h
  obtain ⟨pre, hpre⟩ := Option.isSome_iff_exists.mp hsh
  obtain ⟨c, i', p0, prest, hps, hb, -, -, x, y, -, hxy⟩ := loopShape_spec hpre
  have hpb : pre = loopBody f := by simp [loopBody, hb]
  rw [hpb] at hpre hb
  obtain ⟨hterm, c', g', as, rest, hrev⟩ := lpOf_spec hlp
  rw [hb] at hrev
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq, Stmt.callIf.injEq] at hrev
  obtain ⟨-, ⟨-, -, rfl, -⟩, -⟩ := hrev
  have hpar := okLoop_params h
  rw [hps, List.length_cons, List.range_succ_eq_map, List.map_cons, List.cons.injEq] at hpar
  refine ⟨ip, ei, endc, c, prest, hlp, hend, hpre, by rw [hps, hpar.1], hb, hterm, fun he1 hp ↦ ?_⟩
  subst he1 hp
  obtain rfl : endc = none := by simpa [endOf] using hend.symm
  rcases hxy with ⟨-, hz⟩ | ⟨-, hz⟩ <;> simp [isEnd] at hz

/-! ## The return's items -/

/-- A run's cell at the counter: its base times slot `0` to its stride. -/
def ctrC (r : CRun) : CCell := ⟨(0, r.stride) :: r.base.bases, r.base.off⟩

/-- **What a loop helper's return items give** in `W` at the slots' words `wp` (the parameters) and `wx` (the exit
slots): each guarantee point, run, pointer fact and pointer run at the parameters, or, the end parameter `1` and it
not over the counter, at the exit slots, or a run `[counter, end)` over a base not over the counter, at its cell at
the counter (`ctrC`). -/
def LoopNeed (W : K → Prop) (rd : Reader) (wp wx : ℕ → E) (ei : CIdx) (cu : Cur) : Prop :=
  (∀ y ∈ cu.pa, W (y.addrW wp) ∨ (ei = .val 1 ∧ noSlot0 y = true ∧ W (y.addrW wx))) ∧
  (∀ r ∈ cu.ra, r.F W wp ∨ (ei = .val 1 ∧ noSlot0R r = true ∧ r.F W wx) ∨
    (r.lo = .val 0 ∧ r.hi = ei ∧ noSlot0 r.base = true ∧ W ((ctrC r).addrW wp))) ∧
  (∀ y ∈ cu.pp, (∀ x, PtrSet rd (y.1.addrW wp) y.2 x → W x) ∨
    (ei = .val 1 ∧ noSlot0 y.1 = true ∧ ∀ x, PtrSet rd (y.1.addrW wx) y.2 x → W x)) ∧
  ∀ y ∈ cu.qa, (∀ a, y.1.Set wp a → ∀ x, PtrSet rd a y.2 x → W x) ∨
    (ei = .val 1 ∧ noSlot0R y.1 = true ∧ ∀ a, y.1.Set wx a → ∀ x, PtrSet rd a y.2 x → W x) ∨
    (y.1.lo = .val 0 ∧ y.1.hi = ei ∧ noSlot0 y.1.base = true ∧ ∀ x, PtrSet rd ((ctrC y.1).addrW wp) y.2 x → W x)

variable {g : G} {S : Sem} {q : ℕ}

/-- **A loop helper's return items meet its guarantees** (`LoopNeed`), all taken by the end. -/
theorem steps_loopRet (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr}
    (hpo : PathOk g S fs) {ip : ℕ} {ei : CIdx} (hlp : g.lp = some (ip, ei)) {wp wx : ℕ → E}
    (hslp : SlotOk S.σ (retSlot g.m []) wp) (hslx : SlotOk S.σ (exitSlot g.m ip) wx) {vs : List V} {c : Ctx}
    {pp : List Fr} : ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur},
      Steps g q (some (.ret vs)) c pp fs L cn cu ex cnE cuE → (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) →
      cuE.done = true → LoopNeed (S.W q) S.rd wp wx ei cu
  | _, _, _, _, _, _, .nil _ _, _, hd => by
    obtain ⟨h1, h2, h3, h4⟩ := Cur.done_spec hd
    unfold LoopNeed
    rw [h1, h2, h3, h4]
    exact ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  | _, cn, cu, _, _, cuE, .cons (x := x) (cn1 := cn1) (cu1 := cu1) (ex1 := ex1) ho hst, hI, hd => by
    have hx := hI _ (List.mem_cons_self ..)
    have hI' : ∀ y ∈ _, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
    have ih := steps_loopRet h0 hp hG hpo hlp hslp hslx hst hI' hd
    have hob := steps_obl h0 hp hG hpo hst (gd_zero S) hI'
    have keep : cu1 = cu → LoopNeed (S.W q) S.rd wp wx ei cu := fun he ↦ he ▸ ih
    cases one_view ho with
    | stmt _ _ _ hss h =>
      cases hss
      cases stmtItem_view h with
      | ret _ hl => rw [hlp] at hl; cases hl
      | loopRet _ hl hv =>
        rw [hlp] at hl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl)
        cases hv with
        | @pt s' pa sl e hpa hk _ _ hs he =>
          rw [Cur.setPa_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨fun y hy ↦ ?_, ihr, ihp, ihq⟩
          rw [hpa] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · rcases hs with rfl | ⟨he1, hn, rfl⟩
            · exact .inl (pt_need h0 hG hslp hx.1 hx.2 hk he hob)
            · exact .inr ⟨he1, hn, pt_need h0 hG hslx hx.1 hx.2 hk he hob⟩
          · exact iha y hy
        | @run s' ra sl e hpa hra hk _ hs he =>
          rw [Cur.setRa_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨iha, fun y hy ↦ ?_, ihp, ihq⟩
          rw [hra] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · rcases hs with rfl | ⟨he1, hn, rfl⟩
            · exact .inl (run_need h0 hG hslp hx.1 hx.2 hk he hob)
            · exact .inr (.inl ⟨he1, hn, run_need h0 hG hslx hx.1 hx.2 hk he hob⟩)
          · exact ihr y hy
        | @acc s' ra e hpa hra hk _ _ hlo hhi hnb he =>
          rw [Cur.setRa_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨iha, fun y hy ↦ ?_, ihp, ihq⟩
          rw [hra] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact .inr (.inr ⟨hlo, hhi, hnb, pt_need h0 hG hslp hx.1 hx.2 hk he hob⟩)
          · exact ihr y hy
        | @pf s' offs pp' sl e hpa hra hpp hk hZ hs he =>
          rw [Cur.setPp_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨iha, ihr, fun y hy ↦ ?_, ihq⟩
          rw [hpp] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · rcases hs with rfl | ⟨he1, hn, rfl⟩
            · exact .inl (pf_need h0 hG hslp hx.1 hx.2 hk he hZ hob)
            · exact .inr ⟨he1, hn, pf_need h0 hG hslx hx.1 hx.2 hk he hZ hob⟩
          · exact ihp y hy
        | @q s' offs qa' sl e hpa hra hpp hqa hk _ hs he =>
          rw [Cur.setQa_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨iha, ihr, ihp, fun y hy ↦ ?_⟩
          rw [hqa] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · rcases hs with rfl | ⟨he1, hn, rfl⟩
            · exact .inl (q_need h0 hG hslp hx.1 hx.2 hk he hob)
            · exact .inr (.inl ⟨he1, hn, q_need h0 hG hslx hx.1 hx.2 hk he hob⟩)
          · exact ihq y hy
        | @accQ s' offs qa' e hpa hra hpp hqa hk hZ hlv hlo hhi hnb he =>
          rw [Cur.setQa_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨iha, ihr, ihp, fun y hy ↦ ?_⟩
          rw [hqa] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact .inr (.inr ⟨hlo, hhi, hnb,
              pf_need h0 hG hslp hx.1 hx.2 hk (by rw [Nat.mod_eq_of_lt hlv]; exact he) hZ hob⟩)
          · exact ihq y hy
      | load h1 => cases h1
      | loadW h1 => cases h1
      | loadE h1 => cases h1
      | log2 h1 => cases h1
      | mul h1 => cases h1
      | copy h1 => rcases h1 with h1 | h1 <;> cases h1
      | const h1 => cases h1
      | add h1 => cases h1
      | hint h1 => cases h1
      | call h1 => cases h1
      | callIf h1 => cases h1
    | _ => exact keep rfl

/-! ## The path at the tail -/

/-- **A loop helper's guarantees at return**: given its return items' (`LoopNeed`, in `W₀ ⊆ W`) at the parameters'
words `ws` and the exit slots, on its path: not entered (`σ c = 0`), the next counter is the end, so the exit slots
are the parameters; entered, the tail call's guarantees at its words `ws'` (`hcall`) give each one not over the
counter at the parameters, and a run `[counter, end)` past its cell at the counter. -/
theorem loop_post {σ : Val} {rd : Reader} {W₀ W : K → Prop} (hW : ∀ x, W₀ x → W x) {ws ws' : List E} {ip : ℕ}
    {ei : CIdx} {cu : Cur} (hn : LoopNeed W₀ rd (slotW ws) (Function.update (slotW ws) 1 (vw σ ip)) ei cu)
    (hne : ∀ b, b ≠ 0 → slotW ws' b = slotW ws b) (hs0 : slotW ws' 0 = vw σ ip)
    (hi' : vw σ ip = slotW ws 0 * ofK (addressOfIndex 1)) (hei : noSlot0I ei = true) {c : E}
    (hexit : c = 0 → vw σ ip = (idxC ei).valW (slotW ws))
    (hcall : c ≠ 0 → ∀ x, SigSet cu.pa cu.ra ws' x ∨ PtrSigSet rd cu.pp cu.qa ws' x → W x) :
    SigOk W cu.pa cu.ra ws ∧ PtrOk W rd cu.pp cu.qa ws := by
  have hwx : c = 0 → ei = .val 1 → Function.update (slotW ws) 1 (vw σ ip) = slotW ws := fun h0 he1 ↦ by
    rw [Function.update_eq_self_iff, hexit h0, he1, idxC, valW_baseC]
  have hacc : ∀ r : CRun, r.lo = .val 0 → r.hi = ei → noSlot0 r.base = true → ∀ a, r.Set (slotW ws) a →
      a = (ctrC r).addrW (slotW ws) ∨ (c ≠ 0 ∧ r.Set (slotW ws') a) := by
    rintro r hlo hhi hnb _ ⟨ylo, yhi, j, hylo, hyhi, h3, h4, rfl⟩
    rw [hlo, idxC, valW_baseC] at hylo
    rw [hhi] at hyhi
    have hcap := (rep_spec hyhi).1
    rcases Nat.eq_or_lt_of_le h3 with rfl | h3
    · left
      simp only [CCell.addrW, ctrC, CCell.valW, prodW]
      rw [(rep_spec hylo).2, ← ofK_pow]
      simp only [addressOfIndex, ← pow_mul]
      ring_nf
    · by_cases h0 : c = 0
      · rw [← hexit h0, hi', rep_succ hylo (by omega), Option.some.injEq] at hyhi
        omega
      · refine .inr ⟨h0, ylo + 1, yhi, j, ?_, ?_, by omega, h4, ?_⟩
        · rw [hlo, idxC, valW_baseC, hs0, hi']
          exact rep_succ hylo (by omega)
        · rw [hhi, idx_noSlot0 hei hne]
          exact hyhi
        · rw [valW_noSlot0 hnb hne]
  obtain ⟨hpa, hra, hpp, hqa⟩ := hn
  refine ⟨⟨fun y hy ↦ ?_, fun r hr ↦ ?_⟩, ?_⟩
  · rcases hpa y hy with h1 | ⟨he1, hns, h1⟩
    · exact hW _ h1
    · by_cases h0 : c = 0
      · rw [hwx h0 he1] at h1
        exact hW _ h1
      · refine hcall h0 _ (.inl (.inl ⟨y, hy, ?_⟩))
        rw [CCell.addrW, CCell.addrW, valW_noSlot0 hns hne]
  · rcases hra r hr with h1 | ⟨he1, hns, h1⟩ | ⟨hlo, hhi, hnb, h1⟩
    · exact fun x hx ↦ hW _ (h1 x hx)
    · by_cases h0 : c = 0
      · rw [hwx h0 he1] at h1
        exact fun x hx ↦ hW _ (h1 x hx)
      · exact fun x hx ↦ hcall h0 x (.inl (.inr ⟨r, hr, (set_noSlot0 hns hne).mpr hx⟩))
    · intro x hx
      rcases hacc r hlo hhi hnb x hx with rfl | ⟨h0, hx⟩
      exacts [hW _ h1, hcall h0 _ (.inl (.inr ⟨r, hr, hx⟩))]
  · rintro x (⟨y, hy, hx⟩ | ⟨y, hy, a, ha, hx⟩)
    · rcases hpp y hy with h1 | ⟨he1, hns, h1⟩
      · exact hW _ (h1 x hx)
      · by_cases h0 : c = 0
        · rw [hwx h0 he1] at h1
          exact hW _ (h1 x hx)
        · refine hcall h0 x (.inr (.inl ⟨y, hy, ?_⟩))
          rwa [CCell.addrW, valW_noSlot0 hns hne]
    · rcases hqa y hy with h1 | ⟨he1, hns, h1⟩ | ⟨hlo, hhi, hnb, h1⟩
      · exact hW _ (h1 a ha x hx)
      · by_cases h0 : c = 0
        · rw [hwx h0 he1] at h1
          exact hW _ (h1 a ha x hx)
        · exact hcall h0 x (.inr (.inr ⟨y, hy, a, (set_noSlot0 hns hne).mpr ha, hx⟩))
      · rcases hacc y.1 hlo hhi hnb a ha with rfl | ⟨h0, ha⟩
        exacts [hW _ (h1 x hx), hcall h0 x (.inr (.inr ⟨y, hy, a, ha, hx⟩))]

/-! ## The spec -/

/-- The end is not over the counter. -/
theorem noSlot0_end {ei : CIdx} {endc : Option ℕ} (h : endOf ei = some endc) : noSlot0I ei = true := by
  cases ei with
  | num => rfl
  | val v =>
    rcases v with _ | v
    · simp [endOf] at h
    · rfl
  | mono => simp [endOf] at h

/-- The end's word at the parameters' words: a constant, or parameter `1`. -/
theorem endVal_eq {σ : Val} {p0 : V} {prest : List V} (hps : f.params = p0 :: prest) {ei : CIdx}
    {endc : Option ℕ} (hend : endOf ei = some endc) :
    Res.endVal σ f endc = (idxC ei).valW (slotW (f.params.map σ)) := by
  cases ei with
  | num k =>
    obtain rfl : endc = some k := by simpa [endOf] using hend.symm
    rw [idxC, valW_const]; rfl
  | val v =>
    obtain ⟨rfl, rfl⟩ : v = 1 ∧ endc = none := by
      rcases v with _ | _ | v <;> simp [endOf] at hend ⊢
      exact hend.symm
    simp only [Res.endVal, idxC, valW_baseC, hps]
    rcases prest with _ | ⟨p1, _⟩ <;> rfl
  | mono => simp [endOf] at hend

/-- **The termination fact at the parameters' values** from the entry's, at their words. -/
theorem loop_term (h : okLoop T pows sigOf f H n ends I = true) {σ : Val} (hE : EntryF H (f.params.map σ)) :
    ∀ p ∈ H.sig.term, LtF (vw σ) (idxC p.1) (idxC p.2) := by
  obtain ⟨-, ei, endc, -, prest, -, hend, -, hps, -, hterm, hp1⟩ := okLoop_shape h
  have hs : ∀ b < f.params.length, slotW (f.params.map σ) b = vw σ b := fun b hb ↦ by
    rw [okLoop_params h, List.map_map]; exact slotW_params hb
  have hei : (idxC ei).valW (slotW (f.params.map σ)) = (idxC ei).valW (vw σ) := by
    cases ei with
    | num => rfl
    | val v =>
      obtain rfl : v = 1 := by rcases v with _ | _ | v <;> simp [endOf] at hend ⊢
      rw [idxC, valW_baseC, valW_baseC, hs 1]
      rcases prest with _ | ⟨_, _⟩
      · exact absurd rfl (hp1 rfl)
      · simp [hps]
    | mono => simp [endOf] at hend
  have h0 : (idxC (.val 0)).valW (slotW (f.params.map σ)) = (idxC (.val 0)).valW (vw σ) := by
    rw [idxC, valW_baseC, valW_baseC, hs 0 (by simp [hps])]
  intro p hp
  obtain ⟨ya, yb, h1, h2, h3⟩ := hE p hp
  rw [hterm, List.mem_singleton] at hp
  subst hp
  exact ⟨ya, yb, by rw [← h0]; exact h1, by rw [← hei]; exact h2, h3⟩

/-- **The guarantees at return of a loop helper `okLoop` accepts**, every call having its callee's returned words:
its return items' (`steps_loopRet`) on its path (`loop_post`). -/
theorem loop_ret_ok (h : okLoop T pows sigOf f H n ends I = true) (hpw : pows.Ok) (hself : sigOf f.id = H.sig)
    {rd : Reader} {σ : Val} {es : List Ev} {vs : List V} (hw : Memory.walk σ f.body = .ret es vs)
    (hh : ∀ e ∈ es, e.Holds rd σ) (hE : EntryF H (f.params.map σ)) (hres : ResF H σ) (hgw : GwOk H.sig rd σ)
    (hM : ∀ e ∈ es, EvM sigOf rd σ e) :
    (PostOkC sigOf H rd σ (f.params.map σ) es vs ∧ (H.fas = [] → PostOkW sigOf H rd σ (f.params.map σ) es vs)) ∧
      RetMOk H.sig (f.params.map σ) (vs.map σ) ∧ RetVOk rd H.sig (f.params.map σ ++ vs.map σ) ∧
      RetEqOk H.sig (f.params.map σ ++ vs.map σ) := by
  obtain ⟨ip, ei, endc, c, prest, hlp, hend, hs, hps, hb, -, -⟩ := okLoop_shape h
  obtain ⟨-, W, hW0⟩ := okLoop_wk h
  obtain ⟨-, -, hfa, -, -, hrm, hpv, hre, hpq, he, -⟩ := okLoop_parts h
  obtain ⟨ht, hp, -⟩ := entryOk_parts he
  obtain ⟨h0, -, -⟩ := tabsOk_parts ht
  obtain ⟨rfl, es1, -, hes, hi', hc⟩ := Res.loop_tail hs hps hb hw hh
  have hw' : Memory.walk σ (bodyC H.dups f.body) = .ret es [] := by rw [walk_bodyC]; exact hw
  obtain ⟨q, c', hat, hr⟩ := walk_ret ⟨sizeL (bodyC H.dups f.body), 1048575, 0⟩ 0 _ hw'
  have hm : (semOf sigOf H rd σ f).HM q := fun e he ↦ hM e (by
    have h' : e ∈ (Memory.walk σ (bodyC H.dups f.body)).evs := before_sub he
    rwa [hw'] at h')
  have hG := good_of (R := []) W hW0 he (okLoop_params h) hpw (loop_term h hE) (semOf_ok hw hh) hres nofun nofun hgw
    hr hm
  obtain ⟨pp, fs, L, cnE, cuE, hin, hst, hI, hfin⟩ := pos_steps W hat
  have hpo : PathOk (gOf T pows sigOf f H) (semOf sigOf H rd σ f) fs := ⟨pathG_ok nofun hin hr, hres⟩
  have hlp' : (gOf T pows sigOf f H).lp = some (ip, ei) := hlp
  simp only [fin, hlp', loopFin, Bool.and_eq_true, List.isEmpty_iff] at hfin
  obtain ⟨hd, hpn, hprn⟩ := hfin
  replace hpn : H.sig.postN = [] := hpn
  replace hprn : H.sig.postRN = [] := hprn
  have hcu : curOf (gOf T pows sigOf f H) (.ret []) =
      ⟨H.sig.post, H.sig.postR, [], 0, [], 0, [], 0, H.sig.postP, H.sig.postPR, [], 0, [], 0⟩ := by
    simp only [curOf, hlp']; rfl
  rw [hcu] at hst
  have hws : f.params.map σ = (List.range f.params.length).map (vw σ) := by
    conv_lhs => rw [okLoop_params h]
    rw [List.map_map]; rfl
  have hslp := slotOk_ret σ f.params.length []
  rw [List.map_nil, List.append_nil, ← hws] at hslp
  have hslx := slotOk_exit σ f.params.length ip
  rw [← hws] at hslx
  have hn := steps_loopRet (g := gOf T pows sigOf f H) h0 hp hG hpo hlp' hslp hslx hst hI hd
  have hws0 : f.params.map σ = σ (V.n 0) :: prest.map σ := by rw [hps, List.map_cons]
  have hcall : σ c ≠ 0 → ∀ x, SigSet H.sig.post H.sig.postR ((V.n ip :: prest).map σ) x ∨
      PtrSigSet rd H.sig.postP H.sig.postPR ((V.n ip :: prest).map σ) x →
      WrittenC sigOf H rd σ (f.params.map σ) es x := fun h0 x hx ↦
    .inr ⟨.call f.id (V.n ip :: prest) [], by simp [hes, h0], by
      simp only [EvW, hself, List.append_nil]
      exact hx.imp_right .inl⟩
  have key := loop_post (fun x hx ↦ wAt_ret hw' q (hx.resolve_right fun h ↦ noFAX hfa h.2)) hn (fun b hb ↦ by
      rw [hws0]
      cases b
      exacts [absurd rfl hb, rfl]) rfl (by rw [hws0]; exact hi')
    (noSlot0_end hend) (c := σ c)
    (fun h0 ↦ (endVal_eq hps hend).symm ▸ hi'.trans (Res.char2_eq (by rw [← hc, h0]))) hcall
  have hq : ∀ {ws : List E} x, ¬QSet rd H.sig.postQ ws x := fun x hx ↦ by
    rw [hpq] at hx
    obtain ⟨_, h, _⟩ := hx
    cases h
  have hnn : ∀ {W' : K → Prop}, SigOk W' H.sig.postN H.sig.postRN (H.sig.nv.map (vw σ)) := by
    rw [hpn, hprn]; exact ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  obtain ⟨hsig, hptr⟩ := key
  simp only [PostOkC, PostOkW, List.map_nil, List.append_nil]
  refine ⟨⟨⟨hsig.mono fun _ ↦ .inl, fun x hx ↦ .inl (hptr x hx), fun x hx ↦ (hq x hx).elim, hnn⟩,
    fun _ ↦ ⟨hsig, hptr, fun x hx ↦ (hq x hx).elim, hnn⟩⟩,
    fun k c hkc ↦ ?_, fun i m him ↦ ?_, fun p hp' ↦ ?_⟩
  · rw [hrm] at hkc; cases hkc
  · rw [hpv] at him; cases him
  · rw [hre] at hp'; cases hp'

/-- **`HeapCSpec` from `okLoop`.** -/
theorem okLoop_spec (h : okLoop T pows sigOf f H n ends I = true) : HeapCSpec pows sigOf f H := by
  obtain ⟨-, W, hW0⟩ := okLoop_wk h
  obtain ⟨-, -, -, -, -, hrm, hpv, hre, hpq, he, -⟩ := okLoop_parts h
  refine ⟨okLoop_params h, fun _ _ ↦ ⟨hrm, hpv, hre, hpq⟩, fun hpw hself _ _ _ _ hw hh hE hres _ hgw ↦
    ⟨reads_of (R := []) W he hw hres nofun fun _ hr hm ↦
      good_of (R := []) W hW0 he (okLoop_params h) hpw (loop_term h hE) (semOf_ok hw hh) hres nofun nofun hgw hr hm,
      fun hM ↦ loop_ret_ok h hpw hself hw hh hE hres hgw hM⟩⟩

/-- **`HeapCSpec` from `okLoopD`**: the loop with its dispatches as matches meets it (`okLoop_spec`), and walks as
the function (`walk_dispL`). -/
theorem okLoopD_spec (h : okLoopD T pows sigOf f H n ends I = true) : HeapCSpec pows sigOf f H := by
  have h' := okLoop_spec (f := dispF f) h
  exact ⟨h'.params, h'.loop, fun hpw hs σ _ _ _ hw ↦ h'.sound hpw hs ((walk_dispL σ f.body).trans hw)⟩

end

end LeanVM.Guest.CoreMode.HLoc
