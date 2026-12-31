module

public import LeanVM.Compiler.Check.Moded.Joins

/-! # What the packed walk accepts, `chkL` accepts: returns, closing calls, dispatches -/

namespace LeanVM.Compiler.ModedWalk

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Parameters

@[expose] public section

variable {E : Env} {cx : MCx} {B s : MSt} {f f' : St} {cs cs' : List Stmt} {n' pos : ℕ}

/-- The packed walk's result `ok f' cs' n'` is the walk's `o`, the next position `n`. -/
abbrev Out (B : MSt) (o : Option (MSt × List Stmt)) (n : ℕ) (f' : St) (cs' : List Stmt) (n' : ℕ) : Prop :=
    Res B o n f' cs' n'

theorem not_true_of {b : Bool} (h : b = true) : ¬ (!b) = true := by rw [h]; simp

theorem retK_ok (hE : EnvOk E cx) (h : Rel B f s) {hs one ex}
    (hk : drainK E (fun cs st => retK E pos one cs st) cs f = .ok f' cs' n') :
    Out B (chkS cx (.ret hs one) pos ex cs s) (pos + 1) f' cs' n' := by
  obtain ⟨s1, cs1, f1, h1, h2, h3⟩ := drainK_ok hE ok_ne h hk
  unfold chkS
  simp only [hE.hints, h1]
  cases cs1 with
  | nil => exact absurd h3.symm ok_ne
  | cons c cs1 =>
      cases c with
      | ret vs =>
          obtain ⟨s2, f2, h4, h5, h6⟩ := fireP_ok hE ok_ne h2 h3
          obtain ⟨h7, h6⟩ := chk_ok ok_ne h6
          simp only [band_eq, h5.S, nms_eq hE h5, Bool.and_eq_true] at h7
          have h8 := doneQ_ok hE h5 h7.2.2.2.2
          refine res_nxt ?_ h5 h6
          simp only [h4, cellsIn, h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1, h8, Bool.and_self, Bool.not_true,
            Bool.false_eq_true,
            ↓reduceIte]
      | _ => exact absurd h3.symm ok_ne

theorem haltK_ok (hE : EnvOk E cx) (h : Rel B f s) {hs one dest ex}
    (hk : drainK E (fun cs st => haltK E pos one dest cs st) cs f = .ok f' cs' n') :
    Out B (chkS cx (.halt hs one dest) pos ex cs s) (pos + 2) f' cs' n' := by
  obtain ⟨s1, cs1, f1, h1, h2, h3⟩ := drainK_ok hE ok_ne h hk
  unfold chkS
  simp only [hE.hints, h1]
  cases cs1 with
  | nil => exact absurd h3.symm ok_ne
  | cons c cs1 =>
      cases c with
      | ret vs =>
          obtain ⟨h0, h3⟩ := chk_ok ok_ne h3
          obtain ⟨s2, f2, h4, h5, h6⟩ := fireP_ok hE ok_ne h2 h3
          obtain ⟨h7, h6⟩ := chk_ok ok_ne h6
          simp only [band_eq, h5.S, nms_eq hE h5, Bool.and_eq_true] at h7
          have h8 := doneQ_ok hE h5 h7.2.2
          rw [setC_eq] at h6
          refine res_nxt (s1 := s2.add dest) ?_ (h5.ins dest) h6
          have h0 : noHints cx (pos + 1) 1 = true := noH_ok hE h0
          simp only [h0, h4, cellsIn, h7.1, h7.2.1, h8, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      | _ => exact absurd h3.symm ok_ne

theorem loopK_ok (hE : EnvOk E cx) (h : Rel B f s) {hs g nfp entry oc one args consts ex}
    (hk : drainK E (fun cs st => loopK E pos g nfp entry oc one args consts cs st) cs f = .ok f' cs' n') :
    Out B (chkS cx (.loopNext hs g nfp entry oc one args consts) pos ex cs s)
      (pos + (1 + args.length + 4)) f' cs' n' := by
  obtain ⟨s1, cs1, f1, h1, h2, h3⟩ := drainK_ok hE ok_ne h hk
  unfold chkS
  simp only [hE.hints, h1]
  cases cs1 with
  | nil => exact absurd h3.symm ok_ne
  | cons c cs1 =>
      cases c with
      | callIf cv g' as =>
          obtain ⟨h0, h3⟩ := chk_ok ok_ne h3
          obtain ⟨s2, f2, h4, h5, h6⟩ := fireP_ok hE ok_ne h2 h3
          obtain ⟨h7, h6⟩ := chk_ok ok_ne h6
          rw [setC_eq] at h6
          have h8 := h5.ins entry
          obtain ⟨h9, h6⟩ := chk_ok ok_ne h6
          simp only [band_eq, beq_eq', len_eq, Bool.and_eq_true] at h7
          have hn : cellsIn cx s2 (cv :: as) = true := by rw [← names_cons hE h5, h7.2.1, h7.2.2.1]; rfl
          have hbit : ∀ c, bit (ins f2.S entry) c = (s2.add entry).has c := h8.S
          simp only [band_eq, hbit, len_eq, Bool.and_eq_true] at h9
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h9
          have h10 := doneQ_ok hE h8 a7
          have h11 : noHints cx (pos + 1) (args.length + 4) = true := noH_ok hE a8
          obtain ⟨s3, e1, e2, e3⟩ := res_nxt (o := some (s2.add entry, cs1)) rfl h8 h6
          refine ⟨s3, ?_, e2, by rw [e3, len_eq]; change pos + (args.length + 5) = _; omega⟩
          rw [← e1]
          have e4 : (g' == g && cellsIn cx s2 (cv :: as) && as.length == args.length) = true := by
            rw [h7.1, hn, h7.2.2.2]; rfl
          have e5 : ((args.zipIdx.all fun q => (consts.lookup q.2).isSome ||
            ((s2.add entry).has q.1 && (s2.add entry).has one)) &&
              (s2.add entry).has nfp && (s2.add entry).has one && (s2.add entry).has 0 && (s2.add entry).has 1 &&
              (s2.add entry).has oc && bufsDone cx (s2.add entry)) = true := by
            rw [a1, a2, a3, a4, a5, a6, h10]; rfl
          simp only [h11, h0, h4, e4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ite_eq_right (not_true_of e5)
      | _ => exact absurd h3.symm ok_ne

theorem dispK_ok (hE : EnvOk E cx) (h : Rel B f s) {hs gs nfp back x entry one a0 args rets ex}
    (hk : drainK E (fun cs st => dispK E pos gs nfp back x entry one args rets cs st) cs f = .ok f' cs' n') :
    Out B (chkS cx (.dispatch hs gs nfp back x entry one a0 args rets) pos ex cs s)
      (pos + (args.length + 6 + rets.length)) f' cs' n' := by
  obtain ⟨s1, cs1, f1, h1, h2, h3⟩ := drainK_ok hE ok_ne h hk
  unfold chkS
  simp only [hE.hints, h1]
  cases cs1 with
  | nil => exact absurd h3.symm ok_ne
  | cons c cs1 =>
      cases c with
      | dispatch xv fs as rs =>
          obtain ⟨s2, f2, h4, h5, h6⟩ := fireP_ok hE ok_ne h2 h3
          obtain ⟨b1, h6⟩ := chk_ok ok_ne h6
          rw [setC_eq, natSeqK_eq] at h6
          obtain ⟨s3, f3, h7, r3, h6⟩ := storesK_ok (res := .allocFrameSel nfp x gs) hE ok_ne (h5.ins back)
            (fun hh => hh) (fun {f1 s1} r hb => need_of ((r.S x).symm.trans hb)) h6
          have h7 : storesSt cx (s2.add back) (ModedWalk.hk E (pos + 1)) (.allocFrameSel nfp x gs) nfp back args =
            _ := h7
          obtain ⟨b2, h6⟩ := chk_ok ok_ne h6
          rw [setC_eq, putS_eq, putH_eq] at h6
          simp only [band_eq, beq_eq', len_eq, nms_eq hE h5, cZip_eq hE, cell_eq hE, Bool.and_eq_true] at b1
          obtain ⟨c1, c2, c3, c4, c5, c6⟩ := b1
          simp only [band_eq, Bool.and_eq_true, len_eq, r3.S] at b2
          have d2 : noHints cx (pos + 2) (args.length + 4 + rets.length) = true := by
            have := noH_ok hE b2.2.2
            change noHints cx (pos + 2) (args.length + (4 + rets.length)) = true at this
            rw [← Nat.add_assoc] at this; exact this
          obtain ⟨g1, g2, g3⟩ := nxt_ok h6
          rw [len_eq, len_eq] at g3
          subst g1 g2
          have x0 := Ext.stores s3 nfp args.length
          refine ⟨_, ?_, r3.ext ((x0.add entry).readRets nfp args.length rets) ?_ rfl ?_ ?_ rfl rfl rfl, by
            rw [g3]; change pos + (args.length + (6 + rets.length)) = _; omega⟩
          · have e4 : ((fs == gs) && isCell cx xv x && cellsIn cx s2 as && as.length == args.length &&
                rs.length == rets.length && (rs.zip rets).all fun q => isCell cx q.1 q.2) = true := by
              rw [show (fs == gs) = true from by rw [of_decide_eq_true c1]; simp, c2,
                show cellsIn cx s2 as = true from c3, c4, c5, c6]; rfl
            have e5 := Bool.and_eq_true_iff.mpr ⟨(x0.S x).mpr (Or.inl b2.1), (x0.S one).mpr (Or.inl b2.2.1)⟩
            simp only [d2, h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right (not_true_of e4), h7]
            dsimp only
            rw [ite_eq_right (not_true_of e5)]
          · intro c
            change bit (insL (ins _ entry) rets) c = true ↔ _
            rw [bit_insL, bit_ins]
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            tauto
          · intro o k
            rw [setH_H, len_eq, len_eq, bit_frame]
          · intro o k
            rw [setH_G, len_eq, len_eq, bit_frame]
      | _ => exact absurd h3.symm ok_ne

end
end LeanVM.Compiler.ModedWalk
