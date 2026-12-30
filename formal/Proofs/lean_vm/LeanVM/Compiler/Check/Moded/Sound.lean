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
          rw [ite_eq_right]
          intro hn
          rw [Bool.not_eq_true'] at hn
          exact Bool.false_ne_true (hn.symm.trans e5)
      | _ => exact absurd h3.symm ok_ne

theorem storeArgs_ok {s : MSt} {nfp : ℕ} {args : List ℕ} (h : args.all s.has = true) : storeArgs s nfp args =
    some ((List.range args.length).foldl (fun st k => st.addH nfp (2 + k)) s) := need_of h

theorem dispK_ok (hE : EnvOk E cx) (h : Rel B f s) {hs gs nfp jc x entry one sfp a0 args rets ex}
    (hk : drainK E (fun cs st => dispK E pos gs nfp jc x entry one sfp args rets cs st) cs f = .ok f' cs' n') :
    Out B (chkS cx (.dispatch hs gs nfp jc x entry one sfp a0 args rets) pos ex cs s)
      (pos + (args.length + 6 + rets.length)) f' cs' n' := by
  obtain ⟨s1, cs1, f1, h1, h2, h3⟩ := drainK_ok hE ok_ne h hk
  unfold chkS
  simp only [hE.hints, h1]
  cases cs1 with
  | nil => exact absurd h3.symm ok_ne
  | cons c cs1 =>
      cases c with
      | dispatch xv fs as rs =>
          obtain ⟨b1, h3⟩ := chk_ok ok_ne h3
          have b2 : ModedWalk.hk E pos = hintsOf E.HT pos := by unfold ModedWalk.hk; rw [ife_eq, ite_eq_left b1]
          obtain ⟨b3, h3⟩ := chk_ok ok_ne h3
          obtain ⟨s2, f2, h4, h5, h6⟩ := fireHs_ok hE ok_ne h2 h3
          obtain ⟨b4, h6⟩ := chk_ok ok_ne h6
          rw [putRes_eq, setC_eq] at h6
          have r1 := (h5.setRes true).ins nfp
          obtain ⟨b5, h6⟩ := chk_ok ok_ne h6
          rw [setC_eq] at h6
          have r2 := r1.ins jc
          obtain ⟨b6, h6⟩ := chk_ok ok_ne h6
          rw [setC_eq, putS_eq, putH_eq] at h6
          simp only [band_eq, beq_eq', len_eq, nms_eq hE r1, cZip_eq hE, cell_eq hE, allS r1, Bool.and_eq_true] at b5
          obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := b5
          simp only [band_eq, Bool.and_eq_true, len_eq] at b6
          have d1 : (({ s2 with res := true } : MSt).add nfp |>.add jc).has one = true := (r2.S one).symm.trans b6.1
          have d2 : noHints cx (pos + 1) (args.length + 5 + rets.length) = true := by
            have := noH_ok hE b6.2
            change noHints cx (pos + 1) (args.length + (5 + rets.length)) = true at this
            rw [← Nat.add_assoc] at this; exact this
          have b4' : s2.has x = true := (h5.S x).symm.trans b4
          have hD : fireHD cx s1 (ModedWalk.hk E pos) nfp x = some (({ s2 with res := true } : MSt).add nfp) := by
            unfold fireHD
            rw [b2, h4]
            exact need_of b4'
          obtain ⟨g1, g2, g3⟩ := nxt_ok h6
          rw [len_eq, len_eq] at g3
          subst g1 g2
          let S0 := (({ s2 with res := true } : MSt).add nfp)
          have c8 : S0.has sfp = true := (r1.S sfp).symm.trans c8
          have x0 := (Ext.refl S0).foldAddH nfp 2 (List.range args.length)
          -- The callee's own pointer, then the return registers.
          have x1 := ((x0.addH nfp (2 + args.length + rets.length)).addH nfp 1).add jc |>.addH nfp 0
          have x2 := (x1.add entry).readRets nfp args.length rets 0
          have hSl : ∀ o k, (o = nfp ∧ k < 3 + (args.length + rets.length)) ↔
              (((((False ∨ (o = nfp ∧ ∃ j ∈ List.range args.length, k = 2 + j)) ∨
                (o = nfp ∧ k = 2 + args.length + rets.length)) ∨ (o = nfp ∧ k = 1)) ∨ (o = nfp ∧ k = 0)) ∨
                  (o = nfp ∧ 2 + args.length + 0 ≤ k ∧ k < 2 + args.length + 0 + rets.length)) := by
            intro o k
            simp only [List.mem_range, false_or]
            constructor
            · rintro ⟨rfl, hk⟩
              by_cases k0 : k = 0
              · exact Or.inl (Or.inr ⟨rfl, k0⟩)
              by_cases k1 : k = 1
              · exact Or.inl (Or.inl (Or.inr ⟨rfl, k1⟩))
              by_cases k2 : k < 2 + args.length
              · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, k - 2, by omega, by omega⟩)))
              by_cases k3 : k = 2 + args.length + rets.length
              · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, k3⟩)))
              · exact Or.inr ⟨rfl, by omega, by omega⟩
            · rintro ((((⟨rfl, j, h1, h2⟩ | ⟨rfl, h1⟩) | ⟨rfl, h1⟩) | ⟨rfl, h1⟩) | ⟨rfl, h1, h2⟩)
              all_goals exact ⟨rfl, by omega⟩
          refine ⟨_, ?_, r1.ext x2 ?_ rfl ?_ ?_ rfl rfl rfl, by
            rw [g3]; change pos + (args.length + (6 + rets.length)) = _; omega⟩
          · have e4 : ((fs == gs) && isCell cx xv x && cellsIn cx S0 as && as.length == args.length &&
                rs.length == rets.length && (rs.zip rets).all fun q => isCell cx q.1 q.2) = true := by
              rw [show (fs == gs) = true from by rw [of_decide_eq_true c1]; simp, c2,
                show cellsIn cx S0 as = true from c3, c4, c5, c6]; rfl
            have e6 : ((List.range args.length).foldl (fun st k => st.addH nfp (2 + k)) S0).has sfp = true :=
              (x0.S sfp).mpr (Or.inl c8)
            have e5 : (x1' : MSt) → x1' =
              (((((List.range args.length).foldl (fun st k => st.addH nfp (2 + k)) S0).addH nfp
                (2 + args.length + rets.length)).addH nfp 1).add jc).addH nfp 0 →
                (x1'.has x && x1'.has one) = true := by
              intro x1' hx
              have q1 : S0.has x = true := by
                have := MSt.has_add (st := ({ s2 with res := true } : MSt)) (c := nfp) (d := x)
                exact this.mpr (Or.inr b4')
              rw [hx, (x1.S x).mpr (Or.inl q1), (x1.S one).mpr]
              · rfl
              · rcases MSt.has_add.mp d1 with rfl | hh
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl hh
            simp only [d2, b2 ▸ b3, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hD]
            rw [ite_eq_right (by
              intro hn; rw [Bool.not_eq_true'] at hn; exact Bool.false_ne_true (hn.symm.trans e4))]
            rw [storeArgs_ok (s := S0) c7]
            dsimp only
            rw [ite_eq_right (by rw [e6]; simp), ite_eq_right (by
              intro hn; rw [Bool.not_eq_true'] at hn; exact Bool.false_ne_true (hn.symm.trans (e5 _ rfl)))]
            rfl
          · intro c
            change bit (insL (ins (ins _ jc) entry) rets) c = true ↔ _
            rw [bit_insL, bit_ins, bit_ins]
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            tauto
          · intro o k
            rw [setH_H, bit_run0, len_eq, len_eq]
            exact or_congr Iff.rfl (hSl o k)
          · intro o k
            rw [setH_G, bit_run0, len_eq, len_eq]
            exact or_congr Iff.rfl (hSl o k)
      | _ => exact absurd h3.symm ok_ne

end
end LeanVM.Compiler.ModedWalk
