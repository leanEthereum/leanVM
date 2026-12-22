/-
  LeanVM.Compiler.Check.Complete.Fast.PassF

  The fast passes beside the walk.
-/

module

public import LeanVM.Compiler.Check.Complete.Fast.WalkF

/-!
# The passes over a function

What `checkF` does beside the walk, each against its counterpart in `checkC`: the cells of the instructions
(`blB_below`), the frame addresses (`addrL_eq`), the temporaries' cells (`tmpSet_rel`), the parameters (`initP_rel`,
`initSelf_rel`).
-/

namespace LeanVM.Compiler.CheckC.Fast

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

/-! ## The cells of the instructions -/

theorem allLt_mem {size : Nat} : ∀ {l : List Nat}, allLt size l = true → ∀ a ∈ l, a < size
  | [], _ => fun _ h => nomatch h
  | b :: l, h => by
    have h' : ife (Nat.blt b size) (allLt size l) false = true := h
    rw [ife_eq, Bool.cond_false_right, Bool.and_eq_true, Nat.blt_eq] at h'
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h'.1
    · exact allLt_mem h'.2 a ha

theorem lt3_iff {size a b c : Nat} : lt3 size a b c = true ↔ a < size ∧ b < size ∧ c < size := by
  simp only [lt3, ife_eq, Bool.cond_false_right, Bool.and_eq_true, Nat.blt_eq]

theorem allB_iff {α : Type} {p : α → Bool} : ∀ {l : List α}, allB p l = true ↔ ∀ a ∈ l, p a = true
  | [] => by simp [allB]
  | a :: l => by simp [allB, allB_iff (l := l)]

/-- The cells of the instructions are below `size`. -/
def Below (size : Nat) (ops : List LOp) : Prop := ∀ o ∈ ops, ∀ c ∈ opCells o, c < size

theorem belowB_iff {size : Nat} {ops : List LOp} : belowB size ops = true ↔ Below size ops := by
  simp only [belowB, allB_iff, Nat.blt_eq, Below]

theorem Below.append {size : Nat} {a b : List LOp} (ha : Below size a) (hb : Below size b) : Below size (a ++ b) :=
  fun o ho => (List.mem_append.1 ho).elim (ha o) (hb o)

theorem Below.nil {size : Nat} : Below size [] := fun _ h => nomatch h

theorem Below.cons {size : Nat} {o : LOp} {b : List LOp} (ho : ∀ c ∈ opCells o, c < size) (hb : Below size b) :
    Below size (o :: b) := fun o1 h => by
  rcases List.mem_cons.1 h with rfl | h
  · exact ho
  · exact hb o1 h

theorem opB_below {size : Nat} {o : LOp} (h : opB size o = true) : ∀ c ∈ opCells o, c < size := by
  intro c hc
  cases o with
  | setNextFrame => cases hc
  | set o _ =>
    rw [opB, Nat.blt_eq] at h
    rw [List.mem_singleton.1 hc]; exact h
  | keccak =>
    simp only [opB, lt3_iff, band_eq, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
    simp only [opCells, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hc
    rcases hc with
      ((((((rfl | rfl | rfl | rfl | rfl) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) <;>
      apply Nat.lt_of_succ_le <;> omega
  | _ =>
    simp only [opB, lt3_iff] at h
    simp only [opCells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> apply Nat.lt_of_succ_le <;> omega

theorem derefs_below {size n off k : Nat} {l : List Nat} (hn : n < size) (hl : allLt size l = true) :
    Below size ((l.zipIdx k).map fun (a, i) => LOp.deref n (off + i) a .cell) := by
  intro o ho
  obtain ⟨⟨a, i⟩, ha, rfl⟩ := List.mem_map.1 ho
  have := allLt_mem hl a (List.fst_mem_of_mem_zipIdx ha)
  simp [opCells, hn, this]

mutual
theorem stB_below {size : Nat} : ∀ {s : PStmt}, stB size s = true → ∀ p, Below size (stmtOps s p)
  | .op _ o, h, _ => .cons (opB_below h) .nil
  | .ite _ c bd sfp z hasElse ed one n, h, p => by
    simp only [stB, band_eq, Bool.and_eq_true, lt3_iff, ife_eq] at h
    obtain ⟨⟨h1, h2, h3⟩, hz, hn⟩ := h
    refine .append (.append (.cons (by simp [opCells, h2]) (.cons (by simp [opCells, h1, h2, h3]) .nil))
      (blB_below hz _)) ?_
    cases hasElse with
    | false => exact .nil
    | true =>
      simp only [Bool.cond_true, Bool.and_eq_true, lt3_iff] at hn
      exact .append (.cons (by simp [opCells, hn.1]) (.cons (by simp [opCells, hn.1, h3]) .nil)) (blB_below hn.2 _)
  | .chain _ jn x entry one sfp _ sg, h, p => by
    simp only [stB, band_eq, Bool.and_eq_true, lt3_iff] at h
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, _⟩, hs⟩ := h
    exact .append (.cons (by simp [opCells, h1]) (.cons (by simp [opCells, h2, h3])
      (.cons (by simp [opCells, h3, h4, h5]) .nil))) (sgB_below hs _)
  | .call _ c, h, p => by
    simp only [stB, band_eq, Bool.and_eq_true, lt3_iff, Nat.blt_eq] at h
    obtain ⟨⟨h1, h2, h3⟩, h4, ha, hr⟩ := h
    have h0 : 0 < size := by omega
    refine .append (.append ?_ (.cons (by simp [opCells, h1, h2, h3]) .nil)) (derefs_below h2 hr)
    refine .append (.cons (by simp [opCells, h1]) .nil) (.append (.append (derefs_below h2 ha) ?_) ?_)
    · split
      · exact .cons (by simp [opCells, h2]) .nil
      · exact .nil
    · split <;> exact .cons (by simp [opCells, h2, h4, h0]) (.cons (by simp [opCells, h2, h0]) .nil)
  | .loopNext _ _ nfp entry oc one args consts, h, p => by
    simp only [stB, band_eq, Bool.and_eq_true, lt3_iff] at h
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, _⟩, ha⟩ := h
    have h0 : 0 < size := by omega
    refine .append (.append (.append (.cons (by simp [opCells, h2]) .nil) ?_) ?_)
      (.cons (by simp [opCells, h1, h2, h3]) .nil)
    · intro o ho
      obtain ⟨⟨a, i⟩, hi, rfl⟩ := List.mem_map.1 ho
      have := allLt_mem ha a (List.fst_mem_of_mem_zipIdx hi)
      unfold nextArg
      dsimp only
      split <;> simp [opCells, h4, this]
    · exact .cons (by simp [opCells, h1, h4]) (.cons (by simp [opCells, h4, h5])
        (.cons (by simp [opCells, h4, h0]) .nil))
  | .dispatch _ _ nfp jn x entry one _ args rets, h, p => by
    simp only [stB, band_eq, Bool.and_eq_true, lt3_iff] at h
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ha, hr⟩ := h
    have h0 : 0 < size := by omega
    refine .append (.append ?_ (.cons (by simp [opCells, h1, h4, h5]) .nil)) (derefs_below h1 hr)
    exact .append (.append (derefs_below h1 ha) (.cons (by simp [opCells, h1, h0]) .nil))
      (.cons (by simp [opCells, h2]) (.cons (by simp [opCells, h1, h2]) (.cons (by simp [opCells, h3, h4]) .nil)))
  | .ret _ one, h, _ => by
    simp only [stB, lt3_iff] at h
    have h0 : 0 < size := by omega
    exact .cons (by simp [opCells, h, h0]) .nil
  | .halt _ one dest, h, _ => by
    simp only [stB, lt3_iff] at h
    exact .cons (by simp [opCells, h]) (.cons (by simp [opCells, h]) .nil)

theorem blB_below {size : Nat} : ∀ {b : List PStmt}, blB size b = true → ∀ p, Below size (blockOps b p)
  | [], _, _ => .nil
  | s :: ss, h, p => by
    simp only [blB, ife_eq, Bool.cond_false_right, Bool.and_eq_true] at h
    exact .append (stB_below h.1 _) (blB_below h.2 _)

theorem arB_below {size : Nat} : ∀ {as : List (List PStmt)}, arB size as = true → ∀ p, Below size (armsOps as p)
  | [], _, _ => .nil
  | a :: as, h, p => by
    simp only [arB, ife_eq, Bool.cond_false_right, Bool.and_eq_true] at h
    exact .append (blB_below h.1 _) (arB_below h.2 _)

theorem sgB_below {size : Nat} : ∀ {ss : List (List (List PStmt))}, sgB size ss = true → ∀ p,
    Below size (stagesOps ss p)
  | [], _, _ => .nil
  | s :: ss, h, p => by
    simp only [sgB, ife_eq, Bool.cond_false_right, Bool.and_eq_true] at h
    exact .append (arB_below h.1 _) (sgB_below h.2 _)
end

/-! ## Frame addresses -/

theorem runPl_eq (e : FEnv) : ∀ (vs : List V) (c : Nat), runPl e vs c = CheckC.runPl e.env vs c
  | [], _ => rfl
  | v :: vs, c => by
    rw [runPl, CheckC.runPl, cellV_eq]
    simp only [band_eq, runPl_eq e vs]
    rfl

theorem addrB_eq (e : FEnv) (p : V) : ∀ run : List V, addrB e p run = CheckC.addrB e.env p run
  | [] => rfl
  | r :: rs => by
    rw [addrB, CheckC.addrB, cellV_eq]
    simp only [band_eq, runPl_eq e (r :: rs)]
    rfl

mutual
theorem addrS_eq (e : FEnv) : ∀ s : Stmt, addrS e s = CheckC.addrS e.env s
  | .atom a => by cases a <;> first | rfl | exact addrB_eq e _ _
  | .ite _ z n => by rw [addrS, CheckC.addrS, band_eq, addrL_eq e z, addrL_eq e n]
  | .match_ _ arms => addrA_eq e arms
  | .call _ _ _ | .callIf _ _ _ | .dispatch _ _ _ _ | .ret _ => rfl

theorem addrL_eq (e : FEnv) : ∀ ss : List Stmt, addrL e ss = CheckC.addrL e.env ss
  | [] => rfl
  | s :: ss => by rw [addrL, CheckC.addrL, band_eq, addrS_eq e s, addrL_eq e ss]

theorem addrA_eq (e : FEnv) : ∀ as : List (List Stmt), addrA e as = CheckC.addrA e.env as
  | [] => rfl
  | a :: as => by rw [addrA, CheckC.addrA, band_eq, addrL_eq e a, addrA_eq e as]
end

/-! ## The first state -/

theorem tmpSet_rel (e : FEnv) : ∀ {ts : List V} {W W1 : Nat}, tmpSet e ts W = some W1 →
    CheckC.tmpSet e.env ts (W >>> 64) = some (W1 >>> 64)
  | [], _, _, h => by cases h; rfl
  | t :: ts, W, W1, h => by
    rw [tmpSet, cellV_eq] at h
    rw [CheckC.tmpSet]
    cases hc : CheckC.cellV e.env t with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      simp only [ife_eq, band_eq] at h ⊢
      change (bif Nat.ble 2 c && Nat.blt c e.env.size then _ else _) = _ at h
      cases hb : Nat.ble 2 c && Nat.blt c e.env.size with
      | false => rw [hb] at h; cases h
      | true =>
        rw [hb] at h
        rw [Bool.cond_true, ← sh_ins]
        exact tmpSet_rel e h

theorem initP_rel (e : FEnv) : ∀ {vs : List V} {c : Nat} {f f1 : FSt} {s : CSt}, Rel f s →
    initP e vs c f = some f1 → ∃ s1, CheckC.initP e.env vs c s = some s1 ∧ Rel f1 s1
  | [], _, _, _, _, hr, h => by cases h; exact ⟨_, rfl, hr⟩
  | v :: vs, c, f, f1, s, hr, h => by
    rw [initP, cellV_eq] at h
    rw [CheckC.initP]
    cases hc : CheckC.cellV e.env v with
    | none => rw [hc] at h; cases h
    | some n =>
      rw [hc] at h
      simp only [ife_eq, band_eq, canon_eq, hr.fr] at h ⊢
      cases hb : Nat.beq n c && (CheckC.canon v && CheckC.fr e.env s c) with
      | false => rw [hb] at h; cases h
      | true =>
        rw [hb] at h
        exact initP_rel e ((hr.wr c).know v) h

theorem initSelf_rel (e : FEnv) {f f1 : FSt} {s : CSt} (hr : Rel f s) (h : initSelf e f = some f1) :
    ∃ s1, CheckC.initSelf e.env s = some s1 ∧ Rel f1 s1 := by
  simp only [initSelf, ife_eq, hr.fr] at h
  unfold CheckC.initSelf
  change (bif e.env.reg e.env.id then bif CheckC.fr e.env s (2 + e.env.nargs) then _ else _ else _) = _ at h
  cases hb : e.env.reg e.env.id with
  | false => rw [hb] at h; cases h; exact ⟨_, rfl, hr⟩
  | true =>
    rw [hb, Bool.cond_true] at h
    cases hc : CheckC.fr e.env s (2 + e.env.nargs) with
    | false => rw [hc] at h; cases h
    | true => rw [hc] at h; cases h; exact ⟨_, rfl, (hr.wr _).df _ _⟩

end
end LeanVM.Compiler.CheckC.Fast
