/-
  LeanVM.Compiler.Check.Complete.Frame.Parts

  What the check of a function gives, in parts.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Sound
public import LeanVM.Compiler.Complete.CoreHonest

/-!
# The parts of a function's check

`Checked G fn pf`: the instructions name cells of the frame, the runs whose addresses are taken are consecutive cells,
the temporaries have cells of their own, and the walk of the body returns from the state at the start. It is what
`checkC` decides (`checked_of_check`), and what the pieces of the check of a large function prove
(`Check/Complete/Pieces.lean`).
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

/-! ## The cells of the instructions -/

theorem allLt_mem {size : ℕ} : ∀ {l : List ℕ}, allLt size l = true → ∀ a ∈ l, a < size
  | [], _ => fun _ h => nomatch h
  | _ :: _, h => List.forall_mem_cons.mpr ⟨Nat.blt_eq.mp (band_iff.mp h).1, allLt_mem (band_iff.mp h).2⟩

theorem lt3_iff {size a b c : ℕ} : lt3 size a b c = true ↔ a < size ∧ b < size ∧ c < size := by
  simp only [lt3, band_iff, Nat.blt_eq]

theorem _root_.LeanVM.Compiler.Complete.OpsBelow.append {size : Nat} {a b : List LOp} (ha : OpsBelow size a)
    (hb : OpsBelow size b) : OpsBelow size (a ++ b) :=
  fun o ho => (List.mem_append.1 ho).elim (ha o) (hb o)

theorem _root_.LeanVM.Compiler.Complete.OpsBelow.nil {size : Nat} : OpsBelow size [] := fun _ h => nomatch h

theorem _root_.LeanVM.Compiler.Complete.OpsBelow.cons {size : Nat} {o : LOp} {b : List LOp}
    (ho : (∀ c k, o ≠ .set c k) → ∀ c ∈ opCells o, c < size) (hb : OpsBelow size b) : OpsBelow size (o :: b) := fun o1 h => by
  rcases List.mem_cons.1 h with rfl | h
  · exact ho
  · exact hb o1 h

theorem opB_below {size : Nat} {o : LOp} (h : opB size o = true) (hs : ∀ c k, o ≠ .set c k) :
    ∀ c ∈ opCells o, c < size := by
  intro c hc
  cases o with
  | setNextFrame => cases hc
  | set o k => exact absurd rfl (hs o k)
  | keccak =>
    simp only [opB, lt3_iff, band_iff, Nat.ble_eq, Nat.add_eq] at h
    simp only [opCells, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hc
    rcases hc with
      ((((((rfl | rfl | rfl | rfl | rfl) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) <;>
      apply Nat.lt_of_succ_le <;> omega
  | _ =>
    simp only [opB, lt3_iff] at h
    simp only [opCells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> apply Nat.lt_of_succ_le <;> omega

theorem derefs_below {size n off k : Nat} {l : List Nat} (hn : n < size) (hl : allLt size l = true) :
    OpsBelow size ((l.zipIdx k).map fun (a, i) => LOp.deref n (off + i) a) := by
  intro o ho
  obtain ⟨⟨a, i⟩, ha, rfl⟩ := List.mem_map.1 ho
  have := allLt_mem hl a (List.fst_mem_of_mem_zipIdx ha)
  simp [opCells, hn, this]

mutual
theorem stB_below {size : Nat} : ∀ {s : PStmt}, stB size s = true → ∀ p, OpsBelow size (stmtOps s p)
  | .op _ o, h, _ => .cons (opB_below h) .nil
  | .ite _ c bd sfp z hasElse ed one n, h, p => by
    simp only [stB, band_iff, lt3_iff, ife_eq] at h
    obtain ⟨⟨h1, h2, h3⟩, hz, hn⟩ := h
    refine .append (.append (.cons (by simp [opCells, h2]) (.cons (by simp [opCells, h1, h2, h3]) .nil))
      (blB_below hz _)) ?_
    cases hasElse with
    | false => exact .nil
    | true =>
      simp only [Bool.cond_true, band_iff, lt3_iff] at hn
      exact .append (.cons (by simp [opCells, hn.1]) (.cons (by simp [opCells, hn.1, h3]) .nil)) (blB_below hn.2 _)
  | .chain _ jn x entry one sfp _ sg, h, p => by
    simp only [stB, band_iff, lt3_iff] at h
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, _⟩, hs⟩ := h
    exact .append (.cons (by simp [opCells, h1]) (.cons (by simp [opCells, h2, h3])
      (.cons (by simp [opCells, h3, h4, h5]) .nil))) (sgB_below hs _)
  | .call _ c, h, p => by
    simp only [stB, band_iff, lt3_iff] at h
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ha, hr⟩ := h
    have h0 : 0 < size := by omega
    refine .append (.append ?_ (.cons (by simp [opCells, h1, h2, h3]) .nil)) (derefs_below h2 hr)
    refine .append (.append (.cons (by simp [opCells, h1]) .nil) ?_)
      (.append (.append (derefs_below h2 ha) (.cons (by simp [opCells, h2]) .nil)) ?_)
    · split
      · exact .nil
      · exact .cons (by simp [opCells, h5]) .nil
    · split
      · exact .cons (by simp [opCells, h2, h6]) (.cons (by simp [opCells, h2, h0]) .nil)
      · exact .cons (by simp [opCells, h2, h4]) (.cons (by simp [opCells, h2, h5]) .nil)
  | .loopNext _ _ nfp entry oc one args consts, h, p => by
    simp only [stB, band_iff, lt3_iff] at h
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
  | .dispatch _ _ nfp jn x entry one sfp _ args rets, h, p => by
    simp only [stB, band_iff, lt3_iff] at h
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ha, hr⟩ := h
    refine .append (.append ?_ (.cons (by simp [opCells, h1, h4, h5]) .nil)) (derefs_below h1 hr)
    exact .append (.append (derefs_below h1 ha)
        (.cons (by simp [opCells, h1]) (.cons (by simp [opCells, h1, h6]) .nil)))
      (.cons (by simp [opCells, h2]) (.cons (by simp [opCells, h1, h2]) (.cons (by simp [opCells, h3, h4]) .nil)))
  | .ret _ one, h, _ => by
    simp only [stB, lt3_iff] at h
    have h0 : 0 < size := by omega
    exact .cons (by simp [opCells, h, h0]) .nil
  | .halt _ one dest, h, _ => by
    simp only [stB, lt3_iff] at h
    exact .cons (by simp [opCells, h]) (.cons (by simp [opCells, h]) .nil)

theorem blB_below {size : Nat} : ∀ {b : List PStmt}, blB size b = true → ∀ p, OpsBelow size (blockOps b p)
  | [], _, _ => .nil
  | s :: ss, h, p => by
    simp only [blB, band_iff] at h
    exact .append (stB_below h.1 _) (blB_below h.2 _)

theorem arB_below {size : Nat} : ∀ {as : List (List PStmt)}, arB size as = true → ∀ p, OpsBelow size (armsOps as p)
  | [], _, _ => .nil
  | a :: as, h, p => by
    simp only [arB, band_iff] at h
    exact .append (blB_below h.1 _) (arB_below h.2 _)

theorem sgB_below {size : Nat} : ∀ {ss : List (List (List PStmt))}, sgB size ss = true → ∀ p,
    OpsBelow size (stagesOps ss p)
  | [], _, _ => .nil
  | s :: ss, h, p => by
    simp only [sgB, band_iff] at h
    exact .append (arB_below h.1 _) (sgB_below h.2 _)
end

/-! ## Frame addresses -/

/-- **The places of a frame address**: the run in consecutive cells of the frame from `b` on, the pointer, if shifted,
shifted by `b` from a cell of the frame. -/
def AddrPl (locs : VMap Loc) (size : ℕ) (p : V) (run : List V) : Prop :=
  ∃ b, 2 ≤ b ∧ run ≠ [] ∧ (∀ k (hk : k < run.length), locs[run[k]]? = some (.cell (b + k)) ∧ b + k < size) ∧
    ∃ l, locs[p]? = some l ∧ ∀ n s, l = .shifted n s → s = b ∧ 2 ≤ n ∧ n < size

section

variable {e : Env} {locs : VMap Loc} (hP : ∀ v l, e.P.places v = some l → locs[v]? = some l)

include hP

theorem runPl_ok : ∀ {vs : List V} {c : ℕ}, runPl e vs c = true →
    ∀ k (hk : k < vs.length), locs[vs[k]]? = some (.cell (c + k)) ∧ c + k < e.size
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | v :: vs, c, h, k, hk => by
    unfold runPl at h
    split at h
    · next n hn =>
      simp only [band_iff, Nat.beq_eq, Nat.blt_eq] at h
      obtain ⟨rfl, hs, h⟩ := h
      cases k with
      | zero => exact ⟨cellV_loc hP hn, hs⟩
      | succ k =>
        have := runPl_ok h k (Nat.lt_of_succ_lt_succ hk)
        rwa [Nat.succ_add_eq_add_succ] at this
    · cases h

theorem addrB_ok {p : V} : ∀ {run : List V}, addrB e p run = true → AddrPl locs e.size p run
  | r :: rs, h => by
    rw [addrB] at h
    split at h
    · next b hb =>
      obtain ⟨h2, h⟩ := band_iff.mp h
      obtain ⟨hr, h⟩ := band_iff.mp h
      obtain ⟨i, y, rfl, hy, hp⟩ := pl_true hP h
      refine ⟨b, Nat.le_of_ble_eq_true h2, by simp, runPl_ok hP hr, ?_⟩
      rcases hy with ⟨-, hy⟩ | ⟨hc, hy⟩ <;> refine ⟨_, hy, fun _ _ h => ?_⟩ <;> cases h
      simp only [bor_iff, band_iff, Nat.beq_eq, Nat.blt_eq] at hp
      obtain ⟨h3, h4, h5⟩ := hp.resolve_left (by rw [hc]; simp)
      exact ⟨h3, Nat.le_of_ble_eq_true h4, h5⟩
    · cases h

omit hP

mutual
theorem addrS_ok (hP : ∀ v l, e.P.places v = some l → locs[v]? = some l) {p : V} {run : List V} : ∀ s : Stmt,
    addrS e s = true → Atom.frameAddr p run ∈ stmtAtoms s →
    AddrPl locs e.size p run
  | .atom a, h, ha => by
    simp only [stmtAtoms, List.mem_singleton] at ha
    subst ha
    exact addrB_ok hP h
  | .ite _ z n, h, ha => by
    obtain ⟨h1, h2⟩ := band_iff.mp (by simpa only [addrS] using h)
    exact (List.mem_append.mp (by simpa only [stmtAtoms] using ha)).elim (addrL_ok hP z h1) (addrL_ok hP n h2)
  | .match_ _ arms, h, ha => addrA_ok hP arms (by simpa only [addrS] using h) (by simpa only [stmtAtoms] using ha)
  | .call _ _ _, _, ha | .callIf _ _ _, _, ha | .dispatch _ _ _ _, _, ha | .ret _, _, ha => by simp [stmtAtoms] at ha

/-- **The places of every frame address of a block.** -/
theorem addrL_ok (hP : ∀ v l, e.P.places v = some l → locs[v]? = some l) {p : V} {run : List V} :
    ∀ ss : List Stmt, addrL e ss = true → Atom.frameAddr p run ∈ blockAtoms ss →
    AddrPl locs e.size p run
  | [], _, ha => by simp [blockAtoms] at ha
  | s :: ss, h, ha => by
    obtain ⟨h1, h2⟩ := band_iff.mp (by simpa only [addrL] using h)
    exact (List.mem_append.mp (by simpa only [blockAtoms] using ha)).elim (addrS_ok hP s h1) (addrL_ok hP ss h2)

theorem addrA_ok (hP : ∀ v l, e.P.places v = some l → locs[v]? = some l) {p : V} {run : List V} :
    ∀ as : List (List Stmt), addrA e as = true →
    Atom.frameAddr p run ∈ armsAtoms as → AddrPl locs e.size p run
  | [], _, ha => by simp [armsAtoms] at ha
  | a :: as, h, ha => by
    obtain ⟨h1, h2⟩ := band_iff.mp (by simpa only [addrA] using h)
    exact (List.mem_append.mp (by simpa only [armsAtoms] using ha)).elim (addrL_ok hP a h1) (addrA_ok hP as h2)
end

end

/-! ## The start of the walk -/

/-- The temporaries `ts` have cells of the frame past the header, in the set `W1`, which has the cells of `W` too. -/
def Tmps (e : Env) (ts : List V) (W W1 : ℕ) : Prop :=
  (∀ t ∈ ts, ∃ c, cellV e t = some c ∧ 2 ≤ c ∧ c < e.size ∧ bit W1 c = true) ∧
    ∀ n, bit W n = true → bit W1 n = true

theorem Tmps.append {e : Env} {a b : List V} {W W1 W2 : ℕ} (h1 : Tmps e a W W1) (h2 : Tmps e b W1 W2) :
    Tmps e (a ++ b) W W2 :=
  ⟨fun t ht => (List.mem_append.mp ht).elim
    (fun ht => let ⟨c, a1, a2, a3, a4⟩ := h1.1 t ht; ⟨c, a1, a2, a3, h2.2 c a4⟩) (h2.1 t),
    fun n hn => h2.2 n (h1.2 n hn)⟩

theorem tmpSet_ok {e : Env} : ∀ {ts : List V} {W W1 : ℕ}, tmpSet e ts W = some W1 → Tmps e ts W W1
  | [], W, W1, h => by cases h; exact ⟨fun _ h => (nomatch h), fun _ h => h⟩
  | t :: ts, W, W1, h => by
    unfold tmpSet at h
    split at h
    · next c hc =>
      obtain ⟨hb, h⟩ := ife_some h
      obtain ⟨h1, h2⟩ := band_iff.mp hb
      rw [natSeqK_eq] at h
      refine Tmps.append (a := [t]) ⟨fun x hx => ?_, fun n hn => bit_ins.mpr (Or.inl hn)⟩ (tmpSet_ok h)
      rw [List.mem_singleton.mp hx]
      exact ⟨c, hc, Nat.le_of_ble_eq_true h1, Nat.blt_eq.mp h2, bit_ins.mpr (Or.inr rfl)⟩
    · cases h

theorem cellP_loc {locs : VMap Loc} {v : V} {n : ℕ} (h : cellP locs v = some n) : locs[v]? = some (.cell n) := by
  unfold cellP at h
  split at h
  · next hl => cases h; exact hl
  · cases h

/-- The cell the check reads is the placement's. -/
theorem Tmps.cell {e : Env} {locs : VMap Loc} (hP : ∀ v l, e.P.places v = some l → locs[v]? = some l)
    {ts : List V} {W W1 : ℕ} (h : Tmps e ts W W1) {t : V}
    (ht : t ∈ ts) {n : ℕ} (hn : cellP locs t = some n) : 2 ≤ n ∧ n < e.size ∧ bit W1 n = true := by
  obtain ⟨c, h1, h2⟩ := h.1 t ht
  have := cellV_loc hP h1
  rw [cellP_loc hn] at this
  cases this
  exact h2

/-- **The state at the start**: the parameters are in their cells, and the frame's own pointer in the one after the
return cells, but in `main`. -/
theorem initC_ok {e : Env} {I : Inst} (hO : InstOK e I) {params : List V} {W : ℕ} {st : CSt}
    (hT : Tmps e I.tmps header W) (h : initC e params W = some st) :
    ∃ Φ, Inv e I st Φ ∧ (∀ v ∈ params, Good I Φ v) ∧ (e.id ≠ 1 → Φ (2 + e.nargs + e.nrets) = some I.fpw) := by
  have hE := hO.toEnvOK
  have i0 : Inv e I ⟨W, 0, 0, 0, []⟩ fun _ => none := by
    refine ⟨fun _ _ h => (nomatch h), fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n x hn _ => ?_,
      fun p hp => (nomatch hp)⟩
    · rcases hn with hn | ⟨t, ht, hc⟩
      · refine hT.2 n ?_
        obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
        all_goals decide
      · exact (hT.cell hE.P ht hc).2.2
    all_goals rw [bit_zero] at hn; cases hn
  unfold initC at h
  split at h
  · next st1 h1 =>
    obtain ⟨Φ1, -, i1, g1, -⟩ := putRun_ok hO (Through.nil I) i0 h1
    rcases ife_cases h with ⟨hm, h⟩ | ⟨-, h⟩
    · cases h
      exact ⟨Φ1, i1, g1, fun hne => absurd (Nat.eq_of_beq_eq_true hm) hne⟩
    · rw [natSeqK_eq] at h
      obtain ⟨Φ2, l2, i2, h2⟩ := defC_ok hE i1 (x := .selfFp) _ (fun _ _ h => h) h
      exact ⟨Φ2, i2, fun v hv => (g1 v hv).mono l2, fun _ => by rw [Nat.add_assoc]; exact h2⟩
  · cases h

/-! ## The check -/

/-- **The placed function `pf` of `fn`, of `rets` return cells, is accepted**, given `G`. -/
structure Checked (G : Given) (fn : Core.Fn) (rets : ℕ) (pf : PFn) : Prop where
  two : 2 ≤ pf.frameSize
  below : OpsBelow pf.frameSize (blockOps pf.body 0)
  addr : addrL (envOf G fn rets pf) fn.body = true
  walk : ∃ W st, Tmps (envOf G fn rets pf) (Stmt.tmpsList fn.body) header W ∧
    initC (envOf G fn rets pf) fn.params W = some st ∧ Walks (envOf G fn rets pf) fn.body st pf.body .ret

theorem ret_of : ∀ {r : Option Res}, retB r = true → r = some .ret
  | some .ret, _ => rfl
  | some (.fall _ _), h | none, h => by cases h

/-- **`checkC` accepts only accepted functions.** -/
theorem checked_of_check {G : Given} {fn : Core.Fn} {rets : ℕ} {pf : PFn} (h : checkC G fn rets pf = true) :
    Checked G fn rets pf := by
  unfold checkC at h
  simp only [band_iff] at h
  obtain ⟨h1, h2, h3, h⟩ := h
  refine ⟨Nat.le_of_ble_eq_true h1, blB_below h2 0, h3, ?_⟩
  split at h
  · next W hW =>
    split at h
    · next st hst => exact ⟨W, st, tmpSet_ok hW, hst, ckL_ok _ _ _ _ (ret_of h)⟩
    · cases h
  · cases h

end
end LeanVM.Compiler.CheckC
