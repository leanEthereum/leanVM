module

public import LeanVM.Compiler.Check.Moded.Hints
public import LeanVM.Guest.Compiled.Cpl.ModedAt

/-! # The sites of a function, in one walk

`loopB` and `tablesB` list a function's call sites, dispatches, closing calls and jump tables, five walks that append
lists, and `keyCallsB` tests its calls. `sitesB` tests each where it is met. A chain's table asks its bound only, so the slots are walked at the
dispatches alone. -/

namespace LeanVM.Compiler.ModedWalk

open LeanVM.Core LeanVM.Compiler LeanVM.Compiler.Complete LeanVM.Guest LeanVM.Guest.Compiled LeanVM.Guest.Compiled.Cpl
  GuestPiece

@[expose] public section

variable (pC : CallSite → Bool) (pD : List FnId → Cell → Cell → ℕ → Bool) (pG : FnId → Bool) (pK : ℕ → ℕ → Bool)

mutual
/-- The sites of a statement pass their tests: `pC` a call, `pD` a dispatch with its table's first slot, `pG` a closing
call's callee, `pK` a chain's table, its first slot and its length. -/
def sitesS : PStmt → Bool
  | .op _ _ => true
  | .ite _ _ _ _ zero _ _ _ nonzero => and (sitesB zero) (sitesB nonzero)
  | .chain _ _ _ _ _ _ firsts stages => sitesT stages firsts
  | .call _ c => pC c
  | .loopNext _ callee _ _ _ _ _ _ => pG callee
  | .dispatch _ callees nfp _ x _ _ _ first _ _ => pD callees nfp x first
  | .ret _ _ => true
  | .halt _ _ _ => true

/-- `sitesS` of a block. -/
def sitesB : List PStmt → Bool
  | [] => true
  | x :: xs => and (sitesS x) (sitesB xs)

/-- `sitesS` of a stage's arms. -/
def sitesA : List (List PStmt) → Bool
  | [] => true
  | a :: as => and (sitesB a) (sitesA as)

/-- `sitesS` of a chain's stages, their tables' first slots `fs`. -/
def sitesT : List (List (List PStmt)) → List ℕ → Bool
  | [], _ => true
  | a :: as, fs => and (pK (fs.headD 0) a.length) (and (sitesA a) (sitesT as fs.tail))
end

section sound

set_option linter.unusedSectionVars false

variable {pC pD pG pK} {qD : List FnId × Cell × Cell → Bool} {qT : ℕ × List (Option FnId) → Bool}

/-- What `sitesS` shows of what it walked. -/
def Sites (pC : CallSite → Bool) (qD : List FnId × Cell × Cell → Bool) (pG : FnId → Bool)
    (qT : ℕ × List (Option FnId) → Bool) (c : List CallSite) (d : List (List FnId × Cell × Cell)) (g : List FnId)
    (t : List (ℕ × List (Option FnId))) : Prop :=
  c.all pC = true ∧ d.all qD = true ∧ g.all pG = true ∧ t.all qT = true

theorem Sites.nil : Sites pC qD pG qT [] [] [] [] := ⟨rfl, rfl, rfl, rfl⟩

theorem Sites.append {c c' d d' g g' t t'} (h : Sites pC qD pG qT c d g t) (h' : Sites pC qD pG qT c' d' g' t') :
    Sites pC qD pG qT (c ++ c') (d ++ d') (g ++ g') (t ++ t') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := h'
  exact ⟨by rw [List.all_append, h1, k1]; rfl, by rw [List.all_append, h2, k2]; rfl,
    by rw [List.all_append, h3, k3]; rfl, by rw [List.all_append, h4, k4]; rfl⟩

variable (hD : ∀ cs n x f, pD cs n x f = true → qD (cs, n, x) = true ∧ qT (f, cs.map some) = true)
  (hK : ∀ f n, pK f n = true → qT (f, List.replicate n none) = true)

include hD hK

mutual
theorem sitesS_ok : ∀ (x : PStmt), sitesS pC pD pG pK x = true →
    Sites pC qD pG qT (callSites [x]) (dispatchSites [x]) (loopNexts [x]) (tablesOf [x])
  | .op _ _, _ => by simpa [callSites, dispatchSites, loopNexts, tablesOf] using Sites.nil
  | .ret _ _, _ => by simpa [callSites, dispatchSites, loopNexts, tablesOf] using Sites.nil
  | .halt _ _ _, _ => by simpa [callSites, dispatchSites, loopNexts, tablesOf] using Sites.nil
  | .call _ c, h => ⟨by simpa [callSites] using (show pC c = true from h), by simp [dispatchSites],
      by simp [loopNexts], by simp [tablesOf]⟩
  | .loopNext _ callee _ _ _ _ _ _, h => ⟨by simp [callSites], by simp [dispatchSites],
      by simpa [loopNexts] using (show pG callee = true from h), by simp [tablesOf]⟩
  | .dispatch _ callees nfp _ x _ _ _ first _ _, h => by
      obtain ⟨h1, h2⟩ := hD _ _ _ _ h
      exact ⟨by simp [callSites], by simpa [dispatchSites] using h1, by simp [loopNexts], by simpa [tablesOf] using h2⟩
  | .ite _ _ _ _ zero _ _ _ nonzero, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      simpa [callSites, dispatchSites, loopNexts, tablesOf] using (sitesB_ok zero h1).append (sitesB_ok nonzero h2)
  | .chain _ _ _ _ _ _ firsts stages, h => by
      simpa [callSites, dispatchSites, loopNexts, tablesOf] using sitesT_ok stages firsts h

theorem sitesB_ok : ∀ (b : List PStmt), sitesB pC pD pG pK b = true →
    Sites pC qD pG qT (callSites b) (dispatchSites b) (loopNexts b) (tablesOf b)
  | [], _ => by simpa [callSites, dispatchSites, loopNexts, tablesOf] using Sites.nil
  | x :: xs, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have := (sitesS_ok x h1).append (sitesB_ok xs h2)
      cases x <;> simpa [callSites, dispatchSites, loopNexts, tablesOf] using this

theorem sitesA_ok : ∀ (as : List (List PStmt)), sitesA pC pD pG pK as = true →
    Sites pC qD pG qT (callSitesArms as) (dispatchSitesArms as) (loopNextsArms as) (tablesArms as)
  | [], _ => by simpa [callSitesArms, dispatchSitesArms, loopNextsArms, tablesArms] using Sites.nil
  | a :: as, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      simpa [callSitesArms, dispatchSitesArms, loopNextsArms, tablesArms] using
        (sitesB_ok a h1).append (sitesA_ok as h2)

theorem sitesT_ok : ∀ (ss : List (List (List PStmt))) (fs : List ℕ), sitesT pC pD pG pK ss fs = true →
    Sites pC qD pG qT (callSitesStages ss) (dispatchSitesStages ss) (loopNextsStages ss) (tablesStages fs ss)
  | [], _, _ => by simpa [callSitesStages, dispatchSitesStages, loopNextsStages, tablesStages] using Sites.nil
  | a :: as, fs, h => by
      obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨k1, k2, k3, k4⟩ := (sitesA_ok a h1).append (sitesT_ok as fs.tail h2)
      refine ⟨by simpa [callSitesStages] using k1, by simpa [dispatchSitesStages] using k2,
        by simpa [loopNextsStages] using k3, ?_⟩
      rw [tablesStages, List.all_cons, hK _ _ h0, k4]; rfl
end

omit hD hK in
mutual
/-- The calls `sitesS` walked are those `ok` allows, if its tests ask it. -/
theorem sitesS_calls {ok : Option Cell → FnId → Bool} (hC : ∀ c, pC c = true → ok (some c.oc) c.callee = true)
    (hG : ∀ g, pG g = true → ok none g = true) (hD : ∀ cs n x f, pD cs n x f = true → cs.all (ok none) = true) :
    ∀ (x : PStmt), sitesS pC pD pG pK x = true → x.callsB ok = true
  | .op _ _, _ | .ret _ _, _ | .halt _ _ _, _ => rfl
  | .call _ c, h => hC c h
  | .loopNext _ g _ _ _ _ _ _, h => hG g h
  | .dispatch .., h => hD _ _ _ _ h
  | .ite _ _ _ _ zero _ _ _ nonzero, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨sitesB_calls hC hG hD zero h1, sitesB_calls hC hG hD nonzero h2⟩
  | .chain _ _ _ _ _ _ firsts stages, h => sitesT_calls hC hG hD stages firsts h
theorem sitesB_calls {ok : Option Cell → FnId → Bool} (hC : ∀ c, pC c = true → ok (some c.oc) c.callee = true)
    (hG : ∀ g, pG g = true → ok none g = true) (hD : ∀ cs n x f, pD cs n x f = true → cs.all (ok none) = true) :
    ∀ (b : List PStmt), sitesB pC pD pG pK b = true → callsL ok b = true
  | [], _ => rfl
  | x :: xs, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨sitesS_calls hC hG hD x h1, sitesB_calls hC hG hD xs h2⟩
theorem sitesA_calls {ok : Option Cell → FnId → Bool} (hC : ∀ c, pC c = true → ok (some c.oc) c.callee = true)
    (hG : ∀ g, pG g = true → ok none g = true) (hD : ∀ cs n x f, pD cs n x f = true → cs.all (ok none) = true) :
    ∀ (as : List (List PStmt)), sitesA pC pD pG pK as = true → callsA ok as = true
  | [], _ => rfl
  | a :: as, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨sitesB_calls hC hG hD a h1, sitesA_calls hC hG hD as h2⟩
theorem sitesT_calls {ok : Option Cell → FnId → Bool} (hC : ∀ c, pC c = true → ok (some c.oc) c.callee = true)
    (hG : ∀ g, pG g = true → ok none g = true) (hD : ∀ cs n x f, pD cs n x f = true → cs.all (ok none) = true) :
    ∀ (ss : List (List (List PStmt))) (fs : List ℕ), sitesT pC pD pG pK ss fs = true → callsSg ok ss = true
  | [], _, _ => rfl
  | a :: as, fs, h => by
      obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨sitesA_calls hC hG hD a h1, sitesT_calls hC hG hD as fs.tail h2⟩
end

end sound

/-- **`loopB`, `tablesB` and `keyCallsB` in one walk**: `lps` the loop table, `body` the core body, `slots` the slots `S`
as a list, `n` of them. -/
def sitesOk (lps : Loops) (id : FnId) (loop : Bool) (body : List Stmt) (S : Slots) (slots : List KVal) (n : ℕ)
    (b : List PStmt) : Bool :=
  sitesB (fun cs => (siteOk lps body cs && cs.callee != id) && S.keys.callB id (some cs.oc) cs.callee)
    (fun cs nfp x f => ((dispatchOk lps (cs, nfp, x) && !cs.contains id) && cs.all (S.keys.callB id none)) &&
      ((Nat.ble (Nat.add f cs.length) n && S.seesRun (S.keys.fn id) f cs.length) &&
        tableSlotsFrom (slots.drop f) (cs.map some)))
    (fun g => g == id && loop) (fun f k => Nat.ble (Nat.add f k) n && S.seesRun (S.keys.fn id) f k) b

theorem tableSlotsFrom_none : ∀ (r : List KVal) (k : ℕ), k ≤ r.length → tableSlotsFrom r (List.replicate k none) = true
  | _, 0, _ => by simp [tableSlotsFrom]
  | [], k + 1, h => by simp at h
  | s :: rs, k + 1, h => by
      rw [List.replicate_succ, tableSlotsFrom, tableSlotsFrom_none rs k (by simpa using h)]; rfl

theorem of_sitesOk {lps : Loops} {tf : TracedFn} {pf : Placed} {S : Slots} {slots : List KVal} {n : ℕ}
    (hn : slots.length = n) (h : sitesOk lps tf.core.id tf.core.loop tf.core.body S slots n pf.fn.body = true) :
    loopB lps tf pf = true ∧ tablesBK S tf.core.id slots n pf.fn.body = true ∧
      keyCallsB S.keys tf.core.id pf.fn.body = true := by
  have hc := sitesB_calls (ok := S.keys.callB tf.core.id) (fun _ h => (Bool.and_eq_true_iff.mp h).2)
    (fun g h => by
      obtain rfl : g = tf.core.id := eq_of_beq (Bool.and_eq_true_iff.mp h).1
      simp [Keys.callB])
    (fun _ _ _ _ h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2) pf.fn.body h
  obtain ⟨h1, h2, h3, h4⟩ := sitesB_ok (qD := fun d => dispatchOk lps d && !d.1.contains tf.core.id)
    (qT := fun t => decide (t.1 + t.2.length ≤ n) && S.seesRun (S.keys.fn tf.core.id) t.1 t.2.length &&
      tableSlotsFrom (slots.drop t.1) t.2)
    (fun cs nfp x f h => by
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨b, c⟩ := Bool.and_eq_true_iff.mp b
      obtain ⟨b, d⟩ := Bool.and_eq_true_iff.mp b
      exact ⟨(Bool.and_eq_true_iff.mp a).1, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (by simpa using Nat.le_of_ble_eq_true b), by simpa using d⟩, c⟩⟩)
    (fun f k h => by
      obtain ⟨h, d⟩ := Bool.and_eq_true_iff.mp h
      have h : f + k ≤ n := Nat.le_of_ble_eq_true h
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simpa using h), by simpa using d⟩,
        tableSlotsFrom_none _ _ (by rw [List.length_drop]; omega)⟩)
    pf.fn.body h
  have h1' : (callSites pf.fn.body).all (fun cs => siteOk lps tf.core.body cs && cs.callee != tf.core.id) = true :=
    List.all_eq_true.mpr fun c hc => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 c hc)).1
  exact ⟨by unfold loopB; rw [h1', h2, h3]; rfl, h4, hc⟩

/-- `slotsG` has the length `sitesOk` is given. -/
theorem slots_len : slotsG.vals.toList.length = Deployed.Data.jtSlots := by
  rw [Array.length_toList]; exact slotsG_size_jt

/-- **The loop shape's sites, the jump tables and the calls**, from the walk. -/
theorem facts_of_sites {i : ℕ} {pf : Placed}
    (hs : sitesOk loopsG (guestTraced.getD i default).core.id (guestTraced.getD i default).core.loop
      (guestTraced.getD i default).core.body slotsG slotsG.vals.toList Deployed.Data.jtSlots pf.fn.body = true) :
    loopB loopsG (guestTraced.getD i default) pf = true ∧
      tablesB slotsG (guestTraced.getD i default).core.id pf.fn.body = true ∧
      keyCallsB slotsG.keys (guestTraced.getD i default).core.id pf.fn.body = true := by
  obtain ⟨h1, h2, h3⟩ := of_sitesOk slots_len hs
  rw [← slotsG_size_jt, tablesBK_eq] at h2
  exact ⟨h1, h2, h3⟩

end
end LeanVM.Compiler.ModedWalk
