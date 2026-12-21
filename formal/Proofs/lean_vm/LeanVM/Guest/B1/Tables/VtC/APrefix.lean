/-
  LeanVM.Guest.B1.Tables.VtC.APrefix

  `verify_tables`' statements before its first tail round evaluate alike on every memory holding
  the words they read and every oracle agreeing below the tail rounds' returns.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.AOracle
public import LeanVM.Guest.B1.Tables.VtC.Agree
public import LeanVM.Guest.B1.Tables.VtC.Hon
public import LeanVM.Guest.Memory.LowDef
import Mathlib.Data.List.GetD
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# The prefix, on any memory holding its words

`ev_append`, `ev_congr_w`: the evaluator over a concatenation, and on two oracles agreeing below
the checker's bound. `vtEvA`, `vtEvRestL`: the evaluation list of `vtPreA` (values `17 ..< bfs0@1`) and of
the rest. `vt_prefix_agree`: on two memories agreeing where the prefix loads and two oracles
agreeing below `bfs0@1`, the valuations agree at every value below `bfs0@1` but the range checks' reads.

`VtHonest.linP`: what the prefix reads: the caller's buffers and the own buffers but the round
records. `VtHonest.σS`: the prefix's valuation at frame pointer `fp`, on some memory holding them
(`vt_σS_agree`: every such memory gives it). `flatCalls_congr`: valuations agreeing on the calls'
values set up the same frames.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)

@[expose] public section

/-! ## The evaluator -/

theorem ev_append (rd : Reader) (w : ℕ → E) : ∀ (l : List E) (A B : List Stmt),
    ev rd w l (A ++ B) = ev rd w (ev rd w l A) B
  | _, [], _ => rfl
  | l, s :: A, B => ev_append rd w (l ++ newS rd w l s) A B

/-- A statement's words read the oracle only at their own positions. -/
theorem newS_congr (rd : Reader) {w w' : ℕ → E} (l : List E) (s : Stmt)
    (h : ∀ j < (newS rd w l s).length, w (l.length + j) = w' (l.length + j)) :
    newS rd w l s = newS rd w' l s := by
  cases s with
  | atom a =>
    cases a with
    | keccak ins outs f =>
      simp only [newS, newA, List.length_map, List.length_range] at h ⊢
      exact List.map_congr_left fun j hj ↦ by rw [h j (List.mem_range.mp hj)]
    | frameAddr p r =>
      simp only [newS, newA, List.length_singleton] at h ⊢
      simpa using h 0 Nat.zero_lt_one
    | hint hk =>
      cases hk with
      | witness n dst =>
        cases dst
        · simp only [newS, newA, orc, List.length_map, List.length_range] at h ⊢
          exact List.map_congr_left fun j hj ↦ by rw [h j (List.mem_range.mp hj)]
        · rfl
      | bits v a b dst =>
        cases dst
        · simp only [newS, newA, orc, List.length_map, List.length_range] at h ⊢
          exact List.map_congr_left fun j hj ↦ by rw [h j (List.mem_range.mp hj)]
        · rfl
      | bitsExp v a dst =>
        cases dst
        · simp only [newS, newA, orc, List.length_map, List.length_range] at h ⊢
          exact List.map_congr_left fun j hj ↦ by rw [h j (List.mem_range.mp hj)]
        · rfl
      | digitsExp v nb nd db st sc dst =>
        cases dst
        · simp only [newS, newA, orc, List.length_map, List.length_range] at h ⊢
          exact List.map_congr_left fun j hj ↦ by rw [h j (List.mem_range.mp hj)]
        · rfl
      | windowsExp v st wd ct dst =>
        cases dst
        · simp only [newS, newA, orc, List.length_map, List.length_range] at h ⊢
          exact List.map_congr_left fun j hj ↦ by rw [h j (List.mem_range.mp hj)]
        · rfl
      | log2Ceil b a f dst =>
        simp only [newS, newA, List.length_singleton] at h ⊢
        simpa using h 0 Nat.zero_lt_one
      | alloc d n =>
        simp only [newS, newA, List.length_singleton] at h ⊢
        simpa using h 0 Nat.zero_lt_one
      | allocDyn d n =>
        simp only [newS, newA, List.length_singleton] at h ⊢
        simpa using h 0 Nat.zero_lt_one
      | _ => rfl
    | _ => rfl
  | call f a r =>
    simp only [newS, orc, List.length_map, List.length_range] at h ⊢
    exact List.map_congr_left fun j hj ↦ by rw [h j (List.mem_range.mp hj)]
  | dispatch x f a r =>
    simp only [newS, orc, List.length_map, List.length_range] at h ⊢
    exact List.map_congr_left fun j hj ↦ by rw [h j (List.mem_range.mp hj)]
  | _ => rfl

/-- **The evaluator on two oracles agreeing below the checker's bound.** -/
theorem ev_congr_w (rd : Reader) {w w' : ℕ → E} : ∀ (ss : List Stmt) (l : List E) {c' : ℕ},
    chk l.length ss = some c' → (∀ i < c', w i = w' i) → ev rd w l ss = ev rd w' l ss
  | [], _, _, _, _ => rfl
  | s :: ss, l, c', h, hw => by
    simp only [chk] at h
    split at h
    · rename_i c1 hc1
      obtain ⟨hl1, -, -⟩ := stepS rd w l hc1
      have h' : chk (l ++ newS rd w l s).length ss = some c' := by rw [hl1]; exact h
      obtain ⟨hlen, ⟨m, hm⟩, -⟩ := ev_spec rd w ss _ h'
      have hc : c1 ≤ c' := by
        have := congrArg List.length hm
        rw [hlen, List.length_append, hl1] at this
        omega
      have hn : newS rd w l s = newS rd w' l s := newS_congr rd l s fun j hj ↦
        hw _ (by rw [List.length_append] at hl1; omega)
      show ev rd w (l ++ newS rd w l s) ss = ev rd w' (l ++ newS rd w' l s) ss
      rw [← hn]
      exact ev_congr_w rd ss _ h' hw
    · exact absurd h (by simp)

/-- Every value a statement of a checked list names is below the checker's bound. -/
theorem chk_vals : ∀ (ss : List Stmt) {c c' : ℕ}, chk c ss = some c' → ∀ s ∈ ss, ∀ v ∈ s.vals, v.idx < c'
  | [], _, _, _, s, hs => by cases hs
  | s :: ss, c, c', h, t, ht => by
    simp only [chk] at h
    split at h
    · rename_i c1 hc1
      have hle : c1 ≤ c' := by
        obtain ⟨hlen, ⟨m, hm⟩, -⟩ := ev_spec (fun _ ↦ none) (fun _ ↦ 0) ss (List.replicate c1 0)
          (by simpa using h)
        have := congrArg List.length hm
        simp only [List.length_append, List.length_replicate] at this
        omega
      rcases List.mem_cons.mp ht with rfl | ht
      · intro v hv
        have := (stepS (fun _ ↦ none) (fun _ ↦ 0) (List.replicate c 0) (by simpa using hc1)).2.1 v hv
        omega
      · exact chk_vals ss h t ht
    · exact absurd h (by simp)

/-! ## The prefix -/

theorem flatIte_append : ∀ (A B : List Stmt), flatIte (A ++ B) = flatIte A ++ flatIte B
  | [], _ => rfl
  | s :: A, B => by
    cases s with
    | ite c z n => simp [flatIte, flatIte_append A B]
    | _ => simp [flatIte, flatIte_append A B]

/-- The evaluation list of `vtPreA`. -/
noncomputable def vtEvA : List Stmt := (flatIte vtPreA).map fixNe

/-- The evaluation list of `vtPreB`. -/
noncomputable def vtEvRestL : List Stmt := (flatIte vtPreB).map fixNe

theorem vtEvL_split : vtEvL = vtEvA ++ vtEvRestL := by
  rw [vtEvL, vtEvA, vtEvRestL, ← List.map_append, ← flatIte_append, vtPreA, vtPreB, List.take_append_drop]

theorem vtA_chk : chk 17 vtEvA = some (val% «verify_tables» "bfs0@1") := by unfold vtEvA vtPreA; decide +kernel

theorem chk_append : ∀ (c : ℕ) (A B : List Stmt), chk c (A ++ B) = (chk c A).bind fun c' ↦ chk c' B
  | _, [], _ => rfl
  | c, s :: A, B => by
    simp only [List.cons_append, chk]
    split
    · exact chk_append _ A B
    · rfl

theorem vtRestL_chk : chk (val% «verify_tables» "bfs0@1") vtEvRestL = some (val% «verify_tables» "s87#0[5]" + 1) := by
  have := vt_chk
  rw [vtEvL_split, chk_append, vtA_chk, Option.bind_some] at this
  exact this

/-- **The valuation below `bfs0@1` is the prefix's evaluation.** -/
theorem vtσ_prefix {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 17) {v : V}
    (hv : v.idx < (val% «verify_tables» "bfs0@1")) : vtσ rd w args v = B1.Val.ofArgs (ev rd w args vtEvA) v := by
  obtain ⟨hA, -, -⟩ := ev_spec rd w vtEvA args (by rw [hl]; exact vtA_chk)
  obtain ⟨-, ⟨m, hm⟩, -⟩ := ev_spec rd w vtEvRestL (ev rd w args vtEvA) (by rw [hA]; exact vtRestL_chk)
  rw [vtσ, vtEvL_split, ev_append, hm, ofArgs_old (by rw [hA]; exact hv)]

/-- The range checks' reads of the prefix. -/
noncomputable def vtAux (i : ℕ) : Bool := (auxIdx vtEvA).contains i

theorem vtA_dead : vtEvA.all (deadS vtAux) = true := by unfold vtEvA vtPreA vtAux; decide +kernel

theorem vtA_auxs : ∀ i ∈ auxIdx vtEvA, vtAux i = true := fun i hi ↦ by
  simp [vtAux, hi]

/-- **The prefix's valuations agree** on two memories agreeing where its loads read and two oracles
agreeing below `bfs0@1`: at every value below `bfs0@1` but the range checks' reads. -/
theorem vt_prefix_agree {rd1 rd2 : Reader} {w1 w2 : ℕ → E} {args : List E} (hl : args.length = 17)
    (hw : ∀ i < (val% «verify_tables» "bfs0@1"), w1 i = w2 i)
    (hrd : ∀ d p off, Stmt.atom (.load d p off) ∈ vtEvA →
      rd1 ((vtσ rd1 w1 args p).limb 0 * addressOfIndex off) = rd2 ((vtσ rd1 w1 args p).limb 0 * addressOfIndex off))
    {v : V} (hv : v.idx <
    (val% «verify_tables» "bfs0@1")) (ha : vtAux v.idx = false) : vtσ rd1 w1 args v = vtσ rd2 w2 args v := by
  have hc : chk args.length vtEvA = some (val% «verify_tables» "bfs0@1") := by rw [hl]; exact vtA_chk
  have e1 : ev rd1 w1 args vtEvA = ev rd1 w2 args vtEvA := ev_congr_w rd1 vtEvA args hc hw
  have hag := ev_agree rd1 rd2 w2 vtAux vtEvA args args hc rfl (fun _ _ ↦ rfl) vtA_dead vtA_auxs
    fun d p off hm ↦ by
      have hp : p.idx < (val% «verify_tables» "bfs0@1") := chk_vals vtEvA hc _ hm p (by simp [Stmt.vals, Atom.vals])
      have := hrd d p off hm
      rwa [vtσ_prefix hl hp, e1] at this
  rw [vtσ_prefix hl hv, vtσ_prefix hl hv, e1]
  exact hag _ ha

/-! ## The honest prefix's valuation -/

namespace VtHonest

variable (H : VtHonest) (B : VtBases)

/-- **What the prefix reads**: the caller's buffers and the own buffers but the round records. -/
noncomputable def linP (fs : FnId → ℕ) (S₀ : KeccakState) (fp : ℕ) : Main.Layout :=
  H.linLAt B S₀ ++ (bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownW B (fun _ ↦ 0))).eraseIdx 126

/-- **The prefix's valuation at frame pointer `fp`**, on some memory holding what it reads. -/
noncomputable def σS (cert : FnId → V → ℕ) (fs : FnId → ℕ) (κ : ℕ) (S₀ : KeccakState) (fp : ℕ) : Val := by
  classical
  exact if h : ∃ rd, LowDef κ rd ∧ MemL rd (H.linP B fs S₀ fp) then
    vtσ (Classical.choose h) (vtWb H cert fs fp) (H.args B) else fun _ ↦ 0

end VtHonest

/-- **Every memory holding what the prefix reads gives its valuation**, on an oracle agreeing with
`vtWb` below `bfs0@1`, when the prefix's loads read inside it. -/
theorem vt_σS_agree (H : VtHonest) (B : VtBases) (cert : FnId → V → ℕ) (fs : FnId → ℕ) {κ : ℕ}
    (S₀ : KeccakState) (fp : ℕ) {rd : Reader} {w : ℕ → E} (hlow : LowDef κ rd)
    (hm : MemL rd (H.linP B fs S₀ fp)) (hw : ∀ i < (val% «verify_tables» "bfs0@1"), w i = vtWb H cert fs fp i)
    (hld : ∀ d p off, Stmt.atom (.load d p off) ∈ vtEvA → ∃ i,
      (vtσ rd w (H.args B) p).limb 0 * addressOfIndex off = addressOfIndex i ∧ RegionL (H.linP B fs S₀ fp) i)
    {v : V} (hv : v.idx < (val% «verify_tables» "bfs0@1")) (ha : vtAux v.idx = false) :
    vtσ rd w (H.args B) v = H.σS B cert fs κ S₀ fp v := by
  have hex : ∃ rd, LowDef κ rd ∧ MemL rd (H.linP B fs S₀ fp) := ⟨rd, hlow, hm⟩
  simp only [VtHonest.σS, hex, ↓reduceDIte]
  refine vt_prefix_agree rfl hw (fun d p off hl ↦ ?_) hv ha
  obtain ⟨i, e, hi⟩ := hld d p off hl
  rw [e]
  exact Main.memL_agree hm (Classical.choose_spec hex).2 i hi

/-! ## Calls of agreeing valuations -/

/-- **Valuations agreeing on the calls' values set up the same frames.** -/
theorem flatCalls_congr {σ σ' : Val} : ∀ {pre : List Stmt},
    (∀ s ∈ pre, callB s = true → ∀ v ∈ s.vals, σ v = σ' v) → flatCalls pre σ = flatCalls pre σ'
  | [], _ => rfl
  | s :: pre, h => by
    have ih := flatCalls_congr (pre := pre) fun s' hs' ↦ h s' (List.mem_cons_of_mem _ hs')
    have hs := h s List.mem_cons_self
    unfold flatCalls at ih ⊢
    cases s with
    | call f a r =>
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, List.map_cons, ih, Main.mkCall]
    | callIf c f a =>
      have e : σ c = σ' c := hs rfl c (by simp [Stmt.vals])
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, List.map_cons, ih, Main.mkCall, e]
    | dispatch x fs' a r =>
      have e : σ x = σ' x := hs rfl x (by simp [Stmt.vals])
      simp only [List.filterMap_cons, Stmt.callSF, List.map_cons, ih, Main.mkCall, e]
    | _ => simpa [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS] using ih

/-- A frame of a flat body: its values are some call statement's. -/
theorem flatCalls_vals {σ : Val} : ∀ {pre : List Stmt} {c : Call}, c ∈ flatCalls pre σ →
    ∃ s ∈ pre, callB s = true ∧ ∀ v ∈ c.args ++ c.rets, v ∈ s.vals
  | [], _, h => by simp [flatCalls] at h
  | s :: pre, c, h => by
    unfold flatCalls at h
    rw [List.filterMap_cons] at h
    cases s with
    | call f a r =>
      simp only [Stmt.callSF, Main.Stmt.callS, List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨_, List.mem_cons_self, rfl, fun v hv ↦ by simpa [Stmt.vals, Main.mkCall] using hv⟩
      · obtain ⟨s', hs', h1, h2⟩ := flatCalls_vals (pre := pre) h
        exact ⟨s', List.mem_cons_of_mem _ hs', h1, h2⟩
    | callIf c' f a =>
      simp only [Stmt.callSF, Main.Stmt.callS, List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨_, List.mem_cons_self, rfl, fun v hv ↦ by simp [Stmt.vals, Main.mkCall] at hv ⊢; exact Or.inr hv⟩
      · obtain ⟨s', hs', h1, h2⟩ := flatCalls_vals (pre := pre) h
        exact ⟨s', List.mem_cons_of_mem _ hs', h1, h2⟩
    | dispatch x fs' a r =>
      simp only [Stmt.callSF, List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨_, List.mem_cons_self, rfl, fun v hv ↦ by
          simp [Stmt.vals, Main.mkCall] at hv ⊢; tauto⟩
      · obtain ⟨s', hs', h1, h2⟩ := flatCalls_vals (pre := pre) h
        exact ⟨s', List.mem_cons_of_mem _ hs', h1, h2⟩
    | _ =>
      have h' : c ∈ flatCalls pre σ := by simpa [flatCalls, Stmt.callSF, Main.Stmt.callS] using h
      obtain ⟨s', hs', h1, h2⟩ := flatCalls_vals h'
      exact ⟨s', List.mem_cons_of_mem _ hs', h1, h2⟩

/-- The prefix's calls name values below `bfs0@1` and no range check's read. -/
theorem vtA_callVals : vtPreA.all (fun s ↦ !callB s || s.vals.all fun v ↦ decide (v.idx <
    (val% «verify_tables» "bfs0@1")) && !vtAux v.idx) =
    true := by unfold vtPreA vtAux; decide +kernel

end
end LeanVM.Guest.B1.Tables
