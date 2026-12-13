/-
  Guest.Functions.KeccakGkr.OpenLoopP

  `verify_keccak`'s opening loop (`verify_keccak_loop0`) complete and placed, its next records a
  demand on its caller.
-/

module

public import Guest.Functions.KeccakGkr.OpenLoopC
public import Guest.Functions.Common.Demands
public import Guest.Functions.Common.Sponge
public import Guest.Functions.KeccakGkr.FlatGBE
public import Guest.Functions.KeccakGkr.WinTab
public import Guest.Memory.LiftPure
import Guest.Functions.FiatShamir.LeafPlaced
import Guest.Functions.KeccakGkr.VkSpec
import Guest.Exact.FreeVk
import Guest.Value.FieldBits
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# The opening loop, placed

The loop runs `m` plain rounds from the record at `rE` (a pointer `ptr tE` to a run of `S`'s cells,
the cursor `ptr curE`, the claim `v`, `1`, `e`), the rounds' words at `curE`, the coordinates at
`lpE`, `ptE`, the challenges stored at `zpE` (`olLin`). Iteration `j` keeps the state after its
round in a run of its frame and stores the next record (its pointer that run's address) into the
caller's buffer at `rE + 5(j + 1)`: the loop's demand is those `5m` words (`olDem`), the last
record's pointer the address `tE'` of the run of the final state, which it returns as its layout.

`ol_iter`: iteration `j` on the rest (`loop_stepDem`, its valuation `olσ` with the run's address as
the oracle, `olRound_complete`); `ol_LR`: the iterations from `j` on, by induction on their number;
`openLoop_completeAtDem`: the loop entered (`completeAt_ofLRDem`), exact as `verify_keccak_loop0`
is exact for free.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.ForwardEval
open Common.Parameters Common.Transcript Iop
open Common


@[expose] public section

/-- The loop's caller's words: the first record, the run of `S`, the rounds' words, the
challenges, the two coordinate lists. -/
noncomputable def olLin (S : KeccakState) (rounds : List (E × E)) (v e : E) (lps pts : List E)
    (tE rE curE zpE lpE ptE : ℕ) : Main.Layout :=
  [(rE, [ofK (addressOfIndex tE), ofK (addressOfIndex curE), v, 1, e]), (tE, cellsList S),
    (curE, rounds.flatMap fun c ↦ [c.1, c.2]), (zpE, (plainRun rounds v ⟨S, []⟩).1),
    (lpE, lps.take rounds.length), (ptE, pts.take rounds.length)]

/-- The run of the state after the last of `m` rounds, for the iterations from `j` on with their
first frame at `fp`: in the last iteration's frame. -/
def olEnd (fs : FnId → ℕ) (cert : FnId → V → ℕ) (m j fp : ℕ) : ℕ :=
  fp + (m - 1 - j) * fs fn_idx% «verify_keccak_loop0» + cert fn_idx% «verify_keccak_loop0» (.n 29)

/-- **The loop's results**, its frame at `fp`: nothing returned, the run of the final state at
`tE' = olEnd fs cert m 0 fp` its layout, its demand the `5m` words after the first record, the last
record a pointer to that run, the cursor past the rounds' words, the final claim and the two
products. -/
def OlOut (fs : FnId → ℕ) (cert : FnId → V → ℕ) (S : KeccakState) (rounds : List (E × E)) (v e : E)
    (lps pts : List E) (rE curE : ℕ) :
    ℕ → List E → Main.Layout → Main.Layout → Prop := fun fp rets Lout Ldem ↦
  rets = [] ∧ ∃ (tE' : ℕ) (ws : List E), tE' = olEnd fs cert rounds.length 0 fp ∧
    Lout = [(tE', cellsList (plainRun rounds v ⟨S, []⟩).2.2.state)] ∧ Ldem = [(rE + 5, ws)] ∧
    ws.length = 5 * rounds.length ∧
    ws.drop (5 * (rounds.length - 1)) =
      [ofK (addressOfIndex tE'), ofK (addressOfIndex curE) * gen ^ (2 * rounds.length),
        (plainRun rounds v ⟨S, []⟩).2.1,
        eqEval (lps.take rounds.length) (plainRun rounds v ⟨S, []⟩).1,
        e * eqEval (pts.take rounds.length) (plainRun rounds v ⟨S, []⟩).1]

/-! ## Iteration `j` -/

/-- The rounds after `j` of them. -/
noncomputable abbrev olRun (S : KeccakState) (rounds : List (E × E)) (v : E) (j : ℕ) :
    List E × E × Fs :=
  plainRun (rounds.take j) v ⟨S, []⟩

/-- Record `j`: a pointer to the run at `t` of the state after `j` rounds, the cursor past their
words, the claim and the two products. -/
noncomputable def olRec (S : KeccakState) (rounds : List (E × E)) (v e : E) (lps pts : List E)
    (curE j t : ℕ) : List E :=
  [ptr t, ptr curE * gen ^ (2 * j), (olRun S rounds v j).2.1,
    eqEval (lps.take j) (olRun S rounds v j).1, e * eqEval (pts.take j) (olRun S rounds v j).1]

/-- Iteration `j`'s caller words: record `j`, the run at `tE` it points to, and the loop's. -/
noncomputable def olLinJ (S : KeccakState) (rounds : List (E × E)) (v e : E) (lps pts : List E)
    (rE curE zpE lpE ptE j tE : ℕ) : Main.Layout :=
  [(rE + 5 * j, olRec S rounds v e lps pts curE j tE), (tE, cellsList (olRun S rounds v j).2.2.state),
    (curE, rounds.flatMap fun c ↦ [c.1, c.2]), (zpE, (plainRun rounds v ⟨S, []⟩).1),
    (lpE, lps.take rounds.length), (ptE, pts.take rounds.length)]

/-- The iterations from `j` on: nothing returned, the final run their layout, records `j + 1`
to `m` their demand, the last a pointer to that run. -/
def OlOutJ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (S : KeccakState) (rounds : List (E × E)) (v e : E)
    (lps pts : List E) (rE curE j : ℕ) :
    ℕ → List E → Main.Layout → Main.Layout → Prop := fun fp rets Lout Ldem ↦
  rets = [] ∧ ∃ (tE' : ℕ) (ws : List E), tE' = olEnd fs cert rounds.length j fp ∧
    Lout = [(tE', cellsList (plainRun rounds v ⟨S, []⟩).2.2.state)] ∧
    Ldem = [(rE + 5 * (j + 1), ws)] ∧ ws.length = 5 * (rounds.length - j) ∧
    ws.drop (5 * (rounds.length - j - 1)) = olRec S rounds v e lps pts curE rounds.length tE'

/-- Iteration `j`'s arguments. -/
noncomputable def olArgs (m : ℕ) (tabs : E) (rE zpE lpE ptE j : ℕ) : List E :=
  [gen ^ j, gen ^ m, ptr rE, tabs, ptr zpE, ptr lpE, ptr ptE]

/-! ## Small facts -/

theorem loadHolds_ptr {rd : Reader} {a k : ℕ} {w : E} :
    LoadHolds rd (ptr (a + k)) 0 w ↔ LoadHolds rd (ptr a) k w := by
  rw [ptr_add, loadHolds_mul_gen_pow, Nat.add_zero]

/-- Word `k` of a run at `a` is the word at `ptr b` and offset `o` when `a + k = b + o`. -/
theorem readsAt_ptr {rd : Reader} {a : ℕ} {ws : List E} (h : ReadsAt rd (ptr a) ws) {k : ℕ}
    (hk : k < ws.length) {b o : ℕ} (he : a + k = b + o) : LoadHolds rd (ptr b) o ws[k] := by
  rw [← loadHolds_ptr, ← he, loadHolds_ptr]
  exact h k hk

theorem regionL_mem {L : Main.Layout} {b : ℕ} {xs : List E} (hq : (b, xs) ∈ L) {i : ℕ} (h1 : b ≤ i)
    (h2 : i < b + xs.length) : Main.RegionL L i := ⟨(b, xs), hq, h1, h2⟩

theorem plainRun_nil_pend (rs : List (E × E)) (v : E) (S : KeccakState) :
    (plainRun rs v ⟨S, []⟩).2.2.pend = [] := by
  cases rs with
  | nil => rfl
  | cons c rest => exact plainRun_pend c rest v _

theorem length_cellsList (S : KeccakState) : (cellsList S).length = 13 := rfl

section
variable {S : KeccakState} {rounds : List (E × E)} {v : E}

theorem olRun_length {j : ℕ} (hj : j ≤ rounds.length) : (olRun S rounds v j).1.length = j := by
  rw [olRun, plainRun_length, List.length_take, Nat.min_eq_left hj]

/-- Round `j` from the state after `j` rounds. -/
theorem olRun_succ {j : ℕ} (hj : j < rounds.length) :
    olRun S rounds v (j + 1) =
      ((olRun S rounds v j).1 ++ [((⟨(olRun S rounds v j).2.2.state, []⟩ : Fs).absorbAll
          [rounds[j].1, rounds[j].2] dsObserve).squeeze.1],
        rounds[j].1 + ((⟨(olRun S rounds v j).2.2.state, []⟩ : Fs).absorbAll
          [rounds[j].1, rounds[j].2] dsObserve).squeeze.1 *
          (((olRun S rounds v j).2.1 + rounds[j].2) +
            ((⟨(olRun S rounds v j).2.2.state, []⟩ : Fs).absorbAll
              [rounds[j].1, rounds[j].2] dsObserve).squeeze.1 * rounds[j].2),
        ((⟨(olRun S rounds v j).2.2.state, []⟩ : Fs).absorbAll
          [rounds[j].1, rounds[j].2] dsObserve).squeeze.2) := by
  have hsE := Fs.eq_of_pend (plainRun_nil_pend (rounds.take j) v S)
  rw [olRun, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, plainRun_append]
  dsimp only
  rw [hsE]
  rfl

/-- The loop's challenges from the state after `j` rounds: that round's challenge at `j`. -/
theorem chs_split (j : ℕ) :
    ∃ rest, (plainRun rounds v ⟨S, []⟩).1 = (olRun S rounds v (j + 1)).1 ++ rest := by
  refine ⟨(plainRun (rounds.drop (j + 1)) (olRun S rounds v (j + 1)).2.1
    (olRun S rounds v (j + 1)).2.2).1, ?_⟩
  conv_lhs => rw [← List.take_append_drop (j + 1) rounds, plainRun_append]

theorem olRun_all : olRun S rounds v rounds.length = plainRun rounds v ⟨S, []⟩ := by
  rw [olRun, List.take_length]

end

theorem flatPairs_split (rounds : List (E × E)) {j : ℕ} (hj : j < rounds.length) :
    rounds.flatMap (fun c ↦ [c.1, c.2]) = (rounds.take j).flatMap (fun c ↦ [c.1, c.2]) ++
      rounds[j].1 :: rounds[j].2 :: (rounds.drop (j + 1)).flatMap (fun c ↦ [c.1, c.2]) := by
  have h := List.take_append_drop j rounds
  rw [List.drop_eq_getElem_cons hj] at h
  conv_lhs => rw [← h]
  rw [List.flatMap_append, List.flatMap_cons]
  rfl

theorem eqEval_take_succ (l chs : List E) (ch : E) {j : ℕ} (hj : j < l.length) (hc : chs.length = j) :
    eqEval (l.take (j + 1)) (chs ++ [ch]) = eqEval (l.take j) chs * (1 + l[j] + ch) := by
  rw [take_succ_getD l hj, eqEval_snoc' _ _ _ _ (by simp [hc]; omega),
    List.getD_eq_getElem _ _ hj]

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## Kernel facts of the body -/

theorem ol_loop : coreProgram.loop fn_idx% «verify_keccak_loop0» = true := by decide +kernel

theorem olA_flat : olA.all Stmt.flat = true ∧ olA.all noLoadIte = true := by decide +kernel

theorem olA_addrS : olA.filterMap Main.Stmt.addrS = [(.n 45, .n 29)] := by decide +kernel

theorem olA_allocSz : olA.filterMap Main.Stmt.allocSz = [] := by decide +kernel

theorem olA_loadS : olA.filterMap Stmt.loadS =
    [(.n 10, 0), (.n 10, 1), (.n 12, 0), (.n 12, 1), (.n 11, 8), (.n 11, 9), (.n 11, 10), (.n 11, 11),
      (.n 11, 12), (.n 42, 0), (.n 10, 5), (.n 10, 6), (.n 10, 2), (.n 10, 7), (.n 10, 3), (.n 54, 0),
      (.n 10, 8), (.n 10, 4), (.n 59, 0), (.n 10, 9)] := by decide +kernel

theorem ol_frame : Atom.frameAddr (.n 45) (vRun 29 13) ∈
    Lift.blockAtoms (fn% «verify_keccak_loop0»).body := by
  rw [openLoop_body]
  exact List.mem_of_getElem? (i := 27) (by rfl)

theorem olA_evs (σ : Val) : ∀ l : List Stmt, l.all isAtom = true →
    l.flatMap (flEvs σ) = l.filterMap fun s ↦ match s with
      | .atom a => some (Memory.Ev.atom a)
      | _ => none
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, olA_evs σ l h.2]
    cases s <;> simp_all [isAtom, flEvs, Main.slEvs]

theorem olA_runs (σ : Val) : runs (olA.flatMap (flEvs σ)) = [(.n 29, 13)] := by
  rw [olA_evs σ olA olA_atoms]
  decide +kernel

theorem olA_calls (σ : Val) : flatCalls olA σ = [] := by
  have : olA.filterMap (Stmt.callSF σ) = [] := by
    refine List.filterMap_eq_nil_iff.2 fun s hs ↦ ?_
    have h := List.all_eq_true.mp olA_atoms s hs
    cases s <;> simp_all [isAtom, Stmt.callSF, Main.Stmt.callS]
  simp [flatCalls, this]

theorem ol_frames {α : Type} (c : Bool) (L : List α) :
    (if c then [] else L) ++ (if c then L else []) = L := by
  cases c <;> simp

/-! ## One iteration on the rest -/

/-- `CompleteAtLRDem` for weaker trees and bounds. -/
theorem CompleteAtLRDem.weaken {κ : ℕ} {f : FnId} {Lin : ℕ → Main.Layout} {args : List E}
    {Out : ℕ → List E → Main.Layout → Main.Layout → Prop} {T T' : Reader → Tree → Prop} {B : ℕ}
    {Bd Bd' : ℕ → Prop} (h : CompleteAtLRDem fs cert κ f Lin args Out T B Bd)
    (hT : ∀ rd t, T rd t → T' rd t) (hB : ∀ x, Bd x → Bd' x) :
    CompleteAtLRDem fs cert κ f Lin args Out T' B Bd' := fun fp c hc ↦
  let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp c hc
  ⟨n, Lown, rets, Lout, Ldem, hB _ hn, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, hTt⟩ := hr rd hl hm
    ⟨t, ht, hT rd t hTt⟩⟩

/-- **Iteration `j` on the rest of the loop**, the rest complete with a demand when entered. -/
theorem ol_iter (hfit : Lift.RunsFit fs cert) (κ : ℕ) {S : KeccakState} {rounds : List (E × E)}
    (hmo : rounds.length < 64) (v e : E) {lps pts : List E}
    (hl : rounds.length ≤ lps.length) (hp : rounds.length ≤ pts.length) (tabs : E)
    (rE curE zpE lpE ptE : ℕ) {j : ℕ} (hj : j < rounds.length) (tE : ℕ) (Bt : ℕ) (BdT : ℕ → Prop)
    (htail : j + 1 < rounds.length → ∀ t', CompleteAtLRDem fs cert κ fn_idx% «verify_keccak_loop0»
      (fun _ ↦ olLinJ S rounds v e lps pts rE curE zpE lpE ptE (j + 1) t')
      (olArgs rounds.length tabs rE zpE lpE ptE (j + 1))
      (OlOutJ fs cert S rounds v e lps pts rE curE (j + 1)) (fun _ _ ↦ True) Bt BdT)
    (Bd : ℕ → Prop) (hBd : ∀ x, (j + 1 < rounds.length → BdT x) →
      (¬ j + 1 < rounds.length → x = fs (tailKey fn_idx% «verify_keccak_loop0»)) →
      Bd (fs fn_idx% «verify_keccak_loop0» + 0 + x)) :
    CompleteAtLRDem fs cert κ fn_idx% «verify_keccak_loop0»
      (fun _ ↦ olLinJ S rounds v e lps pts rE curE zpE lpE ptE j tE)
      (olArgs rounds.length tabs rE zpE lpE ptE j)
      (OlOutJ fs cert S rounds v e lps pts rE curE j) (fun _ _ ↦ True)
      (fs fn_idx% «verify_keccak_loop0» +
        if decide (j + 1 < rounds.length) then Bt else fs (tailKey fn_idx% «verify_keccak_loop0»))
      Bd := by
  set tk := decide (j + 1 < rounds.length) with htkdef
  -- the run of the state after round `j`, in the frame
  set S' := (olRun S rounds v (j + 1)).2.2.state with hS'
  have hfit' : cert fn_idx% «verify_keccak_loop0» (.n 29) + 13 ≤ fs fn_idx% «verify_keccak_loop0» := by
    have := hfit _ _ find_openLoop _ _ _ ol_frame
    simpa using this
  have hT := loop_stepDem (fs := fs) (cert := cert) find_openLoop ol_loop κ
    (fun _ ↦ olLinJ S rounds v e lps pts rE curE zpE lpE ptE j tE) (olArgs rounds.length tabs rE zpE lpE ptE j)
    (pre := olA) (c0 := .n 65) (args' := [.n 67, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]) (vs := [])
    (by rw [openLoop_body, ol_split]; rfl) olA_flat.1 olA_flat.2
    (fun fp _ ↦ if tk then [] else [(fp + cert fn_idx% «verify_keccak_loop0» (.n 29), cellsList S')])
    (fun fp _ ↦ if tk then [(fp + cert fn_idx% «verify_keccak_loop0» (.n 29), cellsList S')] else [])
    (fun fp _ q hq ↦ by
      rw [ol_frames, List.mem_singleton] at hq
      subst hq
      simp only [length_cellsList]
      omega)
    (fun fp _ ↦ by rw [ol_frames]; exact List.pairwise_singleton _ _)
    (fun _ ↦ []) [] 0 (fun _ _ ↦ True) (fun _ ↦ trivial) (fun _ ↦ le_rfl) tk
    (fun _ _ _ _ ↦ olArgs rounds.length tabs rE zpE lpE ptE (j + 1))
    (fun fp _ _ _ _ ↦ olLinJ S rounds v e lps pts rE curE zpE lpE ptE (j + 1) (fp + cert fn_idx% «verify_keccak_loop0» (.n 29)))
    (OlOutJ fs cert S rounds v e lps pts rE curE (j + 1)) (fun _ _ _ _ h ↦ h.1) Bt BdT
    (fun h fp _ _ _ ↦ htail (by simpa [htkdef] using h) _) Bd
    (fun x h1 h2 y hy ↦ by
      obtain rfl : y = 0 := Nat.le_zero.mp hy
      exact hBd x (fun h ↦ h1 (by simpa [htkdef] using h)) (fun h ↦ h2 (by simpa [htkdef] using h)))
    (fun _ _ _ _ _ ↦ [])
    (fun fp _ _ _ rest ↦ [(rE + 5 * (j + 1), olRec S rounds v e lps pts curE (j + 1) (fp + cert fn_idx% «verify_keccak_loop0» (.n 29)) ++
      if tk then (rest.2.headD (0, [])).2 else [])])
    (OlOutJ fs cert S rounds v e lps pts rE curE j) (fun _ _ _ _ ↦ True) ?_
  · exact CompleteAtLRDem.weaken hT (fun _ _ _ ↦ trivial) fun _ h ↦ h
  intro fp fps outs dems rest hfl hdl hok hrest
  have hfps : fps = [] := List.length_eq_zero_iff.mp hfl
  have hdems : dems = [] := List.length_eq_zero_iff.mp hdl
  subst hfps hdems
  have hatt : atAllD [] [] [] [] = [] := rfl
  rw [hatt] at hok ⊢
  have houts : outs = [] := by cases outs <;> simp_all [OutsOk]
  subst houts
  -- the rest's results
  have hR : tk = true → ∃ (tE' : ℕ) (ws : List E), tE' = olEnd fs cert rounds.length (j + 1) (fp + fs fn_idx% «verify_keccak_loop0») ∧
      rest.1 = [(tE', cellsList (plainRun rounds v ⟨S, []⟩).2.2.state)] ∧
      rest.2 = [(rE + 5 * (j + 1 + 1), ws)] ∧ ws.length = 5 * (rounds.length - (j + 1)) ∧
      ws.drop (5 * (rounds.length - (j + 1) - 1)) = olRec S rounds v e lps pts curE rounds.length tE' := fun h ↦ by
    obtain ⟨r, -, tE', ws, he, h1, h2, h3, h4⟩ := hrest h
    exact ⟨tE', ws, he, h1, h2, h3, h4⟩
  set t' := fp + cert fn_idx% «verify_keccak_loop0» (.n 29) with ht'
  set ws0 := olRec S rounds v e lps pts curE (j + 1) t' with hws0
  set tl : List E := if tk then (rest.2.headD (0, [])).2 else [] with htl
  have hws0l : ws0.length = 5 := rfl
  refine ⟨?_, fun rd hlow hfr hlin hdem _ hrest1 ↦ ?_⟩
  · -- the results
    by_cases hlast : j + 1 < rounds.length
    · have htk : tk = true := by simp [htkdef, hlast]
      obtain ⟨tE', ws, he, h1, h2, h3, h4⟩ := hR htk
      have htl' : tl = ws := by simp [htl, htk, h2]
      refine ⟨rfl, tE', ws0 ++ ws, ?_, by simp [htk, h1], by rw [htl'], ?_, ?_⟩
      · rw [he, olEnd, olEnd, show rounds.length - 1 - j = (rounds.length - 1 - (j + 1)) + 1 by omega,
          Nat.add_mul, one_mul]
        ring
      · rw [List.length_append, hws0l, h3]; omega
      · rw [List.drop_append, hws0l, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show 5 * (rounds.length - j - 1) - 5 = 5 * (rounds.length - (j + 1) - 1) by omega, h4]
    · have htk : tk = false := by simp [htkdef, hlast]
      have hm1 : j + 1 = rounds.length := by omega
      have htl' : tl = [] := by simp [htl, htk]
      refine ⟨rfl, t', ws0, by rw [ht', olEnd, show rounds.length - 1 - j = 0 by omega]; simp, ?_,
        by rw [htl', List.append_nil], by rw [hws0l]; omega, ?_⟩
      · simp only [htk, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [hS', hm1, olRun_all]
      · rw [show 5 * (rounds.length - j - 1) = 0 by omega, List.drop_zero, hws0, hm1]
  -- the memory
  have mR : (rE + 5 * j, olRec S rounds v e lps pts curE j tE) ∈ olLinJ S rounds v e lps pts rE curE zpE lpE ptE j tE := .head _
  have mT : (tE, cellsList (olRun S rounds v j).2.2.state) ∈ olLinJ S rounds v e lps pts rE curE zpE lpE ptE j tE := .tail _ (.head _)
  have mC : (curE, rounds.flatMap fun c ↦ [c.1, c.2]) ∈ olLinJ S rounds v e lps pts rE curE zpE lpE ptE j tE := .tail _ (.tail _ (.head _))
  have mZ : (zpE, (plainRun rounds v ⟨S, []⟩).1) ∈ olLinJ S rounds v e lps pts rE curE zpE lpE ptE j tE := .tail _ (.tail _ (.tail _ (.head _)))
  have mL : (lpE, lps.take rounds.length) ∈ olLinJ S rounds v e lps pts rE curE zpE lpE ptE j tE := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have mP : (ptE, pts.take rounds.length) ∈ olLinJ S rounds v e lps pts rE curE zpE lpE ptE j tE :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hrec := memL_entry hlin mR
  have hrun := memL_entry hlin mT
  have hcur := memL_entry hlin mC
  have hzp := memL_entry hlin mZ
  have hlp := memL_entry hlin mL
  have hpt := memL_entry hlin mP
  have hrun' : ReadsAt rd (ptr t') (cellsList S') := by
    rw [ol_frames] at hfr
    exact memL_entry hfr (List.mem_singleton_self _)
  have hdem' : ReadsAt rd (ptr (rE + 5 * (j + 1))) (ws0 ++ tl) :=
    memL_entry hdem (List.mem_singleton_self _)
  have hnext : ReadsAt rd (ptr (rE + 5 * (j + 1))) ws0 := (readsAt_append.mp hdem').1
  -- the valuation
  set args := olArgs rounds.length tabs rE zpE lpE ptE j with hargs
  set σ := olσ rd (fun _ ↦ ptr t') args with hσdef
  have hlen : args.length = olNParams := rfl
  have p0 : σ (.n 0) = gen ^ j := ol_param hlen (by decide)
  have p1 : σ (.n 1) = gen ^ rounds.length := ol_param hlen (by decide)
  have p2 : σ (.n 2) = ptr rE := ol_param hlen (by decide)
  have p4 : σ (.n 4) = ptr zpE := ol_param hlen (by decide)
  have p5 : σ (.n 5) = ptr lpE := ol_param hlen (by decide)
  have p6 : σ (.n 6) = ptr ptE := ol_param hlen (by decide)
  have p3 : σ (.n 3) = tabs := ol_param hlen (by decide)
  have hgood : ∀ s ∈ openLoopT, GoodS rd olSt (fun _ ↦ ptr t') σ s := ol_good hlen
  have hidx : ∀ v, σ v = σ (.n v.idx) := fun v ↦ olσ_idx v
  have hpar : (fn% «verify_keccak_loop0»).params.map σ = args := by
    rw [show (fn% «verify_keccak_loop0»).params = (List.range 7).map V.n from rfl]
    refine List.ext_getElem (by simp [hargs, olArgs]) fun i h1 h2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [← List.getD_eq_getElem _ _ h2]
    exact ol_param hlen (by simpa using h1)
  clear_value σ
  have e10 : σ (.n 2) * σ (.n 0) ^ 5 = ptr (rE + 5 * j) := by
    rw [p2, p0, ptr_add, ← pow_mul, mul_comm j 5]
  have hrk : ∀ k (hk : k < 5), LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) k
      ((olRec S rounds v e lps pts curE j tE)[k]'(by simp [olRec]; omega)) := fun k hk ↦ by
    rw [e10]; exact hrec k _
  -- round `j`'s words
  have hcj := hcur
  rw [flatPairs_split rounds hj, readsAt_append, pairs_length, List.length_take,
    Nat.min_eq_left hj.le] at hcj
  have lc0 : LoadHolds rd (ptr curE * gen ^ (2 * j)) 0 rounds[j].1 := hcj.2 0 (by simp)
  have lc2 : LoadHolds rd (ptr curE * gen ^ (2 * j)) 1 rounds[j].2 := hcj.2 1 (by simp)
  have llv : LoadHolds rd (σ (.n 5) * σ (.n 0)) 0 lps[j] := by
    rw [p5, p0, loadHolds_mul_gen_pow, Nat.add_zero]
    have := hlp j (by rw [List.length_take]; omega)
    rwa [List.getElem_take] at this
  have lpv : LoadHolds rd (σ (.n 6) * σ (.n 0)) 0 pts[j] := by
    rw [p6, p0, loadHolds_mul_gen_pow, Nat.add_zero]
    have := hpt j (by rw [List.length_take]; omega)
    rwa [List.getElem_take] at this
  obtain ⟨⟨e10', e11, e12, e42, e54, e59, e45⟩, q1, q2, q3, h65, h67, hH⟩ :=
    olRound_complete (C := fun _ _ _ ↦ True) (rd := rd) (w := fun _ ↦ ptr t') (σ := σ)
      hidx hgood (hrk 0 (by omega)) (hrk 1 (by omega)) (hrk 2 (by omega))
      (hrk 3 (by omega)) (hrk 4 (by omega)) (ptrAt_of_readsCells hrun) lc0 lc2 llv lpv
  -- the state after the round
  set sq := ((⟨(olRun S rounds v j).2.2.state, []⟩ : Fs).absorbAll [rounds[j].1, rounds[j].2]
    dsObserve).squeeze with hsq
  have hsucc := olRun_succ (S := S) (v := v) hj
  have hS'' : S' = sq.2.state := by rw [hS', hsucc]
  have P10 : σ (.n 10) = ptr (rE + 5 * j) := by rw [e10', e10]
  have P11 : σ (.n 11) = ptr tE := e11
  have P12 : σ (.n 12) = ptr (curE + 2 * j) := by rw [e12, ptr_add]; rfl
  have P42 : σ (.n 42) = ptr (zpE + j) := by rw [e42, p4, p0, ptr_add]
  have P54 : σ (.n 54) = ptr (lpE + j) := by rw [e54, p5, p0, ptr_add]
  have P59 : σ (.n 59) = ptr (ptE + j) := by rw [e59, p6, p0, ptr_add]
  have P45 : σ (.n 45) = ptr t' := e45
  -- the stores
  have hst : ∀ k (hk : k < 5), LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) (5 + k) (ws0[k]'(by omega)) :=
    fun k hk ↦ by rw [e10]; exact readsAt_ptr hnext (by omega) (by ring)
  have hA : (Atom.frameAddr (.n 45) (vRun 29 13)).Holds rd σ := by
    have hS := stateAt_of_readsCells hrun'
    rw [hS''] at hS
    refine ⟨by rw [P45]; exact hS.1, fun k hk w' hw' ↦ ?_⟩
    have hk' : k < 13 := by simpa using hk
    rw [P45] at hw'
    rw [hS.2 k hk' w' ⟨hS.1, hw'⟩]
    have := q2 k hk'
    rw [List.getD_eq_getElem _ _ hk] at this
    exact this.symm
  have hchs : ∃ rest', (plainRun rounds v ⟨S, []⟩).1 = (olRun S rounds v j).1 ++ sq.1 :: rest' := by
    obtain ⟨rest', h⟩ := chs_split (S := S) (rounds := rounds) (v := v) j
    exact ⟨rest', by rw [h, hsucc]; simp [hsq]⟩
  have sz : LoadHolds rd (σ (.n 4) * σ (.n 0)) 0 (σ (.n 29)) := by
    obtain ⟨rest', h⟩ := hchs
    rw [h, readsAt_append, olRun_length hj.le] at hzp
    rw [p4, p0, q1]
    exact hzp.2 0 (by simp)
  have hcl : ws0[2]'(by omega) = rounds[j].1 + σ (.n 29) *
      ((olRun S rounds v j).2.1 + (1 + σ (.n 29)) * rounds[j].2) := by
    simp only [hws0, olRec, List.getElem_cons_succ, List.getElem_cons_zero, hsucc, q1]
    ring
  have hep : ws0[3]'(by omega) = eqEval (lps.take j) (olRun S rounds v j).1 * ((1 + σ (.n 29)) + lps[j]) := by
    simp only [hws0, olRec, List.getElem_cons_succ, List.getElem_cons_zero, hsucc, q1]
    rw [eqEval_take_succ _ _ _ (by omega) (olRun_length hj.le)]
    ring
  have hei : ws0[4]'(by omega) =
      e * eqEval (pts.take j) (olRun S rounds v j).1 * ((1 + σ (.n 29)) + pts[j]) := by
    simp only [hws0, olRec, List.getElem_cons_succ, List.getElem_cons_zero, hsucc, q1]
    rw [eqEval_take_succ _ _ _ (by omega) (olRun_length hj.le)]
    ring
  have hHold := hH (next := False) (kret := fun r ↦ r = []) sz hA
    (by rw [P45]; exact hst 0 (by omega))
    (by have := hst 1 (by omega)
        rwa [show ws0[1]'(by omega) = ptr curE * gen ^ (2 * j) * gen ^ 2 by
          simp only [hws0, olRec, List.getElem_cons_succ, List.getElem_cons_zero]; ring] at this)
    (by have := hst 2 (by omega); rwa [hcl] at this)
    (by have := hst 3 (by omega); rwa [hep] at this)
    (by have := hst 4 (by omega); rwa [hei] at this)
    (by rw [h65, p0, p1]; exact isInK_add (by rw [← pow_succ]; exact gen_pow_isInK _) (gen_pow_isInK _))
    (fun _ ↦ trivial) rfl
  -- regions
  have rIn : ∀ {b off a : ℕ} {xs : List E} {p : V}, σ p = ptr b →
      (a, xs) ∈ olLinJ S rounds v e lps pts rE curE zpE lpE ptE j tE → a ≤ b + off →
      b + off < a + xs.length → ∃ i, (σ p).limb 0 * addressOfIndex off = addressOfIndex i ∧
        (Main.RegionL (olLinJ S rounds v e lps pts rE curE zpE lpE ptE j tE) i ∨
          Main.RegionL [(rE + 5 * (j + 1), ws0 ++ tl)] i ∨
          Main.RegionL ((if tk then [] else [(t', cellsList S')]) ++
            (if tk then [(t', cellsList S')] else [])) i ∨ outRegion [] [] i) :=
    fun hp hq h1 h2 ↦ ⟨_, by rw [hp, ptr_limb], Or.inl (regionL_mem hq h1 h2)⟩
  have rDem : ∀ {off : ℕ}, 5 ≤ off → off < 10 → ∃ i,
      (σ (.n 10)).limb 0 * addressOfIndex off = addressOfIndex i ∧
        (Main.RegionL (olLinJ S rounds v e lps pts rE curE zpE lpE ptE j tE) i ∨
          Main.RegionL [(rE + 5 * (j + 1), ws0 ++ tl)] i ∨
          Main.RegionL ((if tk then [] else [(t', cellsList S')]) ++
            (if tk then [(t', cellsList S')] else [])) i ∨ outRegion [] [] i) :=
    fun h1 h2 ↦ ⟨_, by rw [P10, ptr_limb], Or.inr (Or.inl (regionL_mem (List.mem_singleton_self _)
      (by omega) (by rw [List.length_append, hws0l]; omega)))⟩
  have hchl : (plainRun rounds v ⟨S, []⟩).1.length = rounds.length := plainRun_length _ _ _
  refine ⟨fun q hq ↦ by simp [Kid.lins] at hq, fun htk ↦ ?_, trivial, fun htk ↦ ?_, σ, ?_, ?_, ?_,
    olA_allocSz, ?_, ?_, by rw [olA_calls]; trivial, ?_, ?_, ?_, trivial⟩
  · -- the rest's words
    obtain ⟨tE', ws, -, -, h2, -, -⟩ := hR htk
    have htl' : tl = ws := by simp [htl, htk, h2]
    intro q hq
    rw [List.mem_append, h2, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · simp only [olLinJ, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnext
      · rw [← hS']; exact hrun'
      all_goals exact hlin _ (by simp [olLinJ])
    · rw [htl'] at hdem'
      have := (readsAt_append.mp hdem').2
      rwa [hws0l, ← ptr_add, show rE + 5 * (j + 1) + 5 = rE + 5 * (j + 1 + 1) by ring] at this
  · -- the rest reads the loop's words, its demand, its run
    obtain ⟨tE', ws, -, -, h2, -, -⟩ := hR htk
    have htl' : tl = ws := by simp [htl, htk, h2]
    rintro i ⟨q, hq, h1, h3⟩
    rw [List.mem_append, h2, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · simp only [olLinJ, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (regionL_mem (List.mem_singleton_self _) h1
          (by rw [List.length_append, hws0l]
              simp only [olRec, List.length_cons, List.length_nil] at h3
              omega)))
      · refine Or.inr (Or.inr (Or.inl ?_))
        rw [ol_frames]
        exact regionL_mem (List.mem_singleton_self _) h1 h3
      all_goals exact Or.inl ⟨_, by simp only [olLinJ, List.mem_cons]; simp, h1, h3⟩
    · refine Or.inr (Or.inl (regionL_mem (List.mem_singleton_self _) (by dsimp only at h1; omega) ?_))
      rw [List.length_append, hws0l, htl']
      dsimp only at h3
      omega
  · exact hpar
  · intro s hs
    have := List.all_eq_true.mp olA_atoms s hs
    cases s <;> trivial
  · rw [openLoop_body]; exact hHold
  · intro q hq
    rw [olA_addrS, List.mem_singleton] at hq
    subst hq
    exact P45
  · rw [olA_runs]
    intro i hi
    rw [ol_frames] at hi
    obtain ⟨q, hq, h1, h2⟩ := hi
    rw [List.mem_singleton] at hq
    subst hq
    rw [length_cellsList] at h2
    exact ⟨_, List.mem_singleton_self _, h1, h2⟩
  · -- the loop's guard
    rw [h65, p0, p1, ← pow_succ, htkdef]
    constructor
    · intro h
      by_contra hc
      have : j + 1 = rounds.length := by simp at hc; omega
      rw [this, e_add_eq_zero_iff.mpr rfl] at h
      exact h rfl
    · intro h he
      have h' : j + 1 < rounds.length := by simpa using h
      exact absurd (gen_pow_inj (by omega) (by omega) (e_add_eq_zero_iff.mp he)) (by omega)
  · simp only [List.map_cons, List.map_nil, olArgs, h67, p0, p1, p2, p3, p4, p5, p6, pow_succ]
  · rw [olA_loadS]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only
    · exact rIn P10 mR (by omega) (by simp only [olRec, List.length_cons, List.length_nil]; omega)
    · exact rIn P10 mR (by omega) (by simp only [olRec, List.length_cons, List.length_nil]; omega)
    · exact rIn P12 mC (by omega) (by rw [pairs_length]; omega)
    · exact rIn P12 mC (by omega) (by rw [pairs_length]; omega)
    · exact rIn P11 mT (by omega) (by rw [length_cellsList]; omega)
    · exact rIn P11 mT (by omega) (by rw [length_cellsList]; omega)
    · exact rIn P11 mT (by omega) (by rw [length_cellsList]; omega)
    · exact rIn P11 mT (by omega) (by rw [length_cellsList]; omega)
    · exact rIn P11 mT (by omega) (by rw [length_cellsList]; omega)
    · exact rIn P42 mZ (by omega) (by rw [hchl]; omega)
    · exact rDem (by omega) (by omega)
    · exact rDem (by omega) (by omega)
    · exact rIn P10 mR (by omega) (by simp only [olRec, List.length_cons, List.length_nil]; omega)
    · exact rDem (by omega) (by omega)
    · exact rIn P10 mR (by omega) (by simp only [olRec, List.length_cons, List.length_nil]; omega)
    · exact rIn P54 mL (by omega) (by rw [List.length_take_of_le hl]; omega)
    · exact rDem (by omega) (by omega)
    · exact rIn P10 mR (by omega) (by simp only [olRec, List.length_cons, List.length_nil]; omega)
    · exact rIn P59 mP (by omega) (by rw [List.length_take_of_le hp]; omega)
    · exact rDem (by omega) (by omega)

/-- **The iterations from `j` on**, `k + 1` of them. -/
theorem ol_LR (hfit : Lift.RunsFit fs cert) (κ : ℕ) {S : KeccakState} {rounds : List (E × E)}
    (hmo : rounds.length < 64) (v e : E) {lps pts : List E}
    (hl : rounds.length ≤ lps.length) (hp : rounds.length ≤ pts.length) (tabs : E)
    (rE curE zpE lpE ptE : ℕ)
    (htk : fs (tailKey fn_idx% «verify_keccak_loop0») ≤ fs fn_idx% «verify_keccak_loop0») :
    ∀ k j, j + k + 1 = rounds.length → ∀ tE, CompleteAtLRDem fs cert κ fn_idx% «verify_keccak_loop0»
      (fun _ ↦ olLinJ S rounds v e lps pts rE curE zpE lpE ptE j tE)
      (olArgs rounds.length tabs rE zpE lpE ptE j)
      (OlOutJ fs cert S rounds v e lps pts rE curE j) (fun _ _ ↦ True)
      ((k + 1) * fs fn_idx% «verify_keccak_loop0» + fs (tailKey fn_idx% «verify_keccak_loop0»))
      (· ≤ (k + 2) * fs fn_idx% «verify_keccak_loop0») := by
  intro k
  induction k with
  | zero =>
    intro j hj tE
    have h := ol_iter hfit κ (S := S) hmo v e hl hp tabs rE curE zpE lpE ptE (j := j) (by omega) tE 0
      (fun _ ↦ False) (fun h ↦ absurd h (by omega)) (· ≤ 2 * fs fn_idx% «verify_keccak_loop0»)
      (fun x _ h2 ↦ by rw [h2 (by omega)]; omega)
    rw [show decide (j + 1 < rounds.length) = false by simp; omega] at h
    simpa using h
  | succ k ih =>
    intro j hj tE
    have h := ol_iter hfit κ (S := S) hmo v e hl hp tabs rE curE zpE lpE ptE (j := j) (by omega) tE
      ((k + 1) * fs fn_idx% «verify_keccak_loop0» + fs (tailKey fn_idx% «verify_keccak_loop0»))
      (· ≤ (k + 2) * fs fn_idx% «verify_keccak_loop0») (fun _ t' ↦ ih (j + 1) (by omega) t')
      (· ≤ (k + 1 + 2) * fs fn_idx% «verify_keccak_loop0»)
      (fun x h1 _ ↦ by
        have := h1 (by omega)
        rw [show (k + 1 + 2) * fs fn_idx% «verify_keccak_loop0» =
          fs fn_idx% «verify_keccak_loop0» + (k + 2) * fs fn_idx% «verify_keccak_loop0» by ring]
        omega)
    rw [show decide (j + 1 < rounds.length) = true by simp; omega] at h
    simp only [↓reduceIte] at h
    rwa [show fs fn_idx% «verify_keccak_loop0» + ((k + 1) * fs fn_idx% «verify_keccak_loop0» +
      fs (tailKey fn_idx% «verify_keccak_loop0»)) = (k + 1 + 1) * fs fn_idx% «verify_keccak_loop0» +
      fs (tailKey fn_idx% «verify_keccak_loop0») by ring] at h

/-! ## The loop -/

/-- A demand-carrying completeness of a function exact for free is so by exact trees. -/
theorem CompleteAtDem.toE {κ : ℕ} {f : FnId} {Lin : ℕ → Main.Layout} {args : List E}
    {Out : ℕ → List E → Main.Layout → Main.Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDem fs cert κ f Lin args Out T B) (hg : ExactOk f) :
    CompleteAtDem fs cert κ f Lin args Out exT B := fun fp ↦
  let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, _⟩ := hr rd hl hm
    ⟨t, ht, every_exact_of_ok hg ht.2.1 ht.1⟩⟩

/-- `CompleteAtDem` for weaker results. -/
theorem CompleteAtDem.imp {κ : ℕ} {f : FnId} {Lin : ℕ → Main.Layout} {args : List E}
    {Out Out' : ℕ → List E → Main.Layout → Main.Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDem fs cert κ f Lin args Out T B) (hO : ∀ fp r Lo Ld, Out fp r Lo Ld → Out' fp r Lo Ld) :
    CompleteAtDem fs cert κ f Lin args Out' T B := fun fp ↦
  let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, Ldem, hn, hO _ _ _ _ ho, hw, hd, hr⟩

theorem olLinJ_zero (S : KeccakState) (rounds : List (E × E)) (v e : E) (lps pts : List E)
    (rE curE zpE lpE ptE tE : ℕ) :
    olLinJ S rounds v e lps pts rE curE zpE lpE ptE 0 tE = olLin S rounds v e lps pts tE rE curE zpE lpE ptE := by
  simp [olLinJ, olLin, olRec, olRun, plainRun, eqEval]

/-- **The opening loop, complete and placed with its demand**, by a tree exact at every node, within
an iteration's frame per round and one more. -/
theorem openLoop_completeAtDem (hfit : Lift.RunsFit fs cert) (κ : ℕ) {S : KeccakState}
    {rounds : List (E × E)} (hm : 1 ≤ rounds.length) (hmo : rounds.length < 64) (v e : E)
    {lps pts : List E} (hl : rounds.length ≤ lps.length) (hp : rounds.length ≤ pts.length) (tabs : E)
    (tE rE curE zpE lpE ptE : ℕ) (htk : fs (tailKey fn_idx% «verify_keccak_loop0») ≤
      fs fn_idx% «verify_keccak_loop0») :
    CompleteAtDem fs cert κ fn_idx% «verify_keccak_loop0»
      (fun _ ↦ olLin S rounds v e lps pts tE rE curE zpE lpE ptE)
      [1, gen ^ rounds.length, ofK (addressOfIndex rE), tabs, ofK (addressOfIndex zpE),
        ofK (addressOfIndex lpE), ofK (addressOfIndex ptE)]
      (OlOut fs cert S rounds v e lps pts rE curE) exT
      ((rounds.length + 1) * fs fn_idx% «verify_keccak_loop0») := by
  have h := completeAt_ofLRDem (B := (rounds.length + 1) * fs fn_idx% «verify_keccak_loop0»)
    (ol_LR hfit κ (S := S) hmo v e hl hp tabs rE curE zpE lpE ptE htk (rounds.length - 1) 0 (by omega) tE)
    (fun x hx ↦ by rwa [show rounds.length - 1 + 2 = rounds.length + 1 by omega] at hx)
  have h' := CompleteAtDem.imp (CompleteAtDem.toE h (.free vk_loop0_exactFree)) (Out' := OlOut fs cert S rounds v e lps pts rE curE)
    fun _ r Lo Ld ⟨hr, tE', ws, he, h1, h2, h3, h4⟩ ↦ ⟨hr, tE', ws, he, h1, by simpa using h2,
      by rw [h3, Nat.sub_zero], by
        rw [Nat.sub_zero] at h4
        rw [h4, olRec, olRun_all]⟩
  simp only [olLinJ_zero, olArgs, pow_zero] at h'
  exact h'

end
end LeanVM.Guest.Functions.VerifySub
