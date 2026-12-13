/-
  Guest.Functions.KeccakGkr.OpenLoopC

  An iteration of `verify_keccak`'s opening loop (`verify_keccak_loop0`), completely, on its
  evaluated valuation.
-/

module

public import Guest.Functions.KeccakGkr.OpenLoop
public import Guest.Functions.KeccakGkr.LayerCBlock
public import Guest.Functions.ForwardEval.Eval
import Guest.Functions.KeccakGkr.FsComplete
import Guest.KernelLit
import Guest.StmtsAppend
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The opening loop's iteration, completely

`olσ rd w args`: the loop's body evaluated (`ForwardEval.ev`) from its seven arguments
`x, pack_g, rounds, tabs, z_pack, last_point, point`, the oracle `w` giving the frame run's address.
Its stores (`ol_st`) are the challenge at `z_pack·x` and the next record's five words.

`olRound_complete`: on such a valuation, the record `rounds·x^5` holding a pointer `t` to a run of
`S`'s capacity, the cursor, the claim and the two products, the stream holding `c₀, c₂` at the
cursor and the coordinates at `last_point·x`, `point·x`: the record's and the stores' pointers, the challenge and the run are the squeeze
of `c₀, c₂` absorbed into `S`, and with the challenge, the next record (its pointer the run's
address) and the frame run placed and the next iteration's relation when entered, the body holds.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.ForwardEval
open Common.Parameters Common.Transcript
open Common

@[expose] public section

/-- The loop's call of its next iteration. -/
def olCall : Stmt :=
  .callIf (.n 65) fn_idx% «verify_keccak_loop0» [.n 67, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]

/-- The body but its call and its return. -/
def olA : List Stmt := openLoopT.dropLast.dropLast

open LeanVM.Guest.KernelLit in
kernel_rfl ol_split : openLoopT = olA ++ [olCall, .ret []]

/-- The loop's number of parameters. -/
abbrev olNParams : ℕ := 7

theorem ol_chk : ForwardEval.chk olNParams openLoopT = some 68 := by decide +kernel

/-- The stores of the body. -/
def olSt : List Atom := storesOf olNParams openLoopT

theorem ol_st : olSt = [.load (.n 29) (.n 42) 0, .load (.n 45) (.n 10) 5, .load (.n 47) (.n 10) 6,
    .load (.n 52) (.n 10) 7, .load (.n 57) (.n 10) 8, .load (.n 62) (.n 10) 9] := by
  decide +kernel

/-- **The honest valuation of an iteration.** -/
noncomputable def olσ (rd : Reader) (w : ℕ → E) (args : List E) : Val :=
  Functions.Val.ofArgs (ev rd w args openLoopT)

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

/-- **Every statement of the body satisfies its equations.** -/
theorem ol_good (hl : args.length = olNParams) : ∀ s ∈ openLoopT, GoodS rd olSt w (olσ rd w args) s := by
  have h := (ev_spec rd w openLoopT args (by rw [hl]; exact ol_chk)).2.2
  rw [hl] at h
  exact h

theorem ol_param (hl : args.length = olNParams) {i : ℕ} (hi : i < olNParams) :
    olσ rd w args (.n i) = args.getD i 0 :=
  ev_params rd w (by rw [hl]; exact ol_chk) (by rw [hl]; exact hi)

theorem olσ_idx (v : V) : olσ rd w args v = olσ rd w args (.n v.idx) := rfl

end

theorem olA_atoms : olA.all isAtom = true := by decide +kernel

/-- The atoms the equations do not give: the loads, the permutation, the frame run. -/
def olRes : List Atom :=
  [.load (.n 11) (.n 10) 0, .load (.n 12) (.n 10) 1, .load (.n 13) (.n 12) 0,
    .load (.n 16) (.n 12) 1, .load (.n 19) (.n 11) 8, .load (.n 20) (.n 11) 9,
    .load (.n 21) (.n 11) 10, .load (.n 22) (.n 11) 11, .load (.n 23) (.n 11) 12,
    .keccak (rate2 12 25 ++ vRun 19 5 ++ zeroSlots 25) (vRun 29 13) fsFlags,
    .load (.n 29) (.n 42) 0, .frameAddr (.n 45) (vRun 29 13), .load (.n 45) (.n 10) 5,
    .load (.n 47) (.n 10) 6, .load (.n 48) (.n 10) 2, .load (.n 52) (.n 10) 7,
    .load (.n 53) (.n 10) 3, .load (.n 55) (.n 54) 0, .load (.n 57) (.n 10) 8,
    .load (.n 58) (.n 10) 4, .load (.n 60) (.n 59) 0, .load (.n 62) (.n 10) 9]

theorem ol_resid : resid (atomsL olA) = olRes := by decide +kernel

variable {C : CallRel} {rd : Reader} {w : ℕ → E} {σ : Val}

/-- **An iteration of the opening loop, completely.** -/
theorem olRound_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ openLoopT, GoodS rd olSt w σ s)
    {t cur cl ep ei c0 c2 lv pv : E} {S : KeccakState}
    (r0 : LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 0 t)
    (r1 : LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 1 cur)
    (r2 : LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 2 cl)
    (r3 : LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 3 ep)
    (r4 : LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 4 ei)
    (ht : ∀ j < 5, LoadHolds rd t (8 + j) ((capOf S).getD j 0))
    (lc0 : LoadHolds rd cur 0 c0) (lc2 : LoadHolds rd cur 1 c2)
    (llv : LoadHolds rd (σ (.n 5) * σ (.n 0)) 0 lv) (lpv : LoadHolds rd (σ (.n 6) * σ (.n 0)) 0 pv) :
    (σ (.n 10) = σ (.n 2) * σ (.n 0) ^ 5 ∧ σ (.n 11) = t ∧ σ (.n 12) = cur ∧
      σ (.n 42) = σ (.n 4) * σ (.n 0) ∧ σ (.n 54) = σ (.n 5) * σ (.n 0) ∧
      σ (.n 59) = σ (.n 6) * σ (.n 0) ∧ σ (.n 45) = w 45) ∧
    σ (.n 29) = ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1 ∧
      RunOf σ (vRun 29 13) ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.state ∧
      ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.pend = [] ∧
      σ (.n 65) = σ (.n 0) * gen + σ (.n 1) ∧ σ (.n 67) = σ (.n 0) * gen ∧
      ∀ {next : Prop} {kret : List E → Prop},
        LoadHolds rd (σ (.n 4) * σ (.n 0)) 0 (σ (.n 29)) →
        (Atom.frameAddr (.n 45) (vRun 29 13)).Holds rd σ →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 5 (σ (.n 45)) →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 6 (cur * gen ^ 2) →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 7 (c0 + σ (.n 29) * (cl + (1 + σ (.n 29)) * c2)) →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 8 (ep * ((1 + σ (.n 29)) + lv)) →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 9 (ei * ((1 + σ (.n 29)) + pv)) →
        IsInK (σ (.n 65)) →
        (σ (.n 65) ≠ 0 → C fn_idx% «verify_keccak_loop0»
          [σ (.n 67), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6)] []) →
        kret [] → Stmt.HoldsList C rd σ openLoopT next kret := by
  have gA : ∀ a, Stmt.atom a ∈ olA → Good rd olSt w σ a := fun a ha ↦
    hg (.atom a) (by rw [ol_split]; exact List.mem_append_left _ ha)
  have gT : ∀ a, Stmt.atom a ∈ openLoopT → Good rd olSt w σ a := fun a ha ↦ hg (.atom a) ha
  have cst : ∀ d e, Stmt.atom (.const (.n d) e) ∈ openLoopT → σ (.n d) = e := fun d e h ↦ gT _ h
  have add : ∀ d x y, Stmt.atom (.add (.n d) (.n x) (.n y)) ∈ openLoopT →
      σ (.n d) = σ (.n x) + σ (.n y) := fun d x y h ↦ gT _ h
  have mul : ∀ d x y, Stmt.atom (.mul (.n d) (.n x) (.n y)) ∈ openLoopT → x < d → y < d →
      σ (.n d) = σ (.n x) * σ (.n y) := fun d x y h hx hy ↦ good_mul ⟨hx, hy⟩ (gT _ h)
  have nS : ∀ d p off, Atom.load (.n d) (.n p) off ∉ [Atom.load (.n 29) (.n 42) 0,
      .load (.n 45) (.n 10) 5, .load (.n 47) (.n 10) 6, .load (.n 52) (.n 10) 7,
      .load (.n 57) (.n 10) 8, .load (.n 62) (.n 10) 9] → Atom.load (.n d) (.n p) off ∉ olSt :=
    fun d p off h ↦ by rw [ol_st]; exact h
  have ld : ∀ d p off, Stmt.atom (.load (.n d) (.n p) off) ∈ openLoopT →
      Atom.load (.n d) (.n p) off ∉ olSt → ∀ {v}, LoadHolds rd (σ (.n p)) off v → σ (.n d) = v :=
    fun d p off h hS v hv ↦ load_val (gT _ h) hS hv
  have yS : ∀ d p off, Atom.load (.n d) (.n p) off ∈ [Atom.load (.n 29) (.n 42) 0,
      .load (.n 45) (.n 10) 5, .load (.n 47) (.n 10) 6, .load (.n 52) (.n 10) 7,
      .load (.n 57) (.n 10) 8, .load (.n 62) (.n 10) 9] → Atom.load (.n d) (.n p) off ∈ olSt :=
    fun d p off h ↦ by rw [ol_st]; exact h
  -- the record's pointer
  have m7 := mul 7 0 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have m8 := mul 8 7 7 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have m9 := mul 9 8 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have m10 := mul 10 2 9 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have h10 : σ (.n 10) = σ (.n 2) * σ (.n 0) ^ 5 := by rw [m10, m9, m8, m7]; ring
  rw [← h10] at r0 r1 r2 r3 r4 ⊢
  have l11 := ld 11 10 0 (by simp [openLoopT]) (nS _ _ _ (by simp)) r0
  have l12 := ld 12 10 1 (by simp [openLoopT]) (nS _ _ _ (by simp)) r1
  -- the two words, packed
  have mN : ∀ off b, (b = 13 ∧ off = 0 ∨ b = 16 ∧ off = 1) → ∀ s ∈ fsNextT (.n 12) off b, s ∈ openLoopT := by
    rintro off b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) s hs <;>
      simp only [fsNextT, fsPackT, List.mem_cons, List.not_mem_nil, or_false] at hs <;>
      rcases hs with rfl | rfl | rfl <;> simp [openLoopT, fsNextT, fsPackT]
  obtain ⟨e13, -, H13⟩ := fsNext_complete (C := C) (S := olSt) (w := w) (cur := .n 12) (off := 0) (b := 13)
    (fun s hs ↦ hg s (mN _ _ (by simp) s hs))
    (nS _ _ _ (by simp)) (by rw [l12]; exact lc0)
  obtain ⟨e16, -, H16⟩ := fsNext_complete (C := C) (S := olSt) (w := w) (cur := .n 12) (off := 1) (b := 16)
    (fun s hs ↦ hg s (mN _ _ (by simp) s hs))
    (nS _ _ _ (by simp)) (by rw [l12]; exact lc2)
  have H13' := ((holdsList_atoms (C := C) (fsNextT_atoms (.n 12) 0 13) True (fun _ ↦ False)).1
    (H13 trivial)).1
  have H16' := ((holdsList_atoms (C := C) (fsNextT_atoms (.n 12) 1 16) True (fun _ ↦ False)).1
    (H16 trivial)).1
  have p13 := (fsNextT_facts (rd := rd) (σ := σ) H13').2
  have p16 := (fsNextT_facts (rd := rd) (σ := σ) H16').2
  -- the capacity, the padding run
  have hld : ∀ j < 5, σ (.n (19 + j)) = (capOf S).getD j 0 := by
    intro j hj
    refine ld (19 + j) 11 (8 + j) ?_ (nS _ _ _ ?_) (by rw [l11]; exact ht j hj) <;>
      interval_cases j <;> simp [openLoopT, stLoadT]
  have hcap : CapV σ (vRun 19 5) S := by
    unfold CapV
    refine List.ext_getElem (by simp [capOf]) fun j h1 h2 ↦ ?_
    have hj : j < 5 := by simpa using h1
    rw [List.getElem_map, getElem_vRun, hld j hj, List.getD_eq_getElem _ _ (by simpa [capOf] using hj)]
  have hz : ∀ j < 4, σ (.n (25 + j)) = 0 := by
    intro j hj
    interval_cases j <;> exact cst _ 0 (by simp [openLoopT, padRunT])
  have hpad : PadRunOk σ 24 :=
    ⟨cst _ keccakPadValue (by simp [openLoopT, padRunT]), hz 0 (by omega), hz 1 (by omega), hz 2 (by omega),
      hz 3 (by omega)⟩
  -- the permutation
  have hk := keccakA_complete (ins := rate2 12 25 ++ vRun 19 5) (outs := vRun 29 13) (z := 25)
    (by simp [rate2, rateIns]) (by simp) (gT _ (by simp [openLoopT, permA])) ⟨hz 0 (by omega), hz 1 (by omega)⟩
  obtain ⟨q1, q2, q3⟩ := sq2_run (b := 12) (z := 25) (c := 29) p13 p16 hz hcap hk
  rw [e13, e16] at q1 q2 q3
  -- the rest's values
  have m42 := mul 42 4 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have c43 := cst 43 (word 1 0) (by simp [openLoopT])
  have a44 := add 44 43 29 (by simp [openLoopT])
  have c46 := cst 46 (word 4 0) (by simp [openLoopT])
  have m47 := mul 47 12 46 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have l48 := ld 48 10 2 (by simp [openLoopT]) (nS _ _ _ (by simp)) r2
  have m49 := mul 49 44 16 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have a50 := add 50 48 49 (by simp [openLoopT])
  have m51 := mul 51 29 50 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have a52 := add 52 13 51 (by simp [openLoopT])
  have l53 := ld 53 10 3 (by simp [openLoopT]) (nS _ _ _ (by simp)) r3
  have m54 := mul 54 5 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have l55 := ld 55 54 0 (by simp [openLoopT]) (nS _ _ _ (by simp)) (by rw [m54]; exact llv)
  have a56 := add 56 44 55 (by simp [openLoopT])
  have m57 := mul 57 53 56 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have l58 := ld 58 10 4 (by simp [openLoopT]) (nS _ _ _ (by simp)) r4
  have m59 := mul 59 6 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have l60 := ld 60 59 0 (by simp [openLoopT]) (nS _ _ _ (by simp)) (by rw [m59]; exact lpv)
  have a61 := add 61 44 60 (by simp [openLoopT])
  have m62 := mul 62 58 61 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have c63 := cst 63 (word 2 0) (by simp [openLoopT])
  have m64 := mul 64 0 63 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have a65 := add 65 64 1 (by simp [openLoopT])
  have c66 := cst 66 (word 2 0) (by simp [openLoopT])
  have m67 := mul 67 0 66 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have wg : word 2 0 = gen := by rw [show (2 : ℕ) = 2 ^ 1 from rfl, word_two_pow (by norm_num), pow_one]
  have h65 : σ (.n 65) = σ (.n 0) * gen + σ (.n 1) := by rw [a65, m64, c63, wg]
  have h67 : σ (.n 67) = σ (.n 0) * gen := by rw [m67, c66, wg]
  refine ⟨⟨rfl, l11, l12, m42, m54, m59, gT (.frameAddr (.n 45) (vRun 29 13)) (by simp [openLoopT, addrT])⟩, q1, q2, q3, h65, h67,
    fun {next kret} sz hA s5 s6 s7 s8 s9 hK hC hr ↦ ?_⟩
  rw [ol_split, holdsList_append]
  refine block_holds olA_atoms hσ (fun s hs ↦ hg s (by rw [ol_split]; exact List.mem_append_left _ hs))
    (fun a ha ↦ Or.inl ?_) ?_
  · rw [ol_resid] at ha
    simp only [olRes, List.mem_cons, List.not_mem_nil, or_false] at ha
    have rd' : ∀ d p off, Stmt.atom (.load (.n d) (.n p) off) ∈ olA →
        Atom.load (.n d) (.n p) off ∉ olSt → ∀ {v}, LoadHolds rd (σ (.n p)) off v →
        (Atom.load (.n d) (.n p) off).Holds rd σ := fun d p off h hS v hv ↦ holds_read hS (gA _ h) hv
    have st' : ∀ d p off, Stmt.atom (.load (.n d) (.n p) off) ∈ olA →
        Atom.load (.n d) (.n p) off ∈ olSt → LoadHolds rd (σ (.n p)) off (σ (.n d)) →
        (Atom.load (.n d) (.n p) off).Holds rd σ := fun d p off h hS hv ↦ holds_store hS (gA _ h) hv
    have mA : ∀ a, Stmt.atom a ∈ openLoopT → Stmt.atom a ∈ olA := fun a h ↦ by
      rw [ol_split, List.mem_append] at h
      rcases h with h | h
      · exact h
      · simp [olCall] at h
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r0
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r1
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, fsNextT])) (nS _ _ _ (by simp)) (by rw [l12]; exact lc0)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, fsNextT])) (nS _ _ _ (by simp)) (by rw [l12]; exact lc2)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, stLoadT])) (nS _ _ _ (by simp)) (by rw [l11]; exact ht 0 (by omega))
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, stLoadT])) (nS _ _ _ (by simp)) (by rw [l11]; exact ht 1 (by omega))
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, stLoadT])) (nS _ _ _ (by simp)) (by rw [l11]; exact ht 2 (by omega))
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, stLoadT])) (nS _ _ _ (by simp)) (by rw [l11]; exact ht 3 (by omega))
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, stLoadT])) (nS _ _ _ (by simp)) (by rw [l11]; exact ht 4 (by omega))
    · exact hk
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp)) (by rw [m42]; exact sz)
    · exact hA
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp)) s5
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp))
        (by rw [m47, c46, word_g2', l12]; exact s6)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r2
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp))
        (by rw [a52, m51, a50, m49, a44, c43, word_one, l48, e13, e16]; exact s7)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r3
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) (by rw [m54]; exact llv)
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp))
        (by rw [m57, a56, a44, c43, word_one, l53, l55]; exact s8)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r4
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) (by rw [m59]; exact lpv)
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp))
        (by rw [m62, a61, a44, c43, word_one, l58, l60]; exact s9)
  · simp only [olCall, Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
    exact ⟨hK, hC, hr⟩

end
end LeanVM.Guest.Functions.VerifySub
