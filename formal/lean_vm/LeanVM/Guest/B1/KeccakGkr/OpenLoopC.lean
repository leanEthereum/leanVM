/-
  LeanVM.Guest.B1.KeccakGkr.OpenLoopC

  An iteration of `verify_keccak`'s opening loop (`verify_keccak_loop0`), completely, on its
  evaluated valuation.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.OpenLoop
public import LeanVM.Guest.B1.KeccakGkr.PackLoop
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.B1.Fwd.Eval
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.KernelLit
import LeanVM.Guest.StmtsAppend
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The opening loop's iteration, completely

`olσ rd w args`: the loop's body evaluated (`Fwd.ev`) from its six arguments
`x, pack_g, rounds, z_pack, last_point, point`, the oracle `w` giving the frame run's address.
Its stores (`ol_st`) are the challenge at `z_pack·x` and the next record's five words.

`olRound_complete`: on such a valuation, the record `rounds·x^5` holding a pointer `t` to a run of
`S`'s capacity, the cursor, the claim and the two products, the stream holding `c₀, c₂` at the
cursor and the coordinates at `last_point·x`, `point·x`: the record's and the stores' pointers, the challenge and the run are the squeeze
of `c₀, c₂` absorbed into `S`, and with the challenge, the next record (its pointer the run's
address) and the frame run placed and the next iteration's relation when entered, the body holds.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- The loop's call of its next iteration. -/
def olCall : Stmt :=
  .callIf (.n 79) fn_idx% «verify_keccak_loop0» [.n 81, .n 1, .n 2, .n 3, .n 4, .n 5]

/-- The body but its call and its return. -/
def olA : List Stmt := openLoopT.dropLast.dropLast

open LeanVM.Guest.KernelLit in
kernel_rfl ol_split : openLoopT = olA ++ [olCall, .ret []]

/-- The loop's number of parameters. -/
abbrev olNParams : ℕ := 6

theorem ol_chk : Fwd.chk olNParams openLoopT = some 82 := by decide +kernel

/-- The stores of the body. -/
def olSt : List Atom := storesOf olNParams openLoopT

theorem ol_st : olSt = [.load (.n 55) (.n 56) 0, .load (.n 59) (.n 9) 5, .load (.n 61) (.n 9) 6,
    .load (.n 66) (.n 9) 7, .load (.n 71) (.n 9) 8, .load (.n 76) (.n 9) 9] := by
  decide +kernel

/-- **The honest valuation of an iteration.** -/
noncomputable def olσ (rd : Reader) (w : ℕ → E) (args : List E) : Val :=
  B1.Val.ofArgs (ev rd w args openLoopT)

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
  [.load (.n 10) (.n 9) 0, .load (.n 11) (.n 9) 1, .load (.n 12) (.n 11) 0,
    .load (.n 21) (.n 11) 1, .load (.n 30) (.n 10) 8, .load (.n 31) (.n 10) 9,
    .load (.n 32) (.n 10) 10, .load (.n 33) (.n 10) 11, .load (.n 34) (.n 10) 12,
    .keccak (rate2 11 36 ++ vRun 30 5 ++ zeroSlots 36) (vRun 40 13) fsFlags,
    .load (.n 55) (.n 56) 0, .frameAddr (.n 59) (vRun 40 13), .load (.n 59) (.n 9) 5,
    .load (.n 61) (.n 9) 6, .load (.n 62) (.n 9) 2, .load (.n 66) (.n 9) 7,
    .load (.n 67) (.n 9) 3, .load (.n 69) (.n 68) 0, .load (.n 71) (.n 9) 8,
    .load (.n 72) (.n 9) 4, .load (.n 74) (.n 73) 0, .load (.n 76) (.n 9) 9]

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
    (llv : LoadHolds rd (σ (.n 4) * σ (.n 0)) 0 lv) (lpv : LoadHolds rd (σ (.n 5) * σ (.n 0)) 0 pv) :
    (σ (.n 9) = σ (.n 2) * σ (.n 0) ^ 5 ∧ σ (.n 10) = t ∧ σ (.n 11) = cur ∧
      σ (.n 56) = σ (.n 3) * σ (.n 0) ∧ σ (.n 68) = σ (.n 4) * σ (.n 0) ∧
      σ (.n 73) = σ (.n 5) * σ (.n 0) ∧ σ (.n 59) = w 59) ∧
    σ (.n 55) = ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1 ∧
      RunOf σ (vRun 40 13) ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.state ∧
      ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.pend = [] ∧
      σ (.n 79) = σ (.n 0) * gen + σ (.n 1) ∧ σ (.n 81) = σ (.n 0) * gen ∧
      ∀ {next : Prop} {kret : List E → Prop},
        LoadHolds rd (σ (.n 3) * σ (.n 0)) 0 (σ (.n 55)) →
        (Atom.frameAddr (.n 59) (vRun 40 13)).Holds rd σ →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 5 (σ (.n 59)) →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 6 (cur * gen ^ 2) →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 7 (c0 + σ (.n 55) * (cl + (1 + σ (.n 55)) * c2)) →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 8 (ep * ((1 + σ (.n 55)) + lv)) →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 9 (ei * ((1 + σ (.n 55)) + pv)) →
        IsInK (σ (.n 79)) →
        (σ (.n 79) ≠ 0 → C fn_idx% «verify_keccak_loop0»
          [σ (.n 81), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] []) →
        kret [] → Stmt.HoldsList C rd σ openLoopT next kret := by
  have gA : ∀ a, Stmt.atom a ∈ olA → Good rd olSt w σ a := fun a ha ↦
    hg (.atom a) (by rw [ol_split]; exact List.mem_append_left _ ha)
  have gT : ∀ a, Stmt.atom a ∈ openLoopT → Good rd olSt w σ a := fun a ha ↦ hg (.atom a) ha
  have cst : ∀ d e, Stmt.atom (.const (.n d) e) ∈ openLoopT → σ (.n d) = e := fun d e h ↦ gT _ h
  have add : ∀ d x y, Stmt.atom (.add (.n d) (.n x) (.n y)) ∈ openLoopT →
      σ (.n d) = σ (.n x) + σ (.n y) := fun d x y h ↦ gT _ h
  have mul : ∀ d x y, Stmt.atom (.mul (.n d) (.n x) (.n y)) ∈ openLoopT → x < d → y < d →
      σ (.n d) = σ (.n x) * σ (.n y) := fun d x y h hx hy ↦ good_mul ⟨hx, hy⟩ (gT _ h)
  have nS : ∀ d p off, Atom.load (.n d) (.n p) off ∉ [Atom.load (.n 55) (.n 56) 0,
      .load (.n 59) (.n 9) 5, .load (.n 61) (.n 9) 6, .load (.n 66) (.n 9) 7,
      .load (.n 71) (.n 9) 8, .load (.n 76) (.n 9) 9] → Atom.load (.n d) (.n p) off ∉ olSt :=
    fun d p off h ↦ by rw [ol_st]; exact h
  have ld : ∀ d p off, Stmt.atom (.load (.n d) (.n p) off) ∈ openLoopT →
      Atom.load (.n d) (.n p) off ∉ olSt → ∀ {v}, LoadHolds rd (σ (.n p)) off v → σ (.n d) = v :=
    fun d p off h hS v hv ↦ load_val (gT _ h) hS hv
  have yS : ∀ d p off, Atom.load (.n d) (.n p) off ∈ [Atom.load (.n 55) (.n 56) 0,
      .load (.n 59) (.n 9) 5, .load (.n 61) (.n 9) 6, .load (.n 66) (.n 9) 7,
      .load (.n 71) (.n 9) 8, .load (.n 76) (.n 9) 9] → Atom.load (.n d) (.n p) off ∈ olSt :=
    fun d p off h ↦ by rw [ol_st]; exact h
  -- the record's pointer
  have m6 := mul 6 0 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have m7 := mul 7 6 6 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have m8 := mul 8 7 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have m9 := mul 9 2 8 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have h9 : σ (.n 9) = σ (.n 2) * σ (.n 0) ^ 5 := by rw [m9, m8, m7, m6]; ring
  rw [← h9] at r0 r1 r2 r3 r4 ⊢
  have l10 := ld 10 9 0 (by simp [openLoopT]) (nS _ _ _ (by simp)) r0
  have l11 := ld 11 9 1 (by simp [openLoopT]) (nS _ _ _ (by simp)) r1
  -- the two words, packed
  have mN : ∀ off b, (b = 12 ∧ off = 0 ∨ b = 21 ∧ off = 1) → ∀ s ∈ fsNextT (.n 11) off b, s ∈ openLoopT := by
    rintro off b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) s hs <;> simp [openLoopT, hs]
  obtain ⟨e12, -, H12⟩ := fsNext_complete (C := C) (S := olSt) (w := w) (cur := .n 11) (off := 0) (b := 12)
    (fun s hs ↦ hg s (mN _ _ (by simp) s hs))
    (nS _ _ _ (by simp)) (by rw [l11]; exact lc0)
  obtain ⟨e21, -, H21⟩ := fsNext_complete (C := C) (S := olSt) (w := w) (cur := .n 11) (off := 1) (b := 21)
    (fun s hs ↦ hg s (mN _ _ (by simp) s hs))
    (nS _ _ _ (by simp)) (by rw [l11]; exact lc2)
  have H12' := ((holdsList_atoms (C := C) (fsNextT_atoms (.n 11) 0 12) True (fun _ ↦ False)).1
    (H12 trivial)).1
  have H21' := ((holdsList_atoms (C := C) (fsNextT_atoms (.n 11) 1 21) True (fun _ ↦ False)).1
    (H21 trivial)).1
  have p12 := (fsNextT_facts (rd := rd) (σ := σ) H12').2
  have p21 := (fsNextT_facts (rd := rd) (σ := σ) H21').2
  have c12 := fsPack_cells_limb2 (x := .n 12) (b := 13) (t := dsObserve) (by simp)
    fun s hs ↦ hg s (mN 0 12 (by simp) s (List.mem_cons_of_mem _ hs))
  have c21 := fsPack_cells_limb2 (x := .n 21) (b := 22) (t := dsObserve) (by simp)
    fun s hs ↦ hg s (mN 1 21 (by simp) s (List.mem_cons_of_mem _ hs))
  -- the capacity, the padding run
  have hld : ∀ j < 5, σ (.n (30 + j)) = (capOf S).getD j 0 := by
    intro j hj
    refine ld (30 + j) 10 (8 + j) ?_ (nS _ _ _ ?_) (by rw [l10]; exact ht j hj) <;>
      interval_cases j <;> simp [openLoopT, stLoadT]
  have hcap : CapV σ (vRun 30 5) S := by
    unfold CapV
    refine List.ext_getElem (by simp [capOf]) fun j h1 h2 ↦ ?_
    have hj : j < 5 := by simpa using h1
    rw [List.getElem_map, getElem_vRun, hld j hj, List.getD_eq_getElem _ _ (by simpa [capOf] using hj)]
  have hz : ∀ j < 4, σ (.n (36 + j)) = 0 := by
    intro j hj
    interval_cases j <;> exact cst _ 0 (by simp [openLoopT, padRunT])
  -- the permutation
  have hins : ∀ v ∈ rate2 11 36 ++ vRun 30 5, (σ v).limb 2 = 0 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · simp only [rate2, rateIns, List.take, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact c12.1
      · exact c12.2
      · exact c21.1
      · exact c21.2
      · exact zero_limb2 (hz 0 (by omega))
      · exact zero_limb2 (hz 1 (by omega))
      · exact zero_limb2 (hz 2 (by omega))
      · exact zero_limb2 (hz 3 (by omega))
    · exact capV_limb2 hcap v hv
  have hk := keccakA_complete (ins := rate2 11 36 ++ vRun 30 5) (outs := vRun 40 13) (z := 36)
    (by simp [rate2, rateIns]) (by simp) (gT _ (by simp [openLoopT, permA, openRate, rate2]))
    ⟨hz 0 (by omega), hz 1 (by omega)⟩ hins
  -- `challenge_from_state`
  have gc : ∀ x, Stmt.atom x ∈ challengeT (.n 40) (.n 41) 53 → Good rd olSt w σ x :=
    fun x hx ↦ gT x (by simp [openLoopT, hx])
  have HC : ∀ a, Stmt.atom a ∈ challengeT (.n 40) (.n 41) 53 → a.Holds rd σ := by
    intro a ha
    simp only [challengeT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl
    · exact holds_of_pure rfl (gc _ (by simp [challengeT]))
    · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gc _ (by simp [challengeT]))
    · exact holds_of_pure rfl (gc _ (by simp [challengeT]))
  obtain ⟨q1, q2, q3⟩ := sq2_run (b := 11) (z := 36) (c := 40) (d := 53) p12 p21 hz hcap hk
    (challengeT_facts HC)
  rw [e12, e21] at q1 q2 q3
  -- the rest's values
  have m56 := mul 56 3 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have c57 := cst 57 (word 1 0) (by simp [openLoopT])
  have a58 := add 58 57 55 (by simp [openLoopT])
  have c60 := cst 60 (word 4 0) (by simp [openLoopT])
  have m61 := mul 61 11 60 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have l62 := ld 62 9 2 (by simp [openLoopT]) (nS _ _ _ (by simp)) r2
  have m63 := mul 63 58 21 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have a64 := add 64 62 63 (by simp [openLoopT])
  have m65 := mul 65 55 64 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have a66 := add 66 12 65 (by simp [openLoopT])
  have l67 := ld 67 9 3 (by simp [openLoopT]) (nS _ _ _ (by simp)) r3
  have m68 := mul 68 4 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have l69 := ld 69 68 0 (by simp [openLoopT]) (nS _ _ _ (by simp)) (by rw [m68]; exact llv)
  have a70 := add 70 58 69 (by simp [openLoopT])
  have m71 := mul 71 67 70 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have l72 := ld 72 9 4 (by simp [openLoopT]) (nS _ _ _ (by simp)) r4
  have m73 := mul 73 5 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have l74 := ld 74 73 0 (by simp [openLoopT]) (nS _ _ _ (by simp)) (by rw [m73]; exact lpv)
  have a75 := add 75 58 74 (by simp [openLoopT])
  have m76 := mul 76 72 75 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have c77 := cst 77 (word 2 0) (by simp [openLoopT])
  have m78 := mul 78 0 77 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have a79 := add 79 78 1 (by simp [openLoopT])
  have c80 := cst 80 (word 2 0) (by simp [openLoopT])
  have m81 := mul 81 0 80 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have wg : word 2 0 = gen := by rw [show (2 : ℕ) = 2 ^ 1 from rfl, word_two_pow (by norm_num), pow_one]
  have h79 : σ (.n 79) = σ (.n 0) * gen + σ (.n 1) := by rw [a79, m78, c77, wg]
  have h81 : σ (.n 81) = σ (.n 0) * gen := by rw [m81, c80, wg]
  refine ⟨⟨rfl, l10, l11, m56, m68, m73, gT (.frameAddr (.n 59) (vRun 40 13)) (by simp [openLoopT, addrT])⟩, q1, q2, q3, h79, h81,
    fun {next kret} sz hA s5 s6 s7 s8 s9 hK hC hr ↦ ?_⟩
  rw [ol_split, holdsList_append]
  refine block_holds olA_atoms hσ (fun s hs ↦ hg s (by rw [ol_split]; exact List.mem_append_left _ hs))
    (fun a ha ↦ Or.inl ?_) ?_
  · rw [ol_resid] at ha
    simp only [olRes, List.mem_cons, List.not_mem_nil, or_false] at ha
    have rd' : ∀ d p off, Stmt.atom (.load (.n d) (.n p) off) ∈ olA →
        Atom.load (.n d) (.n p) off ∉ olSt → ∀ {v}, LoadHolds rd (σ (.n p)) off v →
        (Atom.load (.n d) (.n p) off).Holds rd σ := fun d p off h hS v hv ↦ VerifySub.holds_read hS (gA _ h) hv
    have st' : ∀ d p off, Stmt.atom (.load (.n d) (.n p) off) ∈ olA →
        Atom.load (.n d) (.n p) off ∈ olSt → LoadHolds rd (σ (.n p)) off (σ (.n d)) →
        (Atom.load (.n d) (.n p) off).Holds rd σ := fun d p off h hS hv ↦ VerifySub.holds_store hS (gA _ h) hv
    have mA : ∀ a, Stmt.atom a ∈ openLoopT → Stmt.atom a ∈ olA := fun a h ↦ by
      rw [ol_split, List.mem_append] at h
      rcases h with h | h
      · exact h
      · simp [olCall] at h
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r0
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r1
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, fsNextT])) (nS _ _ _ (by simp)) (by rw [l11]; exact lc0)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, fsNextT])) (nS _ _ _ (by simp)) (by rw [l11]; exact lc2)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, stLoadT])) (nS _ _ _ (by simp)) (by rw [l10]; exact ht 0 (by omega))
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, stLoadT])) (nS _ _ _ (by simp)) (by rw [l10]; exact ht 1 (by omega))
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, stLoadT])) (nS _ _ _ (by simp)) (by rw [l10]; exact ht 2 (by omega))
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, stLoadT])) (nS _ _ _ (by simp)) (by rw [l10]; exact ht 3 (by omega))
    · exact rd' _ _ _ (mA _ (by simp [openLoopT, stLoadT])) (nS _ _ _ (by simp)) (by rw [l10]; exact ht 4 (by omega))
    · exact hk
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp)) (by rw [m56]; exact sz)
    · exact hA
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp)) s5
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp))
        (by rw [m61, c60, word_g2', l11]; exact s6)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r2
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp))
        (by rw [a66, m65, a64, m63, a58, c57, word_one, l62, e12, e21]; exact s7)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r3
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) (by rw [m68]; exact llv)
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp))
        (by rw [m71, a70, a58, c57, word_one, l67, l69]; exact s8)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r4
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) (by rw [m73]; exact lpv)
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp))
        (by rw [m76, a75, a58, c57, word_one, l72, l74]; exact s9)
  · simp only [olCall, Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
    exact ⟨hK, hC, hr⟩

end
end LeanVM.Guest.B1.VerifySub
