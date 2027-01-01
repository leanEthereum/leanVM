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
import LeanVM.Core.StmtsAppend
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- The loop's call of its next iteration. -/
def olCall : Stmt :=
  .callIf (.n 76) fn_idx% «verify_keccak_loop0» [.n 78, .n 1, .n 2, .n 3, .n 4, .n 5]

/-- The body but its call and its return. -/
def olA : List Stmt := openLoopT.dropLast.dropLast

open LeanVM.Guest.KernelLit in
kernel_rfl ol_split : openLoopT = olA ++ [olCall, .ret []]

/-- The loop's number of parameters. -/
abbrev olNParams : ℕ := 6

theorem ol_chk : Fwd.chk olNParams openLoopT = some 79 := by decide +kernel

/-- The stores of the body. -/
def olSt : List Atom := storesOf olNParams openLoopT

theorem ol_st : olSt = [.load (.n 52) (.n 53) 0, .load (.n 56) (.n 9) 5, .load (.n 58) (.n 9) 6,
    .load (.n 63) (.n 9) 7, .load (.n 68) (.n 9) 8, .load (.n 73) (.n 9) 9] := by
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
    .keccak (rate2 11 35 ++ vRun 30 4) (vRun 38 12) fsFlags,
    .load (.n 52) (.n 53) 0, .frameAddr (.n 56) (vRun 38 12), .load (.n 56) (.n 9) 5,
    .load (.n 58) (.n 9) 6, .load (.n 59) (.n 9) 2, .load (.n 63) (.n 9) 7,
    .load (.n 64) (.n 9) 3, .load (.n 66) (.n 65) 0, .load (.n 68) (.n 9) 8,
    .load (.n 69) (.n 9) 4, .load (.n 71) (.n 70) 0, .load (.n 73) (.n 9) 9]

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
      σ (.n 53) = σ (.n 3) * σ (.n 0) ∧ σ (.n 65) = σ (.n 4) * σ (.n 0) ∧
      σ (.n 70) = σ (.n 5) * σ (.n 0) ∧ σ (.n 56) = w 56) ∧
    σ (.n 52) = ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1 ∧
      RunOf σ (vRun 38 12) ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.state ∧
      ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.pend = [] ∧
      σ (.n 76) = σ (.n 0) * gen + σ (.n 1) ∧ σ (.n 78) = σ (.n 0) * gen ∧
      ∀ {next : Prop} {kret : List E → Prop},
        LoadHolds rd (σ (.n 3) * σ (.n 0)) 0 (σ (.n 52)) →
        (Atom.frameAddr (.n 56) (vRun 38 12)).Holds rd σ →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 5 (σ (.n 56)) →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 6 (cur * gen ^ 2) →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 7 (c0 + σ (.n 52) * (cl + (1 + σ (.n 52)) * c2)) →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 8 (ep * ((1 + σ (.n 52)) + lv)) →
        LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 9 (ei * ((1 + σ (.n 52)) + pv)) →
        IsInK (σ (.n 76)) →
        (σ (.n 76) ≠ 0 → C fn_idx% «verify_keccak_loop0»
          [σ (.n 78), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] []) →
        kret [] → Stmt.HoldsList C rd σ openLoopT next kret := by
  have gA : ∀ a, Stmt.atom a ∈ olA → Good rd olSt w σ a := fun a ha ↦
    hg (.atom a) (by rw [ol_split]; exact List.mem_append_left _ ha)
  have gT : ∀ a, Stmt.atom a ∈ openLoopT → Good rd olSt w σ a := fun a ha ↦ hg (.atom a) ha
  have cst : ∀ d e, Stmt.atom (.const (.n d) e) ∈ openLoopT → σ (.n d) = e := fun d e h ↦ gT _ h
  have add : ∀ d x y, Stmt.atom (.add (.n d) (.n x) (.n y)) ∈ openLoopT →
      σ (.n d) = σ (.n x) + σ (.n y) := fun d x y h ↦ gT _ h
  have mul : ∀ d x y, Stmt.atom (.mul (.n d) (.n x) (.n y)) ∈ openLoopT → x < d → y < d →
      σ (.n d) = σ (.n x) * σ (.n y) := fun d x y h hx hy ↦ good_mul ⟨hx, hy⟩ (gT _ h)
  have nS : ∀ d p off, Atom.load (.n d) (.n p) off ∉ [Atom.load (.n 52) (.n 53) 0,
      .load (.n 56) (.n 9) 5, .load (.n 58) (.n 9) 6, .load (.n 63) (.n 9) 7,
      .load (.n 68) (.n 9) 8, .load (.n 73) (.n 9) 9] → Atom.load (.n d) (.n p) off ∉ olSt :=
    fun d p off h ↦ by rw [ol_st]; exact h
  have ld : ∀ d p off, Stmt.atom (.load (.n d) (.n p) off) ∈ openLoopT →
      Atom.load (.n d) (.n p) off ∉ olSt → ∀ {v}, LoadHolds rd (σ (.n p)) off v → σ (.n d) = v :=
    fun d p off h hS v hv ↦ load_val (gT _ h) hS hv
  have yS : ∀ d p off, Atom.load (.n d) (.n p) off ∈ [Atom.load (.n 52) (.n 53) 0,
      .load (.n 56) (.n 9) 5, .load (.n 58) (.n 9) 6, .load (.n 63) (.n 9) 7,
      .load (.n 68) (.n 9) 8, .load (.n 73) (.n 9) 9] → Atom.load (.n d) (.n p) off ∈ olSt :=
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
  have hcap : CapV σ (vRun 30 4) S := by
    unfold CapV
    refine List.ext_getElem (by simp [capOf]) fun j h1 h2 ↦ ?_
    have hj : j < 5 := by simpa using h1
    rw [List.getElem_map, getElem_vRun, hld j hj, List.getD_eq_getElem _ _ (by simpa [capOf] using hj)]
  have hz : σ (.n 35) = 0 := cst _ 0 (by simp [openLoopT, padRunT])
  -- the permutation
  have hins : ∀ v ∈ rate2 11 35, (σ v).limb 2 = 0 := by
    intro v hv
    rcases mem_rateIns hv with h | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      exacts [c12.1, c12.2, c21.1, c21.2]
    · exact zero_limb2 hz
  have hk := keccakA_complete (ins := rate2 11 35 ++ vRun 30 4) (outs := vRun 38 12)
    (by simp [rate2, rateIns]) (by simp) (gT _ (by simp [openLoopT, permA, openRate, rate2]))
    (cells0_of (by simp [rate2, rateIns]) hins hcap)
  -- `challenge_from_state`
  have gc : ∀ x, Stmt.atom x ∈ challengeT (.n 38) (.n 39) 50 → Good rd olSt w σ x :=
    fun x hx ↦ gT x (by simp [openLoopT, hx])
  have HC : ∀ a, Stmt.atom a ∈ challengeT (.n 38) (.n 39) 50 → a.Holds rd σ := by
    intro a ha
    simp only [challengeT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl
    · exact holds_of_pure rfl (gc _ (by simp [challengeT]))
    · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gc _ (by simp [challengeT]))
    · exact holds_of_pure rfl (gc _ (by simp [challengeT]))
  obtain ⟨q1, q2, q3⟩ := sq2_run (b := 11) (z := 35) (c := 38) (d := 50) p12 p21 hz hcap hk
    (challengeT_facts HC)
  rw [e12, e21] at q1 q2 q3
  -- the rest's values
  have m53 := mul 53 3 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have c54 := cst 54 (word 1 0) (by simp [openLoopT])
  have a55 := add 55 54 52 (by simp [openLoopT])
  have c57 := cst 57 (word 4 0) (by simp [openLoopT])
  have m58 := mul 58 11 57 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have l59 := ld 59 9 2 (by simp [openLoopT]) (nS _ _ _ (by simp)) r2
  have m60 := mul 60 55 21 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have a61 := add 61 59 60 (by simp [openLoopT])
  have m62 := mul 62 52 61 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have a63 := add 63 12 62 (by simp [openLoopT])
  have l64 := ld 64 9 3 (by simp [openLoopT]) (nS _ _ _ (by simp)) r3
  have m65 := mul 65 4 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have l66 := ld 66 65 0 (by simp [openLoopT]) (nS _ _ _ (by simp)) (by rw [m65]; exact llv)
  have a67 := add 67 55 66 (by simp [openLoopT])
  have m68 := mul 68 64 67 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have l69 := ld 69 9 4 (by simp [openLoopT]) (nS _ _ _ (by simp)) r4
  have m70 := mul 70 5 0 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have l71 := ld 71 70 0 (by simp [openLoopT]) (nS _ _ _ (by simp)) (by rw [m70]; exact lpv)
  have a72 := add 72 55 71 (by simp [openLoopT])
  have m73 := mul 73 69 72 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have c74 := cst 74 (word 2 0) (by simp [openLoopT])
  have m75 := mul 75 0 74 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have a76 := add 76 75 1 (by simp [openLoopT])
  have c77 := cst 77 (word 2 0) (by simp [openLoopT])
  have m78 := mul 78 0 77 (by simp [openLoopT]) (by norm_num) (by norm_num)
  have wg : word 2 0 = gen := by rw [show (2 : ℕ) = 2 ^ 1 from rfl, word_two_pow (by norm_num), pow_one]
  have h76 : σ (.n 76) = σ (.n 0) * gen + σ (.n 1) := by rw [a76, m75, c74, wg]
  have h78 : σ (.n 78) = σ (.n 0) * gen := by rw [m78, c77, wg]
  refine ⟨⟨rfl, l10, l11, m53, m65, m70, gT (.frameAddr (.n 56) (vRun 38 12)) (by simp [openLoopT, addrT])⟩, q1, q2, q3, h76, h78,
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
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp)) (by rw [m53]; exact sz)
    · exact hA
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp)) s5
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp))
        (by rw [m58, c57, word_g2', l11]; exact s6)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r2
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp))
        (by rw [a63, m62, a61, m60, a55, c54, word_one, l59, e12, e21]; exact s7)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r3
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) (by rw [m65]; exact llv)
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp))
        (by rw [m68, a67, a55, c54, word_one, l64, l66]; exact s8)
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) r4
    · exact rd' _ _ _ (mA _ (by simp [openLoopT])) (nS _ _ _ (by simp)) (by rw [m70]; exact lpv)
    · exact st' _ _ _ (mA _ (by simp [openLoopT])) (yS _ _ _ (by simp))
        (by rw [m73, a72, a55, c54, word_one, l69, l71]; exact s9)
  · simp only [olCall, Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
    exact ⟨hK, hC, hr⟩

end
end LeanVM.Guest.B1.VerifySub
