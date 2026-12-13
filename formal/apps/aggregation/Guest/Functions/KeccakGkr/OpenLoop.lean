/-
  Guest.Functions.KeccakGkr.OpenLoop

  The opening's loop of `verify_keccak` (`verify_keccak_loop0`): a plain round of degree two per
  pack coordinate, its record carrying `eq(P, step)` and `eq(rho, step)` so far.
-/

module

public import Guest.Data.NameStrings
import Guest.KernelLit
public import Guest.Functions.Common.Basic
public import Guest.CoreData
public import Guest.Functions.KeccakGkr.InterfaceP
import Guest.Functions.KeccakGkr.Lib
public import Guest.Functions.KeccakGkr.PackLoop
import Guest.Functions.KeccakGkr.VkSpec
import Guest.Functions.Common.Find
import Guest.Functions.Common.Run
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD
import Guest.StmtsAppend

/-!
# The opening's loop

`verify_keccak_loop0(xt, pack_g, rounds, tabs, z_pack, last_point, point)`: at `xt = g^j` the
record `rounds·g^(5j)` holds a pointer to the carried state, the cursor, the claim, `eq_pack` and
`eq_inst` (`OPEN_SLOTS = 5` words); the round reads `c₀`, `c₂` at the cursor, permutes them with
the five words loaded through the pointer, stores the challenge `c` at `z_pack·g^j`, and writes
the next record: the address of the permutation's run, the cursor `·g^2`, the claim
`c₀ + c·(claim + (1 + c)·c₂)`, `eq_pack·(1 + c + last_point[j])`, `eq_inst·(1 + c + point[j])`.
`openLoop_sound`: from `xt = 1` to `pack_g = g^m`, the rounds are `plainRun` of the stream words,
the last record holds a pointer naming the final state, the cursor and claim and the two products
as `eqEval`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Transcript Iop
open Common Common.Parameters

@[expose] public section

variable {rd : Reader}

/-- The loop's body. -/
def openLoopT : List Stmt :=
  [.atom (.mul (.n 7) (.n 0) (.n 0)), .atom (.mul (.n 8) (.n 7) (.n 7)),
    .atom (.mul (.n 9) (.n 8) (.n 0)), .atom (.mul (.n 10) (.n 2) (.n 9)),
    .atom (.load (.n 11) (.n 10) 0), .atom (.load (.n 12) (.n 10) 1)] ⧺
  fsNextT (.n 12) 0 13 ⧺ fsNextT (.n 12) 1 16 ⧺ stLoadT (.n 11) 19 ⧺ padRunT 24 ⧺
  [permA (rate2 12 25 ++ vRun 19 5) (vRun 29 13) 25,
    .atom (.mul (.n 42) (.n 4) (.n 0)), .atom (.load (.n 29) (.n 42) 0),
    .atom (.const (.n 43) (word 1 0)), .atom (.add (.n 44) (.n 43) (.n 29)),
    addrT 45 (vRun 29 13), .atom (.load (.n 45) (.n 10) 5), .atom (.const (.n 46) (word 4 0)),
    .atom (.mul (.n 47) (.n 12) (.n 46)), .atom (.load (.n 47) (.n 10) 6),
    .atom (.load (.n 48) (.n 10) 2), .atom (.mul (.n 49) (.n 44) (.n 16)),
    .atom (.add (.n 50) (.n 48) (.n 49)), .atom (.mul (.n 51) (.n 29) (.n 50)),
    .atom (.add (.n 52) (.n 13) (.n 51)), .atom (.load (.n 52) (.n 10) 7),
    .atom (.load (.n 53) (.n 10) 3), .atom (.mul (.n 54) (.n 5) (.n 0)),
    .atom (.load (.n 55) (.n 54) 0), .atom (.add (.n 56) (.n 44) (.n 55)),
    .atom (.mul (.n 57) (.n 53) (.n 56)), .atom (.load (.n 57) (.n 10) 8),
    .atom (.load (.n 58) (.n 10) 4), .atom (.mul (.n 59) (.n 6) (.n 0)),
    .atom (.load (.n 60) (.n 59) 0), .atom (.add (.n 61) (.n 44) (.n 60)),
    .atom (.mul (.n 62) (.n 58) (.n 61)), .atom (.load (.n 62) (.n 10) 9),
    .atom (.const (.n 63) (word 2 0)), .atom (.mul (.n 64) (.n 0) (.n 63)),
    .atom (.add (.n 65) (.n 64) (.n 1)), .atom (.const (.n 66) (word 2 0)),
    .atom (.mul (.n 67) (.n 0) (.n 66)),
    .callIf (.n 65) fn_idx% «verify_keccak_loop0»
      [.n 67, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6],
    .ret []]

open LeanVM.Guest.KernelLit in
kernel_rfl openLoop_body : (fn% «verify_keccak_loop0»).body = openLoopT

theorem find_openLoop : coreProgram.find? fn_idx% «verify_keccak_loop0» = some
    fn% «verify_keccak_loop0» :=
  coreProgram_find?_at (j := idx% «verify_keccak_loop0») rfl

/-- One iteration's facts at `x`: the record at `R·x^5`, the round's words; from a state its
pointer names, the round's squeeze, its challenge stored, the next record. -/
def OpenStep (R zp lp pt x : E) : Prop :=
  ∃ t cur cl ep ei c0 c2 lv pv : E,
    LoadHolds rd (R * x ^ 5) 0 t ∧ LoadHolds rd (R * x ^ 5) 1 cur ∧
    LoadHolds rd (R * x ^ 5) 2 cl ∧ LoadHolds rd (R * x ^ 5) 3 ep ∧
    LoadHolds rd (R * x ^ 5) 4 ei ∧ LoadHolds rd cur 0 c0 ∧ LoadHolds rd cur 1 c2 ∧
    LoadHolds rd (lp * x) 0 lv ∧ LoadHolds rd (pt * x) 0 pv ∧
    LoadHolds rd (R * x ^ 5) 6 (cur * gen ^ 2) ∧
    ∀ S, PtrOf rd t S →
      (((⟨S, []⟩ : Fs).absorb c0 dsObserve).absorb c2 dsObserve).squeeze.2.pend = [] ∧
      LoadHolds rd (zp * x) 0 (((⟨S, []⟩ : Fs).absorb c0 dsObserve).absorb c2 dsObserve).squeeze.1 ∧
      (∃ t', StateAt rd t'
          (((⟨S, []⟩ : Fs).absorb c0 dsObserve).absorb c2 dsObserve).squeeze.2.state ∧
        LoadHolds rd (R * x ^ 5) 5 t') ∧
      (∀ ch, ch = (((⟨S, []⟩ : Fs).absorb c0 dsObserve).absorb c2 dsObserve).squeeze.1 →
        LoadHolds rd (R * x ^ 5) 7 (c0 + ch * (cl + (1 + ch) * c2)) ∧
        LoadHolds rd (R * x ^ 5) 8 (ep * (1 + ch + lv)) ∧
        LoadHolds rd (R * x ^ 5) 9 (ei * (1 + ch + pv)))

theorem eqEval_snoc' (l r : List E) (a b : E) (h : l.length = r.length) :
    eqEval (l ++ [a]) (r ++ [b]) = eqEval l r * (1 + a + b) := by
  simp [eqEval, List.zipWith_append h, List.foldl_append]

theorem pairs_length (ms : List (E × E)) : (ms.flatMap fun m ↦ [m.1, m.2]).length = 2 * ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [ih]; ring

theorem take_succ_getD (l : List E) {j : ℕ} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l.getD j 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
  rfl

theorem rec_shift {R : E} {j k : ℕ} {v : E} (h : LoadHolds rd (R * gen ^ (5 * j)) (5 + k) v) :
    LoadHolds rd (R * gen ^ (5 * (j + 1))) k v := by
  rw [loadHolds_mul_gen_pow] at h ⊢
  rwa [show 5 * (j + 1) + k = 5 * j + (5 + k) by ring]

theorem word_g2' : word 4 0 = gen ^ 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl]; exact word_two_pow (by decide)

/-- **An iteration.** -/
theorem openLoop_step (d : ℕ) (x N R tb zp lp pt : E)
    (h : coreProgram.relN rd (d + 1) fn_idx% «verify_keccak_loop0» [x, N, R, tb, zp, lp, pt] []) :
    OpenStep (rd := rd) R zp lp pt x ∧
      (x * gen + N ≠ 0 → coreProgram.relN rd d fn_idx% «verify_keccak_loop0»
        [x * gen, N, R, tb, zp, lp, pt] []) := by
  obtain ⟨fn', hf', σ, hpar, hbody⟩ := h
  rw [find_openLoop] at hf'
  cases hf'
  rw [show (fn% «verify_keccak_loop0»).params = (List.range 7).map V.n from rfl] at hpar
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hpar
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hpar
  rw [openLoop_body, openLoopT, holdsList_append, holdsList_append, holdsList_append,
    holdsList_append, holdsList_append] at hbody
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at hbody
  obtain ⟨e7, e8, e9, e10, l11, l12, hbody⟩ := hbody
  obtain ⟨⟨l13, p13⟩, hbody⟩ := (holds_fsNextT _ _ _ _ _).1 hbody
  obtain ⟨⟨l16, p16⟩, hbody⟩ := (holds_fsNextT _ _ _ _ _).1 hbody
  obtain ⟨hst, hbody⟩ := (holds_stLoadT _ _ _ _).1 hbody
  obtain ⟨⟨-, z25, z26, z27, z28⟩, hbody⟩ := (holds_padRunT _ _ _).1 hbody
  simp only [permA, addrT, Stmt.Holds] at hbody
  obtain ⟨hk, e42, l29, e43, e44, hA, l45, e46, e47, l47, l48, e49, e50, e51, e52, l52, l53, e54,
    l55, e56, e57, l57, l58, e59, l60, e61, e62, l62, e63, e64, e65, e66, e67, -, hcall, -⟩ := hbody
  have hR : σ (.n 10) = σ (.n 2) * σ (.n 0) ^ 5 := by
    rw [e10, e9, e8, e7]; ring
  rw [hR] at l11 l12 l45 l47 l48 l52 l53 l57 l58 l62
  have h44 : σ (.n 44) = 1 + σ (.n 29) := by rw [e44, e43, word_one]
  refine ⟨⟨_, _, _, _, _, _, _, _, _, l11, l12, l48, l53, l58, l13, l16,
    by rw [← e54]; exact l55, by rw [← e59]; exact l60,
    by rw [e47, e46, word_g2'] at l47; exact l47, fun S hS ↦ ?_⟩, fun hne ↦ ?_⟩
  · obtain ⟨q1, q2, q3⟩ := sq2_run (b := 12) (by simpa using p13) (by simpa using p16)
      (fun j hj ↦ by interval_cases j; exacts [z25, z26, z27, z28])
      (capV_of_load hst hS) hk
    change σ (.n 29) = (((⟨S, []⟩ : Fs).absorb _ dsObserve).absorb _ dsObserve).squeeze.1 at q1
    change RunOf σ (vRun 29 13) (((⟨S, []⟩ : Fs).absorb _ dsObserve).absorb _ dsObserve).squeeze.2.state at q2
    change (((⟨S, []⟩ : Fs).absorb _ dsObserve).absorb _ dsObserve).squeeze.2.pend = [] at q3
    refine ⟨q3, by rw [← q1, ← e42]; exact l29, ⟨_, addrT_stateAt (by simp) hA q2, l45⟩,
      fun ch hch ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [e52, e51, e50, e49, h44, q1, ← hch] at l52; exact l52
    · rw [e57, e56, h44, q1, ← hch] at l57; exact l57
    · rw [e62, e61, h44, q1, ← hch] at l62; exact l62
  · have h65 : σ (.n 65) = σ (.n 0) * gen + σ (.n 1) := by rw [e65, e64, e63, word_gen]
    have h67 : σ (.n 67) = σ (.n 0) * gen := by rw [e67, e66, word_gen]
    have := hcall (by rw [h65]; exact hne)
    simpa [h67] using this

/-- **The loop** from `xt = 1` to `pack_g = g^m` (`0 < m < ordG`): every iteration's facts. -/
theorem openLoop_all {N R tb zp lp pt : E} {m : ℕ} (hN : N = gen ^ m) (hm : m < ordG)
    (h : coreProgram.Rel rd fn_idx% «verify_keccak_loop0» [1, N, R, tb, zp, lp, pt] []) :
    ∀ j < m, OpenStep (rd := rd) R zp lp pt (gen ^ j) :=
  fun j hj ↦ loop_sound (P := coreProgram) (f := fn_idx% «verify_keccak_loop0»)
    (ps := [N, R, tb, zp, lp, pt]) (N := N) (B := OpenStep (rd := rd) R zp lp pt)
    (fun d x hx ↦ openLoop_step d x N R tb zp lp pt hx) hN hm 0 (by simpa using h) j
    (Nat.zero_le _) hj

/-- **The loop, as plain rounds**: from the first record (a pointer naming `S`, the cursor `cur`,
the claim `v`, `1`, `e`) and the coordinates `lps`, `pts` at `lp`, `pt`, the `m` rounds are
`plainRun` of the stream words at `cur`, their challenges at `zp`; record `m` holds a pointer naming
the final state, the cursor `cur·g^(2m)`, the final claim, `eqEval lps chs` and
`e·eqEval pts chs`. -/
theorem openLoop_sound {N R tb zp lp pt : E}
    {m : ℕ} (hN : N = gen ^ m) (hm : m < ordG)
    (h : coreProgram.Rel rd fn_idx% «verify_keccak_loop0» [1, N, R, tb, zp, lp, pt] [])
    {t cur v e : E} {S : KeccakState} {lps pts : List E} (hlpL : m ≤ lps.length)
    (hptL : m ≤ pts.length) (hlp : ReadsAt rd lp lps) (hpt : ReadsAt rd pt pts)
    (h0 : LoadHolds rd R 0 t) (h1 : LoadHolds rd R 1 cur) (h2 : LoadHolds rd R 2 v)
    (h3 : LoadHolds rd R 3 1) (h4 : LoadHolds rd R 4 e) (ht : PtrOf rd t S) :
    ∃ rounds : List (E × E), rounds.length = m ∧
      ReadsAt rd cur (rounds.flatMap fun c ↦ [c.1, c.2]) ∧
      ReadsAt rd zp (plainRun rounds v ⟨S, []⟩).1 ∧ (plainRun rounds v ⟨S, []⟩).2.2.pend = [] ∧
      ∃ t', PtrOf rd t' (plainRun rounds v ⟨S, []⟩).2.2.state ∧
        LoadHolds rd (R * gen ^ (5 * m)) 0 t' ∧
        LoadHolds rd (R * gen ^ (5 * m)) 1 (cur * gen ^ (2 * m)) ∧
        LoadHolds rd (R * gen ^ (5 * m)) 2 (plainRun rounds v ⟨S, []⟩).2.1 ∧
        LoadHolds rd (R * gen ^ (5 * m)) 3 (eqEval (lps.take m) (plainRun rounds v ⟨S, []⟩).1) ∧
        LoadHolds rd (R * gen ^ (5 * m)) 4 (e * eqEval (pts.take m) (plainRun rounds v ⟨S, []⟩).1) := by
  have hall := openLoop_all hN hm h
  -- the invariant after `j` rounds
  have inv : ∀ j ≤ m, ∃ rounds : List (E × E), rounds.length = j ∧
      ReadsAt rd cur (rounds.flatMap fun c ↦ [c.1, c.2]) ∧
      ReadsAt rd zp (plainRun rounds v ⟨S, []⟩).1 ∧ (plainRun rounds v ⟨S, []⟩).2.2.pend = [] ∧
      ∃ t', PtrOf rd t' (plainRun rounds v ⟨S, []⟩).2.2.state ∧
        LoadHolds rd (R * gen ^ (5 * j)) 0 t' ∧
        LoadHolds rd (R * gen ^ (5 * j)) 1 (cur * gen ^ (2 * j)) ∧
        LoadHolds rd (R * gen ^ (5 * j)) 2 (plainRun rounds v ⟨S, []⟩).2.1 ∧
        LoadHolds rd (R * gen ^ (5 * j)) 3 (eqEval (lps.take j) (plainRun rounds v ⟨S, []⟩).1) ∧
        LoadHolds rd (R * gen ^ (5 * j)) 4
          (e * eqEval (pts.take j) (plainRun rounds v ⟨S, []⟩).1) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨[], rfl, readsAt_nil _ _, readsAt_nil _ _, rfl, t, ht, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using h0
      · simpa using h1
      · simpa [plainRun] using h2
      · simpa [plainRun, eqEval] using h3
      · simpa [plainRun, eqEval] using h4
    | succ j ih =>
      intro hj
      obtain ⟨rounds, hlen, hcur, hzp, hpe, t', htok, r0, r1, r2, r3, r4⟩ := ih (by omega)
      obtain ⟨t1, cur1, cl, ep, ei, c0, c2, lv, pv, l0, l1, l2, l3, l4, lc0, lc2, llv, lpv, n1,
        hstep⟩ := hall j (by omega)
      rw [← pow_mul, mul_comm j 5] at l0 l1 l2 l3 l4 n1 hstep
      rw [loadHolds_unique l0 r0] at hstep
      rw [loadHolds_unique l1 r1] at lc0 lc2 n1
      set s := plainRun rounds v ⟨S, []⟩ with hs
      have hsE : s.2.2 = ⟨s.2.2.state, []⟩ := Fs.eq_of_pend hpe
      obtain ⟨hpe2, lch, ⟨t2, hst2, n0⟩, hrest⟩ := hstep s.2.2.state htok
      set ch := (((⟨s.2.2.state, []⟩ : Fs).absorb c0 dsObserve).absorb c2 dsObserve).squeeze.1
        with hch
      obtain ⟨n2, n3, n4⟩ := hrest ch rfl
      rw [loadHolds_unique l2 r2] at n2
      rw [loadHolds_unique l3 r3] at n3
      rw [loadHolds_unique l4 r4] at n4
      have hlast : plainRun [(c0, c2)] s.2.1 s.2.2 =
          ([ch], c0 + ch * ((s.2.1 + c2) + ch * c2),
            (((⟨s.2.2.state, []⟩ : Fs).absorb c0 dsObserve).absorb c2 dsObserve).squeeze.2) := by
        conv_lhs => rw [hsE]
        simp only [plainRun, hch]
      have hrun : plainRun (rounds ++ [(c0, c2)]) v ⟨S, []⟩ = (s.1 ++ [ch],
          c0 + ch * ((s.2.1 + c2) + ch * c2),
          (((⟨s.2.2.state, []⟩ : Fs).absorb c0 dsObserve).absorb c2 dsObserve).squeeze.2) := by
        rw [plainRun_append]
        dsimp only
        rw [← hs, hlast]
      have hlen' : rounds.length = j := hlen
      have hptsL : s.1.length = j := by rw [hs, plainRun_length, hlen]
      refine ⟨rounds ++ [(c0, c2)], by simp [hlen], ?_, ?_, ?_, t2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.flatMap_append, readsAt_append]
        refine ⟨hcur, ?_⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pairs_length, hlen]
        intro k hk
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k
        · simpa using lc0
        · simpa using lc2
      · rw [hrun, readsAt_append]
        refine ⟨hzp, ?_⟩
        intro k hk
        obtain rfl : k = 0 := by simpa using hk
        rw [hptsL]
        simpa using lch
      · rw [hrun]; exact hpe2
      · rw [hrun]; exact hst2.ptrOf
      · exact rec_shift (k := 0) n0
      · have := rec_shift (k := 1) n1
        convert this using 1
        rw [mul_assoc, ← pow_add]; congr 2
      · rw [hrun]
        have := rec_shift (k := 2) n2
        convert this using 1
        ring
      · rw [hrun]
        have := rec_shift (k := 3) n3
        convert this using 1
        have hlv : lv = lps.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact loadHolds_unique (by simpa using (loadHolds_mul_gen_pow rd lp j 0 lv).1 llv)
            (hlp j (by omega))
        rw [take_succ_getD lps (by omega), eqEval_snoc' _ _ _ _ (by simp [hptsL]; omega), hlv]
        ring
      · rw [hrun]
        have := rec_shift (k := 4) n4
        convert this using 1
        have hpv : pv = pts.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact loadHolds_unique (by simpa using (loadHolds_mul_gen_pow rd pt j 0 pv).1 lpv)
            (hpt j (by omega))
        rw [take_succ_getD pts (by omega), eqEval_snoc' _ _ _ _ (by simp [hptsL]; omega), hpv]
        ring
  exact inv m le_rfl

end
end LeanVM.Guest.Functions.VerifySub
