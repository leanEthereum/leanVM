/-
  Guest.Functions.Whir.RoundSound

  A fold round, inline in `open_stacked` (`osRoundCore`), gives `opening_round`'s meaning.
-/

module

public import Guest.Functions.Whir.Round
public import Guest.Functions.Whir.Template
public import Guest.Functions.Bits.GrindT
public import Guest.Functions.FiatShamir.Templates
import Guest.Functions.Common.Vc
public import Guest.Functions.Whir.Flat
public import Guest.Functions.Bits.MeaningP
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The inline fold round, soundly

`GcOk C rd σ`: every inline `grind_check` holding at `σ` passes its proof of work (`gcOk_of`,
where every deployed grind's expansion is sound). A permutation (`osPerm`) on the waiting scalars'
rate cells, the padding run's zeros (`PadOk`, `osPad_ok`) and the five words of a state writes
the run of the carried sponge's next state (`osPerm_run`); the words are loaded through a pointer
naming it (`stLoadT_cap`) or copied off the previous output run (`runOf_cap`, `osStIn_cap`), and
`fs_ptr` of a run names its state where it is materialized (`addrT_ptrOf`, `osPtr_ptrOf`); `SpAt`
says which. `osRoundCore_mean`: the round's statements at `σ`, its sponge holding `S`, give
`MeaningOpeningRound rd S` on the words `[cb·g^co, claim, tabs, fold_challenges·g^i,
round_coefs·g^(2i)]`, its output run holding the sponge after `β`, the cursor five words on and the
folded claim.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest
  LeanVM.Guest.Functions Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript
open Common

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-- **Every inline `grind_check` holding at `σ` passes its proof of work.** -/
def GcOk (C : CallRel) (rd : Reader) (σ : Val) : Prop :=
  ∀ (b o : ℕ) (w tabs : V), b ∈ grindBitsDeployed → WinTabs rd (σ tabs) →
    AllOk C rd σ (gcInlineT b o w tabs) → ((σ w).limb 0).lane.toNat % 2 ^ b = 0

theorem renameList_isAtom (r : V → V) :
    ∀ (ss : List Stmt), ss.all Stmt.isAtom = true → (Stmt.renameList r ss).all Stmt.isAtom = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Stmt.renameList, List.all_cons, renameList_isAtom r ss h.2, Bool.and_true]
    cases s <;> simp_all [Stmt.rename, Stmt.isAtom]

theorem renameArms_isAtom (r : V → V) : ∀ (arms : List (List Stmt)),
    (arms.all fun a ↦ a.all Stmt.isAtom) = true →
      ((Stmt.renameArms r arms).all fun a ↦ a.all Stmt.isAtom) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Stmt.renameArms, List.all_cons, renameList_isAtom r a h.1, renameArms_isAtom r as h.2,
      Bool.and_self]

theorem renameList_flat (r : V → V) :
    ∀ (ss : List Stmt), ss.all Stmt.flat = true → (Stmt.renameList r ss).all Stmt.flat = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Stmt.renameList, List.all_cons, renameList_flat r ss h.2, Bool.and_true]
    cases s with
    | match_ x arms => exact renameArms_isAtom r arms h.1
    | _ => simp_all [Stmt.rename, Stmt.flat]

theorem gcPre_flat (b : ℕ) : (gcPre b).all Stmt.flat = true := by
  simp only [gcPre, gcHead, gcTailPre, List.all_append, List.all_cons, List.all_nil, Stmt.flat,
    Bool.and_true, Bool.true_and, List.all_eq_true, List.mem_flatten, List.mem_map, List.mem_range]
  rintro s ⟨l, ⟨i, -, rfl⟩, hs⟩
  simp only [gcIterAt, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem gcInlineT_flat (b o : ℕ) (w tabs : V) : (gcInlineT b o w tabs).all Stmt.flat = true :=
  renameList_flat _ _ (gcPre_flat b)

/-- **Inline grinds pass** on a reader where every deployed grind's expansion passes its proof
of work (`gcInline_sound` on a memory image of `2^κ ≥ 2^11` words). -/
theorem gcOk_of (hs : ∀ b ∈ grindBitsDeployed, ∀ (σ : Val) (o : ℕ) (w tabs : V),
    WinTabs rd (σ tabs) → Stmt.HoldsList C rd σ (gcInlineT b o w tabs) True (fun _ ↦ True) →
      ((σ w).limb 0).lane.toNat % 2 ^ b = 0) : GcOk C rd σ := by
  intro b o w tabs hb ht h
  exact hs b hb σ o w tabs ht ((holdsList_flat (C := C) (rd := rd) (σ := σ) _
    (gcInlineT_flat b o w tabs) True (fun _ ↦ True)).mpr ⟨h, trivial⟩)

/-! ## The sponge's permutations -/

/-- The padding run, once set, holds its constants. -/
def PadOk (σ : Val) (pad : Option ℕ) : Prop := ∀ p, pad = some p → PadRunOk σ p

/-- **The padding run after `osPad`** holds its constants: set there, or already. -/
theorem osPad_ok {pad : Option ℕ} {k : ℕ} (hp : PadOk σ pad) (hok : AllOk C rd σ (osPad pad k).1) :
    PadRunOk σ (osPad pad k).2.1 := by
  cases pad with
  | some p => exact hp p rfl
  | none =>
    simp only [osPad, padRunT, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const] at hok
    exact hok

theorem osPad_some {pad : Option ℕ} {k : ℕ} (hp : PadOk σ pad) (hok : AllOk C rd σ (osPad pad k).1) :
    PadOk σ (some (osPad pad k).2.1) := fun _ h ↦ by cases Option.some.inj h; exact osPad_ok hp hok

/-- The run `osRun b n` is fsk's `vRun b n`. -/
theorem osRun_eq_vRun (b n : ℕ) : osRun b n = vRun b n := rfl

/-- **The five loads through a pointer naming `S`** read `capOf S`. -/
theorem stLoadT_cap {p : V} {b : ℕ} {S : KeccakState} (hok : AllOk C rd σ (stLoadT p b))
    (hp : PtrOf rd (σ p) S) : (osRun b 5).map σ = capOf S := by
  have h := (holdsList_flat (C := C) (rd := rd) (σ := σ) (stLoadT p b) rfl True (fun _ ↦ True)).mpr
    ⟨hok, trivial⟩
  exact stLoadT_capOf ((holds_stLoadT p b True _).mp h).1 hp

/-- **The five loads through a pointer** are the words a permutation reads there. -/
theorem stLoadT_capAt {p : V} {b : ℕ} (hok : AllOk C rd σ (stLoadT p b)) :
    CapAt rd (σ p) ((osRun b 5).map σ) := by
  have h := (holdsList_flat (C := C) (rd := rd) (σ := σ) (stLoadT p b) rfl True (fun _ ↦ True)).mpr
    ⟨hok, trivial⟩
  have h' := ((holds_stLoadT p b True _).mp h).1
  refine ⟨by simp [osRun], fun j hj ↦ ?_⟩
  simpa [osRun, List.getD_eq_getElem?_getD, hj] using h' j hj

/-- A permutation's output run read through `σ`: its cell `k`. -/
theorem runOf_osRun {out : ℕ} {S : KeccakState} (h : RunOf σ (osRun out 13) S) (k : ℕ) (hk : k < 13) :
    σ (.n (out + k)) = cellsOfState S false ⟨k, hk⟩ := by
  simpa [osRun, List.getD_eq_getElem?_getD, hk] using h k hk

/-- **A permutation's output run holds its state's `capOf` at `8 .. 12`**, the next one's words. -/
theorem runOf_cap {out : ℕ} {S : KeccakState} (h : RunOf σ (osRun out 13) S) :
    (osRun (out + 8) 5).map σ = capOf S := by
  have e : ∀ j < 5, σ (.n (out + 8 + j)) = (capOf S).getD j 0 := fun j hj ↦ by
    rw [Nat.add_assoc, runOf_osRun h (8 + j) (by omega)]
    interval_cases j <;> rfl
  refine List.ext_getElem (by simp [osRun, capOf]) fun j h1 _ ↦ ?_
  simp only [osRun, List.length_map, List.length_range] at h1
  simp only [osRun, List.getElem_map, List.getElem_range]
  rw [e j h1, List.getD_eq_getElem _ _ (by simp [capOf]; omega)]

/-- The padding run's zeros a permutation's value slots read. -/
theorem padRunOk_zeros {z : ℕ} (hz : PadRunOk σ (z - 1)) (hz1 : 1 ≤ z) :
    σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0 := by
  obtain ⟨-, h0, h1, -⟩ := hz
  rw [Nat.sub_add_cancel hz1] at h0
  rw [show z - 1 + 2 = z + 1 by omega] at h1
  exact ⟨h0, h1⟩

/-- **The sponge's permutation** on the rate cells `xs` of the `k` scalars `ps` waiting, over the
padding run's zeros, and the five words `capOf S`: its output run holds the carried sponge's next
state. -/
theorem osPerm_run {k : ℕ} {xs : List ℕ} {z cap out : ℕ} {S : KeccakState} {ps : List (E × ℕ)}
    (hk : ps.length = k) (hk4 : k ≤ 4) (hxl : xs.length = 2 * k)
    (hx : xs.map (fun j ↦ σ (.n j)) = ps.flatMap fun p ↦ [p.1, word 0 p.2])
    (hz : PadRunOk σ (z - 1)) (hz1 : 1 ≤ z) (hc : (osRun cap 5).map σ = capOf S)
    (h : StmtOk C rd σ (osPerm k xs z cap out)) (hk3 : k ≠ 3 := by simp) :
    RunOf σ (osRun out 13) (⟨S, ps⟩ : Fs).perm := by
  subst hk
  have hl : (rateIns ps.length (xs.map V.n) z ++ osRun cap 5).length = 13 := by
    rw [List.length_append, length_rateIns hk4 (by simp [hxl]) z]; simp [osRun]
  have ho := (holds_keccak_permA (rd := rd) (σ := σ) hl (by simp [osRun]) (padRunOk_zeros hz hz1)).mp h
  refine permA_carried (by simp [osRun]) ?_ ho
  rw [List.map_append, hc, rateIns_words hk4 hk3 hz hz1]
  rw [List.take_of_length_le (by simp [hxl]), List.map_map]
  exact hx

/-- **The sponge's permutation from five loaded words**: its output run holds the next state of
the sponge of those words (`ofCap`) with the scalars `ps` waiting. -/
theorem osPerm_loaded {k : ℕ} {xs : List ℕ} {z cap out : ℕ} {ps : List (E × ℕ)}
    (hk : ps.length = k) (hk4 : k ≤ 4) (hxl : xs.length = 2 * k)
    (hx : xs.map (fun j ↦ σ (.n j)) = ps.flatMap fun p ↦ [p.1, word 0 p.2])
    (hz : PadRunOk σ (z - 1)) (hz1 : 1 ≤ z) (h : StmtOk C rd σ (osPerm k xs z cap out))
    (hk3 : k ≠ 3 := by simp) :
    RunOf σ (osRun out 13) (⟨ofCap ((osRun cap 5).map σ), ps⟩ : Fs).perm := by
  subst hk
  have hl : (rateIns ps.length (xs.map V.n) z ++ osRun cap 5).length = 13 := by
    rw [List.length_append, length_rateIns hk4 (by simp [hxl]) z]; simp [osRun]
  have ho := (holds_keccak_permA (rd := rd) (σ := σ) hl (by simp [osRun]) (padRunOk_zeros hz hz1)).mp h
  refine permA_loaded (by simp [osRun]) ?_ ho
  rw [List.map_append, rateIns_words hk4 hk3 hz hz1]
  rw [List.take_of_length_le (by simp [hxl]), List.map_map]
  exact hx

/-- **`fs_ptr` of a permutation's output run** names its state. -/
theorem addrT_ptrOf {d out : ℕ} {S : KeccakState} (h : StmtOk C rd σ (addrT d (osRun out 13)))
    (hr : RunOf σ (osRun out 13) S) : PtrOf rd (σ (.n d)) S :=
  (addrT_stateAt (by simp [osRun]) h hr).ptrOf

/-- **The sponge holds `S`**: under `run` its run holds `S`'s cells, else its pointer names `S`. -/
def SpAt (rd : Reader) (σ : Val) (run : Bool) (sp : ℕ) (S : KeccakState) : Prop :=
  if run then RunOf σ (osRun sp 13) S else PtrOf rd (σ (.n sp)) S

/-- `SpAt` at a template state's sponge. -/
abbrev SpOf (rd : Reader) (σ : Val) (st : OsSt) (S : KeccakState) : Prop := SpAt rd σ st.run st.sp S

/-- **The state cells `osStIn` reads** are the sponge's `capOf`. -/
theorem osStIn_cap {run : Bool} {sp b : ℕ} {S : KeccakState} (hok : AllOk C rd σ (osStIn run sp b))
    (h : SpAt rd σ run sp S) : (osRun b 5).map σ = capOf S := by
  cases run with
  | false => exact stLoadT_cap hok h
  | true =>
    simp only [osStIn, ↓reduceIte, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_copy,
      osCp] at hok
    obtain ⟨e0, e1, e2, e3, e4⟩ := hok
    rw [Nat.add_zero, Nat.add_zero] at e0
    rw [← runOf_cap (out := sp) h]
    simp [osRun, List.range_succ, e0, e1, e2, e3, e4, Nat.add_assoc]

/-- **The sponge as a pointer** (`osPtr`) names its state, the run's address materialized. -/
theorem osPtr_ptrOf {st : OsSt} {S : KeccakState} (hok : AllOk C rd σ (osPtr st).1)
    (h : SpOf rd σ st S) : PtrOf rd (σ (.n (osPtr st).2.sp)) S ∧ (osPtr st).2.run = false := by
  unfold osPtr at hok ⊢
  unfold SpOf SpAt at h
  refine ⟨?_, rfl⟩
  cases hr : st.run <;>
    simp only [hr, Bool.false_eq_true, ↓reduceIte, allOk_cons, allOk_nil, and_true] at h hok ⊢
  · exact h
  · exact addrT_ptrOf hok h

/-- `osPtr` changes only the next free value and the sponge. -/
@[simp] theorem osPtr_cb (s : OsSt) : (osPtr s).2.cb = s.cb := rfl
@[simp] theorem osPtr_co (s : OsSt) : (osPtr s).2.co = s.co := rfl
@[simp] theorem osPtr_claim (s : OsSt) : (osPtr s).2.claim = s.claim := rfl
@[simp] theorem osPtr_pad (s : OsSt) : (osPtr s).2.pad = s.pad := rfl
@[simp] theorem osPtr_mats (s : OsSt) : (osPtr s).2.mats = s.mats := rfl
@[simp] theorem osPtr_word0 (s : OsSt) : (osPtr s).2.word0 = s.word0 := rfl
@[simp] theorem osPtr_pow0 (s : OsSt) : (osPtr s).2.pow0 = s.pow0 := rfl
@[simp] theorem osPtr_sent (s : OsSt) : (osPtr s).2.sent = s.sent := rfl
@[simp] theorem osPtr_ys (s : OsSt) : (osPtr s).2.ys = s.ys := rfl
@[simp] theorem osPtr_lam (s : OsSt) : (osPtr s).2.lam = s.lam := rfl
@[simp] theorem osPtr_lamInv (s : OsSt) : (osPtr s).2.lamInv = s.lamInv := rfl
@[simp] theorem osPtr_hs (s : OsSt) : (osPtr s).2.hs = s.hs := rfl
@[simp] theorem osPtr_lamPow (s : OsSt) : (osPtr s).2.lamPow = s.lamPow := rfl
@[simp] theorem osPtr_lp (s : OsSt) : (osPtr s).2.lp = s.lp := rfl
@[simp] theorem osPtr_rts (s : OsSt) : (osPtr s).2.rts = s.rts := rfl

/-- **A fold round inline gives `opening_round`'s meaning**, on a table's reader, from the pointer
naming `S`, the padding run holding its constants once set: its arguments the pointer, the cursor
`cb·g^co`, the claim, the window table and the slots of `α` and of `α, β`; its returns the pointer
after `β`, the cursor five words on and the folded claim; the padding run set after it. -/
theorem osRoundCore_mean (hgc : GcOk C rd σ) (hwt : WinTabs rd (σ (.n osTabs)))
    {b cb co claim i sp : ℕ} {run : Bool} {pad : Option ℕ} (hp : PadOk σ pad) {S : KeccakState}
    (ht : SpAt rd σ run sp S) (hok : AllOk C rd σ (osRoundCore c b cb co claim i sp run pad)) :
    PadRunOk σ (osPad pad (b + 17)).2.1 ∧
    MeaningOpeningRound rd S (RunOf σ (osRun (osRoundC ((osPad pad (b + 17)).2.2 + 16)) 13))
      [σ (.n cb) * gen ^ co, σ (.n claim), σ (.n osTabs),
        σ (.n (osFch c)) * gen ^ i, σ (.n (osCoefs c)) * gen ^ (2 * i)]
      [σ (.n cb) * gen ^ co * gen ^ 5, σ (.n (osRoundD ((osPad pad (b + 17)).2.2 + 16) + 9))] := by
  unfold osRoundCore at hok
  simp only [allOk_append] at hok
  obtain ⟨hrd, hst, hpd, hka, hrest⟩ := hok
  rw [allOk_cons, allOk_append] at hrest
  obtain ⟨kB, hg, hkc⟩ := hrest
  have hz := osPad_ok hp hpd
  refine ⟨hz, ?_⟩
  obtain ⟨ss, p, q, e⟩ : ∃ ss p q, osPad pad (b + 17) = (ss, p, q) := ⟨_, _, _, rfl⟩
  simp only [e] at hz hka kB hg hkc ⊢
  generalize hP : q + 16 = P at kB hg hkc ⊢
  have hz' : PadRunOk σ (p + 1 - 1) := by simpa using hz
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.flatten_cons, List.flatten_nil, List.append_nil, allOk_cons, allOk_nil,
    and_true, stmtOk_atom, holds_load, holds_copy, holds_const, osLd, osCp, osCst, Nat.mul_zero,
    Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc] at hrd
  obtain ⟨lu, cu, ku, lw, cw, kw, lc0, cc0, kc0, lc1, cc1, kc1⟩ := hrd
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_copy, holds_const,
    osLd, osCp, osCst] at hka
  obtain ⟨kA, ln, cn, kn⟩ := hka
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_mul, holds_add,
    osLd, osMul, osAdd] at hkc
  obtain ⟨kC, sα, sα', sβ, m0, a1, a2, m3, a4, a5, m6, a7, m8, a9⟩ := hkc
  set u0 := σ (.n b)
  set w := σ (.n (b + 3))
  set x0 := σ (.n (b + 6))
  set x1 := σ (.n (b + 9))
  set n2 := σ (.n (q + 13))
  set ps : List (E × ℕ) := [(u0, dsObserve), (w, dsObserve), (x0, dsObserve), (x1, dsObserve)]
  -- the four scalars' permutation, from the words loaded through the pointer
  have rA := osPerm_run (ps := ps) rfl (by simp [ps]) rfl
    (by simp [ps, cu, ku, cw, kw, cc0, kc0, cc1, kc1, word_dsObserve]) hz' (by omega)
    (osStIn_cap hst ht) kA (by simp [ps])
  -- the nonce's permutation, from the first's output run
  have hN : (⟨(⟨S, ps⟩ : Fs).perm, [(n2, dsPowNonce)]⟩ : Fs).perm =
      (rdS2 S [u0, w, x0, x1]).nonceState n2 := by
    rw [rdS2, absorbAll_four]
    simp [Fs.nonceState, Fs.absorb, rateScalars, ps]
  have rB := osPerm_run (ps := [(n2, dsPowNonce)]) rfl (by simp) rfl (by simp [cn, kn]; rfl) hz'
    (by omega) (by simpa [Nat.add_assoc] using runOf_cap rA) kB
  rw [hN] at rB
  have hb7 : foldGrind ≠ 0 := by decide
  have hfg : Pcs.Parameters.Whir.foldGrindingBits = foldGrind := rfl
  obtain ⟨gok, hα, hs3⟩ := grindSqueeze_cells hb7 n2 (σ (.n P)) (σ (.n (P + 1)))
    ((runOf_osRun rB 0 (by omega)).trans (cellsOfState_zero _))
    ((runOf_osRun rB 1 (by omega)).trans (cellsOfState_one _))
    (hgc foldGrind (P + 13) (.n (P + 1)) (.n osTabs) (by decide) hwt hg)
  -- the squeeze of `β`
  have rC := osPerm_run (ps := []) rfl (by simp) rfl (by simp) hz' (by omega) (runOf_cap rB) kC
  have b1 : σ (.n (osRoundC P)) = challengeOf (⟨(rdS2 S [u0, w, x0, x1]).nonceState n2, []⟩ : Fs).perm :=
    (runOf_osRun rC 0 (by omega)).trans (cellsOfState_zero _)
  refine ⟨u0, w, x0, x1, n2, ?_, ?_⟩
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    rw [loadHolds_mul_gen_pow]
    interval_cases k
    · simpa using lu
    · simpa using lw
    · simpa using lc0
    · simpa using lc1
    · simpa [Nat.add_assoc] using ln
  · simp only [rdG2, hfg, hα, hs3, Fs.squeeze]
    refine ⟨hfg ▸ gok, ?_, ?_, ?_, rC, ?_⟩
    · rw [loadHolds_mul_gen_pow, Nat.add_zero]; simpa using sα
    · rw [loadHolds_mul_gen_pow, Nat.add_zero]; simpa using sα'
    · rw [loadHolds_mul_gen_pow, ← b1]; simpa using sβ
    · rw [a9, a1, m0, m8, a7, a4, a2, m3, m6, a5, b1]
      simp only [roundClaim]

end
end LeanVM.Guest.Functions.Whir
