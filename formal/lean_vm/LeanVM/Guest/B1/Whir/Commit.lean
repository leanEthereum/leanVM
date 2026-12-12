/-
  LeanVM.Guest.B1.Whir.Commit

  The sponge's blocks in `open_stacked` (its permutations, pointers and cursor), a non-final
  level's next commitment, OOD point, OOD value and query nonce (`osCommit`), and the final level's
  polynomial and query nonce (`osFinalMsg`), soundly.
-/

module

public import LeanVM.Guest.B1.Whir.Template
public import LeanVM.Guest.B1.Whir.Flat
public import LeanVM.Guest.B1.Bits.GrindT
public import LeanVM.Guest.B1.Bits.MeaningP
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.Fs.Message
import LeanVM.Guest.B1.Common.Vc
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# The sponge's blocks and the level's messages

* `GcOk C rd σ`: every inline `grind_check` holding at `σ` passes its proof of work (`gcOk_of`).
* A permutation (`osPerm`) on the waiting scalars' rate cells, the padding run's zeros (`PadOk`,
  `osPad_ok`) and the five words of a state writes the run of the carried sponge's next state
  (`osPerm_run`), and its `KECCAK` pins the top limbs of the words it reads (`osPerm_two_limb2`,
  `osPerm_cap_limb2`); `SpAt` says whether the sponge is a run or a pointer, `osPtr_ptrOf` that
  `fs_ptr` names it.
* `OsSt.cur`: the cursor through a valuation; `readsAt_append`, `osCurS_val`, `osMatS_val`.
* `osCommit_sound`: the next root's halves read at the cursor and stored in `level_roots`, permuted
  from the state the sponge holds; the OOD point that output's challenge, then `squeeze_point_from`'s
  squeezes, stored in `ood_z`; the OOD value and the query nonce read past the root and permuted
  from the state through the returned pointer, leaving its challenge and proof-of-work lane
  (`oodPt`, `oodQ`).
* `osFinalMsg_sound`: the final polynomial and the nonce, by `opening_message` with a nonce.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-! ## Inline grinds -/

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
of work (`gcInline_sound`). -/
theorem gcOk_of (hs : ∀ b ∈ grindBitsDeployed, ∀ (σ : Val) (o : ℕ) (w tabs : V),
    WinTabs rd (σ tabs) → Stmt.HoldsList C rd σ (gcInlineT b o w tabs) True (fun _ ↦ True) →
      ((σ w).limb 0).lane.toNat % 2 ^ b = 0) : GcOk C rd σ := by
  intro b o w tabs hb ht h
  exact hs b hb σ o w tabs ht ((holdsList_flat (C := C) (rd := rd) (σ := σ) _
    (gcInlineT_flat b o w tabs) True (fun _ ↦ True)).mpr ⟨h, trivial⟩)

/-- A flat block's statements holding give its `HoldsList`. -/
theorem holdsList_of_allOk {ss : List Stmt} (hf : ss.all Stmt.flat = true) (h : AllOk C rd σ ss) :
    Stmt.HoldsList C rd σ ss True (fun _ ↦ True) :=
  (holdsList_flat (C := C) (rd := rd) (σ := σ) ss hf True (fun _ ↦ True)).mpr ⟨h, trivial⟩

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
    (hp : PtrOf rd (σ p) S) : (osRun b 5).map σ = capOf S :=
  stLoadT_capOf ((holds_stLoadT p b True _).mp (holdsList_of_allOk rfl hok)).1 hp

/-- **The five loads through a pointer**, their top limbs zero, are the words a permutation reads
there. -/
theorem stLoadT_capAt {p : V} {b : ℕ} (hok : AllOk C rd σ (stLoadT p b))
    (hz : ∀ j < 5, (σ (.n (b + j))).limb 2 = 0) : CapAt rd (σ p) ((osRun b 5).map σ) := by
  have h' := ((holds_stLoadT p b True _).mp (holdsList_of_allOk rfl hok)).1
  refine ⟨by simp [osRun], fun j hj ↦ ⟨?_, ?_⟩⟩
  · simpa [osRun, List.getD_eq_getElem?_getD, hj] using h' j hj
  · simpa [osRun, List.getD_eq_getElem?_getD, hj] using hz j hj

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

theorem osPerm_len {k : ℕ} (hk4 : k ≤ 4) {xs : List ℕ} (hxl : xs.length = 2 * k) (z cap : ℕ) :
    (rateIns k (xs.map V.n) z ++ osRun cap 5).length = 13 := by
  rw [List.length_append, length_rateIns hk4 (by simp [hxl]) z]; simp [osRun]

/-- **The sponge's permutation** on the rate cells `xs` of the `k` scalars `ps` waiting, over the
padding run's zeros, and the five words `capOf S`: its output run holds the carried sponge's next
state. -/
theorem osPerm_run {k : ℕ} {xs : List ℕ} {z cap out : ℕ} {S : KeccakState} {ps : List (E × ℕ)}
    (hk : ps.length = k) (hk4 : k ≤ 4) (hxl : xs.length = 2 * k)
    (hx : xs.map (fun j ↦ σ (.n j)) = pendCells ps)
    (hz : PadRunOk σ (z - 1)) (hz1 : 1 ≤ z) (hc : (osRun cap 5).map σ = capOf S)
    (h : StmtOk C rd σ (osPerm k xs z cap out)) (hk3 : k ≠ 3 := by simp) :
    RunOf σ (osRun out 13) (⟨S, ps⟩ : Fs).perm := by
  subst hk
  have ho := (holds_keccak_permA (rd := rd) (σ := σ) (osPerm_len hk4 hxl z cap) (by simp [osRun])
    (padRunOk_zeros hz hz1)).mp h
  refine permA_carried (by simp [osRun]) ?_ ho.2
  rw [List.map_append, hc, rateIns_words hk4 hk3 hz hz1]
  rw [List.take_of_length_le (by simp [hxl]), List.map_map]
  exact hx

/-- **The sponge's permutation from five loaded words**: its output run holds the next state of
the sponge of those words (`ofCap`) with the scalars `ps` waiting. -/
theorem osPerm_loaded {k : ℕ} {xs : List ℕ} {z cap out : ℕ} {ps : List (E × ℕ)}
    (hk : ps.length = k) (hk4 : k ≤ 4) (hxl : xs.length = 2 * k)
    (hx : xs.map (fun j ↦ σ (.n j)) = pendCells ps)
    (hz : PadRunOk σ (z - 1)) (hz1 : 1 ≤ z) (h : StmtOk C rd σ (osPerm k xs z cap out))
    (hk3 : k ≠ 3 := by simp) :
    RunOf σ (osRun out 13) (⟨ofCap ((osRun cap 5).map σ), ps⟩ : Fs).perm := by
  subst hk
  have ho := (holds_keccak_permA (rd := rd) (σ := σ) (osPerm_len hk4 hxl z cap) (by simp [osRun])
    (padRunOk_zeros hz hz1)).mp h
  refine permA_loaded (by simp [osRun]) ?_ ho.2
  rw [List.map_append, rateIns_words hk4 hk3 hz hz1]
  rw [List.take_of_length_le (by simp [hxl]), List.map_map]
  exact hx

/-- **A permutation reads `KECCAK` cells**: the five state words it reads have their top limbs
zero. -/
theorem osPerm_cap_limb2 {k : ℕ} {xs : List ℕ} {z cap out : ℕ} (hk4 : k ≤ 4)
    (hxl : xs.length = 2 * k) (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0)
    (h : StmtOk C rd σ (osPerm k xs z cap out)) : ∀ j < 5, (σ (.n (cap + j))).limb 2 = 0 := by
  have ho := (holds_keccak_permA (rd := rd) (σ := σ) (osPerm_len hk4 hxl z cap) (by simp [osRun])
    hz).mp h
  intro j hj
  have := ho.1 ⟨8 + j, by omega⟩
  have h8 : (rateIns k (xs.map V.n) z).length = 8 := length_rateIns hk4 (by simp [hxl]) z
  simp only at this
  rw [List.getElem_append_right (by omega)] at this
  simpa [osRun, h8] using this

/-- **A two-scalar permutation reads `KECCAK` cells**: the scalars' first cells have their top
limbs zero. -/
theorem osPerm_two_limb2 {a b c d z cap out : ℕ} (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0)
    (h : StmtOk C rd σ (osPerm 2 [a, b, c, d] z cap out)) :
    (σ (.n a)).limb 2 = 0 ∧ (σ (.n c)).limb 2 = 0 := by
  have ho := (holds_keccak_permA (rd := rd) (σ := σ) (osPerm_len (k := 2) (by decide)
    (xs := [a, b, c, d]) rfl z cap) (by simp [osRun]) hz).mp h
  exact ⟨by simpa [rateIns] using ho.1 ⟨0, by decide⟩, by simpa [rateIns] using ho.1 ⟨2, by decide⟩⟩

/-- **A permutation's read words have zero top limbs** when the words they hold do. -/
theorem tops_of_map {ins : List V} {ws : List E} (hl : ins.length = 13) (hm : ins.map σ = ws)
    (hz : ∀ w ∈ ws, w.limb 2 = 0) : ∀ k : Fin 13, (σ (ins[k.val]'(by omega))).limb 2 = 0 :=
  fun _ ↦ hz _ (hm ▸ List.mem_map_of_mem (List.getElem_mem _))

/-- A state's five words are `KECCAK` cells. -/
theorem capOf_limb2 (S : KeccakState) : ∀ w ∈ capOf S, w.limb 2 = 0 := by
  simp only [capOf, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl | rfl | rfl) <;> exact cellsOfState_limb2 _ _ _

/-- The rate cells of scalars waiting are `KECCAK` cells. -/
theorem rateOf_limb2 (ps : List (E × ℕ)) : ∀ w ∈ rateOf ps, w.limb 2 = 0 := by
  intro w hw
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
  rfl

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

/-! ## The cursor and materialized pointers -/

/-- The cursor: its base value times `g^co`. -/
def OsSt.cur (σ : Val) (st : OsSt) : E := σ (.n st.cb) * gen ^ st.co

/-- Words read from `p`, then from past them. -/
theorem readsAt_append {p : E} {xs ys : List E} (h1 : ReadsAt rd p xs)
    (h2 : ReadsAt rd (p * gen ^ xs.length) ys) : ReadsAt rd p (xs ++ ys) := by
  intro k hk
  by_cases h : k < xs.length
  · rw [List.getElem_append_left h]; exact h1 k h
  · rw [List.getElem_append_right (by omega)]
    have := h2 (k - xs.length) (by simp at hk; omega)
    rwa [loadHolds_mul_gen_pow, Nat.add_sub_cancel' (by omega)] at this

theorem readsAt_getD' {p : E} {xs : List E} (h : ReadsAt rd p xs) {j : ℕ} (hj : j < xs.length) :
    LoadHolds rd p j (xs.getD j 0) := by
  rw [List.getD_eq_getElem _ _ hj]; exact h j hj

theorem osMatS_val {P : List (ℕ × ℕ × ℕ)} {base off : ℕ} {s : OsSt} (hm : MatsOk σ s.mats)
    (h : off < u128Bound) (hok : AllOk C rd σ (osMatS P base off s).1) :
    σ (.n (osMatS P base off s).2.1) = σ (.n base) * gen ^ off ∧
      MatsOk σ (osMatS P base off s).2.2.mats :=
  ⟨osMatP_val hm h hok, osMatsAfter_ok hm h hok⟩

/-- `osMatS_val`, the statements first, so that they name the state. -/
theorem osMatS_val' {P : List (ℕ × ℕ × ℕ)} {base off : ℕ} {s : OsSt}
    (hok : AllOk C rd σ (osMatS P base off s).1) (hm : MatsOk σ s.mats) (h : off < u128Bound) :
    σ (.n (osMatS P base off s).2.1) = σ (.n base) * gen ^ off ∧
      MatsOk σ (osMatS P base off s).2.2.mats := osMatS_val hm h hok

theorem osCurS_val {s : OsSt} (h : s.co < u128Bound) (hok : AllOk C rd σ (osCurS s).1) :
    σ (.n (osCurS s).2.1) = s.cur σ := osMat_val h hok

/-! ## Runs of squeezes -/

theorem squeezeN_length : ∀ (n : ℕ) (s : Fs), (s.squeezeN n).1.length = n
  | 0, _ => rfl
  | n + 1, s => by simp only [Fs.squeezeN, List.length_cons, squeezeN_length n]

theorem squeezeN_snoc : ∀ (n : ℕ) (s : Fs), s.squeezeN (n + 1) =
    ((s.squeezeN n).1 ++ [(s.squeezeN n).2.squeeze.1], (s.squeezeN n).2.squeeze.2)
  | 0, s => rfl
  | n + 1, s => by
    rw [Fs.squeezeN, squeezeN_snoc n s.squeeze.2]
    rfl

theorem squeezeN_pend {s : Fs} (hs : s.pend = []) : ∀ n, (s.squeezeN n).2.pend = []
  | 0 => hs
  | n + 1 => by rw [squeezeN_snoc]; rfl

/-- A sponge with nothing waiting is its state. -/
theorem fs_of_pend {s : Fs} (h : s.pend = []) : s = ⟨s.state, []⟩ := by
  cases s; simp_all

/-! ## Inline blocks as `Fs/Templates.lean`'s -/

theorem osLanes2_eq (J : ℕ) : osLanes2 J = challengeLanesT (.n J) (.n (J + 1)) (J + 13) := rfl

/-- **A word packed with its top limb** (`osPackTop`): the word loaded from `cb·g^co`, and, once
the first cell is a `KECCAK` cell, the two cells its rate cells (`fsPack_pin`). -/
theorem osPackTop_cells {cb co tag y : ℕ} (h : AllOk C rd σ (osPackTop cb co tag y))
    (hz : (σ (.n (y + 6))).limb 2 = 0) :
    LoadHolds rd (σ (.n cb)) co (σ (.n y)) ∧
      (σ (.n (y + 6)), σ (.n (y + 8))) = Keccak.scalarCells (σ (.n y)) tag := by
  have hl : LoadHolds rd (σ (.n cb)) co (σ (.n y)) := h (osLd y cb co) (by simp [osPackTop])
  have hk : IsInK (σ (.n (y + 3))) := (h (.atom (.assertInK (.n (y + 3)) (.n (y + 3))))
    (by simp [osPackTop])).1
  have c4 : σ (.n (y + 4)) = word 0 0 1 := h (osCst (y + 4) ySqW) (by simp [osPackTop])
  have m5 : σ (.n (y + 5)) = σ (.n (y + 4)) * σ (.n (y + 3)) :=
    h (osMul (y + 5) (y + 4) (y + 3)) (by simp [osPackTop])
  have a6 : σ (.n (y + 6)) = σ (.n y) + σ (.n (y + 5)) := h (osAdd (y + 6) y (y + 5)) (by simp [osPackTop])
  have c7 : σ (.n (y + 7)) = word 0 tag := h (osCst (y + 7) (word 0 tag)) (by simp [osPackTop])
  have a8 : σ (.n (y + 8)) = σ (.n (y + 3)) + σ (.n (y + 7)) :=
    h (osAdd (y + 8) (y + 3) (y + 7)) (by simp [osPackTop])
  rw [a6, m5, c4, word_y_sq] at hz ⊢
  rw [a8, c7]
  obtain ⟨e1, e2⟩ := fsPack_pin hk hz tag
  exact ⟨hl, Prod.ext e1 e2⟩

/-! ## A non-final level's commitment -/

/-- The sponge after a non-final level's next root `x0, x1` and its OOD point of `mu` coordinates:
the root absorbed, then `mu` squeezes; the point. -/
def oodPt (F : Fs) (x0 x1 : E) (mu : ℕ) : List E × Fs := (F.absorbAll [x0, x1] dsObserve).squeezeN mu

/-- The query nonce's permutation after the OOD value `y0`. -/
def oodQ (F : Fs) (x0 x1 : E) (mu : ℕ) (y0 nn : E) : KeccakState :=
  ((oodPt F x0 x1 mu).2.absorb y0 dsObserve).nonceState nn

/-- What a non-final level's commitment leaves, from the state `S`: the root's halves `x0, x1`, the
OOD value `y0` and the query nonce `nn` read at the cursor, the root in `level_roots` (its halves'
top limbs zero); the OOD point
in `ood_z`; the query nonce's permutation's challenge, proof-of-work lane and the sponge holding
it; the padding run set. -/
structure CommitOut (rd : Reader) (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) (S : KeccakState)
    (st st' : OsSt) (x0 x1 y0 nn : E) : Prop where
  reads : ReadsAt rd (st.cur σ) [x0, x1, y0, nn]
  root0 : LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 2) x0
  root1 : LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 3) x1
  top : x0.limb 2 = 0 ∧ x1.limb 2 = 0
  ood : ReadsAt rd (σ (.n (osOodz c)) * gen ^ ((lvl + 1) * ligColsCap))
    (oodPt ⟨S, []⟩ x0 x1 lv.logCols).1
  ys : st'.ys = [st'.ys.getD 0 0] ∧ σ (.n (st'.ys.getD 0 0)) = y0
  word0 : σ (.n st'.word0) = challengeOf (oodQ ⟨S, []⟩ x0 x1 lv.logCols y0 nn)
  pow0 : σ (.n st'.pow0) = powLane (oodQ ⟨S, []⟩ x0 x1 lv.logCols y0 nn)
  sp : SpOf rd σ st' (oodQ ⟨S, []⟩ x0 x1 lv.logCols y0 nn)
  pad : PadOk σ st'.pad
  mats : MatsOk σ st'.mats
  eq : st' = { st with
    k := st'.k, sp := st'.sp, run := true, co := st.co + 4, pad := st'.pad, mats := st'.mats,
    word0 := st'.word0, pow0 := st'.pow0, ys := st'.ys }

/-- **A non-final level's commitment, soundly**, from the sponge holding `S`, nothing waiting. -/
theorem osCommit_sound {lvl : ℕ} {lv : OsLv} {st : OsSt} (hp : PadOk σ st.pad) {S : KeccakState}
    (ht : SpOf rd σ st S) (hlc : 2 ≤ lv.logCols)
    (hspf : ∀ a r, C (spfName lv.logCols) a r → MeaningSqueezePointFrom lv.logCols rd a r)
    (hm : MatsOk σ st.mats) (hoff : (lvl + 1) * ligColsCap < u128Bound)
    (hok : AllOk C rd σ (osCommit c lvl lv st).1) :
    ∃ x0 x1 y0 nn, CommitOut rd σ c lvl lv S st (osCommit c lvl lv st).2 x0 x1 y0 nn := by
  unfold osCommit at hok ⊢
  simp only [osLanes2_eq, allOk_append, allOk_cons] at hok
  obtain ⟨hrd, hst, hpd, ⟨hK1, hch1, hadd1⟩, ho0, ⟨hspfc, -⟩, hpk1, hpk2, hst2, hK2, hlan⟩ := hok
  set b := st.k with hb
  set pd := osPad st.pad (b + 11) with hpdd
  set P := pd.2.2 with hP
  set z := pd.2.1 + 1 with hz
  have hz0 := osPad_ok hp hpd
  have hz' : PadRunOk σ (z - 1) := by rw [hz, Nat.add_sub_cancel]; exact hz0
  have hzz := padRunOk_zeros hz' (by omega)
  -- the root's halves and their cells
  simp only [allOk_nil, and_true, stmtOk_atom, holds_load, holds_copy, holds_const,
    osLd, osCp, osCst] at hrd
  obtain ⟨l0, c1, k2, l3, c4, k5, r0, r1⟩ := hrd
  set x0 := σ (.n b)
  set x1 := σ (.n (b + 3))
  obtain ⟨z1, z4⟩ := osPerm_two_limb2 hzz hK1
  have e01 : (σ (.n (b + 1)), σ (.n (b + 2))) = Keccak.scalarCells x0 1 :=
    fsPackCellT_cells (x := .n b) ⟨c1, k2⟩ (by rw [c1] at z1; exact z1)
  have e34 : (σ (.n (b + 4)), σ (.n (b + 5))) = Keccak.scalarCells x1 1 :=
    fsPackCellT_cells (x := .n (b + 3)) ⟨c4, k5⟩ (by rw [c4] at z4; exact z4)
  set F1 : Fs := (⟨S, []⟩ : Fs).absorbAll [x0, x1] dsObserve with hF1
  have hF1e : F1 = ⟨S, [(x0, dsObserve), (x1, dsObserve)]⟩ := by
    simp [hF1, Fs.absorbAll, Fs.absorb, rateScalars]
  have rK1 : RunOf σ (osRun P 13) F1.perm := by
    rw [hF1e]
    refine osPerm_run rfl (by simp) rfl ?_ hz' (by omega) (osStIn_cap hst ht) hK1
    simp only [List.map_cons, List.map_nil, pendCells, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.append_nil]
    rw [show dsObserve = 1 from rfl, ← e01, ← e34]
  -- the OOD point's first coordinate, its pointer and the point
  have hch : σ (.n (P + 15)) = challengeOf F1.perm :=
    challengeT_value (s0 := .n P) (s1 := .n (P + 1)) (b := P + 13)
      ⟨hch1, hadd1.1, hadd1.2.1⟩
      (by simpa using runOf_osRun rK1 0 (by omega)) (by simpa using runOf_osRun rK1 1 (by omega))
  have hptr1 : PtrOf rd (σ (.n (P + 16))) F1.perm := addrT_ptrOf hadd1.2.2.1 rK1
  set s1 : OsSt := { st with k := P + 17, pad := some pd.2.1 } with hs1
  obtain ⟨ev0, hm0⟩ := osMatS_val' ho0 hm hoff
  set q := (osMatS c.plan (osOodz c) ((lvl + 1) * ligColsCap) s1).2.2.k with hq
  simp only [stmtOk_call, List.map_cons, List.map_nil] at hspfc
  obtain ⟨rP1, tq, htq, eq⟩ := (hspf _ _ hspfc).sound hlc hptr1
  simp only [List.cons.injEq, and_true] at eq
  rw [ev0] at rP1
  rw [← eq] at htq
  obtain ⟨m, hmm⟩ : ∃ m, lv.logCols = m + 1 := ⟨lv.logCols - 1, by omega⟩
  set G := (⟨F1.perm, []⟩ : Fs).squeezeN (lv.logCols - 1) with hGd
  have hPt : oodPt ⟨S, []⟩ x0 x1 lv.logCols = (σ (.n (P + 15)) :: G.1, G.2) := by
    rw [oodPt, ← hF1, hch, hGd, hmm, Nat.add_sub_cancel]; rfl
  have hG2 : G.2 = ⟨G.2.state, []⟩ := fs_of_pend (squeezeN_pend rfl _)
  -- the value, the query nonce and their permutation
  set y := q + 1 with hy
  set n := y + 9 with hn
  set J := n + 14 with hJ
  obtain ⟨zy, zn⟩ := osPerm_two_limb2 hzz hK2
  obtain ⟨hy0, ey⟩ := osPackTop_cells hpk1 zy
  obtain ⟨hnn, en⟩ := osPackTop_cells hpk2 zn
  set y0 := σ (.n y)
  set nn := σ (.n n)
  have hQ : oodQ ⟨S, []⟩ x0 x1 lv.logCols y0 nn =
      (⟨G.2.state, [(y0, dsObserve), (nn, dsPowNonce)]⟩ : Fs).perm := by
    rw [oodQ, hPt]
    dsimp only
    rw [hG2]
    simp [Fs.nonceState, Fs.absorb, rateScalars]
  have rK2 : RunOf σ (osRun J 13) (oodQ ⟨S, []⟩ x0 x1 lv.logCols y0 nn) := by
    rw [hQ]
    refine osPerm_run rfl (by simp) rfl ?_ hz' (by omega) (stLoadT_cap hst2 htq.ptrOf) hK2
    simp only [List.map_cons, List.map_nil, pendCells, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.append_nil]
    rw [show dsObserve = 1 from rfl, show dsPowNonce = 4 from rfl, ← ey, ← en]
  obtain ⟨ew, ep⟩ := challengeLanesT_values ((holds_challengeLanesT _ _ _ True _).mp
      (holdsList_of_allOk rfl hlan)).1
    (by simpa using runOf_osRun rK2 0 (by omega)) (by simpa using runOf_osRun rK2 1 (by omega))
  refine ⟨x0, x1, y0, nn, ?_, r0, r1, ⟨by rw [c1] at z1; exact z1, by rw [c4] at z4; exact z4⟩, ?_,
    ⟨rfl, rfl⟩, ew, ep, rK2,
    fun _ h ↦ by cases Option.some.inj h; exact hz0, hm0, rfl⟩
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    simp only [OsSt.cur]
    rw [loadHolds_mul_gen_pow]
    interval_cases k
    · simpa using l0
    · simpa using l3
    · simpa [Nat.add_assoc] using hy0
    · simpa [Nat.add_assoc] using hnn
  · rw [hPt]; exact rP1

/-! ## The final level's message -/

/-- What the final level's message leaves, from the state `S`: the polynomial `xs` read at the
cursor and stored in `final_msg`, the nonce `nn` after it, the nonce's permutation's challenge,
proof-of-work lane and a pointer naming it. -/
structure FinalOut (rd : Reader) (σ : Val) (c : OsCfg) (n : ℕ) (S : KeccakState) (st st' : OsSt)
    (xs : List E) (nn : E) : Prop where
  len : xs.length = n
  reads : ReadsAt rd (st.cur σ) (xs ++ [nn])
  fmsg : ReadsAt rd (σ (.n (osFmsg c))) xs
  word0 : σ (.n st'.word0) = challengeOf (((⟨S, []⟩ : Fs).absorbAll xs dsObserve).nonceState nn)
  pow0 : σ (.n st'.pow0) = powLane (((⟨S, []⟩ : Fs).absorbAll xs dsObserve).nonceState nn)
  sp : PtrOf rd (σ (.n st'.sp)) (((⟨S, []⟩ : Fs).absorbAll xs dsObserve).nonceState nn)
  run : st'.run = false
  cur : st'.cur σ = st.cur σ * gen ^ (n + 1)
  eq : st' = { st with
    k := st'.k, sp := st'.sp, run := false, cb := st'.cb, co := 0, word0 := st'.word0,
    pow0 := st'.pow0 }

/-- **The final level's message, soundly**, from the sponge holding `S`. -/
theorem osFinalMsg_sound {st : OsSt} {S : KeccakState} (ht : SpOf rd σ st S)
    (hom : ∀ a r, C (omName (c.yrLen, 1)) a r → MeaningOpeningMessage c.yrLen 1 rd a r)
    (hco : st.co < u128Bound) (hok : AllOk C rd σ (osFinalMsg c st).1) :
    ∃ xs nn, FinalOut rd σ c c.yrLen S st (osFinalMsg c st).2 xs nn := by
  unfold osFinalMsg at hok ⊢
  simp only [allOk_append] at hok
  obtain ⟨hpt, hcu, hcall⟩ := hok
  obtain ⟨hptr, -⟩ := osPtr_ptrOf hpt ht
  have ecu := osCurS_val (s := (osPtr st).2) hco hcu
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_call, List.map_cons, List.map_nil, osRun,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, Nat.add_zero] at hcall
  obtain ⟨xs, hxl, hrd, hfmsg, nn, hnn, t1, ht1, hret⟩ := (hom _ _ hcall).sound hptr
  simp only [↓reduceIte, omState, List.cons.injEq, and_true] at hret ht1 hnn
  obtain ⟨e0, e1, et1, ecur⟩ := hret
  rw [ecu, show OsSt.cur σ (osPtr st).2 = st.cur σ from rfl] at hrd hnn ecur
  refine ⟨xs, nn, hxl, readsAt_append hrd ?_, hfmsg, e0, e1, et1 ▸ ht1.ptrOf, rfl, ?_, rfl⟩
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    rw [hxl]
    exact (loadHolds_mul_gen_pow _ _ _ _ _).mpr (by simpa using hnn trivial)
  · simp only [OsSt.cur, pow_zero, mul_one]
    exact ecur

end
end LeanVM.Guest.B1.Whir
