/-
  Guest.Functions.Whir.Commit

  A non-final level's next commitment, high part, OOD nonce, point and value and query nonce
  (`osCommit`), and the final level's lane and query nonce (`osFinalMsg`), soundly.
-/

module

public import Guest.Functions.Whir.Folds
public import Guest.Functions.FiatShamir.Message
import Guest.Functions.FiatShamir.Templates
import Guest.Functions.Common.Vc
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The level's message

`osCommit_sound`: from the pointer naming `S`, `opening_message` reads the next
root's two cells, the high part and the OOD nonce at the cursor, stores the words in `sent` (the
root also in `level_roots`), absorbs them and permutes with the nonce; the grind passes on the
permutation's second cell (`levelOodGrind` bits), its first is the OOD point's first coordinate
(`squeeze_point_from`); the value and the query nonce are read at the cursor past the message and
permuted from the state loaded through `squeeze_point_from`'s pointer, leaving the first query
word, the proof of work and the pointer to the query nonce's permutation (`oodQ`). `osFinalMsg_sound`: the final lane and the nonce, by `opening_message` with
a nonce.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions Common
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-- `osMatS_val`, the statements first, so that they name the state. -/
theorem osMatS_val' {P : List (ℕ × ℕ × ℕ)} {base off : ℕ} {s : OsSt}
    (hok : AllOk C rd σ (osMatS P base off s).1) (hm : MatsOk σ s.mats) (h : off < u128Bound) :
    σ (.n (osMatS P base off s).2.1) = σ (.n base) * gen ^ off ∧
      MatsOk σ (osMatS P base off s).2.2.mats := osMatS_val hm h hok

/-! ## Runs of squeezes -/

/-- `n` squeezes from a sponge with nothing waiting are the first, then `n - 1` more. -/
theorem squeezeN_succ' (s : Fs) (n : ℕ) :
    s.squeezeN (n + 1) = (s.squeeze.1 :: (s.squeeze.2.squeezeN n).1, (s.squeeze.2.squeezeN n).2) :=
  rfl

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

/-! ## A non-final level's message -/

/-- The sponge after a non-final level's message `xs` and its OOD nonce `n1`: the message absorbed
and the OOD grind's challenge drawn (`Fs.grindSqueeze`). -/
def oodG (F : Fs) (xs : List E) (n1 : E) : E × Fs :=
  (F.absorbAll xs dsObserve).grindSqueeze levelOodGrind n1

/-- The OOD point of a level of `mu` message coordinates: the grind's challenge, then `mu - 1`
squeezes; and the sponge after it. -/
def oodPt (F : Fs) (xs : List E) (n1 : E) (mu : ℕ) : List E × Fs :=
  ((oodG F xs n1).1 :: ((oodG F xs n1).2.squeezeN (mu - 1)).1, ((oodG F xs n1).2.squeezeN (mu - 1)).2)

/-- The query nonce's permutation after the OOD value `y0`. -/
def oodQ (F : Fs) (xs : List E) (n1 : E) (mu : ℕ) (y0 nn : E) : KeccakState :=
  ((oodPt F xs n1 mu).2.absorbAll [y0] dsObserve).nonceState nn

/-- What a non-final level's message leaves, from the state `S`: the root's two cells `x0, x1` and
the high part read at the cursor, stored at `sent` and the root in `level_roots`; the OOD nonce
`n1` read past them, its grind passing; the OOD point squeezed from its permutation and stored in
`ood_z`; the value `y0` and the query nonce `nn` read past it; the query nonce's permutation's
first cell, second cell and a pointer naming it; the padding run set. -/
structure CommitOut (rd : Reader) (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) (S : KeccakState)
    (st st' : OsSt) (x0 x1 : E) (high : List E) (n1 y0 nn : E) : Prop where
  high_len : high.length = lv.folds
  reads : ReadsAt rd (st.cur σ) (x0 :: x1 :: high ++ [n1, y0, nn])
  sent : ReadsAt rd (σ (.n st'.sent)) (x0 :: x1 :: high)
  root0 : LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 2) x0
  root1 : LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 3) x1
  oodOk : ((⟨S, []⟩ : Fs).absorbAll (x0 :: x1 :: high) dsObserve).GrindOk levelOodGrind n1
  ood : ReadsAt rd (σ (.n (osOodz c)) * gen ^ ((lvl + 1) * ligColsCap))
    (oodPt ⟨S, []⟩ (x0 :: x1 :: high) n1 lv.logCols).1
  ys : st'.ys = [st'.ys.getD 0 0] ∧ σ (.n (st'.ys.getD 0 0)) = y0
  word0 : σ (.n st'.word0) = challengeOf (oodQ ⟨S, []⟩ (x0 :: x1 :: high) n1 lv.logCols y0 nn)
  pow0 : σ (.n st'.pow0) = powCell (oodQ ⟨S, []⟩ (x0 :: x1 :: high) n1 lv.logCols y0 nn)
  sp : SpOf rd σ st' (oodQ ⟨S, []⟩ (x0 :: x1 :: high) n1 lv.logCols y0 nn)
  pad : PadOk σ st'.pad
  cur : st'.cur σ = st.cur σ * gen ^ (lv.folds + 5)
  mats : MatsOk σ st'.mats
  co : st'.co = 2

/-- **A non-final level's message, soundly**, from the sponge holding `S`. -/
theorem osCommit_sound {lvl : ℕ} {lv : OsLv} {st : OsSt} (hp : PadOk σ st.pad) {S : KeccakState}
    (ht : SpOf rd σ st S) (hlc : 2 ≤ lv.logCols)
    (hom : ∀ a r, C (omName (2 + lv.folds, 1)) a r →
      MeaningOpeningMessage (2 + lv.folds) 1 rd a r)
    (hgc : GcOk C rd σ) (hwt : WinTabs rd (σ (.n osTabs)))
    (hspf : ∀ a r, C (spfName lv.logCols) a r →
      MeaningSqueezePointFrom lv.logCols rd a r)
    (hm : MatsOk σ st.mats) (hco : st.co < u128Bound)
    (hoff : (lvl + 1) * ligColsCap < u128Bound)
    (hok : AllOk C rd σ (osCommit c lvl lv st).1) :
    ∃ x0 x1 high n1 y0 nn,
      CommitOut rd σ c lvl lv S st (osCommit c lvl lv st).2 x0 x1 high n1 y0 nn := by
  unfold osCommit at hok ⊢
  simp only [allOk_append] at hok
  obtain ⟨-, hpt, hcu, hmsg, hgi, hld, ho0, hrest, hst, hpd, hK⟩ := hok
  obtain ⟨hptr, -⟩ := osPtr_ptrOf (st := { st with k := st.k + 2 }) hpt ht
  set s0 : OsSt := (osPtr { st with k := st.k + 2 }).2 with hs0
  set r := (osCurS s0).2.2.k with hr
  set g := r + 4 + gcLen levelOodGrind - 2 with hgdef
  set s1 : OsSt := { (osCurS s0).2.2 with k := g + 2 } with hs1
  set q := (osMatS c.plan (osOodz c) ((lvl + 1) * ligColsCap) s1).2.2.k with hq
  set b := q + 1 with hb
  have ecu := osCurS_val (s := s0) hco hcu
  -- the message and the OOD nonce
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_call, List.map_cons, List.map_nil, osRun,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, Nat.add_zero] at hmsg
  obtain ⟨xs, hxl, hrd, hsent, n1, hn1, t1, ht1, hret⟩ := (hom _ _ hmsg).sound hptr
  obtain ⟨x0, x1, high, rfl⟩ : ∃ x0 x1 high, xs = x0 :: x1 :: high := by
    rcases xs with _ | ⟨x0, _ | ⟨x1, high⟩⟩
    · simp only [List.length_nil] at hxl; omega
    · simp only [List.length_cons, List.length_nil] at hxl; omega
    · exact ⟨x0, x1, high, rfl⟩
  simp only [↓reduceIte, omState, List.cons.injEq, and_true] at hret ht1 hn1
  obtain ⟨e0, e1, et1, ecur⟩ := hret
  rw [ecu] at hrd hn1 ecur
  replace ht1 := ht1.ptrOf
  rw [← et1] at ht1
  set F1 := (⟨S, []⟩ : Fs).absorbAll (x0 :: x1 :: high) dsObserve with hF1
  -- the OOD grind
  have hlb : levelOodGrind ≠ 0 := by decide
  obtain ⟨gok, hgα, hgs⟩ := grindSqueeze_cells hlb n1 _ _ e0 e1
    (hgc levelOodGrind (r + 4) (.n (r + 1)) (.n osTabs) (by decide) hwt hgi)
  have hG : oodG ⟨S, []⟩ (x0 :: x1 :: high) n1 = (σ (.n r), ⟨F1.nonceState n1, []⟩) := by
    rw [oodG, ← hF1, Prod.ext_iff]
    exact ⟨hgα, hgs⟩
  -- the root
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd] at hld
  obtain ⟨ls0, lr0, ls1, lr1⟩ := hld
  -- the OOD point
  obtain ⟨ev0, hm0⟩ := osMatS_val' ho0 hm hoff
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_call, stmtOk_atom, holds_load, holds_copy,
    holds_const, osLd, osCp, osCst, List.map_cons, List.map_nil] at hrest
  obtain ⟨hspf', ly0, cy0, ky0, lnn, cnn, knn⟩ := hrest
  obtain ⟨rP1, tq, htq, eq⟩ := (hspf _ _ hspf').sound hlc ht1
  simp only [List.cons.injEq, and_true] at eq
  rw [ev0] at rP1
  rw [← eq] at htq
  set G1 := (⟨F1.nonceState n1, []⟩ : Fs).squeezeN (lv.logCols - 1) with hG1d
  have hG1 : G1.2 = ⟨G1.2.state, []⟩ := fs_of_pend (squeezeN_pend rfl _)
  have hPt : oodPt ⟨S, []⟩ (x0 :: x1 :: high) n1 lv.logCols = (σ (.n r) :: G1.1, G1.2) := by
    rw [oodPt, hG]
  -- the value, the query nonce and its permutation
  set y0 := σ (.n b)
  set nn := σ (.n (b + 3))
  have hQ : oodQ ⟨S, []⟩ (x0 :: x1 :: high) n1 lv.logCols y0 nn =
      (⟨G1.2.state, [(y0, dsObserve), (nn, dsPowNonce)]⟩ : Fs).perm := by
    rw [oodQ, hPt]
    dsimp only
    rw [hG1]
    simp [Fs.absorbAll, Fs.nonceState, Fs.absorb, rateScalars]
  have hz := osPad_ok hp hpd
  have hz' : PadRunOk σ ((osPad (osMatS c.plan (osOodz c) ((lvl + 1) * ligColsCap) s1).2.2.pad
      (b + 11)).2.1 + 1 - 1) := by rw [Nat.add_sub_cancel]; exact hz
  simp only [allOk_cons, allOk_nil, and_true] at hK
  have kK := hK
  have rK := osPerm_run (ps := [(y0, dsObserve), (nn, dsPowNonce)]) rfl (by simp) rfl
    (by simp [cy0, ky0, cnn, knn, word_dsObserve]; rfl) hz' (by omega)
    (stLoadT_cap hst htq.ptrOf) kK
  rw [← hQ] at rK
  have hxl' : high.length = lv.folds := by simp only [List.length_cons] at hxl; omega
  have hx0 : σ (.n g) = x0 := loadHolds_unique ls0 (hsent 0 (by simp))
  have hx1 : σ (.n (g + 1)) = x1 := loadHolds_unique ls1 (hsent 1 (by simp))
  have h2 : ReadsAt rd (OsSt.cur σ s0 * gen ^ (x0 :: x1 :: high).length) [n1, y0, nn] := by
    intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · show LoadHolds rd _ 0 n1
      rw [hxl]; exact (loadHolds_mul_gen_pow _ _ _ _ _).mpr (by simpa using hn1 trivial)
    · have := ly0; rw [ecur, loadHolds_mul_gen_pow] at this
      show LoadHolds rd _ 1 y0
      rw [loadHolds_mul_gen_pow, hxl]; simpa [Nat.add_assoc] using this
    · have := lnn; rw [ecur, loadHolds_mul_gen_pow] at this
      show LoadHolds rd _ 2 nn
      rw [loadHolds_mul_gen_pow, hxl]; simpa [Nat.add_assoc] using this
  refine ⟨x0, x1, high, n1, y0, nn, ?_⟩
  dsimp only
  refine ⟨hxl', readsAt_append hrd h2, hsent, hx0 ▸ lr0, hx1 ▸ lr1, gok, ?_, ⟨rfl, rfl⟩,
    (runOf_osRun rK 0 (by omega)).trans (cellsOfState_zero _),
    (runOf_osRun rK 1 (by omega)).trans (cellsOfState_one _), rK,
    fun _ h ↦ by cases Option.some.inj h; exact hz, ?_, hm0, rfl⟩
  · rw [hPt]; exact rP1
  · show σ (.n (r + 3)) * gen ^ 2 = st.cur σ * gen ^ (lv.folds + 5)
    rw [ecur, show OsSt.cur σ s0 = st.cur σ from rfl, mul_assoc, ← pow_add]
    ring_nf

/-! ## The final level's message -/

/-- What the final level's message leaves, from the state `S`: the lane `xs` read at the cursor
and stored in `final_msg`, the nonce `nn` after it, the nonce's permutation's first cell (the first
query word), second cell (the proof of work) and a pointer naming it. -/
structure FinalOut (rd : Reader) (σ : Val) (c : OsCfg) (n : ℕ) (S : KeccakState) (st st' : OsSt)
    (xs : List E) (nn : E) : Prop where
  len : xs.length = n
  reads : ReadsAt rd (st.cur σ) (xs ++ [nn])
  fmsg : ReadsAt rd (σ (.n (osFmsg c))) xs
  word0 : σ (.n st'.word0) = challengeOf (((⟨S, []⟩ : Fs).absorbAll xs dsObserve).nonceState nn)
  pow0 : σ (.n st'.pow0) = powCell (((⟨S, []⟩ : Fs).absorbAll xs dsObserve).nonceState nn)
  sp : PtrOf rd (σ (.n st'.sp)) (((⟨S, []⟩ : Fs).absorbAll xs dsObserve).nonceState nn)
  run : st'.run = false
  cur : st'.cur σ = st.cur σ * gen ^ (n + 1)
  mats : MatsOk σ st'.mats
  co : st'.co = 0

/-- **The final level's message, soundly**, from the sponge holding `S`. -/
theorem osFinalMsg_sound {lv : OsLv} {st : OsSt} {S : KeccakState} (ht : SpOf rd σ st S)
    (hom : ∀ a r, C (omName (c.yrLen + lv.folds, 1)) a r →
      MeaningOpeningMessage (c.yrLen + lv.folds) 1 rd a r)
    (hm : MatsOk σ st.mats) (hco : st.co < u128Bound)
    (hok : AllOk C rd σ (osFinalMsg c lv st).1) :
    ∃ xs nn, FinalOut rd σ c (c.yrLen + lv.folds) S st (osFinalMsg c lv st).2 xs nn := by
  unfold osFinalMsg at hok ⊢
  simp only [allOk_append] at hok
  obtain ⟨hpt, hcu, hcall⟩ := hok
  obtain ⟨hptr, hrun⟩ := osPtr_ptrOf hpt ht
  have ecu := osCurS_val (s := (osPtr st).2) hco hcu
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_call, List.map_cons, List.map_nil, osRun,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, Nat.add_zero] at hcall
  obtain ⟨xs, hxl, hrd, hfmsg, nn, hnn, t1, ht1, hret⟩ := (hom _ _ hcall).sound hptr
  simp only [↓reduceIte, omState, List.cons.injEq, and_true] at hret ht1 hnn
  obtain ⟨e0, e1, et1, ecur⟩ := hret
  rw [ecu, show OsSt.cur σ (osPtr st).2 = st.cur σ from rfl] at hrd hnn ecur
  refine ⟨xs, nn, hxl, readsAt_append hrd ?_, hfmsg, e0, e1, et1 ▸ ht1.ptrOf, hrun, ?_, hm, rfl⟩
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    rw [hxl]
    exact (loadHolds_mul_gen_pow _ _ _ _ _).mpr (by simpa using hnn trivial)
  · simp only [OsSt.cur, pow_zero, mul_one]
    exact ecur

end
end LeanVM.Guest.Functions.Whir
