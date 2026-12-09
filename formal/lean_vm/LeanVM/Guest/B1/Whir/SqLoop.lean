/-
  LeanVM.Guest.B1.Whir.SqLoop

  The squeeze loop of `open_stacked` (one squeeze and its `decode_query_windows` an iteration),
  soundly.
-/

module

public import LeanVM.Guest.B1.Whir.Loops
public import LeanVM.Guest.B1.Whir.Commit
import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.Bits.QueryWindows
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Whir.DataSpecP
public import LeanVM.Guest.B1.Common.Sponge
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# The squeeze loop

At `x = g^j`, the iteration loads the sponge's token from the squeeze run's row `sqz·x`, squeezes
with nothing waiting, stores the next token after it, and decodes the challenge's positions and
their windows into the records at `queries·x^(128/depth)` (`decode_query_windows`, reading the
window table `tabs`). `SqIter` is that meaning; `sqLoop_sound`: from the loop's relation, it holds
at every iteration; `sqChain`: the iterations from a row squeeze from its token (`SqueezesR`),
each decoding its challenge.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {P : Program} {rd : Reader}

/-- **One iteration of the squeeze loop at `x`**: the token at the row `sqz·x`, one squeeze from
it (`PermR`, nothing waiting), its next token stored after it, the challenge's positions and windows
decoded into the records at `queries·x^(128/d)`. -/
def SqIter (rd : Reader) (d cd : ℕ) (sqz queries tabs x : E) : Prop :=
  ∃ t ch pw t' : E, LoadHolds rd (sqz * x) 0 t ∧ PermR rd t (permMsgs []) ch pw t' ∧
    LoadHolds rd (sqz * x) 1 t' ∧
    MeaningDecodeQueryWindows d cd rd [ch, queries * x ^ (128 / d), tabs] []

/-- The value of the records' pointer, where the loop's tail starts one on. -/
def sqLoopE (lv : OsLv) : ℕ := 13 + osPowLen (128 / lv.depth)

/-- The squeeze loop's body before its tail. -/
def sqLoopA (lv : OsLv) : List Stmt :=
  let pw := osPowSteps 0 (osPowDigits (128 / lv.depth)) 0 13
  [osMul 5 2 0, osLd 6 5 0, osCst 7 (word 1 0), osCst 8 (word 0 0), osCst 9 (word 0 0),
    osKeccak (osMsg [] 8) 6 10, osLd 12 5 1] ⧺
    pw.1 ⧺ [osMul (sqLoopE lv) 3 pw.2] ⧺
    [.call (dqwName lv.depth lv.capDepth) [.n 10, .n (sqLoopE lv), .n 4] []]

theorem sqLoopBody_split (lv : OsLv) (name : FnId) :
    sqLoopBody lv name = (sqLoopA lv ++ osLoopTailA (sqLoopE lv + 1)) ⧺
      [.callIf (.n (sqLoopE lv + 1 + 2)) name
        (.n (sqLoopE lv + 1 + 4) :: (List.range (5 - 1)).map fun i ↦ .n (i + 1)), .ret []] := by
  simp only [sqLoopBody, sqLoopA, sqLoopE, osLoopTail_split, List.append_assoc]

theorem osMat_flat (b o k : ℕ) : (osMat b o k).1.all Stmt.flat = true := by
  unfold osMat; split_ifs <;> rfl

theorem sqLoopA_flat (lv : OsLv) :
    (sqLoopA lv ++ osLoopTailA (sqLoopE lv + 1)).all Stmt.flat = true := by
  simp [sqLoopA, osKeccak, osLoopTailA, osPowSteps_flat, Stmt.flat]

/-- **The squeeze loop's iteration**: from its body's atoms and calls at `x`, the iteration's
meaning, the guard `x·g + N` and the next call's arguments. -/
theorem sqLoop_step (lv : OsLv) (hpw : digitsVal (osPowDigits (128 / lv.depth)) 1 = 128 / lv.depth)
    (hdec : ∀ args rets, WinTabs rd (args.getD 2 0) →
      P.Rel rd (dqwName lv.depth lv.capDepth)
        args rets → MeaningDecodeQueryWindows lv.depth lv.capDepth rd args rets)
    (σ : Val) (x N sqz queries tabs : E) (hwt : WinTabs rd tabs)
    (hp : (osParams 5).map σ = [x, N, sqz, queries, tabs])
    (hA : AllOk (P.Rel rd) rd σ (sqLoopA lv ++ osLoopTailA (sqLoopE lv + 1))) :
    SqIter rd lv.depth lv.capDepth sqz queries tabs x ∧
      σ (.n (sqLoopE lv + 1 + 2)) = x * gen + N ∧
      (.n (sqLoopE lv + 1 + 4) :: (List.range (5 - 1)).map fun i ↦ V.n (i + 1)).map σ =
        x * gen :: [N, sqz, queries, tabs] := by
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp
  obtain ⟨h0, h1, h2, h3, h4⟩ := hp
  rw [allOk_append] at hA
  obtain ⟨hA, hT⟩ := hA
  obtain ⟨t2, t4⟩ := osLoopTailA_val hT
  unfold sqLoopA at hA
  simp only [allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, stmtOk_call, holds_mul,
    holds_load, holds_const, osMul, osLd, osCst, List.map_cons, List.map_nil, and_assoc] at hA
  obtain ⟨m5, l6, -, c8, c9, hK, l12, hpw1, hmul, hdc⟩ := hA
  rw [stmtOk_osKeccak (osMsg_length _ _), osMsg_tag (c8.trans word_zero) (c9.trans word_zero)
    (ps := []) rfl (by simp) (by simp)] at hK
  have hrow : σ (.n 5) = sqz * x := by rw [m5, h0, h2, mul_comm]
  have hpwv := osPowSteps_val (C := P.Rel rd) (σ := σ) 0 (osPowDigits (128 / lv.depth)) 0 13
    1 (by rw [pow_one]) hpw1
  rw [hpw, h0] at hpwv
  rw [hpwv, h3] at hmul
  refine ⟨⟨σ (.n 6), σ (.n 10), σ (.n 11), σ (.n 12), hrow ▸ l6, hK, hrow ▸ l12, ?_⟩, ?_, ?_⟩
  · have := hdec _ _ (by simpa [h4] using hwt) hdc
    simpa [hmul, h4] using this
  · rw [t2, h0, h1]
  · simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, Nat.zero_add, t4, h0, h1, h2, h3, h4]

/-- **The squeeze loop, soundly**: entered at `g^e` with the bound `g^n`, `e < n < ord g`, the
iteration's meaning holds at every `g^j`, `e ≤ j < n`. -/
theorem sqLoop_sound {name : FnId} {fn : Fn} (hf : P.find? name = some fn)
    (lv : OsLv) (hps : fn.params = osParams 5) (hb : fn.body = sqLoopBody lv name)
    (hpw : digitsVal (osPowDigits (128 / lv.depth)) 1 = 128 / lv.depth)
    (hdec : ∀ args rets, WinTabs rd (args.getD 2 0) →
      P.Rel rd (dqwName lv.depth lv.capDepth)
        args rets → MeaningDecodeQueryWindows lv.depth lv.capDepth rd args rets)
    {e n : ℕ} (hen : e < n) (hn : n < ordG) (sqz queries tabs : E) (hwt : WinTabs rd tabs)
    (hg : gen ^ e + gen ^ n ≠ 0 → P.Rel rd name [gen ^ e, gen ^ n, sqz, queries, tabs] []) :
    ∀ j, e ≤ j → j < n → SqIter rd lv.depth lv.capDepth sqz queries tabs (gen ^ j) := by
  rw [sqLoopBody_split] at hb
  refine loop_guarded_from (rest := [sqz, queries, tabs]) hen hn rfl
    (loop_sound_flat hf (sqLoopA_flat lv) hb ?_) hg
  intro σ x hp hA
  rw [hps] at hp
  exact sqLoop_step lv hpw hdec σ x (gen ^ n) sqz queries tabs hwt hp hA

/-! ## The chain of squeezes -/

theorem sqIter_at {d cd : ℕ} {sqz queries tabs : E} {j : ℕ}
    (h : SqIter rd d cd sqz queries tabs (gen ^ j)) :
    ∃ t ch pw t' : E, LoadHolds rd sqz j t ∧ PermR rd t (permMsgs []) ch pw t' ∧
      LoadHolds rd sqz (j + 1) t' ∧
      MeaningDecodeQueryWindows d cd rd [ch, queries * gen ^ (j * (128 / d)), tabs] [] := by
  obtain ⟨t, ch, pw, t', h1, h2, h3, h4⟩ := h
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at h1
  rw [loadHolds_mul_gen_pow] at h3
  exact ⟨t, ch, pw, t', h1, h2, h3, by rwa [← pow_mul] at h4⟩

/-- **The chain**: from the token `t0` at the squeeze run's row `e`, the `n` iterations from `e`
squeeze `n` times from it (`SqueezesR`), the last token at row `e + n`; iteration `e + j` decodes
the `j`-th challenge. -/
theorem sqChain {d cd : ℕ} {sqz queries tabs : E} :
    ∀ (n e : ℕ) (t0 : E), LoadHolds rd sqz e t0 →
      (∀ j, e ≤ j → j < e + n → SqIter rd d cd sqz queries tabs (gen ^ j)) →
      ∃ (rs : List E) (t' : E), SqueezesR rd n t0 rs t' ∧ LoadHolds rd sqz (e + n) t' ∧
        ∀ j < n, MeaningDecodeQueryWindows d cd rd
          [rs.getD j 0, queries * gen ^ ((e + j) * (128 / d)), tabs] []
  | 0, e, t0, h0, _ => ⟨[], t0, ⟨rfl, rfl⟩, h0, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, e, t0, h0, hit => by
    obtain ⟨t, ch, pw, t1, l1, hK, l2, hd⟩ := sqIter_at (hit e le_rfl (by omega))
    rw [loadHolds_unique l1 h0] at hK
    obtain ⟨rs, t', hs, hl, hdec⟩ :=
      sqChain n (e + 1) t1 l2 fun j h1 h2 ↦ hit j (by omega) (by omega)
    refine ⟨ch :: rs, t', ⟨ch, pw, t1, rs, ?_, rfl, hs⟩, by rwa [← Nat.add_assoc,
      Nat.add_right_comm], fun j hj ↦ ?_⟩
    · rw [obsMsgs_eq [] 0 (by simp)]
      exact hK
    · rcases j with _ | j
      · simpa using hd
      · have := hdec j (by omega)
        rwa [show e + 1 + j = e + (j + 1) by omega] at this

end
end LeanVM.Guest.B1.Whir
