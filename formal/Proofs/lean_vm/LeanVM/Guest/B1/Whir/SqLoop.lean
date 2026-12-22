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

At `x = g^j`, the iteration loads the sponge's pointer from the squeeze run's row `sqz·x`, squeezes
from the five words loaded through it with nothing waiting (`SqStep`), stores the pointer to the
output after it, and decodes the challenge's positions and their windows into the records at
`queries·x^(192/depth)` (`decode_query_windows`, reading the window table `tabs`). `SqIter` is that
meaning; `sqLoop_sound`: from the loop's relation, it holds at every iteration; `sqChain`: the
iterations from a row squeeze from its pointer (`SqRun`), each decoding its challenge;
`SqRun.sound`: through a pointer naming `S`, those are `Fs.squeezeN`'s.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {P : Program} {rd : Reader}

/-- **One squeeze through a pointer**: from the five words `ws` loaded through `p`, nothing
waiting, the permutation whose run `q` points to, its challenge `ch`. -/
def SqStep (rd : Reader) (p q ch : E) : Prop :=
  ∃ ws, CapAt rd p ws ∧ StateAt rd q (Fs.ofWords ws).perm ∧ ch = challengeOf (Fs.ofWords ws).perm

/-- **`n` squeezes through pointers** from `p`: their challenges `rs`, the last pointer `p'`. -/
def SqRun (rd : Reader) : ℕ → E → List E → E → Prop
  | 0, p, rs, p' => rs = [] ∧ p' = p
  | n + 1, p, rs, p' => ∃ q ch rs', SqStep rd p q ch ∧ rs = ch :: rs' ∧ SqRun rd n q rs' p'

/-- **Squeezes through a pointer naming `S`** are `Fs.squeezeN`'s from `S`, the last pointer
naming the state left. -/
theorem SqRun.sound : ∀ (n : ℕ) {p : E} {rs : List E} {p' : E} {S : KeccakState},
    SqRun rd n p rs p' → PtrOf rd p S →
      rs = ((⟨S, []⟩ : Fs).squeezeN n).1 ∧ PtrOf rd p' ((⟨S, []⟩ : Fs).squeezeN n).2.state
  | 0, p, rs, p', S, h, ht => by
    obtain ⟨hr, hp⟩ := h
    subst hr hp
    exact ⟨rfl, ht⟩
  | n + 1, p, rs, p', S, h, ht => by
    obtain ⟨q, ch, rs', ⟨ws, hw, hq, hch⟩, hr, hrest⟩ := h
    have e : (Fs.ofWords ws).perm = (⟨S, []⟩ : Fs).perm := by
      rw [hw.eq_capOf ht]; exact (sim_ofWords S).perm
    rw [e] at hq hch
    obtain ⟨h1, h2⟩ := SqRun.sound n hrest hq.ptrOf
    subst hr hch
    exact ⟨by rw [h1]; rfl, h2⟩

/-- **One iteration of the squeeze loop at `x`**: the pointer at the row `sqz·x`, one squeeze
through it (`SqStep`), the pointer to its output stored after it, the challenge's positions and
windows decoded into the records at `queries·x^(192/d)`. -/
def SqIter (rd : Reader) (d cd : ℕ) (sqz queries tabs x : E) : Prop :=
  ∃ t ch t' : E, LoadHolds rd (sqz * x) 0 t ∧ SqStep rd t t' ch ∧ LoadHolds rd (sqz * x) 1 t' ∧
    MeaningDecodeQueryWindows d cd rd [ch, queries * x ^ (192 / d), tabs] []

/-- The value of the records' pointer, where the loop's tail starts one on. -/
def sqLoopE (lv : OsLv) : ℕ := 34 + osPowLen (192 / lv.depth)

/-- The squeeze loop's body before its tail. -/
def sqLoopA (lv : OsLv) : List Stmt :=
  let pw := osPowSteps 0 (osPowDigits (192 / lv.depth)) 0 34
  [osMul 5 2 0, osLd 6 5 0] ⧺ stLoadT (.n 6) 7 ⧺ padRunT 12 ⧺
    [osPerm 0 [] 13 7 17, osCst 30 ySqW, osMul 31 30 18, osAdd 32 17 31, addrT 33 (osRun 17 13),
      osLd 33 5 1] ⧺
    pw.1 ⧺ [osMul (sqLoopE lv) 3 pw.2] ⧺
    [.call (dqwName lv.depth lv.capDepth) [.n 32, .n (sqLoopE lv), .n 4] []]

theorem sqLoopBody_split (lv : OsLv) (name : FnId) :
    sqLoopBody lv name = (sqLoopA lv ++ osLoopTailA (sqLoopE lv + 1)) ⧺
      [.callIf (.n (sqLoopE lv + 1 + 2)) name
        (.n (sqLoopE lv + 1 + 4) :: (List.range (5 - 1)).map fun i ↦ .n (i + 1)), .ret []] := by
  simp only [sqLoopBody, sqLoopA, sqLoopE, osLoopTail_split, List.append_assoc]

theorem osMat_flat (b o k : ℕ) : (osMat b o k).1.all Stmt.flat = true := by
  unfold osMat; split_ifs <;> rfl

theorem sqLoopA_flat (lv : OsLv) :
    (sqLoopA lv ++ osLoopTailA (sqLoopE lv + 1)).all Stmt.flat = true := by
  simp [sqLoopA, osPerm, permA, addrT, stLoadT, padRunT, osLoopTailA, osPowSteps_flat, Stmt.flat]

/-- **The squeeze loop's iteration**: from its body's atoms and calls at `x`, the iteration's
meaning, the guard `x·g + N` and the next call's arguments. -/
theorem sqLoop_step (lv : OsLv) (hpw : digitsVal (osPowDigits (192 / lv.depth)) 1 = 192 / lv.depth)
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
  simp only [allOk_append, and_assoc] at hA
  obtain ⟨h56, hst, hpd, hK3, hpw1, hmul, hdc⟩ := hA
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_load, holds_const,
    holds_add, osMul, osLd, osCst, osAdd] at h56 hK3 hmul
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_call, List.map_cons, List.map_nil] at hdc
  obtain ⟨m5, l6⟩ := h56
  obtain ⟨hK, c30, m31, a32, hAd, l12⟩ := hK3
  have hz : PadRunOk σ 12 := osPad_ok (pad := none) (k := 12) (fun _ h ↦ by cases h) hpd
  have rK := osPerm_loaded (ps := []) rfl (by simp) rfl (by simp [pendCells]) hz (by omega) hK
  have hcz := osPerm_cap_limb2 (k := 0) (xs := []) (by native_decide) rfl (padRunOk_zeros hz (by omega)) hK
  have hstep : SqStep rd (σ (.n 6)) (σ (.n 33)) (σ (.n 32)) :=
    ⟨_, stLoadT_capAt hst hcz, addrT_stateAt (by simp [osRun]) hAd rK,
      challengeT_value (s0 := .n 17) (s1 := .n 18) (b := 30) ⟨c30, m31, a32⟩
        (by simpa [Fs.ofWords] using runOf_osRun rK 0 (by omega))
        (by simpa [Fs.ofWords] using runOf_osRun rK 1 (by omega))⟩
  have hrow : σ (.n 5) = sqz * x := by rw [m5, h0, h2, mul_comm]
  have hpwv := osPowSteps_val (C := P.Rel rd) (σ := σ) 0 (osPowDigits (192 / lv.depth)) 0 34
    1 (by rw [pow_one]) hpw1
  rw [hpw, h0] at hpwv
  rw [hpwv, h3] at hmul
  refine ⟨⟨σ (.n 6), σ (.n 32), σ (.n 33), hrow ▸ l6, hstep, hrow ▸ l12, ?_⟩, ?_, ?_⟩
  · have := hdec _ _ (by simpa [h4] using hwt) hdc
    simpa [hmul, h4] using this
  · rw [t2, h0, h1]
  · simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, Nat.zero_add, t4, h0, h1, h2, h3, h4]

/-- **The squeeze loop, soundly**: entered at `g^e` with the bound `g^n`, `e < n < ord g`, the
iteration's meaning holds at every `g^j`, `e ≤ j < n`. -/
theorem sqLoop_sound {name : FnId} {fn : Fn} (hf : P.find? name = some fn)
    (lv : OsLv) (hps : fn.params = osParams 5) (hb : fn.body = sqLoopBody lv name)
    (hpw : digitsVal (osPowDigits (192 / lv.depth)) 1 = 192 / lv.depth)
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
    ∃ t ch t' : E, LoadHolds rd sqz j t ∧ SqStep rd t t' ch ∧ LoadHolds rd sqz (j + 1) t' ∧
      MeaningDecodeQueryWindows d cd rd [ch, queries * gen ^ (j * (192 / d)), tabs] [] := by
  obtain ⟨t, ch, t', h1, h2, h3, h4⟩ := h
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at h1
  rw [loadHolds_mul_gen_pow] at h3
  exact ⟨t, ch, t', h1, h2, h3, by rwa [← pow_mul] at h4⟩

/-- **The chain**: from the pointer `t0` at the squeeze run's row `e`, the `n` iterations from `e`
squeeze `n` times through it (`SqRun`), the last pointer at row `e + n`; iteration `e + j` decodes
the `j`-th challenge. -/
theorem sqChain {d cd : ℕ} {sqz queries tabs : E} :
    ∀ (n e : ℕ) (t0 : E), LoadHolds rd sqz e t0 →
      (∀ j, e ≤ j → j < e + n → SqIter rd d cd sqz queries tabs (gen ^ j)) →
      ∃ (rs : List E) (t' : E), SqRun rd n t0 rs t' ∧ LoadHolds rd sqz (e + n) t' ∧
        ∀ j < n, MeaningDecodeQueryWindows d cd rd
          [rs.getD j 0, queries * gen ^ ((e + j) * (192 / d)), tabs] []
  | 0, e, t0, h0, _ => ⟨[], t0, ⟨rfl, rfl⟩, h0, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, e, t0, h0, hit => by
    obtain ⟨t, ch, t1, l1, hK, l2, hd⟩ := sqIter_at (hit e le_rfl (by omega))
    rw [loadHolds_unique l1 h0] at hK
    obtain ⟨rs, t', hs, hl, hdec⟩ :=
      sqChain n (e + 1) t1 l2 fun j h1 h2 ↦ hit j (by omega) (by omega)
    refine ⟨ch :: rs, t', ⟨t1, ch, rs, hK, rfl, hs⟩, by rwa [← Nat.add_assoc,
      Nat.add_right_comm], fun j hj ↦ ?_⟩
    · rcases j with _ | j
      · simpa using hd
      · have := hdec j (by omega)
        rwa [show e + 1 + j = e + (j + 1) by omega] at this

end
end LeanVM.Guest.B1.Whir
