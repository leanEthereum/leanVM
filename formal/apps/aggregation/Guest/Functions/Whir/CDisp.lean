/-
  Guest.Functions.Whir.CDisp

  A dispatch on the rate's selector, honestly: the rate's arm called at fixed returns; `level_rate`'s
  block (`osRates`); the positions' dispatch into `level_positions` (`osPositions`).
-/

module

public import Guest.Functions.Whir.RateCfg
import Guest.Functions.Whir.CLvCommit
import Guest.Functions.Whir.CAtoms
public import Guest.Functions.Whir.CLvMsg
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The rate's dispatches, honestly

* `stmtOk_dispatch_of`: a dispatch at the selector `g^i`, `i` below its arms' count, holds when its
  `i`-th arm's relation does.
* `rateDisp_blk`: a dispatch on the rate's selector (`LvRate`) over `(c.lvAt lvl).map f`, its
  returns listed from `r`, holds at those returns when `C (f lv)` does.
* `osRates_complete`: `level_rate`'s block, the padding run where it sets it, its values listed by
  `rateF` at the rate's row: the closing lane `0x80`, the row's `g^posOff`, `g^squeezes`, `g^(n / resBatch)`, `g^(n % resBatch)` (the
  state's new `rts` entry, `osRateVals`), the level's queries' cells (`lp`).
* `sqStateD`: the state after squeezes; `osSqCell`: the cell of the level's `g^squeezes`.
* `osPosCall s`: the dispatch into `level_positions`' arguments (the first word, the sponge's
  pointer, `lp`, the table, `g^squeezes`) and return; `osPositions_complete`: the pointer
  materialized, the dispatch at its return the pointer to the last squeeze's output run.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open Common

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

/-- **A dispatch at the selector `g^i`** holds when its `i`-th arm's relation does. -/
theorem stmtOk_dispatch_of {C : CallRel} {rd : Reader} {σ : Val} {x : V} {fs : List FnId}
    {args rets : List V} {i : ℕ} (hx : σ x = ofK (addressOfIndex i)) (hi : i < fs.length)
    (hc : C (fs.getD i 0) (args.map σ) (rets.map σ)) :
    StmtOk C rd σ (.dispatch x fs args rets) :=
  ⟨i, hi, hx, by rwa [List.getD_eq_getElem _ _ hi] at hc⟩

/-- **A dispatch on the rate's selector at its returns**: the returns listed from `r`. -/
theorem rateDisp_blk {σ : Val} {c : OsCfg} {lvl : ℕ} {lv : OsLv} {r n : ℕ} (f : OsLv → FnId)
    {args : List ℕ} (rets : List E) (hl : rets.length = n) (hargs : ∀ i ∈ args, i < r) (h0 : 0 < r)
    (hrate : ∀ C rd, HM M H C rd → LvRate σ c lvl lv)
    (hC : ∀ C rd, HM M H C rd → C (f lv) (args.map fun i ↦ σ (.n i)) rets) :
    BlkA M H σ r (r + n) [.dispatch (.n osRate) ((c.lvAt lvl).map f) (args.map V.n) (osRun r n)]
      (fun σ' ↦ ∀ j < n, σ' (.n (r + j)) = rets.getD j 0) := by
  refine BlkA.ofHM (lstF r rets) fun C rd hH σ' ha hr ↦ ?_
  have hv : ∀ j < n, σ' (.n (r + j)) = rets.getD j 0 := fun j hj ↦
    lstF_at hr (by omega) j (by omega)
  refine ⟨?_, hv⟩
  simp only [allOk_cons, allOk_nil, and_true]
  obtain ⟨ri, hri, hx, hlen, hlv⟩ := hrate C rd hH
  have e1 : (args.map V.n).map σ' = args.map fun i ↦ σ (.n i) := by
    simp only [List.map_map]
    exact List.map_congr_left fun i hi ↦ ha i (hargs i hi)
  have e2 : (osRun r n).map σ' = rets := by
    rw [osRun_map]
    refine List.ext_getElem (by simp [hl]) fun j h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    rw [hv j h1, List.getD_eq_getElem _ _ h2]
  have hx' : σ' (.n osRate) = ofK (addressOfIndex ri) := by rw [ha 0 h0]; exact hx
  have hlt : ri < ((c.lvAt lvl).map f).length := by simp [hlen, hri]
  refine stmtOk_dispatch_of hx' hlt ?_
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map,
    ← List.getD_eq_getElem _ default (by simpa using hlt), hlv, e1, e2]
  exact hC C rd hH

/-! ## `level_rate`'s values -/

/-- The values `osRates` writes from `k - 1` (`k` its first arm's), at the rate `ri`'s row `lv`; `q`
the level's queries' cells. -/
def rateF (k ri : ℕ) (lv : OsLv) (q : E) : ℕ → E := fun i ↦
  if i < k then word (2 ^ 63) 0
  else if i < k + 8 then
    (if (i - k) % 2 = 1 ∨ ri = 0 then gw ((osRateVals lv).getD ((i - k) / 2) 0) else 0)
  else if i < k + 8 + 4 * (ligNRates - 1) then
    (if ri ≠ 0 ∧ (i - k - 8) / 4 = ri - 1 then gw ((osRateVals lv).getD ((i - k - 8) % 4) 0) else 0)
  else q

/-- **`level_rate`, honestly**: the padding run where the level sets it, the closing lane, the
rate's row's values as words, the level's queries' cells `queries·g^posOff`. -/
theorem osRates_complete {c : OsCfg} {lvl : ℕ} {lv : OsLv} {st : OsSt} (σ : Val) (hsf : st.Sf c)
    (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (hrate : ∀ C rd, HM M H C rd → LvRate σ c lvl lv) :
    BlkA M H σ st.k (osRates c lvl st).2.k (osRates c lvl st).1 (fun σ' ↦
      OsStep c σ σ' st (osRates c lvl st).2 ∧
      (∀ j < 4, σ' (.n (osRatesK st + 2 * j + 1)) = gw ((osRateVals lv).getD j 0)) ∧
      σ' (.n (osRates c lvl st).2.lp) = σ (.n (osQpos c)) * gw lv.posOff) := by
  refine BlkA.of_ne fun ⟨C0, rd0, hH0⟩ ↦ ?_
  obtain ⟨ri, hri, hx, hlen, hlv⟩ := hrate C0 rd0 hH0
  have hn4 : ligNRates = 4 := rfl
  have k33 := hsf.k
  have kB := hsf.kB
  obtain ⟨ss, p, j, e⟩ : ∃ ss p j, osPad st.pad st.k = (ss, p, j) := ⟨_, _, _, rfl⟩
  have hpj : st.k ≤ j ∧ p + 5 ≤ j := by
    cases hpad : st.pad with
    | none =>
      rw [hpad] at e
      simp only [osPad, Prod.mk.injEq] at e
      obtain ⟨-, h1, h2⟩ := e
      omega
    | some p0 =>
      have := hsf.below.pad p0 hpad
      rw [hpad] at e
      simp only [osPad, Prod.mk.injEq] at e
      obtain ⟨-, h1, h2⟩ := e
      omega
  have hK : osRatesK st = j + 1 := by simp only [osRatesK, e]
  set k := j + 1 with hk
  set m := k + 8 + 4 * (ligNRates - 1) with hm
  set q := σ (.n (osQpos c)) * gw lv.posOff
  have hvl : (osRateVals lv).length = 4 := rfl
  have A := osPad_blk (M := M) (H := H) (σ := σ) (k := st.k) (pad := st.pad)
    (fun p0 h ↦ by have := hsf.below.pad p0 h; omega) fun C rd hC ↦ (hok C rd hC).pad
  rw [e] at A
  have hstm : (osRates c lvl st).1 = ss ++ (osCst j (word (2 ^ 63) 0) ::
      .match_ (.n osRate) ((c.lvAt lvl).zipIdx.map fun (lv, r) ↦ osRateArm k r lv) ::
      [osMul m (osQpos c) (k + 1)]) := by
    rw [osRates_eq, hK, e]
  have hst2 : (osRates c lvl st).2 =
      { st with
        k := m + 1
        lp := m
        pad := some p
        rts := st.rts ++ [[k + 1, k + 3, k + 5, k + 7]] } := by
    rw [osRates_eq, hK, e]
  rw [hstm, hst2, hK]
  have B := BlkA.seq (M := M) (H := H) hpj.1 (show j ≤ m + 1 by omega) A
    (B := osCst j (word (2 ^ 63) 0) ::
      .match_ (.n osRate) ((c.lvAt lvl).zipIdx.map fun (lv, r) ↦ osRateArm k r lv) ::
      [osMul m (osQpos c) (k + 1)])
    (OutB := fun σ' ↦ (∀ j' < 4, σ' (.n (k + 2 * j' + 1)) = gw ((osRateVals lv).getD j' 0)) ∧
      σ' (.n m) = q) fun σ1 ha1 _ ↦ by
    refine BlkA.ofHM (rateF k ri lv q) (fun C rd hH σ' ha hr ↦ ?_) ?_
    · have hodd : ∀ j' < 4, σ' (.n (k + 2 * j' + 1)) = gw ((osRateVals lv).getD j' 0) := fun j' hj ↦ by
        rw [hr _ (by omega) (by omega)]
        simp only [rateF]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (Or.inl (by omega)),
          show (k + 2 * j' + 1 - k) / 2 = j' by omega]
      set addr : ℕ → ℕ := fun i ↦ if ri = 0 then k + 2 * i else k + 8 + 4 * (ri - 1) + i with haddrD
      have haddr : ∀ i < 4, σ' (.n (addr i)) = gw ((osRateVals lv).getD i 0) := fun i hi ↦ by
        simp only [haddrD]
        split_ifs with h0
        · rw [hr _ (by omega) (by omega)]
          simp only [rateF]
          rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (Or.inr h0),
            show (k + 2 * i - k) / 2 = i by omega]
        · rw [hr _ (by omega) (by omega)]
          simp only [rateF]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_left ⟨h0, by omega⟩, show (k + 8 + 4 * (ri - 1) + i - k - 8) % 4 = i by omega]
      have hmem : ∀ a, Stmt.atom a ∈ osRateArm k ri lv → ∃ i < 4,
          a = .const (.n (addr i)) (gw ((osRateVals lv).getD i 0)) ∨
            a = .copy (.n (k + 2 * i + 1)) (.n (addr i)) := by
        intro a h
        simp only [osRateArm, List.mem_flatten, List.mem_map] at h
        obtain ⟨l, ⟨⟨e, i⟩, hei, rfl⟩, hal⟩ := h
        rw [List.mem_iff_getElem] at hei
        obtain ⟨n, hn, he⟩ := hei
        simp only [List.length_zipIdx] at hn
        simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨n, by omega, ?_⟩
        rw [List.getD_eq_getElem _ _ hn]
        simpa [haddrD] using hal
      have hst : σ' (.n (osQpos c)) = σ (.n (osQpos c)) := by
        rw [ha _ (by show osB c + 38 < j; omega), ha1 _ (by show osB c + 38 < st.k; omega)]
      have h0 := hodd 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at h0
      have hq : σ' (.n m) = q := by
        rw [hr _ (by omega) (by omega)]; simp only [rateF]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨?_, hodd, hq⟩
      simp only [allOk_cons, allOk_nil, and_true, StmtOk, holds_mul, osMul, holds_const, osCst]
      refine ⟨?_, ⟨ri, by simpa [hlen] using hri, by rw [ha 0 (by omega), ha1 0 (by omega)]; exact hx, ?_⟩, ?_⟩
      · rw [hr _ (by omega) (by omega)]; simp only [rateF]; rw [ite_eq_left (by omega)]
      · have harm : ((c.lvAt lvl).zipIdx.map fun (lv, r) ↦ osRateArm k r lv)[ri]'(by simpa [hlen] using hri) =
            osRateArm k ri lv := by
          rw [List.getElem_map, List.getElem_zipIdx]
          simp only [Nat.zero_add]
          rw [← hlv, List.getD_eq_getElem _ _ (by omega)]
        rw [harm]
        intro a ha'
        obtain ⟨i, hi, rfl | rfl⟩ := hmem a ha'
        · rw [holds_const]; exact haddr i hi
        · rw [holds_copy, hodd i hi, haddr i hi]
      · show σ' (.n m) = σ' (.n (osQpos c)) * σ' (.n (k + 1))
        rw [hq, hst, h0]; rfl
    · refine noWin_cons rfl (noWin_cons (noWin_match fun arm harm => ?_) rfl)
      obtain ⟨⟨lv, r⟩, -, rfl⟩ := List.mem_map.mp harm
      exact noWin_flatten_map fun ⟨_, _⟩ => rfl
  refine BlkA.monoH B.agree fun C rd hH σ' ha ⟨⟨hpad, hodd, hq⟩, hag⟩ ↦ ?_
  have hok' := hok C rd hH
  refine ⟨⟨⟨⟨⟨by have := hsf.below.sp; show st.sp < m + 1; omega,
    fun h ↦ by have := hsf.below.run h; show st.sp + 13 ≤ m + 1; omega,
    by have := hsf.below.cb; show st.cb < m + 1; omega,
    by have := hsf.below.claim; show st.claim < m + 1; omega,
    fun p0 hp0 ↦ by cases Option.some.inj hp0; show p + 5 ≤ m + 1; omega, ?_⟩, hsf.co,
    by show osHeadK c ≤ m + 1; omega⟩,
    matsOk_agree hok'.mats hsf.below.mats fun i hi ↦ hag i hi, fun p0 hp0 ↦ ?_⟩,
    by show st.k ≤ m + 1; omega, hag⟩, hodd, hq⟩
  · intro mm hmm; obtain ⟨a1, a2, a3⟩ := hsf.below.mats mm hmm
    exact ⟨by have : mm.out < st.k := a1; show mm.out < m + 1; omega,
      by have : mm.src < st.k := a2; show mm.src < m + 1; omega,
      by have : mm.base < st.k := a3; show mm.base < m + 1; omega⟩
  · cases Option.some.inj hp0; exact hpad

/-- The state after `n` squeezes from `S`. -/
def sqStateD (S : KeccakState) (n : ℕ) : KeccakState := ((⟨S, []⟩ : Fs).squeezeN n).2.state

/-- The cell of `g^squeezes`, the last level's second `level_rate` value. -/
def osSqCell (s : OsSt) : ℕ := (s.rts.getLast?.getD []).getD 1 0

/-- The arguments and returns of `osPositions c lvl s`'s dispatch into `level_positions`: the
sponge's pointer, materialized (`osPtr`). -/
def osPosCall (s : OsSt) : List V × List V :=
  ([s.word0, (osPtr s).2.sp, s.lp, osTabs, osSqCell s].map V.n, [.n (osPtr s).2.k])

/-- **The positions, honestly**: the sponge's pointer `a0` materialized, the dispatch into
`level_positions` at its return `tq`, its last squeeze's output run; the sponge then a pointer to
it. -/
theorem osPositions_complete {c : OsCfg} {lvl : ℕ} {lv : OsLv} {st : OsSt} (σ : Val) (hsf : st.Sf c)
    (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (hw0 : st.word0 < st.k) (hlp : st.lp < st.k)
    (hsq : osSqCell st < st.k) (hrate : ∀ C rd, HM M H C rd → LvRate σ c lvl lv) (S : KeccakState)
    (a0 tq : E) (hS : ∀ C rd, HM M H C rd → st.run = true → RunOf σ (osRun st.sp 13) S)
    (ha0 : ∀ C rd, HM M H C rd → if st.run then RunHeld rd a0 S else a0 = σ (.n st.sp))
    (hC : ∀ C rd, HM M H C rd → C (osPositionsName lv)
      [σ (.n st.word0), a0, σ (.n st.lp), σ (.n osTabs), σ (.n (osSqCell st))] [tq]) :
    BlkA M H σ st.k (osPositions c lvl st).2.k (osPositions c lvl st).1 (fun σ' ↦
      OsStep c σ σ' st (osPositions c lvl st).2 ∧
      (osPositions c lvl st).2.cur σ' = st.cur σ ∧
      (osPosCall st).1.map σ' =
        [σ (.n st.word0), a0, σ (.n st.lp), σ (.n osTabs), σ (.n (osSqCell st))] ∧
      (osPosCall st).2.map σ' = [tq] ∧
      σ' (.n (osPositions c lvl st).2.sp) = tq ∧ (osPositions c lvl st).2.run = false) := by
  set k := st.k with hk
  set m := osPtr st with hm
  obtain ⟨mb, mk0, -, -, -, -, -, mrun⟩ := osPtr_facts hsf.below
  rw [← hm] at mb mk0 mrun
  have mk : k ≤ m.2.k := mk0
  have kB := hsf.kB
  set args := [st.word0, m.2.sp, st.lp, osTabs, osSqCell st] with hargsD
  have hargs : ∀ i ∈ args, i < m.2.k := fun i hi ↦ by
    simp only [hargsD, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · omega
    · exact mb.sp
    · omega
    · show 7 < m.2.k; omega
    · omega
  have hA0 := osPtr_blk (M := M) (H := H) (σ := σ) (S := S) (a := a0) hsf.below hS ha0
  have h := BlkA.seq (M := M) (H := H) mk (show m.2.k ≤ m.2.k + 1 by omega) hA0
    (B := [.dispatch (.n osRate) ((c.lvAt lvl).map osPositionsName) (args.map V.n) (osRun m.2.k 1)])
    (OutB := fun σ' ↦ ∀ j < 1, σ' (.n (m.2.k + j)) = [tq].getD j 0) fun σ1 ha1 ho1 ↦
    rateDisp_blk (M := M) (H := H) (σ := σ1) (c := c) (lvl := lvl) (lv := lv) (r := m.2.k) (n := 1)
      osPositionsName (args := args) [tq] rfl hargs (by omega)
      (fun C rd hH ↦ by
        obtain ⟨ri, hri, hx, hlen, hlv⟩ := hrate C rd hH
        exact ⟨ri, hri, by rw [ha1 0 (by omega)]; exact hx, hlen, hlv⟩)
      fun C rd hH ↦ by
        obtain ⟨ep, -⟩ := ho1 C rd hH
        have e : args.map (fun i ↦ σ1 (.n i)) =
            [σ (.n st.word0), a0, σ (.n st.lp), σ (.n osTabs), σ (.n (osSqCell st))] := by
          simp only [hargsD, List.map_cons, List.map_nil]
          rw [ep, ha1 _ hw0, ha1 _ hlp, ha1 osTabs (by show 7 < k; omega), ha1 _ hsq]
        rw [e]; exact hC C rd hH
  have hstm : (osPositions c lvl st).1 = m.1 ++
      [.dispatch (.n osRate) ((c.lvAt lvl).map osPositionsName) (args.map V.n) (osRun m.2.k 1)] := rfl
  have ek : (osPositions c lvl st).2.k = m.2.k + 1 := rfl
  rw [ek, hstm]
  refine BlkA.monoH h.agree fun C rd hH σ' ha ⟨⟨⟨ep, _⟩, e4⟩, hag⟩ ↦ ?_
  have hok' := hok C rd hH
  have e4' : σ' (.n m.2.k) = tq := by simpa using e4 0 (by omega)
  have eA' : args.map (fun i ↦ σ' (.n i)) =
      [σ (.n st.word0), a0, σ (.n st.lp), σ (.n osTabs), σ (.n (osSqCell st))] := by
    simp only [hargsD, List.map_cons, List.map_nil]
    rw [ep, hag _ hw0, hag _ hlp, hag osTabs (by show 7 < k; omega), hag _ hsq]
  refine ⟨⟨⟨⟨⟨by show m.2.k < m.2.k + 1; omega, fun h ↦ (by
      have h' : m.2.run = true := h
      rw [mrun] at h'; cases h'),
    by have := hsf.below.cb; show st.cb < m.2.k + 1; omega,
    by have := hsf.below.claim; show st.claim < m.2.k + 1; omega,
    fun p hp ↦ by have := hsf.below.pad p hp; show p + 5 ≤ m.2.k + 1; omega, ?_⟩, hsf.co,
    by have := hsf.k; show osHeadK c ≤ m.2.k + 1; omega⟩,
    matsOk_agree hok'.mats hsf.below.mats fun i hi ↦ hag i hi, (hok'.agree hag).pad⟩,
    by show k ≤ m.2.k + 1; omega, hag⟩, ?_, ?_, ?_, e4', mrun⟩
  · intro mm hmm; obtain ⟨a, b, d⟩ := hsf.below.mats mm hmm
    exact ⟨by have : mm.out < k := a; show mm.out < m.2.k + 1; omega,
      by have : mm.src < k := b; show mm.src < m.2.k + 1; omega,
      by have : mm.base < k := d; show mm.base < m.2.k + 1; omega⟩
  · show σ' (.n st.cb) * gen ^ st.co = σ (.n st.cb) * gen ^ st.co
    rw [hag _ hsf.below.cb]
  · show (args.map V.n).map σ' = _
    rw [List.map_map]; exact eA'
  · show [σ' (.n m.2.k)] = [tq]
    rw [e4']

end
end LeanVM.Guest.Functions.Whir
