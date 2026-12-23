module

public import ProverAsm.Commit.X64.RunLayers.Driver.StepBlk

/-!
# `run_layers`' driver: the live loops, whatever the radix

With live rows, a sweep visits their blocks run by run: at a run's first row (`LvP`, `c117`, `c173`, `c229`) the
code reads the row; within the run (`RunP`, `c124`, `c180`, `c236`) the next rows while they fall in the run's block;
the call on the run's block returns past the run (`EndP`, `c115`, `c171`, `c227`), on to the next run or, the rows
done, the next head or the return.

Region `3` is the row the cut reads, `p + 8 i` (`lvR`, `row_load`, `row_fresh`, `row_al`). The blocks swept are those
of the rows before the run (`doneL`), after its call those of the rows before the next run (`doneR`). The steps:
`lv_call` (a run's call, from either cut), `lv_one` (a run of one row, the last), `lv_edge` (into a run),
`run_end` (a run's end, the next row in another block), `run_next` (the next row in the run), `run_last` (the last
row), `end_lv` (on to the next run).
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- After a run's call: the blocks of the live rows before row `len - g 28 + g 29` swept. -/
def doneR (a : RunLayersArgs) (g : Nat → BitVec 64) (x : Nat) : Bool :=
  liveDone (liveRows a) (a.N - (g 20).toNat) ((liveRows a).length - (g 28).toNat + (g 29).toNat) x

/-- **Within a live run** from row `i` (ghost `27` its address, `31` its value), at its row `i + g 29` (region `3`,
ghost `32`), the row before it in ghost `30`: the run's rows so far in row `i`'s block. -/
def RunP [Kraken.Labels] (r S : Nat) (a : RunLayersArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  SwP r (doneL a) S a m0 g d ∧ ∃ p rs i, a.live = some (p, rs) ∧ i + (g 28).toNat = rs.length ∧
    0 < (g 29).toNat ∧ (g 29).toNat < (g 28).toNat ∧ g 27 = p + BitVec.ofNat 64 (8 * i) ∧
    g 32 = p + BitVec.ofNat 64 (8 * (i + (g 29).toNat)) ∧ RunStart rs (a.N - (g 20).toNat) i ∧
    (g 31).toNat = rs.getD i 0 ∧ (g 30).toNat = rs.getD (i + (g 29).toNat - 1) 0 ∧
    ∀ t < (g 29).toNat,
      rs.getD (i + t) 0 / 2 ^ (a.N - (g 20).toNat) = rs.getD i 0 / 2 ^ (a.N - (g 20).toNat)

/-- **After a run's call**: the run from row `i`, `g 29` rows, its block swept; the next run's first row at
ghost `27`. -/
def EndP [Kraken.Labels] (r S : Nat) (a : RunLayersArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  SwP r (doneR a) S a m0 g d ∧ ∃ p rs i, a.live = some (p, rs) ∧ i + (g 28).toNat = rs.length ∧
    0 < (g 29).toNat ∧ (g 29).toNat ≤ (g 28).toNat ∧ g 27 = p + BitVec.ofNat 64 (8 * (i + (g 29).toNat)) ∧
    RunStart rs (a.N - (g 20).toNat) (i + (g 29).toNat)

/-- From a run's first row to its call: the next run's address, a run of one row. -/
abbrev σOne : List (Nat × Sym) := [(27, .bin .add .W64 (.var 27) (.lit 8)), (29, .lit 1)]

/-- From a run's first row into the run. -/
abbrev σIn : List (Nat × Sym) :=
  [(29, .lit 1), (30, .load 3 0 8), (31, .load 3 0 8), (32, rowAt (.var 27) (.lit 1))]

/-- A run's end, the row read in another block. -/
abbrev σEnd : List (Nat × Sym) := [(27, rowAt (.var 27) (.var 29))]

/-- The next row of the run. -/
abbrev σNextRow : List (Nat × Sym) :=
  [(29, .bin .add .W64 (.var 29) (.lit 1)), (30, .load 3 0 8),
    (32, rowAt (.var 27) (.bin .add .W64 (.var 29) (.lit 1)))]

/-- The last row, in the run. -/
abbrev σLast : List (Nat × Sym) := [(27, rowAt (.var 27) (.var 28)), (29, .var 28)]

/-- On to the next run. -/
abbrev σRun : List (Nat × Sym) := [(28, .bin .sub .W64 (.var 28) (.var 29)), (32, .var 27)]

/-- The live rows, the record's. -/
theorem liveRows_eq {a : RunLayersArgs} {p : BitVec 64} {rs : List Nat} (hp : a.live = some (p, rs)) :
    liveRows a = rs := by
  simp [liveRows, hp]

/-- A cut with a live row's region. -/
theorem lvR [Kraken.Labels] {m0 : MachineData} {B : Cut} (hB : B.rs = rs2 ++ [(32, 8)]) {g : Nat → BitVec 64}
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 224) (hG : G8 m0 g) : B.regions g = R8 m0 ++ [(g 32, 8)] := by
  show B.rs.map (fun p => (g p.1, p.2)) = _
  rw [hB]
  show [(g 17, 232), (g 18, 8), (g 19, 48), (g 32, 8)] = _
  rw [h17, hG.1, hG.2]
  rfl

/-- The `j`-th row from row `i`. -/
theorem rowAt_eval [Kraken.Labels] {E : Env} {x y : Sym} {p : BitVec 64} {i j : Nat}
    (hx : x.eval E = p + BitVec.ofNat 64 (8 * i)) (hy : y.eval E = BitVec.ofNat 64 j) :
    (rowAt x y).eval E = p + BitVec.ofNat 64 (8 * (i + j)) := by
  show BinOp.apply .add .W64 (x.eval E) (BinOp.apply .mul .W64 (y.eval E) (BitVec.ofNat 64 8)) = _
  rw [add64, mul64, hx, hy, ← BitVec.ofNat_mul, addr_add, Nat.mul_add, Nat.mul_comm j 8]

/-- A word below `2^64` shifted right by `k < 64`. -/
theorem shr_ofNat {u k : Nat} (hu : u < 2 ^ 64) (hk : k < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 k) = BitVec.ofNat 64 (u / 2 ^ k) := by
  rw [shr64 _ _ hk]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hu)]

/-- The test whether two rows fall in one block of `2^k` rows. -/
theorem cond_blk [Kraken.Labels] {E : Env} {x y : Sym} {u v k : Nat} (hx : x.eval E = BitVec.ofNat 64 u)
    (hy : y.eval E = BitVec.ofNat 64 v) (h25 : E.vars 25 = BitVec.ofNat 64 k) (hk : k < 64) (hu : u < 2 ^ 64)
    (hv : v < 2 ^ 64) {b : Bool}
    (hb : (SBool.not (SBool.cmp .eq .W64 (.bin .shr .W64 x (.var 25)) (.bin .shr .W64 y (.var 25)))).eval E = b) :
    decide (u / 2 ^ k = v / 2 ^ k) = !b := by
  have hb' : (!CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (x.eval E) (E.vars 25))
      (BinOp.apply .shr .W64 (y.eval E) (E.vars 25))) = b := hb
  rw [hx, hy, h25, shr_ofNat hu hk, shr_ofNat hv hk, eq64,
    beq_ofNat (lt_of_le_of_lt (Nat.div_le_self _ _) hu) (lt_of_le_of_lt (Nat.div_le_self _ _) hv)] at hb'
  subst hb'
  simp

/-- An equality test of two words below `2^64`. -/
theorem cond_eqS [Kraken.Labels] {E : Env} {x y : Sym} {u v : Nat} (hx : x.eval E = BitVec.ofNat 64 u)
    (hy : y.eval E = BitVec.ofNat 64 v) (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) {b : Bool}
    (hb : (SBool.cmp .eq .W64 x y).eval E = b) : decide (u = v) = b := by
  have hb' : CmpOp.apply .eq .W64 (x.eval E) (y.eval E) = b := hb
  rw [hx, hy, eq64, beq_ofNat hu hv] at hb'
  exact hb'

/-- An unsigned `above` test (`JA` after `CMP x, y`) of two words below `2^64`, taken. -/
theorem cond_above [Kraken.Labels] {E : Env} {x y : Sym} {u v : Nat} (hx : x.eval E = BitVec.ofNat 64 u)
    (hy : y.eval E = BitVec.ofNat 64 v) (hu : u < 2 ^ 64) (hv : v < 2 ^ 64)
    (hb : (SBool.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))).eval E = true) : v < u := by
  have hb' : (!CmpOp.apply .ult .W64 (x.eval E) (y.eval E) && !CmpOp.apply .eq .W64 (x.eval E) (y.eval E)) =
      true := hb
  rw [hx, hy, ult64, eq64, beq_ofNat hu hv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu,
    Nat.mod_eq_of_lt hv] at hb'
  rcases Nat.lt_trichotomy v u with h | rfl | h
  · exact h
  · simp at hb'
  · simp [h] at hb'

/-- A negated test. -/
theorem cond_not [Kraken.Labels] {E : Env} {c : SBool} {b : Bool} (h : (SBool.not c).eval E = b) :
    c.eval E = !b := by
  rw [← h]
  exact (Bool.not_not _).symm

/-- A row of the list, as `getD` reads it. -/
theorem getD_lt {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD, h]

/-- A run's rows, as `liveDone_run` reads them. -/
theorem run_getElem {rs : List Nat} {i j k : Nat} (hi : i < rs.length)
    (h : ∀ t < j, rs.getD (i + t) 0 / 2 ^ k = rs.getD i 0 / 2 ^ k) :
    ∀ t < j, ∀ h' : i + t < rs.length, rs[i + t] / 2 ^ k = rs[i] / 2 ^ k := fun t ht h' => by
  rw [← getD_lt h', ← getD_lt hi]
  exact h t ht

/-- **A sweep's facts under new ghosts**, those below `26` kept, the blocks swept the same. -/
theorem swP_ghost [Kraken.Labels] {r S : Nat} {a : RunLayersArgs} {m0 : MachineData}
    {done done' : (Nat → BitVec 64) → Nat → Bool} {g g' : Nat → BitVec 64} {d : MachineData}
    (hP : SwP r done S a m0 g d) (hg : ∀ i < 26, g' i = g i) (hd : ∀ x, done' g' x = done g x) :
    SwP r done' S a m0 g' d := by
  have h20 := hg 20 (by decide)
  have h21 := hg 21 (by decide)
  have hiP : inP a g' = inP a g := by unfold inP; rw [h21]
  unfold SwP at hP ⊢
  rw [hiP, h20, h21, hg 22 (by decide), hg 23 (by decide), hg 24 (by decide), hg 25 (by decide)]
  rw [show done' g' = done g from funext hd]
  exact ⟨hP.1, ⟨(hg 18 (by decide)).trans hP.2.1.1, (hg 19 (by decide)).trans hP.2.1.2⟩, hP.2.2⟩

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- **A live row's word**, region `3` row `i`. -/
theorem row_load (h : RunLayersPre S a m0) {p : BitVec 64} {rs : List Nat} (hp : a.live = some (p, rs))
    {i : Nat} (hi : i < rs.length) {B : Cut} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    (hR : B.regions g = R8 m0 ++ [(p + BitVec.ofNat 64 (8 * i), 8)]) (hb : Base S a m0 d) :
    (Sym.load 3 0 8).eval (B.env g d ret) = BitVec.ofNat 64 (rs.getD i 0) := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨hbnw, -⟩ := buf_off h
  obtain ⟨-, -, hpnw, hpoff, hpap⟩ := row_facts h hp hi
  have hl := pre_live h
  rw [hp] at hl
  have hu := hl.2.2.2.1 i hi
  show (B.env g d ret).load 3 0 8 = _
  rw [load_eq, base_of hR, getD_lt hi, ← Oct.wordOf_usize hu]
  show BitVec.ofNat 64 (wordOf d.dmem (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 0) 8) = _
  rw [addr_add, Nat.add_zero]
  congr 1
  refine wordOf_congr fun j hj => hb.2 _ fun hx => hx.elim (fun hx => ?_) fun hx => ?_
  · rw [inRange_iff hbnw, addr_add, toNat_add_ofNat _ _ (by omega)] at hx
    unfold Apart at hpap
    omega
  · rw [scratch_iff hS0, addr_add, toNat_add_ofNat _ _ (by omega)] at hx
    omega

/-- **A live row's region is fresh**: data memory, apart from the frame, not outer memory. -/
theorem row_fresh (h : RunLayersPre S a m0) (hS : 224 ≤ S) {B : Cut2} (hBrs : B.rs = rs2 ++ [(32, 8)])
    (hBro : B.ro = [1, 2, 3]) (hBborn : B.born = []) {g : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {p : BitVec 64} {rs : List Nat} (hp : a.live = some (p, rs)) {i : Nat}
    (hi : i < rs.length) (hR : B.regions g = R8 m0 ++ [(p + BitVec.ofNat 64 (8 * i), 8)]) :
    Fresh2 m0 d (Out S a m0) B g 3 := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨hbnw, -⟩ := buf_off h
  obtain ⟨hmap, hti, hpnw, hpoff, hpap⟩ := row_facts h hp hi
  intro r3 hr3 b n hb
  have hlt := regions_lt (B := B.toCut) hb
  have hl4 : B.rs.length = 4 := by rw [hBrs]; rfl
  obtain rfl : r3 = 3 := by omega
  rw [hR] at hb
  cases hb
  refine ⟨fun j hj => hk _ (hmap j hj), by unfold NoWrap; omega, fun r2 b2 n2 hne2 hb2 hor => ?_,
    fun _ j hj hout => ?_, fun hb => by simp [hBborn] at hb⟩
  · have hr2 : r2 ∉ B.ro := hor.resolve_left (by rw [hBro]; simp)
    rw [hBro] at hr2
    have hlt2 := regions_lt (B := B.toCut) hb2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr2
    obtain rfl : r2 = 0 := by omega
    rw [hR] at hb2
    cases hb2
    unfold Apart
    rw [rsp_sub (by omega), hti]
    omega
  · rw [out_iff h hS, toNat_add_ofNat _ _ (by omega)] at hout
    rcases hout with hout | hout
    · omega
    · rw [inRange_iff hbnw, toNat_add_ofNat _ _ (by omega)] at hout
      unfold Apart at hpap
      omega

omit [Host] in
/-- The aliases of a cut with a live row's region, `s` its address. -/
theorem row_al [Kraken.Labels] {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64} {q : BitVec 64}
    (hR : B.regions g = R8 m0 ++ [(q, 8)]) {s : Sym} (hBal : B.aliases = argAl ++ [(s, 3, 0)])
    (hs : s.eval (B.env g d ret) = q) :
    ∀ x ∈ B.aliases, x.1.eval (B.env g d ret) = (B.env g d ret).base x.2.1 + BitVec.ofInt 64 x.2.2 := by
  rw [hBal]
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact argAl_ok' hR x hx
  · simp only [List.mem_singleton] at hx
    subst hx
    have hb3 : (B.env g d ret).base 3 = q := by rw [base_of hR]; rfl
    show s.eval _ = (B.env g d ret).base 3 + BitVec.ofInt 64 0
    rw [hb3, hs]
    simp

/-- The numbers at a sweep's cut: `N`, `layer`, the shift. -/
theorem sw_vals' (h : RunLayersPre S a m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH A P g st) {r : Nat}
    {done : (Nat → BitVec 64) → Nat → Bool} (hSw : SwP r done S a m0 g st.data) :
    (A.envAt k g st.data).vars 9 = BitVec.ofNat 64 a.N ∧
      (A.envAt k g st.data).vars 20 = BitVec.ofNat 64 (g 20).toNat ∧
      (A.envAt k g st.data).vars 25 = BitVec.ofNat 64 (a.N - (g 20).toNat) ∧
      (g 20).toNat < a.N ∧ a.N ≤ 63 ∧ a.outer ≤ (g 20).toNat := by
  obtain ⟨-, -, -, -, -, hr9, -, -, -, -, ho, -, hN, -⟩ := pre_main h
  exact ⟨(hA.fixed.regs .r9).trans (ofNat_of_toNat hr9), ofNat_of_toNat rfl, hSw.2.2.2.2.2.2.2.2.2.1,
    hSw.2.2.2.1, hN, le_trans ho hSw.2.2.1⟩

/-- A live row is a row of the sub-block, below `2^64`. -/
theorem row_lt (h : RunLayersPre S a m0) {p : BitVec 64} {rs : List Nat} (hp : a.live = some (p, rs)) (i : Nat) :
    rs.getD i 0 < 2 ^ (a.N - a.outer) ∧ rs.getD i 0 < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hN, -⟩ := pre_main h
  have hl := pre_live h
  rw [hp] at hl
  have h1 : rs.getD i 0 < 2 ^ (a.N - a.outer) := by
    rcases Nat.lt_or_ge i rs.length with hi | hi
    · rw [getD_lt hi]; exact hl.2.2.2.2.2.1 _ (List.getElem_mem hi)
    · rw [show rs.getD i 0 = 0 by simp [List.getD, hi]]; exact Nat.two_pow_pos _
  exact ⟨h1, lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- **A run's call**, from a live cut whose region `3` is row `i`, on the block of row `i0`, not yet swept:
the blocks swept one more. -/
theorem lv_call (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {R : Nat} {A B : Cut2}
    (hArs : A.rs = rs2 ++ [(32, 8)]) (hBrs : B.rs = rs2) (hBal : B.aliases = argAl) (hBbd : B.bounds = [])
    {caps : List Write} (hcaps : capsOk caps = true) {lbl : Label} {g : Nat → BitVec 64}
    (hclo : CloOk S Sc a m0 R caps lbl g) {P : (Nat → BitVec 64) → MachineData → Prop} {st st1 : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH A P g st) {done : (Nat → BitVec 64) → Nat → Bool}
    (hSw : SwP R done S a m0 g st.data) {p : BitVec 64} {rs : List Nat} (hp : a.live = some (p, rs)) {i i0 : Nat}
    (hi : i < rs.length) (hq : g 32 = p + BitVec.ofNat 64 (8 * i))
    (hnd : done g (rs.getD i0 0 / 2 ^ (a.N - (g 20).toNat)) = false) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lbl B.i))
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 26 ≤ q.1) (hok : callOk2 σ [] [] A B 3 Sy [(0, 0, 224)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 224)] ++ []).all (covered σ (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 56)) {s : Sym}
    (hrsi : Sy.reg .rsi = some (.bin .shr .W64 s (.var 25)))
    (hs : s.eval (A.envAt k g st.data) = BitVec.ofNat 64 (rs.getD i0 0)) (hkw : wordsIn Sy (swW ++ caps) = true)
    {done' : (Nat → BitVec 64) → Nat → Bool}
    (hd' : ∀ x, done' (gOf σ (A.envAt k g st.data)) x =
      (done g x || x == rs.getD i0 0 / 2 ^ (a.N - (g 20).toNat)))
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ d2, SwP R done' S a m0 (gOf σ (A.envAt k g st.data)) d2 → P' (gOf σ (A.envAt k g st.data)) d2)
    {Rel : (Nat → BitVec 64) → Prop} (hRel : Rel (gOf σ (A.envAt k g st.data))) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', At2 k m0 224 (Out S a m0) NoH B P' g' s ∧ Rel g') ∨ AtStop s)
      st1 := by
  have hS : 224 ≤ S := by omega
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨hbnw, -⟩ := buf_off h
  obtain ⟨-, hti, hpnw, hpoff, hpap⟩ := row_facts h hp hi
  obtain ⟨-, -, v25, hLN, hN, ho⟩ := sw_vals' h hA hSw
  obtain ⟨hr0, hr64⟩ := row_lt h hp i0
  have hAR : A.regions g = R8 m0 ++ [(p + BitVec.ofNat 64 (8 * i), 8)] := by
    rw [lvR hArs hA.fixed.base_eq hSw.2.1, hq]
  have hbl : rs.getD i0 0 / 2 ^ (a.N - (g 20).toNat) < 2 ^ ((g 20).toNat - a.outer) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show (g 20).toNat - a.outer + (a.N - (g 20).toNat) = a.N - a.outer by omega]
    exact hr0
  refine sw_call h hSc hAR (fun x hx j hj => ?_) hBrs hBal hBbd hcaps hclo hA hSw hbl hnd hm hpc hσ hok hcv hrsp
    hrdi ?_ hkw hd' hP' hRel
  · simp only [List.mem_singleton] at hx
    subst hx
    dsimp only at hj ⊢
    refine ⟨fun hin => ?_, ?_⟩
    · rw [inRange_iff hbnw, toNat_add_ofNat _ _ (by omega), hti] at hin
      unfold Apart at hpap
      omega
    · rw [toNat_add_ofNat _ _ (by omega), hti]
      omega
  · rw [NativeRustcX64.reg, hm.regs .rsi _ hrsi]
    show (BinOp.apply .shr .W64 (s.eval (A.envAt k g st.data)) ((A.envAt k g st.data).vars 25)).toNat = _
    rw [hs, v25, shr_ofNat hr64 (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hr64)]

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
