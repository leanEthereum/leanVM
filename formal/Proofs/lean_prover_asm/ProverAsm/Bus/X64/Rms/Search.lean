module

public import ProverAsm.Bus.X64.Rms.Entry
public import ProverAsm.Bus.X64.FoldWindow.Search
public import ProverAsm.Bus.X64.Rms.End.Defs

/-!
# `round_message_scalar`'s window: the window's bounds and the runs' search

From `s11` (the window width's and the full pairs' words) to `c18`: the window's start `index · R`
(ghost 25) and end `min (index · R + R) fullPairs` (26). From `c18` the runs' header gives the runs'
buffer (28) and count (29); `runs` skips the runs that end at or before the start, which the code
inlines as a binary search on the runs' ends (`KitCovered`'s `BsInv` over `FoldWindow.endsL`): the
step `l39` (base 51, size 54, half 52, probe 50, the run read at 27), the last step `e47` (base 50).
At `n63` the runs' cursor (55) is the first run not skipped, the runs' end at 30; an empty window
goes to the final store (`f923`) with the totals zero.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (lab endsL sorted_endsL endsL_getD keep_iff shr1_toNat szT_toNat add_toNat)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 shr1 shl4 eq64 ult64 shl4_toNat)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

@[expose] public section

/-- `c18`'s facts: the runs' header, the window's start and end. -/
def Q18 (R fullPairs index : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (_ : MachineData) : Prop :=
  g 24 = cA m0 ∧ (g 25).toNat = lo R index ∧ (g 26).toNat = hi R fullPairs index

/-- The search's facts: the runs' buffer and count, the window. -/
def SB (identity : List (Nat × Nat)) (R fullPairs index : Nat) (m0 : MachineData) (g : Nat → BitVec 64) :
    Prop :=
  g 28 = pA m0 ∧ (g 29).toNat = identity.length ∧ (g 25).toNat = lo R index ∧ (g 26).toNat = hi R fullPairs index

/-- At a step: the invariant at the base and size (ghosts 51, 54), more than one run left, the half
(52), the probe (50), the run read at 27. -/
def Q39 (identity : List (Nat × Nat)) (R fullPairs index : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (_ : MachineData) : Prop :=
  SB identity R fullPairs index m0 g ∧ BsInv (endsL identity) (lo R index) (g 51).toNat (g 54).toNat ∧
    1 < (g 54).toNat ∧ (g 52).toNat = (g 54).toNat / 2 ∧ (g 50).toNat = (g 51).toNat + (g 54).toNat / 2 ∧
    g 53 = BitVec.ofNat 64 (16 * (g 50).toNat) ∧ g 27 = pA m0 + g 53

/-- At the last step: one run left at the base (50), read at 27. -/
def Q47 (identity : List (Nat × Nat)) (R fullPairs index : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (_ : MachineData) : Prop :=
  SB identity R fullPairs index m0 g ∧ BsInv (endsL identity) (lo R index) (g 50).toNat 1 ∧
    g 53 = BitVec.ofNat 64 (16 * (g 50).toNat) ∧ g 27 = pA m0 + g 53

/-- The runs skipped: those that end at or before the window's start. -/
abbrev skipN (identity : List (Nat × Nat)) (R index : Nat) : Nat := pp (endsL identity) (lo R index)

/-- `n63`'s facts: the window nonempty, the runs' cursor at the first run not skipped and their end,
the summand's environment and the `SplitEq`. -/
def Q63 (identity : List (Nat × Nat)) (R fullPairs index : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (_ : MachineData) : Prop :=
  (g 25).toNat = lo R index ∧ (g 26).toNat = hi R fullPairs index ∧ lo R index < hi R fullPairs index ∧
    g 55 = pA m0 + BitVec.ofNat 64 (16 * skipN identity R index) ∧
    g 30 = pA m0 + BitVec.ofNat 64 (16 * identity.length) ∧ g 56 = wA m0 ∧ g 57 = eA m0 ∧ g 58 = off (eA m0) 72

/-- The final store's facts: the totals' words are the message `M`'s limbs. -/
def QF (M : Msg) (g : Nat → BitVec 64) (_ : MachineData) : Prop :=
  ∀ q ∈ totAt, g q.1 = lwk q.2.2 (M (Fin.ofNat 4 q.2.1))

end

public section

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by simp [BinOp.apply, low, ext]

/-- An empty window's message is zero. -/
theorem rmsWindow_empty {R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
    {values : Array E} (h : hi R fullPairs index ≤ lo R index) : rmsWindow R fullPairs identity eq values index = 0 := by
  unfold rmsWindow sumOpenRuns runs
  simp only [runsFrom, show min (index * R + R) fullPairs ≤ index * R from h, ite_true, List.filter_nil,
    List.foldl_nil]

theorem QF_zero (g : Nat → BitVec 64) (d : MachineData) (h : ∀ j, 120 ≤ j → j < 132 → g j = 0#64) : QF 0 g d := by
  intro q hq
  have hq' : 120 ≤ q.1 ∧ q.1 < 132 ∧ q.2.2 < 3 := by
    simp only [totAt, runSumAt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
  rw [h _ hq'.1 hq'.2.1, show (0 : Msg) (Fin.ofNat 4 q.2.1) = 0 from rfl, lwk_zero]

section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

/-- A cut's region `r`'s base: its ghost. -/
theorem base_of {c : Cut2} {r j n : Nat} (h : c.rs[r]? = some (j, n)) (g : Nat → BitVec 64) (d : MachineData) :
    (c.envAt k g d).base r = g j :=
  Env.base_eq (n := n) (by show (c.regions g)[r]? = _; rw [Cut.regions_get, h]; rfl)

/-- A word of an object, loaded at a cut. -/
theorem ld (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {c : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 c Q g st) {o : BitVec 64 × Nat} (ho : o ∈ objs m0 identity eq values) {r o' t : Nat}
    (ht : t + 8 ≤ o.2) (hb : (c.envAt k g st.data).base r + BitVec.ofNat 64 o' = off o.1 t) :
    (c.envAt k g st.data).load r o' 8 = word m0.dmem (off o.1 t) :=
  load_obj hI hS hA.p.1.2 rfl ho ht hb

theorem bounds_win (hI : Inp S R fullPairs identity eq values index m0) :
    hi R fullPairs index ≤ fullPairs ∧ index * R + R < 2 ^ 62 ∧ identity.length ≤ 2 ^ 60 := by
  have h1 := hI.size; have h2 := hI.pairs; have h3 := hI.start; have h4 := hI.R10
  have hn := (hI.obj (pA m0, 16 * identity.length) (by simp [objs])).1
  unfold NoWrap at hn
  refine ⟨Nat.min_le_right _ _, by omega, by omega⟩

/-- The window width's and the full pairs' words. -/
theorem w_R (hI : Inp S R fullPairs identity eq values index m0) : word m0.dmem (aA m0) = BitVec.ofNat 64 R := by
  have := ProverAsm.Bus.X64.word_of_usizeAt hI.wR; simpa [off] using this

theorem w_P (hI : Inp S R fullPairs identity eq values index m0) :
    word m0.dmem (bA m0) = BitVec.ofNat 64 fullPairs := by
  have := ProverAsm.Bus.X64.word_of_usizeAt hI.wP; simpa [off] using this

theorem w_len (hI : Inp S R fullPairs identity eq values index m0) :
    word m0.dmem (off (cA m0) 16) = BitVec.ofNat 64 identity.length := by
  obtain ⟨cap, -, -, h16, -⟩ := hI.runsV
  exact ProverAsm.Bus.X64.word_of_usizeAt h16

/-- Run `j`'s end. -/
theorem w_end (hI : Inp S R fullPairs identity eq values index m0) {j : Nat} (hj : j < identity.length) :
    word m0.dmem (off (pA m0) (16 * j + 8)) = BitVec.ofNat 64 identity[j].2 :=
  ProverAsm.Bus.X64.word_of_usizeAt (hI.runs.2 j hj).2

theorem end_lt (hI : Inp S R fullPairs identity eq values index m0) {j : Nat} (hj : j < identity.length) :
    identity[j].2 < 2 ^ 64 := (hI.runs.2 j hj).2.1

omit [Host] in
theorem shl4_eq (x : BitVec 64) : x <<< 4 = BitVec.ofNat 64 (16 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  congr 1
  omega

omit [Host] in
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-! ## From `s11` to `c18` -/

/-- **The window's bounds.** -/
theorem s11_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtR k S m0 s11 (Q11 m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtR k S m0 c18 (Q18 R fullPairs index m0) g' st') st := by
  obtain ⟨g22, g23⟩ := hA.p.2
  obtain ⟨hhi, hR, -⟩ := bounds_win hI
  refine At2.walk hp hA (cuts := [c18.i]) (jt := jt) w11 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok := e11_18
  set env := s11.envAt k g st.data
  have eR : env.load 4 0 8 = BitVec.ofNat 64 R := by
    rw [ld hI hS hA (o := (aA m0, 8)) (by simp [objs]) (t := 0) (by simp)
      (by rw [base_of (j := 22) (n := 8) rfl, g22])]
    simpa [off] using w_R hI
  have eP : env.load 5 0 8 = BitVec.ofNat 64 fullPairs := by
    rw [ld hI hS hA (o := (bA m0, 8)) (by simp [objs]) (t := 0) (by simp)
      (by rw [base_of (j := 23) (n := 8) rfl, g23])]
    simpa [off] using w_P hI
  have eC : env.load 2 16 8 = cA m0 := by
    rw [ld hI hS hA (o := (reg m0 .rsi, 40)) (by simp [objs]) (t := 16) (by simp)
      (by rw [base_of (j := 4) (n := 40) rfl, show (4 : Nat) = Reg64.rsi.idx from rfl, hA.fixed.regs])]
    rfl
  have e3 : (env.vars 3).toNat = index := by
    show (g Reg64.rdx.idx).toNat = _; rw [hA.fixed.regs]; exact hI.idx
  have hlo : (loS.eval env).toNat = index * R := by
    simp only [Sym.eval, mul64, eR, BitVec.toNat_mul, e3, toNat_ofNat_lt (show R < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have := hI.pairs; have := hI.size
  have hP : (BitVec.ofNat 64 fullPairs).toNat = fullPairs := toNat_ofNat_lt (by omega)
  have hRn : (BitVec.ofNat 64 R).toNat = R := toNat_ofNat_lt (by omega)
  have hx : ((Sym.bin .add .W64 loS (.load 4 0 8)).eval env).toNat = index * R + R := by
    show (BinOp.apply .add .W64 (loS.eval env) (env.load 4 0 8)).toNat = _
    rw [add64, add_toNat (by rw [hlo, eR, hRn]; omega), hlo, eR, hRn]
  have hhiS : (hiS.eval env).toNat = hi R fullPairs index := by
    show (if CmpOp.apply .ult .W64 (env.load 5 0 8) ((Sym.bin .add .W64 loS (.load 4 0 8)).eval env) = true
      then env.load 5 0 8 else (Sym.bin .add .W64 loS (.load 4 0 8)).eval env).toNat = _
    rw [ult64, eP, hP, hx]
    by_cases hc : fullPairs < index * R + R
    · simp only [hc, decide_true, ite_true, hP, hi]; omega
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false, hx, hi]; omega
  have hσ := σ_11_18
  have hf := fixed_next (env := env) hA.fixed rfl (edge_low hok)
  have g24 : gOf (σE w11.S0 c18 4 20) env 24 = cA m0 := by rw [hσ, gOf_some (T := .load 2 16 8) rfl]; exact eC
  have hBd : ((0 : Nat), (0 : Nat), (728 : Nat)) ∈ c18.dirty := List.mem_singleton_self _
  refine .done _ ⟨_, rstep hI hS hA rfl rfl (fun q hq => by simp only [s11, mkS, dirtyB, List.mem_singleton] at hq; exact hq)
    hBd rfl rfl rfl hm hpc hok (fresh_obj hI hS (hA.kept.trans (hm.kept_ro hA.wf)) hf rfl rfl (by decide) (by decide) rfl ?_)
    (fun q hq => by cases hq) ⟨g24, ?_, ?_⟩⟩
  · have hdrop : c18.rs.drop 4 = [(24, 24)] := rfl
    rw [hdrop]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨by rw [g24]; exact hI.obj (cA m0, 24) (by simp [objs]), by decide⟩
  · rw [hσ, gOf_some (T := loS) rfl]; exact hlo
  · rw [hσ, gOf_some (T := hiS) rfl]; exact hhiS

/-! ## From `c18` -/

/-- The run at the probe, its alias. -/
theorem run_alias {B : Cut2} (hal : B.aliases = [(runAt (.var 53), 4, 0)]) (h4 : B.rs[4]? = some (27, 16))
    {g : Nat → BitVec 64} {d : MachineData} (h : g 28 + g 53 = g 27) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  rw [hal]
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  show BinOp.apply .add .W64 (g 28) (g 53) = (B.envAt k g d).base 4 + BitVec.ofInt 64 0
  rw [add64, base_of h4, h, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- The `SplitEq`'s low bits, their alias. -/
theorem n63_alias {g : Nat → BitVec 64} {d : MachineData} (h : g 58 = g 57 + BitVec.ofNat 64 72) :
    ∀ q ∈ n63.aliases, q.1.eval (n63.envAt k g d) = (n63.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [n63, mkS, List.mem_singleton] at hq
  subst hq
  show (n63.envAt k g d).base 5 + BitVec.ofInt 64 72 = (n63.envAt k g d).base 6 + BitVec.ofInt 64 0
  rw [base_of (j := 57) (n := 48) rfl, base_of (j := 58) (n := 8) rfl, h,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  rfl

/-- A run's 16 bytes. -/
theorem run_obj (hI : Inp S R fullPairs identity eq values index m0) {j : Nat} (hj : j < identity.length) :
    Obj S m0 (pA m0 + BitVec.ofNat 64 (16 * j)) 16 :=
  obj_sub hI (o := (pA m0, 16 * identity.length)) (by simp [objs]) (t := 16 * j) (by simp only; omega) (by decide)

/-- A run's end, loaded from region 4 of a cut whose region 4 is run `j`. -/
theorem ld_end (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {c : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 c Q g st) (h4 : c.rs[4]? = some (27, 16)) {j : Nat} (hj : j < identity.length)
    (h27 : g 27 = pA m0 + BitVec.ofNat 64 (16 * j)) :
    (c.envAt k g st.data).load 4 8 8 = BitVec.ofNat 64 identity[j].2 := by
  rw [ld hI hS hA (o := (pA m0, 16 * identity.length)) (by simp [objs]) (t := 16 * j + 8) (by simp only; omega)
    (by rw [base_of h4, h27, addr_add]), w_end hI hj]

/-- `n63`'s new regions: the summand's environment's word and the `SplitEq`'s. -/
theorem fresh63 (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {g : Nat → BitVec 64}
    {d : MachineData} (hk : Kept m0.dmem d.dmem) (hf : Fixed m0 728 g) (h56 : g 56 = wA m0) (h57 : g 57 = eA m0)
    (h58 : g 58 = off (eA m0) 72) : Fresh2 m0 d (Out S m0) n63 g 4 := by
  have hdrop : n63.rs.drop 4 = [(56, 8), (57, 48), (58, 8)] := rfl
  refine fresh_obj hI hS hk hf rfl rfl (by decide) (by decide) rfl ?_
  rw [hdrop]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨by rw [h56]; exact hI.obj (wA m0, 8) (by simp [objs]), by decide⟩
  · exact ⟨by rw [h57]; exact hI.obj (eA m0, 48) (by simp [objs]), by decide⟩
  · exact ⟨by rw [h58]; exact hI.obj (off (eA m0) 72, 8) (by simp [objs]), by decide⟩

/-- The environment's words at a cut whose region 2 is the environment. -/
theorem env_words (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {c : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 c Q g st) (h2 : c.rs[2]? = some (4, 40)) :
    (c.envAt k g st.data).load 2 32 8 = wA m0 ∧ (c.envAt k g st.data).load 2 24 8 = eA m0 := by
  have hb : (c.envAt k g st.data).base 2 = reg m0 .rsi := by
    rw [base_of h2, show (4 : Nat) = Reg64.rsi.idx from rfl, hA.fixed.regs]
  exact ⟨ld hI hS hA (o := (reg m0 .rsi, 40)) (by simp [objs]) (t := 32) (by simp) (by rw [hb]),
    ld hI hS hA (o := (reg m0 .rsi, 40)) (by simp [objs]) (t := 24) (by simp) (by rw [hb])⟩

omit [Host] in
theorem tot0_lookup (j : Nat) (h2 : j < 132) (h1 : 120 ≤ j) : tot0.lookup j = some (.lit 0) := by
  obtain ⟨t, rfl⟩ : ∃ t, j = 120 + t := ⟨j - 120, by omega⟩
  have ht : t < 12 := by omega
  match t, ht with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl

/-- Where the search goes from `c18`. -/
@[expose] def Srch (identity : List (Nat × Nat)) (R fullPairs index : Nat) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (st : MachineState) : Prop :=
  ∃ g, AtR k S m0 f923 (QF (rmsWindow R fullPairs identity eq values index)) g st ∨
    AtR k S m0 n63 (Q63 identity R fullPairs index m0) g st ∨
    AtR k S m0 l39 (Q39 identity R fullPairs index m0) g st ∨ AtR k S m0 e47 (Q47 identity R fullPairs index m0) g st

/-- **To the final store, an empty window.** -/
theorem to923_empty (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtR k S m0 A Q g st) (hA0 : A.rs[0]? = some (17, 736)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 728))
    (hAl : A.labels = labs) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + f923.i)) {σ : List (Nat × Sym)} (hσ : σ = tot0)
    (hok : edgeOk2 σ A f923 4 Sy dirtyB = true) (he : hi R fullPairs index ≤ lo R index) :
    AtR k S m0 f923 (QF (rmsWindow R fullPairs identity eq values index)) (gOf σ (A.envAt k g st.data)) st' := by
  refine rstep hI hS hA hA0 rfl hAd (List.mem_singleton_self _) hAl rfl rfl hm hpc hok (fresh2_none (by decide))
    (fun q hq => by cases hq) ?_
  rw [rmsWindow_empty he]
  refine QF_zero _ _ fun j h1 h2 => ?_
  rw [hσ, gOf_some (tot0_lookup j h2 h1)]
  rfl

theorem len_le (hI : Inp S R fullPairs identity eq values index m0) : identity.length ≤ 2 ^ 60 :=
  (bounds_win hI).2.2

/-- **From the runs' header**: the final store (an empty window, no run), `n63` (no run), the
search's step (two runs or more) or its last step (one). -/
theorem c18_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtR k S m0 c18 (Q18 R fullPairs index m0) g st) :
    Eventually (step1 Host.exe) (Srch (k := k) (S := S) identity R fullPairs index eq values m0) st := by
  obtain ⟨g24, g25, g26⟩ := hA.p.2
  have hl := len_le hI
  have b4 : (c18.envAt k g st.data).base 4 = cA m0 := by rw [base_of (j := 24) (n := 24) rfl, g24]
  have eP : (c18.envAt k g st.data).load 4 8 8 = pA m0 :=
    ld hI hS hA (o := (cA m0, 24)) (by simp [objs]) (t := 8) (by simp) (by rw [b4])
  have eL : (c18.envAt k g st.data).load 4 16 8 = BitVec.ofNat 64 identity.length := by
    rw [ld hI hS hA (o := (cA m0, 24)) (by simp [objs]) (t := 16) (by simp) (by rw [b4]), w_len hI]
  have hLn : (BitVec.ofNat 64 identity.length).toNat = identity.length := toNat_ofNat_lt (by omega)
  obtain ⟨eW, eE⟩ := env_words hI hS hA rfl
  have e25 : ((c18.envAt k g st.data).vars 25).toNat = lo R index := g25
  have e26 : ((c18.envAt k g st.data).vars 26).toNat = hi R fullPairs index := g26
  have hk : ∀ {st' : MachineState} {Sy : SState}, Match (c18.envAt k g st.data) Sy st'.data → Kept m0.dmem st'.data.dmem :=
    fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  have hlen0 : (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((c18.envAt k g st.data).load 4 16 8) ((c18.envAt k g st.data).load 4 16 8)) (BitVec.ofNat 64 0)) =
      decide (identity.length = 0) := by
    rw [and64, eq64, eL]
    by_cases h : identity.length = 0
    · simp [h]
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro h'; apply h; have := congrArg BitVec.toNat h'; rwa [hLn] at this
  have hlen1 : (CmpOp.apply .eq .W64 ((c18.envAt k g st.data).load 4 16 8) (BitVec.ofNat 64 1)) = decide (identity.length = 1) := by
    rw [eq64, eL]
    by_cases h : identity.length = 1
    · simp [h]
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro h'; apply h; have := congrArg BitVec.toNat h'; rwa [hLn] at this
  have hwin : (CmpOp.apply .ult .W64 ((c18.envAt k g st.data).vars 25) ((c18.envAt k g st.data).vars 26)) = decide (lo R index < hi R fullPairs index) := by
    rw [ult64, e25, e26]
  have hs := sorted_endsL hI.sorted
  have hlE : (endsL identity).length = identity.length := by simp [endsL]
  refine At2.walk hp hA (cuts := [l39.i, e47.i, n63.i, f923.i]) (jt := jt) w18 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- an empty window, no run: the final store
    have c1 := hc.1
    simp only [SBool.eval, Sym.eval, hwin, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    exact .done _ ⟨_, .inl (to923_empty hI hS hA rfl (fun q hq => by simpa [c18, mkS, dirtyB] using hq) rfl hm hpc
      σ_18_923 e18_923 (by omega))⟩
  · -- no run: the summand's environment
    have c1 := hc.1
    have c2 := hc.2.1
    simp only [SBool.eval, Sym.eval, hwin, Bool.not_eq_false', decide_eq_true_eq] at c1
    simp only [SBool.eval, Sym.eval, hlen0, decide_eq_true_eq] at c2
    have hid : identity = [] := List.length_eq_zero_iff.mp c2
    have hσ := σ_18_63
    have hok := e18_63
    have hf := fixed_next (env := c18.envAt k g st.data) hA.fixed rfl (edge_low hok)
    have v55 : (Sym.bin .add .W64 ptrL (.bin .shl .W64 lenL (.lit 4))).eval (c18.envAt k g st.data) = pA m0 + BitVec.ofNat 64 0 := by
      show BinOp.apply .add .W64 ((c18.envAt k g st.data).load 4 8 8) (BinOp.apply .shl .W64 ((c18.envAt k g st.data).load 4 16 8) (BitVec.ofNat 64 4)) = _
      rw [add64, shl4, eP, eL, c2]; rfl
    have g56 : gOf (σE w18.S1 n63 4 20) (c18.envAt k g st.data) 56 = wA m0 := by rw [hσ, gOf_some rfl]; exact eW
    have g57 : gOf (σE w18.S1 n63 4 20) (c18.envAt k g st.data) 57 = eA m0 := by rw [hσ, gOf_some rfl]; exact eE
    have g58 : gOf (σE w18.S1 n63 4 20) (c18.envAt k g st.data) 58 = off (eA m0) 72 := by
      rw [hσ, gOf_some rfl]; show BinOp.apply .add .W64 ((c18.envAt k g st.data).load 2 24 8) (BitVec.ofNat 64 72) = _; rw [add64, eE]
    refine .done _ ⟨_, .inr (.inl (rstep (B := n63) hI hS hA rfl rfl (fun q hq => by simpa [c18, mkS, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc hok (fresh63 hI hS (hk hm) hf g56 g57 g58)
      (n63_alias (by rw [g58, g57])) ⟨?_, ?_, c1, ?_, ?_, g56, g57, g58⟩))⟩
    · rw [hσ, gOf_some rfl]; exact e25
    · rw [hσ, gOf_some rfl]; exact e26
    · rw [hσ, gOf_some rfl, v55, hid]; rfl
    · rw [hσ, gOf_some rfl, v55, hid]; rfl
  · -- two runs or more: a step
    have c1 := hc.1
    have c2 := hc.2.1
    simp only [SBool.eval, Sym.eval, hlen1, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    simp only [SBool.eval, Sym.eval, hlen0, decide_eq_false_iff_not] at c2
    have h2 : 2 ≤ identity.length := by omega
    have hσ := σ_18_39
    have hok := e18_39
    have hf := fixed_next (env := c18.envAt k g st.data) hA.fixed rfl (edge_low hok)
    have vh : (Sym.bin .shr .W64 lenL (.lit 1)).eval (c18.envAt k g st.data) = BitVec.ofNat 64 (identity.length / 2) := by
      show BinOp.apply .shr .W64 ((c18.envAt k g st.data).load 4 16 8) (BitVec.ofNat 64 1) = _
      rw [shr1, eL]
      apply BitVec.eq_of_toNat_eq
      rw [shr1_toNat, hLn, toNat_ofNat_lt (by omega)]
    have v53 : (Sym.bin .shl .W64 (.bin .shr .W64 lenL (.lit 1)) (.lit 4)).eval (c18.envAt k g st.data) =
        BitVec.ofNat 64 (16 * (identity.length / 2)) := by
      show BinOp.apply .shl .W64 ((Sym.bin .shr .W64 lenL (.lit 1)).eval (c18.envAt k g st.data)) (BitVec.ofNat 64 4) = _
      rw [shl4, vh, shl4_eq, toNat_ofNat_lt (by omega)]
    have g28 : gOf (σE w18.S2 l39 4 20) (c18.envAt k g st.data) 28 = pA m0 := by rw [hσ, gOf_some rfl]; exact eP
    have g53 : gOf (σE w18.S2 l39 4 20) (c18.envAt k g st.data) 53 = BitVec.ofNat 64 (16 * (identity.length / 2)) := by
      rw [hσ, gOf_some rfl]; exact v53
    have g27 : gOf (σE w18.S2 l39 4 20) (c18.envAt k g st.data) 27 = pA m0 + BitVec.ofNat 64 (16 * (identity.length / 2)) := by
      rw [hσ, gOf_some rfl]
      show BinOp.apply .add .W64 ((c18.envAt k g st.data).load 4 8 8) ((Sym.bin .shl .W64 (.bin .shr .W64 lenL (.lit 1)) (.lit 4)).eval (c18.envAt k g st.data)) = _
      rw [add64, eP, v53]
    have g50 : (gOf (σE w18.S2 l39 4 20) (c18.envAt k g st.data) 50).toNat = identity.length / 2 := by
      rw [hσ, gOf_some rfl, vh, toNat_ofNat_lt (by omega)]
    have g51 : (gOf (σE w18.S2 l39 4 20) (c18.envAt k g st.data) 51).toNat = 0 := by rw [hσ, gOf_some rfl]; rfl
    have g54 : (gOf (σE w18.S2 l39 4 20) (c18.envAt k g st.data) 54).toNat = identity.length := by rw [hσ, gOf_some rfl]; exact (congrArg BitVec.toNat eL).trans hLn
    have g52 : (gOf (σE w18.S2 l39 4 20) (c18.envAt k g st.data) 52).toNat = identity.length / 2 := by
      rw [hσ, gOf_some rfl, vh, toNat_ofNat_lt (by omega)]
    have hdrop : l39.rs.drop 4 = [(27, 16)] := rfl
    refine .done _ ⟨_, .inr (.inr (.inl (rstep (B := l39) hI hS hA rfl rfl (fun q hq => by simpa [c18, mkS, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc hok
      (fresh_obj hI hS (hk hm) hf rfl rfl (by decide) (by decide) rfl (by
        rw [hdrop]; intro q hq; simp only [List.mem_singleton] at hq; subst hq
        exact ⟨by rw [g27]; exact run_obj hI (by omega), by decide⟩))
      (run_alias rfl rfl (by rw [g28, g53, g27])) ⟨⟨g28, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩)))⟩
    · rw [hσ, gOf_some rfl]; exact (congrArg BitVec.toNat eL).trans hLn
    · rw [hσ, gOf_some rfl]; exact e25
    · rw [hσ, gOf_some rfl]; exact e26
    · rw [g51, g54, ← hlE]; exact bs_init _ (by omega)
    · rw [g54]; omega
    · rw [g52, g54]
    · rw [g50, g51, g54]; omega
    · rw [g53, g50]
    · rw [g27, g53]
  · -- one run: the last step
    have c1 := hc.1
    have c2 := hc.2.1
    simp only [SBool.eval, Sym.eval, hlen1, Bool.not_eq_false', decide_eq_true_eq] at c1
    have hσ := σ_18_47
    have hok := e18_47
    have hf := fixed_next (env := c18.envAt k g st.data) hA.fixed rfl (edge_low hok)
    have g28 : gOf (σE w18.S3 e47 4 20) (c18.envAt k g st.data) 28 = pA m0 := by rw [hσ, gOf_some rfl]; exact eP
    have g53 : gOf (σE w18.S3 e47 4 20) (c18.envAt k g st.data) 53 = BitVec.ofNat 64 (16 * 0) := by rw [hσ, gOf_some rfl]; rfl
    have g27 : gOf (σE w18.S3 e47 4 20) (c18.envAt k g st.data) 27 = pA m0 + BitVec.ofNat 64 (16 * 0) := by
      rw [hσ, gOf_some rfl]
      show BinOp.apply .add .W64 ((c18.envAt k g st.data).load 4 8 8) (BitVec.ofNat 64 0) = _
      rw [add64, eP]
    have g50 : (gOf (σE w18.S3 e47 4 20) (c18.envAt k g st.data) 50).toNat = 0 := by rw [hσ, gOf_some rfl]; rfl
    have hdrop : e47.rs.drop 4 = [(27, 16)] := rfl
    refine .done _ ⟨_, .inr (.inr (.inr (rstep (B := e47) hI hS hA rfl rfl (fun q hq => by simpa [c18, mkS, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc hok
      (fresh_obj hI hS (hk hm) hf rfl rfl (by decide) (by decide) rfl (by
        rw [hdrop]; intro q hq; simp only [List.mem_singleton] at hq; subst hq
        exact ⟨by rw [g27]; exact run_obj hI (by omega), by decide⟩))
      (run_alias rfl rfl (by rw [g28, g53, g27])) ⟨⟨g28, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩)))⟩
    · rw [hσ, gOf_some rfl]; exact (congrArg BitVec.toNat eL).trans hLn
    · rw [hσ, gOf_some rfl]; exact e25
    · rw [hσ, gOf_some rfl]; exact e26
    · rw [g50]; have := bs_init (l := endsL identity) (lo R index) (by omega); rwa [hlE, c1] at this
    · rw [g53, g50]
    · rw [g27, g53]

/-! ## The search's steps -/

/-- Where a step goes. -/
@[expose] def Step39 (identity : List (Nat × Nat)) (R fullPairs index : Nat) (m0 : MachineData) (g0 : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  ∃ g, (AtR k S m0 l39 (Q39 identity R fullPairs index m0) g st ∧ (g 54).toNat < (g0 54).toNat) ∨
    AtR k S m0 e47 (Q47 identity R fullPairs index m0) g st

/-- **A step of the search**: another step, its size smaller, or the last step. -/
theorem l39_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtR k S m0 l39 (Q39 identity R fullPairs index m0) g st) :
    Eventually (step1 Host.exe) (Step39 (k := k) (S := S) identity R fullPairs index m0 g) st := by
  obtain ⟨⟨g28, g29, g25, g26⟩, hinv, hsz, g52, g50, g53, g27⟩ := hA.p.2
  have hl := len_le hI
  have hs := sorted_endsL hI.sorted
  obtain ⟨hmid, hinv'⟩ := bs_step hs hinv hsz
  have hlE : (endsL identity).length = identity.length := by simp [endsL]
  rw [hlE, ← g50] at hmid
  rw [← g50, endsL_getD hmid] at hinv'
  have hE := ld_end hI hS hA rfl hmid (by rw [g27, g53])
  have he64 := end_lt hI hmid
  have hk : keepB.eval (l39.envAt k g st.data) = decide (lo R index < identity[(g 50).toNat].2) := by
    show (!CmpOp.apply .ult .W64 ((l39.envAt k g st.data).load 4 8 8) (g 25) &&
      !CmpOp.apply .eq .W64 ((l39.envAt k g st.data).load 4 8 8) (g 25)) = _
    rw [ult64, eq64, keep_iff, hE, toNat_ofNat_lt he64, g25]
  have vnb : (nbS.eval (l39.envAt k g st.data)).toNat =
      if lo R index < identity[(g 50).toNat].2 then (g 51).toNat else (g 50).toNat := by
    show (if keepB.eval (l39.envAt k g st.data) = true then g 51 else g 50).toNat = _
    rw [hk]; split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> simp [h]
  have vns : (nsS.eval (l39.envAt k g st.data)).toNat = (g 54).toNat - (g 54).toNat / 2 := by
    show (BinOp.apply .sub .W64 (g 54) (g 52)).toNat = _
    rw [sub64, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, g52]; omega), g52]
  have vnh : (nhS.eval (l39.envAt k g st.data)).toNat = ((g 54).toNat - (g 54).toNat / 2) / 2 := by
    show (BinOp.apply .shr .W64 (nsS.eval (l39.envAt k g st.data)) (BitVec.ofNat 64 1)).toNat = _
    rw [shr1, shr1_toNat, vns]
  have hb : (nbS.eval (l39.envAt k g st.data)).toNat + (nsS.eval (l39.envAt k g st.data)).toNat ≤ identity.length := by
    rw [vnb, vns]; have := hinv'.2.1; rw [hlE] at this; split at this <;> split <;> omega
  have vnm : (nmS.eval (l39.envAt k g st.data)).toNat =
      ((g 54).toNat - (g 54).toNat / 2) / 2 + (nbS.eval (l39.envAt k g st.data)).toNat := by
    show (BinOp.apply .add .W64 (nhS.eval (l39.envAt k g st.data)) (nbS.eval (l39.envAt k g st.data))).toNat = _
    rw [add64, add_toNat (by rw [vnh]; omega), vnh]
  have hstep : ∀ c, SBool.eval (l39.envAt k g st.data) (.and (.not (.cmp .ult .W64 nsS (.lit 1)))
      (.not (.cmp .eq .W64 nsS (.lit 1)))) = c → (c = true ↔ 1 < (g 54).toNat - (g 54).toNat / 2) := by
    intro c hc
    rw [← hc]
    show (!CmpOp.apply .ult .W64 (nsS.eval (l39.envAt k g st.data)) (BitVec.ofNat 64 1) &&
      !CmpOp.apply .eq .W64 (nsS.eval (l39.envAt k g st.data)) (BitVec.ofNat 64 1)) = true ↔ _
    rw [ult64, eq64, keep_iff, vns]
    simp
  have hkm : ∀ {st' : MachineState} {Sy : SState}, Match (l39.envAt k g st.data) Sy st'.data → Kept m0.dmem st'.data.dmem :=
    fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  have kv : ∀ {σ : List (Nat × Sym)} (j : Nat), σ.lookup j = some (.var j) → gOf σ (l39.envAt k g st.data) j = g j :=
    fun j h => by rw [gOf_some h]; rfl
  refine At2.walk hp hA (cuts := [l39.i, e47.i]) (jt := jt) w39 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- another step
    have c1 := (hstep _ hc.1).mp rfl
    have hσ := σ_39_39
    have hok := e39_39
    have hf := fixed_next (env := l39.envAt k g st.data) hA.fixed rfl (edge_low hok)
    have n53 : gOf (σE w39.S0 l39 4 20) (l39.envAt k g st.data) 53 =
        BitVec.ofNat 64 (16 * (nmS.eval (l39.envAt k g st.data)).toNat) := by
      rw [hσ, gOf_some rfl]
      show BinOp.apply .shl .W64 (nmS.eval (l39.envAt k g st.data)) (BitVec.ofNat 64 4) = _
      rw [shl4, shl4_eq]
    have n50 : gOf (σE w39.S0 l39 4 20) (l39.envAt k g st.data) 50 = nmS.eval (l39.envAt k g st.data) := by
      rw [hσ, gOf_some rfl]
    have n28 : gOf (σE w39.S0 l39 4 20) (l39.envAt k g st.data) 28 = pA m0 := by rw [hσ, kv 28 rfl, g28]
    have n27 : gOf (σE w39.S0 l39 4 20) (l39.envAt k g st.data) 27 =
        gOf (σE w39.S0 l39 4 20) (l39.envAt k g st.data) 28 + gOf (σE w39.S0 l39 4 20) (l39.envAt k g st.data) 53 := by
      rw [hσ, gOf_some rfl, gOf_some rfl, gOf_some rfl]
      exact add64 _ _
    have n51 : (gOf (σE w39.S0 l39 4 20) (l39.envAt k g st.data) 51).toNat = (nbS.eval (l39.envAt k g st.data)).toNat := by
      rw [hσ, gOf_some rfl]
    have n54 : (gOf (σE w39.S0 l39 4 20) (l39.envAt k g st.data) 54).toNat = (g 54).toNat - (g 54).toNat / 2 := by
      rw [hσ, gOf_some rfl, vns]
    have n52 : (gOf (σE w39.S0 l39 4 20) (l39.envAt k g st.data) 52).toNat = ((g 54).toNat - (g 54).toNat / 2) / 2 := by
      rw [hσ, gOf_some rfl, vnh]
    have hmid' : (nmS.eval (l39.envAt k g st.data)).toNat < identity.length := by rw [vnm]; omega
    have hdrop : l39.rs.drop 4 = [(27, 16)] := rfl
    refine .done _ ⟨_, .inl ⟨rstep (B := l39) hI hS hA rfl rfl (fun q hq => by simpa [l39, mkS, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc hok
      (fresh_obj hI hS (hkm hm) hf rfl rfl (by decide) (by decide) rfl (by
        rw [hdrop]; intro q hq; simp only [List.mem_singleton] at hq; subst hq
        exact ⟨by rw [n27, n28, n53]; exact run_obj hI hmid', by decide⟩))
      (run_alias rfl rfl n27.symm) ⟨⟨n28, ?_, ?_, ?_⟩, ?_, by rw [n54]; exact c1, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · rw [hσ, kv 29 rfl]; exact g29
    · rw [hσ, kv 25 rfl]; exact g25
    · rw [hσ, kv 26 rfl]; exact g26
    · rw [n51, n54, vnb]; split <;> rename_i h <;> simp only [h, ite_true, ite_false] at hinv' <;> exact hinv'
    · rw [n52, n54]
    · rw [n50, n51, n54, vnm]; omega
    · rw [n53, n50]
    · rw [n27, n28]
    · rw [n54]; omega
  · -- the last step
    have c1 := hc.1
    have c1' : ¬ 1 < (g 54).toNat - (g 54).toNat / 2 := fun h => by
      have := (hstep _ c1).mpr h; exact absurd this (by decide)
    have hσ := σ_39_47
    have hok := e39_47
    have hf := fixed_next (env := l39.envAt k g st.data) hA.fixed rfl (edge_low hok)
    have n53 : gOf (σE w39.S1 e47 4 20) (l39.envAt k g st.data) 53 =
        BitVec.ofNat 64 (16 * (nbS.eval (l39.envAt k g st.data)).toNat) := by
      rw [hσ, gOf_some rfl]
      show BinOp.apply .shl .W64 (nbS.eval (l39.envAt k g st.data)) (BitVec.ofNat 64 4) = _
      rw [shl4, shl4_eq]
    have n50 : gOf (σE w39.S1 e47 4 20) (l39.envAt k g st.data) 50 = nbS.eval (l39.envAt k g st.data) := by
      rw [hσ, gOf_some rfl]
    have n28 : gOf (σE w39.S1 e47 4 20) (l39.envAt k g st.data) 28 = pA m0 := by rw [hσ, kv 28 rfl, g28]
    have n27 : gOf (σE w39.S1 e47 4 20) (l39.envAt k g st.data) 27 =
        gOf (σE w39.S1 e47 4 20) (l39.envAt k g st.data) 28 + gOf (σE w39.S1 e47 4 20) (l39.envAt k g st.data) 53 := by
      rw [hσ, gOf_some rfl, gOf_some rfl, gOf_some rfl]
      exact add64 _ _
    have h1 : (g 54).toNat - (g 54).toNat / 2 = 1 := by have := hinv'.1; omega
    have hlast : (nbS.eval (l39.envAt k g st.data)).toNat < identity.length := by
      have := hb; rw [vns, h1] at this; omega
    have hdrop : e47.rs.drop 4 = [(27, 16)] := rfl
    refine .done _ ⟨_, .inr (rstep (B := e47) hI hS hA rfl rfl (fun q hq => by simpa [l39, mkS, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc hok
      (fresh_obj hI hS (hkm hm) hf rfl rfl (by decide) (by decide) rfl (by
        rw [hdrop]; intro q hq; simp only [List.mem_singleton] at hq; subst hq
        exact ⟨by rw [n27, n28, n53]; exact run_obj hI hlast, by decide⟩))
      (run_alias rfl rfl n27.symm) ⟨⟨n28, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩)⟩
    · rw [hσ, kv 29 rfl]; exact g29
    · rw [hσ, kv 25 rfl]; exact g25
    · rw [hσ, kv 26 rfl]; exact g26
    · rw [n50, vnb, ← h1]; split <;> rename_i h <;> simp only [h, ite_true, ite_false] at hinv' <;> exact hinv'
    · rw [n53, n50]
    · rw [n27, n28]

/-- Where the search's end goes. -/
@[expose] def Done47 (identity : List (Nat × Nat)) (R fullPairs index : Nat) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (st : MachineState) : Prop :=
  ∃ g, AtR k S m0 f923 (QF (rmsWindow R fullPairs identity eq values index)) g st ∨
    AtR k S m0 n63 (Q63 identity R fullPairs index m0) g st

omit [Host] in
/-- The last step's result: the base, plus one when its run ends at or before the start. -/
theorem fin_eval {b e lo : BitVec 64} (hb : b.toNat + 1 < 2 ^ 64) :
    (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 b (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 lo e = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat =
      b.toNat + if e.toNat ≤ lo.toNat then 1 else 0 := by
  have h1 : b - BitVec.ofNat 64 18446744073709551615 = b + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have h2 : (b + 1#64).toNat = b.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [sub64, sub64, h1, ult64]
  by_cases h : lo.toNat < e.toNat
  · simp only [decide_eq_true h, ite_true, show ¬e.toNat ≤ lo.toNat by omega, ite_false]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h2]; simp), h2]; simp
  · simp only [show decide (lo.toNat < e.toNat) = false by simpa using h, show e.toNat ≤ lo.toNat by omega,
      ite_true, Bool.false_eq_true, ite_false]
    simp [h2]

/-- **The search's last step**: the runs' cursor at the first run not skipped; to `n63`, or to the
final store with an empty window. -/
theorem e47_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtR k S m0 e47 (Q47 identity R fullPairs index m0) g st) :
    Eventually (step1 Host.exe) (Done47 (k := k) (S := S) identity R fullPairs index eq values m0) st := by
  obtain ⟨⟨g28, g29, g25, g26⟩, hinv, g53, g27⟩ := hA.p.2
  have hl := len_le hI
  have hs := sorted_endsL hI.sorted
  have hfin := bs_final hs hinv
  have hlE : (endsL identity).length = identity.length := by simp [endsL]
  have hlo : (g 50).toNat < identity.length := by have := hinv.2.1; rw [hlE] at this; omega
  rw [endsL_getD hlo] at hfin
  have hE := ld_end hI hS hA rfl hlo (by rw [g27, g53])
  have he64 := end_lt hI hlo
  have v55 : ((Sym.bin .sub .W64 (.bin .sub .W64 (.var 50) (.lit 18446744073709551615))
      (.ite (ltS (.var 25) endL) (.lit 1) (.lit 0))).eval (e47.envAt k g st.data)).toNat = skipN identity R index := by
    show (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (g 50) (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 (g 25) ((e47.envAt k g st.data).load 4 8 8) = true then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0)).toNat = _
    rw [fin_eval (by omega), hE, toNat_ofNat_lt he64, g25]
    exact hfin.symm
  have hpp : skipN identity R index ≤ identity.length := by
    have := pp_le (endsL identity) (lo R index); rwa [hlE] at this
  have hwin : (CmpOp.apply .ult .W64 ((e47.envAt k g st.data).vars 25) ((e47.envAt k g st.data).vars 26)) =
      decide (lo R index < hi R fullPairs index) := by
    rw [ult64]; show decide ((g 25).toNat < (g 26).toNat) = _; rw [g25, g26]
  have kv : ∀ {σ : List (Nat × Sym)} (j : Nat), σ.lookup j = some (.var j) → gOf σ (e47.envAt k g st.data) j = g j :=
    fun j h => by rw [gOf_some h]; rfl
  refine At2.walk hp hA (cuts := [n63.i, f923.i]) (jt := jt) w47 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have c1 := hc.1
    simp only [SBool.eval, Sym.eval, hwin, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    exact .done _ ⟨_, .inl (to923_empty hI hS hA rfl (fun q hq => by simpa [e47, mkS, dirtyB] using hq) rfl hm hpc
      σ_47_923 e47_923 (by omega))⟩
  · have c1 := hc.1
    simp only [SBool.eval, Sym.eval, hwin, Bool.not_eq_false', decide_eq_true_eq] at c1
    have hσ := σ_47_63
    have hok := e47_63
    have hf := fixed_next (env := e47.envAt k g st.data) hA.fixed rfl (edge_low hok)
    obtain ⟨eW, eE⟩ := env_words hI hS hA rfl
    have g56 : gOf (σE w47.S1 n63 4 20) (e47.envAt k g st.data) 56 = wA m0 := by rw [hσ, gOf_some rfl]; exact eW
    have g57 : gOf (σE w47.S1 n63 4 20) (e47.envAt k g st.data) 57 = eA m0 := by rw [hσ, gOf_some rfl]; exact eE
    have g58 : gOf (σE w47.S1 n63 4 20) (e47.envAt k g st.data) 58 = off (eA m0) 72 := by
      rw [hσ, gOf_some rfl]
      show BinOp.apply .add .W64 ((e47.envAt k g st.data).load 2 24 8) (BitVec.ofNat 64 72) = _
      rw [add64, eE]
    refine .done _ ⟨_, .inr (rstep (B := n63) hI hS hA rfl rfl (fun q hq => by simpa [e47, mkS, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc hok (fresh63 hI hS (hA.kept.trans (hm.kept_ro hA.wf)) hf g56 g57 g58)
      (n63_alias (by rw [g58, g57])) ⟨?_, ?_, c1, ?_, ?_, g56, g57, g58⟩)⟩
    · rw [hσ, kv 25 rfl]; exact g25
    · rw [hσ, kv 26 rfl]; exact g26
    · rw [hσ, gOf_some rfl]
      show BinOp.apply .add .W64 (g 28) (BinOp.apply .shl .W64 (Sym.eval (e47.envAt k g st.data)
        (.bin .sub .W64 (.bin .sub .W64 (.var 50) (.lit 18446744073709551615))
          (.ite (ltS (.var 25) endL) (.lit 1) (.lit 0)))) (BitVec.ofNat 64 4)) = _
      rw [add64, shl4, shl4_eq, v55, g28]
    · rw [hσ, gOf_some rfl]
      show BinOp.apply .add .W64 (g 28) (BinOp.apply .shl .W64 (g 29) (BitVec.ofNat 64 4)) = _
      rw [add64, shl4, shl4_eq, g29, g28]

end

end

end ProverAsm.Bus.X64.Rms
