module

public import ProverAsm.Bus.X64.Rms.RunsLoop

/-!
# `round_message_scalar`'s window: the runs' head and the peeked run

At the runs' head (`r103`) the code takes the next run (`peekV`: the peeked one, else the cursor's
unless at the runs' end). None left: the rest of the window is one open run to its end, to the
blocks' loop (`k142`). Else, at `q116`, run `j` (`Q116`): covered from the position, its rows
skipped (back to `r103`, or the final store at the window's end); a gap before it, the open run up
to its start (to `k142`, the run peeked).

`RunInv p`: what the blocks' loop keeps of a run from the block at `p`: the loops' words, the run's
end (ghost 42), the iterator after the run (`advV`, the peek's flag at 49, the peeked run at 38), the
message the totals `T` plus the run's sums `S` plus the rest of the run's `SplitEq::sum` from `p`
plus the open runs after it.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (lab flag flag_lit flag_merge and8_one)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 eq64 ult64)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

@[expose] public section

/-- The run the runs' head takes: the peeked one if the peek's flag is set, else the cursor's unless
at the runs' end (`0`). -/
def peekV (g : Nat → BitVec 64) : BitVec 64 :=
  if flag (g 101) % 2 = 0 then (if g 100 = g 30 then 0#64 else g 100) else g 103

/-- The cursor after a run, from its value `cur`, the peek's flag `x` and the done byte `c`. -/
def advN (x c cur : BitVec 64) : BitVec 64 :=
  cur + BitVec.ofNat 64 (if flag x % 2 = 1 ∨ flag c % 2 = 1 then 0 else 16)

/-- The run's sums' words are `S`'s limbs. -/
def RS (S : Msg) (g : Nat → BitVec 64) : Prop := ∀ q ∈ runSumAt, g q.1 = lwk q.2.2 (S (Fin.ofNat 4 q.2.1))

/-- **The peeked run `j`.** -/
def Q116 (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LB R fullPairs index identity eq m0 g ∧ (g 102).toNat < hi R fullPairs index ∧
    ∃ T, j < identity.length ∧ g 104 = pA m0 + BitVec.ofNat 64 (16 * j) ∧
      (flag (g 101) % 2 = 0 → g 100 = pA m0 + BitVec.ofNat 64 (16 * j)) ∧
      (flag (g 101) % 2 = 1 → g 100 = pA m0 + BitVec.ofNat 64 (16 * (j + 1))) ∧
      g 48 = (if g 100 = g 30 then 1#64 else 0#64) ∧ PastJ identity (g 102).toNat j ∧
      rmsWindow R fullPairs identity eq values index =
        add4 T (openSum (hi R fullPairs index) (fR eq values) (g 102).toNat (identity.drop j)) ∧ QF T g d

/-- **A run in the blocks' loop**, from the block at `p`. -/
structure RunInv (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  lb : LB R fullPairs index identity eq m0 g
  rows : g 39 = BitVec.ofNat 64 184 + qA m0
  cnt : (g 62).toNat = values.size
  pe : p < (g 42).toNat
  eW : (g 42).toNat ≤ hi R fullPairs index
  cont : ∃ j' T S, ((g 42).toNat < hi R fullPairs index →
      ItR identity m0 (advN (g 43) (g 48) (g 37)) (flag (g 49) % 2) (g 38) j' ∧
        PastJ identity (g 42).toNat j') ∧
    rmsWindow R fullPairs identity eq values index =
      add4 (add4 T (add4 S (eq.sumFrom (g 42).toNat (termR values) ((g 42).toNat - p) p)))
        (openSum (hi R fullPairs index) (fR eq values) (g 42).toNat (identity.drop j')) ∧
    QF T g d ∧ RS S g

/-- The blocks' head: the block at the pair in RDX (ghost 60). -/
def QK (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RunInv R fullPairs index identity eq values m0 (g 60).toNat g d

end

public section

/-! ## Values -/

theorem flag_trunc32 (x : BitVec 64) : flag (UnOp.apply .trunc .W32 x) = flag x := by
  unfold flag
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

theorem flag_bytes4 (x : BitVec 64) : flag (UnOp.apply (.bytes 0 4) .W64 x) = flag x := by
  unfold flag
  simp only [UnOp.apply, Sym.bytesOf, BitVec.toNat_ofNat]
  omega

theorem flag_ite (c : Bool) : flag (if c then 1#64 else 0#64) % 2 = if c then 1 else 0 := by
  cases c <;> rfl

section
variable [Kraken.Labels] {env : Env}

theorem peekS_eval : peekS.eval env = peekV env.vars := by
  show (if (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.vars 101) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = true
    then env.vars 103 else if (!CmpOp.apply .eq .W64 (env.vars 100) (env.vars 30)) = true then env.vars 100
      else BitVec.ofNat 64 0) = _
  rw [and8_one, eq64]
  unfold peekV
  by_cases h1 : flag (env.vars 101) % 2 = 0 <;> by_cases h2 : env.vars 100 = env.vars 30 <;> simp [h1, h2]

theorem doneS_eval : doneS.eval env = if env.vars 100 = env.vars 30 then 1#64 else 0#64 := by
  show (if CmpOp.apply .eq .W64 (env.vars 100) (env.vars 30) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [eq64]
  by_cases h : env.vars 100 = env.vars 30 <;> simp [h]

theorem flag1S_eval : flag (flag1S.eval env) = 1 := by
  show flag (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 1))) = 1
  rw [flag_trunc32, flag_merge]; rfl

theorem advS_eval (x c cur : Sym) : (advS x c cur).eval env = advN (x.eval env) (c.eval env) (cur.eval env) :=
  adv_val _ _ _

theorem minS_toNat (x y : Sym) : ((minS x y).eval env).toNat = min ((x.eval env).toNat) ((y.eval env).toNat) := by
  show (if CmpOp.apply .ult .W64 (x.eval env) (y.eval env) = true then x.eval env else y.eval env).toNat = _
  rw [ult64]
  by_cases h : (x.eval env).toNat < (y.eval env).toNat <;> simp [h] <;> omega

end

/-! ## Runs -/

theorem sorted_drop {identity : List (Nat × Nat)} (hs : Sorted identity) (j : Nat) : Sorted (identity.drop j) :=
  ⟨hs.1.drop, fun r hr => hs.2 r (List.mem_of_mem_drop hr)⟩

theorem drop_cons {identity : List (Nat × Nat)} {j : Nat} (hj : j < identity.length) :
    identity.drop j = identity[j] :: identity.drop (j + 1) := List.drop_eq_getElem_cons hj

/-- The runs after `j` end at or after run `j`'s end. -/
theorem pastJ_next {identity : List (Nat × Nat)} (hs : Sorted identity) {j : Nat} (hj : j < identity.length)
    {pos : Nat} (hp : pos ≤ identity[j].2) : PastJ identity pos (j + 1) := by
  intro r hr
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr
  rw [List.getElem_drop] at e
  subst e
  have hi' := hi; simp only [List.length_drop] at hi'
  have := ProverAsm.Bus.X64.FoldWindow.sorted_get hs (i := j) (j := j + 1 + i) hj (by omega) (by omega)
  have := ProverAsm.Bus.X64.FoldWindow.sorted_lt hs (i := j + 1 + i) (by omega)
  omega

theorem pastJ_gap {identity : List (Nat × Nat)} (hs : Sorted identity) {j : Nat} (hj : j < identity.length)
    {pos : Nat} (hp : pos ≤ identity[j].1) : PastJ identity pos j := by
  rw [PastJ, drop_cons hj]
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · have := ProverAsm.Bus.X64.FoldWindow.sorted_lt hs hj; omega
  · have := pastJ_next hs hj (pos := pos) (by have := ProverAsm.Bus.X64.FoldWindow.sorted_lt hs hj; omega) r hr
    exact this

section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

theorem pA_ne (hI : Inp S R fullPairs identity eq values index m0) : pA m0 ≠ 0#64 := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := hI.runsV
  exact h

theorem runs_nw (hI : Inp S R fullPairs identity eq values index m0) :
    (pA m0).toNat + 16 * identity.length ≤ 2 ^ 64 := by
  have := (hI.obj (pA m0, 16 * identity.length) (by simp [objs])).1
  exact this

theorem run_ne (hI : Inp S R fullPairs identity eq values index m0) {j : Nat} (hj : j < identity.length) :
    pA m0 + BitVec.ofNat 64 (16 * j) ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  have hn := runs_nw hI
  rw [toNat_add_ofNat _ _ (by omega)] at this
  have : (pA m0).toNat ≠ 0 := fun h0 => pA_ne hI (BitVec.eq_of_toNat_eq (by simpa using h0))
  simp at *; omega

theorem run_inj (hI : Inp S R fullPairs identity eq values index m0) {i j : Nat} (hi : i ≤ identity.length)
    (hj : j ≤ identity.length) (h : pA m0 + BitVec.ofNat 64 (16 * i) = pA m0 + BitVec.ofNat 64 (16 * j)) : i = j := by
  have := congrArg BitVec.toNat (add_left_cancel h)
  have hl := runs_nw hI
  have hp : (pA m0).toNat ≠ 0 := fun h0 => pA_ne hI (BitVec.eq_of_toNat_eq (by simpa using h0))
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this
  omega

/-- **The run the head takes**: run `j`, or none when `j` is past the runs. -/
theorem peek_run (hI : Inp S R fullPairs identity eq values index m0) {g : Nat → BitVec 64}
    (g30 : g 30 = pA m0 + BitVec.ofNat 64 (16 * identity.length)) {j : Nat}
    (hit : ItR identity m0 (g 100) (flag (g 101) % 2) (g 103) j) :
    (j < identity.length ∧ peekV g = pA m0 + BitVec.ofNat 64 (16 * j)) ∨ (j = identity.length ∧ peekV g = 0#64) := by
  obtain ⟨hj, hpk, h0, h1⟩ := hit
  unfold peekV
  rcases Nat.lt_or_ge j identity.length with hl | hl
  · left
    refine ⟨hl, ?_⟩
    by_cases hp : flag (g 101) % 2 = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), h0 hp, g30, ite_eq_right_of_eq_false _ _ (eq_false (fun h => by have := run_inj hI (by omega) le_rfl h; omega))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      have := (h1 (by omega)).2
      rw [this, ite_eq_left_of_eq_true _ _ (eq_true hl)]
  · right
    have hjl : j = identity.length := by omega
    refine ⟨hjl, ?_⟩
    by_cases hp : flag (g 101) % 2 = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (by rw [h0 hp, g30, hjl]))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      have := (h1 (by omega)).2
      rw [this, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- **The cursor after run `j`**, from `Q116`'s cursor facts. -/
theorem adv_run (hI : Inp S R fullPairs identity eq values index m0) {g : Nat → BitVec 64}
    (g30 : g 30 = pA m0 + BitVec.ofNat 64 (16 * identity.length)) {j : Nat} (hj : j < identity.length)
    (c0 : flag (g 101) % 2 = 0 → g 100 = pA m0 + BitVec.ofNat 64 (16 * j))
    (c1 : flag (g 101) % 2 = 1 → g 100 = pA m0 + BitVec.ofNat 64 (16 * (j + 1)))
    (g48 : g 48 = if g 100 = g 30 then 1#64 else 0#64) :
    advN (g 101) (g 48) (g 100) = pA m0 + BitVec.ofNat 64 (16 * (j + 1)) := by
  unfold advN
  rcases Nat.mod_two_eq_zero_or_one (flag (g 101)) with hp | hp
  · have hc := c0 hp
    have hne : g 100 ≠ g 30 := fun h => by
      rw [hc, g30] at h; have := run_inj hI (by omega) le_rfl h; omega
    rw [g48, ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false (by rw [hp, flag_lit (by decide)]; decide)), hc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (.inl hp)), c1 hp]; simp

/-! ## The runs' head -/

theorem lb_keep {g : Nat → BitVec 64} (hB : LB R fullPairs index identity eq m0 g) {σ : List (Nat × Sym)}
    {env : Env} (hv : env.vars = g) (h : keeps σ lbG = true) : LB R fullPairs index identity eq m0 (gOf σ env) := by
  have kv : ∀ j ∈ lbG, gOf σ env j = g j := fun j hj => by rw [keeps_eval h hj, hv]
  obtain ⟨h19, h30, h35, h31, h32, h40, h46, h41, h47⟩ := hB
  refine ⟨by rw [kv 19 (by decide), h19], by rw [kv 30 (by decide), h30], by rw [kv 35 (by decide), h35],
    by rw [kv 31 (by decide), h31], by rw [kv 32 (by decide), h32], by rw [kv 40 (by decide), h40],
    by rw [kv 46 (by decide), h46], by rw [kv 41 (by decide), h41], by rw [kv 47 (by decide), kv 41 (by decide), h47]⟩

theorem qf_keep {M : Msg} {g : Nat → BitVec 64} {d d' : MachineData} (hQ : QF M g d) {σ : List (Nat × Sym)}
    {env : Env} (hv : env.vars = g) (h : keeps σ totG = true) : QF M (gOf σ env) d' := by
  intro q hq
  have hm : q.1 ∈ totG := by
    simp only [totAt, runSumAt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
  rw [keeps_eval h hm, hv]; exact hQ q hq

omit [Host] in
theorem rs_zero {g : Nat → BitVec 64} (h : ∀ j, 132 ≤ j → j < 144 → g j = 0#64) : RS 0 g := by
  intro q hq
  have hq' : 132 ≤ q.1 ∧ q.1 < 144 := by
    simp only [runSumAt, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
  rw [h _ hq'.1 hq'.2, show (0 : Msg) (Fin.ofNat 4 q.2.1) = 0 from rfl, lwk_zero]

omit [Host] in
theorem run0_lookup (j : Nat) (h1 : 132 ≤ j) (h2 : j < 144) : (j, Sym.lit 0) ∈ run0 := by
  simp only [run0, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨j - 132, by omega, by omega, trivial⟩

/-- The rows' `Vec`'s words, loaded from region 4 of a loop cut. -/
theorem rows_loads (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {c : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 c Q g st) (h4 : c.rs[4]? = some (19, 24)) (g19 : g 19 = vA m0) :
    (c.envAt k g st.data).load 4 8 8 = qA m0 ∧
      ((c.envAt k g st.data).load 4 16 8).toNat = values.size := by
  have hb : (c.envAt k g st.data).base 4 = vA m0 := by rw [base_of h4, g19]
  obtain ⟨⟨cap, -, -, h16, -⟩, -⟩ := hI.rowsV
  refine ⟨ld hI hS hA (o := (vA m0, 24)) (by simp [objs]) (t := 8) (by simp) (by rw [hb]), ?_⟩
  rw [ld hI hS hA (o := (vA m0, 24)) (by simp [objs]) (t := 16) (by simp) (by rw [hb]),
    ProverAsm.Bus.X64.word_of_usizeAt h16, toNat_ofNat_lt h16.1]
  simp

/-- Where the runs' head at run `j` and the position `pos` goes. -/
@[expose] def Head (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (pos j : Nat) (st : MachineState) : Prop :=
  ∃ g, (AtR k S m0 k142 (QK R fullPairs index identity eq values m0) g st ∧ (g 60).toNat = pos) ∨
    (AtR k S m0 q116 (Q116 R fullPairs index identity eq values m0 j) g st ∧ (g 102).toNat = pos)

/-- **The runs' head**: no run left, the rest of the window one open run (to `k142`); else the
peeked run (`q116`). -/
theorem r103_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 r103 (QR R fullPairs index identity eq values m0 j) g st) :
    Eventually (step1 Host.exe) (Head (k := k) (S := S) R fullPairs index identity eq values m0 (g 102).toNat j) st := by
  obtain ⟨hB, hpos, T, hit, hpast, hmsg, hT⟩ := hA.p.2
  have hpk := peek_run hI hB.fin hit
  have hk : ∀ {st' : MachineState} {Sy : SState}, Match (r103.envAt k g st.data) Sy st'.data →
      Kept m0.dmem st'.data.dmem := fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  have hpos' : CmpOp.apply .ult .W64 (g 102) (g 35) = true := by rw [ult64, hB.hi]; simpa using hpos
  have hpkz : (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (peekV g) (peekV g)) (BitVec.ofNat 64 0)) =
      decide (peekV g = 0#64) := by rw [and64, eq64]; rfl
  obtain ⟨eQ, eN⟩ := rows_loads hI hS hA rfl hB.rows
  refine At2.walk hp hA (cuts := [r103.i, q116.i, k142.i, f923.i]) (jt := jt) w103
    ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the window's end: excluded
    have c2 := hc.2.1
    beta_reduce at c2
    simp only [SBool.eval, Sym.eval] at c2
    change (!CmpOp.apply .ult .W64 (g 102) (g 35)) = true at c2
    rw [hpos'] at c2; cases c2
  · have c2 := hc.2.1
    beta_reduce at c2
    simp only [SBool.eval, Sym.eval] at c2
    change (!CmpOp.apply .ult .W64 (g 102) (g 35)) = true at c2
    rw [hpos'] at c2; cases c2
  · -- no run left: one open run to the window's end
    have c3 := hc.2.1
    beta_reduce at c3
    change SBool.eval _ (.cmp .eq .W64 (.bin .and .W64 peekS peekS) (.lit 0)) = true at c3
    simp only [SBool.eval, Sym.eval] at c3
    rw [show Sym.eval (r103.envAt k g st.data) peekS = peekV g from peekS_eval, hpkz] at c3
    have hz : peekV g = 0#64 := of_decide_eq_true c3
    have hjl : j = identity.length := by
      rcases hpk with ⟨hl, hv⟩ | ⟨hl, -⟩
      · exact absurd (hv.symm.trans hz) (run_ne hI hl)
      · exact hl
    have hok := e103_142
    have ht := t103_142
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hl, hkp⟩ := ht
    have kv : ∀ j ∈ lbG ++ totG, gOf (σE w103.S1 k142 5 37) (r103.envAt k g st.data) j = g j :=
      fun j hj => by rw [keeps_eval hkp hj]; rfl
    have lv : ∀ (j : Nat) (T : Sym), (j, T) ∈ ([(60, .var 102), (42, .var 35), (62, .load 4 16 8),
        (37, .var 100), (38, peekS), (39, rows184), (43, .var 101), (48, doneS), (49, flag1S)] ++ run0) →
        gOf (σE w103.S1 k142 5 37) (r103.envAt k g st.data) j = T.eval (r103.envAt k g st.data) :=
      fun _ _ h => lkAll_eval hl h
    have g60 : (gOf (σE w103.S1 k142 5 37) (r103.envAt k g st.data) 60).toNat = (g 102).toNat := by
      rw [lv 60 (.var 102) (by simp)]; rfl
    have g42 : (gOf (σE w103.S1 k142 5 37) (r103.envAt k g st.data) 42).toNat = hi R fullPairs index := by
      rw [lv 42 (.var 35) (by simp)]; exact hB.hi
    refine .done _ ⟨_, .inl ⟨rstep (B := k142) hI hS hA rfl rfl (fun q hq => by simpa [r103, mkR, mkL, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq) ?_, g60⟩⟩
    refine ⟨lb_keep hB rfl (keeps_sub hkp (by decide)), by rw [lv 39 rows184 (by simp)]; show BinOp.apply .add .W64 (BitVec.ofNat 64 184) ((r103.envAt k g st.data).load 4 8 8) = _; rw [add64, eQ],
      by rw [lv 62 (.load 4 16 8) (by simp)]; exact eN, by rw [g60, g42]; exact hpos, by rw [g42],
      ⟨j, T, 0, fun h => by rw [g42] at h; omega, ?_, qf_keep hT rfl (keeps_sub hkp (by decide)),
        rs_zero fun j h1 h2 => by rw [lv j (.lit 0) (List.mem_append_right _ (run0_lookup j h1 h2))]; rfl⟩⟩
    rw [hmsg, g42, g60, openSum_stop le_rfl, hjl, List.drop_length, openSum_nil hpos]
    simp only [add4_eq, add_zero, zero_add, fR, SplitEq.sum]
  · -- run `j`: peeked
    have c3 := hc.1
    beta_reduce at c3
    change SBool.eval _ (.cmp .eq .W64 (.bin .and .W64 peekS peekS) (.lit 0)) = false at c3
    simp only [SBool.eval, Sym.eval] at c3
    rw [show Sym.eval (r103.envAt k g st.data) peekS = peekV g from peekS_eval, hpkz] at c3
    have hnz : peekV g ≠ 0#64 := of_decide_eq_false c3
    obtain ⟨hjl, hv⟩ : j < identity.length ∧ peekV g = pA m0 + BitVec.ofNat 64 (16 * j) := by
      rcases hpk with h | ⟨-, h⟩
      · exact h
      · exact absurd h hnz
    have hok := e103_116
    have ht := t103_116
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hl, hkp⟩ := ht
    have kv : ∀ j ∈ [100, 101, 102] ++ lbG ++ totG,
        gOf (σE w103.S2 q116 5 37) (r103.envAt k g st.data) j = g j := fun j hj => by rw [keeps_eval hkp hj]; rfl
    have g104 : gOf (σE w103.S2 q116 5 37) (r103.envAt k g st.data) 104 = pA m0 + BitVec.ofNat 64 (16 * j) := by
      rw [lkAll_eval hl (j := 104) (T := peekS) (by simp), peekS_eval]; exact hv
    have hf := fixed_next (env := r103.envAt k g st.data) hA.fixed rfl (edge_low hok)
    have hdrop : q116.rs.drop 5 = [(104, 16)] := rfl
    refine .done _ ⟨_, .inr ⟨rstep (B := q116) hI hS hA rfl rfl (fun q hq => by simpa [r103, mkR, mkL, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc hok
      (fresh_obj hI hS (hk hm) hf rfl rfl (by decide) (by decide) rfl (by
        rw [hdrop]; intro q hq; simp only [List.mem_singleton] at hq; subst hq
        exact ⟨by rw [g104]; exact run_obj hI hjl, by decide⟩))
      (fun q hq => by cases hq) ⟨lb_keep hB rfl (keeps_sub hkp (by decide)), by rw [kv 102 (by decide)]; exact hpos,
        T, hjl, g104, ?_, ?_, ?_, ?_, ?_, qf_keep hT rfl (keeps_sub hkp (by decide))⟩, by rw [kv 102 (by decide)]⟩⟩
    · rw [kv 101 (by decide), kv 100 (by decide)]; exact hit.2.2.1
    · rw [kv 101 (by decide), kv 100 (by decide)]
      intro h1
      rw [(hit.2.2.2 h1).1, Nat.min_eq_left (by omega)]
    · rw [lkAll_eval hl (j := 48) (T := doneS) (by simp), doneS_eval, kv 100 (by decide), kv 30 (by decide)]; rfl
    · rw [kv 102 (by decide)]; exact hpast
    · rw [kv 102 (by decide)]; exact hmsg

/-! ## The peeked run -/

/-- Run `j`'s start and end, loaded from region `r` of a cut whose region `r` is run `j`. -/
theorem ld_run (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {c : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 c Q g st) {r v : Nat} (hr : c.rs[r]? = some (v, 16)) {j : Nat} (hj : j < identity.length)
    (hv : g v = pA m0 + BitVec.ofNat 64 (16 * j)) :
    (c.envAt k g st.data).load r 0 8 = BitVec.ofNat 64 identity[j].1 ∧
      (c.envAt k g st.data).load r 8 8 = BitVec.ofNat 64 identity[j].2 := by
  have hn := runs_nw hI
  refine ⟨?_, ?_⟩
  · rw [ld hI hS hA (o := (pA m0, 16 * identity.length)) (by simp [objs]) (t := 16 * j) (by simp only; omega)
      (by rw [base_of hr, hv]; simp [off]), ProverAsm.Bus.X64.word_of_usizeAt (hI.runs.2 j hj).1]
  · rw [ld hI hS hA (o := (pA m0, 16 * identity.length)) (by simp [objs]) (t := 16 * j + 8) (by simp only; omega)
      (by rw [base_of hr, hv, addr_add]), w_end hI hj]

theorem start_lt (hI : Inp S R fullPairs identity eq values index m0) {j : Nat} (hj : j < identity.length) :
    identity[j].1 < 2 ^ 64 := (hI.runs.2 j hj).1.1

/-- **To the final store**: the totals the window's message. -/
theorem to923 (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtR k S m0 A Q g st) (hA0 : A.rs[0]? = some (17, 736)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 728))
    (hAl : A.labels = labs) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + f923.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A f923 4 Sy dirtyB = true) (hkp : keeps σ totG = true) {T : Msg} (hT : QF T g st.data)
    (he : rmsWindow R fullPairs identity eq values index = T) :
    AtR k S m0 f923 (QF (rmsWindow R fullPairs identity eq values index)) (gOf σ (A.envAt k g st.data)) st' := by
  refine rstep hI hS hA hA0 rfl hAd (List.mem_singleton_self _) hAl rfl rfl hm hpc hok (fresh2_none (by decide))
    (fun q hq => by cases hq) ?_
  rw [he]; exact qf_keep hT rfl hkp

/-- Where the peeked run `j` at the position `pos` goes. -/
@[expose] def Peeked (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (pos j : Nat) (st : MachineState) : Prop :=
  ∃ g, AtR k S m0 f923 (QF (rmsWindow R fullPairs identity eq values index)) g st ∨
    (AtR k S m0 r103 (QR R fullPairs index identity eq values m0 (j + 1)) g st ∧ pos ≤ (g 102).toNat) ∨
    (AtR k S m0 k142 (QK R fullPairs index identity eq values m0) g st ∧ (g 60).toNat = pos)

/-- **The peeked run**: covered from the position, its rows skipped (the runs' head, or the final
store at the window's end); else the open run up to its start (the blocks' loop). -/
theorem q116_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 q116 (Q116 R fullPairs index identity eq values m0 j) g st) :
    Eventually (step1 Host.exe) (Peeked (k := k) (S := S) R fullPairs index identity eq values m0 (g 102).toNat j) st := by
  obtain ⟨hB, hpos, T, hj, g104, c0, c1, g48, hpast, hmsg, hT⟩ := hA.p.2
  obtain ⟨eS, eE⟩ := ld_run hI hS hA (r := 5) rfl hj g104
  have hs := hI.sorted
  have hsl := ProverAsm.Bus.X64.FoldWindow.sorted_lt hs hj
  have hst := start_lt hI hj
  have hen := end_lt hI hj
  have hP : Past (g 102).toNat (identity.drop j) := ⟨sorted_drop hs j, hpast⟩
  have hd := drop_cons hj
  have hk : ∀ {st' : MachineState} {Sy : SState}, Match (q116.envAt k g st.data) Sy st'.data →
      Kept m0.dmem st'.data.dmem := fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  have e35 := hB.hi
  have ecov : SBool.eval (q116.envAt k g st.data) (.or (.cmp .ult .W64 (.load 5 0 8) (.var 102))
      (.cmp .eq .W64 (.load 5 0 8) (.var 102))) = decide (identity[j].1 ≤ (g 102).toNat) := by
    show (CmpOp.apply .ult .W64 ((q116.envAt k g st.data).load 5 0 8) (g 102) ||
      CmpOp.apply .eq .W64 ((q116.envAt k g st.data).load 5 0 8) (g 102)) = _
    rw [ult64, eq64, eS, toNat_ofNat_lt hst]
    by_cases h : identity[j].1 ≤ (g 102).toNat
    · rcases Nat.lt_or_ge identity[j].1 (g 102).toNat with h' | h'
      · simp [h, h']
      · have : BitVec.ofNat 64 identity[j].1 = g 102 := BitVec.eq_of_toNat_eq (by rw [toNat_ofNat_lt hst]; omega)
        simp [h, this]
    · have : BitVec.ofNat 64 identity[j].1 ≠ g 102 := fun h' => h (by rw [← h', toNat_ofNat_lt hst])
      simp [h, show ¬identity[j].1 < (g 102).toNat by omega, this]
  refine At2.walk hp hA (cuts := [r103.i, k142.i, f923.i]) (jt := jt) w116
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- covered to the window's end: the final store
    have c2 := hc.2.1
    beta_reduce at c2
    rw [ecov] at c2
    have hcov : identity[j].1 ≤ (g 102).toNat := of_decide_eq_true c2
    have c1' := hc.1
    beta_reduce at c1'
    change (!CmpOp.apply .ult .W64 ((minS (.var 35) (.load 5 8 8)).eval (q116.envAt k g st.data)) (g 35)) = true at c1'
    rw [ult64, minS_toNat] at c1'
    change (!decide (min (g 35).toNat ((q116.envAt k g st.data).load 5 8 8).toNat < (g 35).toNat)) = true at c1'
    rw [eE, toNat_ofNat_lt hen, e35] at c1'
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c1'
    have hend : hi R fullPairs index ≤ identity[j].2 := by omega
    exact .done _ ⟨_, .inl (to923 hI hS hA rfl (fun q hq => by simpa [q116, mkR, mkL, dirtyB] using hq) rfl hm hpc
      e116_923a t116_923 hT (by
        rw [hmsg, hd, openSum_in (hd ▸ hP) hpos hcov, Nat.min_eq_right hend, openSum_stop le_rfl, add4_eq, add_zero]))⟩
  · -- covered: the runs' head past the run
    have c2 := hc.2.1
    beta_reduce at c2
    rw [ecov] at c2
    have hcov : identity[j].1 ≤ (g 102).toNat := of_decide_eq_true c2
    have c1' := hc.1
    beta_reduce at c1'
    change (!CmpOp.apply .ult .W64 ((minS (.var 35) (.load 5 8 8)).eval (q116.envAt k g st.data)) (g 35)) = false at c1'
    rw [ult64, minS_toNat] at c1'
    change (!decide (min (g 35).toNat ((q116.envAt k g st.data).load 5 8 8).toNat < (g 35).toNat)) = false at c1'
    rw [eE, toNat_ofNat_lt hen, e35] at c1'
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1'
    have hend : identity[j].2 < hi R fullPairs index := by omega
    have hok := e116_103a
    have ht := t116_103
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hl, hkp⟩ := ht
    have g102 : (gOf (σE w116.S0 r103 5 37) (q116.envAt k g st.data) 102).toNat = identity[j].2 := by
      rw [lkAll_eval hl (j := 102) (T := minS (.var 35) (.load 5 8 8)) (by simp), minS_toNat]
      change min (g 35).toNat ((q116.envAt k g st.data).load 5 8 8).toNat = _
      rw [eE, toNat_ofNat_lt hen, e35]; omega
    have g101 : flag (gOf (σE w116.S0 r103 5 37) (q116.envAt k g st.data) 101) % 2 = 0 := by
      rw [lkAll_eval hl (j := 101) (T := .lit 0) (by simp)]; rfl
    have g100 : gOf (σE w116.S0 r103 5 37) (q116.envAt k g st.data) 100 = pA m0 + BitVec.ofNat 64 (16 * (j + 1)) := by
      rw [lkAll_eval hl (j := 100) (T := advS (.var 101) (.var 48) (.var 100)) (by simp), advS_eval]
      exact adv_run hI hB.fin hj c0 c1 g48
    refine .done _ ⟨_, .inr (.inl ⟨rstep (B := r103) hI hS hA rfl rfl (fun q hq => by simpa [q116, mkR, mkL, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq)
      ⟨lb_keep hB rfl (keeps_sub hkp (by decide)), by rw [g102]; exact hend, T, ⟨hj, by rw [g101]; decide,
        fun _ => g100, fun h => by rw [g101] at h; cases h⟩, by rw [g102]; exact pastJ_next hs hj le_rfl, ?_,
        qf_keep hT rfl (keeps_sub hkp (by decide))⟩, by rw [g102]; exact hpast _ (by rw [hd]; exact List.mem_cons_self ..)⟩)⟩
    rw [hmsg, g102, hd, openSum_in (hd ▸ hP) hpos hcov, Nat.min_eq_left hend.le]
  · -- excluded: a gap at the window's end
    have c2 := hc.2.2.1
    beta_reduce at c2
    rw [ecov] at c2
    have c3 := hc.2.1
    beta_reduce at c3
    change (!CmpOp.apply .ult .W64 (g 102) ((minS (.var 35) (.load 5 0 8)).eval (q116.envAt k g st.data))) = true at c3
    rw [ult64, minS_toNat] at c3
    change (!decide ((g 102).toNat < min (g 35).toNat ((q116.envAt k g st.data).load 5 0 8).toNat)) = true at c3
    rw [eS, toNat_ofNat_lt hst, e35] at c3
    have := of_decide_eq_false c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c3
    omega
  · have c2 := hc.2.2.1
    beta_reduce at c2
    rw [ecov] at c2
    have c3 := hc.2.1
    beta_reduce at c3
    change (!CmpOp.apply .ult .W64 (g 102) ((minS (.var 35) (.load 5 0 8)).eval (q116.envAt k g st.data))) = true at c3
    rw [ult64, minS_toNat] at c3
    change (!decide ((g 102).toNat < min (g 35).toNat ((q116.envAt k g st.data).load 5 0 8).toNat)) = true at c3
    rw [eS, toNat_ofNat_lt hst, e35] at c3
    have := of_decide_eq_false c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c3
    omega
  · -- a gap: the open run up to the run's start
    have c2 := hc.2.1
    beta_reduce at c2
    rw [ecov] at c2
    have hgap : (g 102).toNat < identity[j].1 := by have := of_decide_eq_false c2; omega
    have hok := e116_142
    have ht := t116_142
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hl, hkp⟩ := ht
    have lv : ∀ (j : Nat) (T : Sym), (j, T) ∈ ([(60, .var 102), (42, minS (.var 35) (.load 5 0 8)),
        (62, .load 4 16 8), (37, .var 100), (38, .ptr 5 0), (39, rows184), (43, .var 101), (48, .var 48),
        (49, flag1S)] ++ run0) →
        gOf (σE w116.S2 k142 5 37) (q116.envAt k g st.data) j = T.eval (q116.envAt k g st.data) :=
      fun _ _ h => lkAll_eval hl h
    obtain ⟨eQ, eN⟩ := rows_loads hI hS hA rfl hB.rows
    have g60 : (gOf (σE w116.S2 k142 5 37) (q116.envAt k g st.data) 60).toNat = (g 102).toNat := by
      rw [lv 60 (.var 102) (by simp)]; rfl
    have g42 : (gOf (σE w116.S2 k142 5 37) (q116.envAt k g st.data) 42).toNat =
        min (hi R fullPairs index) identity[j].1 := by
      rw [lv 42 (minS (.var 35) (.load 5 0 8)) (by simp), minS_toNat]
      change min (g 35).toNat ((q116.envAt k g st.data).load 5 0 8).toNat = _
      rw [eS, toNat_ofNat_lt hst, e35]
    have g38 : gOf (σE w116.S2 k142 5 37) (q116.envAt k g st.data) 38 = pA m0 + BitVec.ofNat 64 (16 * j) := by
      rw [lv 38 (.ptr 5 0) (by simp)]
      show (q116.envAt k g st.data).base 5 + BitVec.ofInt 64 0 = _
      rw [base_of (j := 104) (n := 16) rfl, g104, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hadv : advN (gOf (σE w116.S2 k142 5 37) (q116.envAt k g st.data) 43)
        (gOf (σE w116.S2 k142 5 37) (q116.envAt k g st.data) 48)
        (gOf (σE w116.S2 k142 5 37) (q116.envAt k g st.data) 37) = pA m0 + BitVec.ofNat 64 (16 * (j + 1)) := by
      rw [lv 43 (.var 101) (by simp), lv 48 (.var 48) (by simp), lv 37 (.var 100) (by simp)]
      exact adv_run hI hB.fin hj c0 c1 g48
    refine .done _ ⟨_, .inr (.inr ⟨rstep (B := k142) hI hS hA rfl rfl (fun q hq => by simpa [q116, mkR, mkL, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq)
      ⟨lb_keep hB rfl (keeps_sub hkp (by decide)), ?_, ?_, ?_, ?_, ⟨j, T, 0, ?_, ?_, qf_keep hT rfl (keeps_sub hkp (by decide)),
        rs_zero fun j h1 h2 => by rw [lv j (.lit 0) (List.mem_append_right _ (run0_lookup j h1 h2))]; rfl⟩⟩, g60⟩)⟩
    · rw [lv 39 rows184 (by simp)]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 184) ((q116.envAt k g st.data).load 4 8 8) = _
      rw [add64, eQ]
    · rw [lv 62 (.load 4 16 8) (by simp)]; exact eN
    · rw [g60, g42]; omega
    · rw [g42]; omega
    · intro _
      have f49 : flag (gOf (σE w116.S2 k142 5 37) (q116.envAt k g st.data) 49) % 2 = 1 := by
        rw [lv 49 flag1S (by simp), flag1S_eval]
      refine ⟨⟨hj.le, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩, ?_⟩
      · rw [f49]; decide
      · intro h; rw [f49] at h; cases h
      · rw [hadv, Nat.min_eq_left (by omega)]
      · rw [g38, ite_eq_left_of_eq_true _ _ (eq_true hj)]
      · rw [g42]; exact pastJ_gap hs hj (by omega)
    · rw [hmsg, g42, g60, hd, openSum_gap (hd ▸ hP) hpos (by omega), Nat.min_comm identity[j].1]
      simp only [add4_eq, zero_add, fR, SplitEq.sum, add_assoc]

end

end

end ProverAsm.Bus.X64.Rms
