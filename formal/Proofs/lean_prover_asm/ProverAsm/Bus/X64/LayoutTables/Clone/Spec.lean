module

public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.LayoutTables.Clone.Leaf
public import ProverAsm.Bus.X64.LayoutTables.Clone.LeafSteps
public import ProverAsm.Bus.X64.LayoutTables.Clone.InnerKeys
public import ProverAsm.Bus.X64.LayoutTables.Clone.InnerSteps

/-!
# `clone_subtree`: the contract

The cuts in the order the run meets them (`node`): the leaf's `lm` and `lb`, the leaf loop's four
per key, the internal node's `ie` to `ib`, the internal loop's seven per key. A leaf's cut holds at
height `0`, an internal node's at a positive height (`fact`). Each step goes to a later cut or ends
(`cut_step`), so the measure `μ` falls. `clone_at` proves the contract at each height from the
contract one below (the children's clones), `clone_subtree_spec` at every height.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverX64V3Clmul.Verifier.FieldEGlobal

@[expose] public section

/-- The cuts: `lm`, `lb`, the leaf loop's `ll`, `lk`, `lq`, `lc` from 2, `ie` to `ib` from 46, the
internal loop's `il`, `ik`, `iq`, `ic`, `iv`, `ir2`, `iy` from 51. -/
def node (j : Nat) : Cut2 :=
  if j = 0 then lm else if j = 1 then lb
  else if j < 46 then [ll, lk, lq, lc].getD ((j - 2) % 4) ll ((j - 2) / 4)
  else if j < 51 then [ie, ir, ia, im, ib].getD (j - 46) ie
  else [il, ik, iq, ic, iv, ir2, iy].getD ((j - 51) % 7) il ((j - 51) / 7)

/-- The facts at the cuts: a leaf's at height `0`, an internal node's at a positive height. -/
def fact [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) (n : Node)
    (j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  if j = 0 then fun g d => h = 0 ∧ Pm rt σ0 m0 0 g d
  else if j = 1 then fun g d => h = 0 ∧ Pb rt σ0 m0 0 g d
  else if j < 46 then
    let i := (j - 2) / 4
    fun g d => h = 0 ∧ [Pl rt σ0 m0 0 n i, Pk (leafK 0 n i) rt σ0 m0 n i, Pq (leafK 0 n i) rt σ0 m0 n i,
      Pc (leafK 0 n i) rt σ0 m0 n i].getD ((j - 2) % 4) (Pl rt σ0 m0 0 n i) g d
  else if j < 51 then
    fun g d => 0 < h ∧ [Pe rt σ0 m0 h, PC rt σ0 m0 h n (fun _ => []), PC rt σ0 m0 h n (fun _ => []),
      Pim rt σ0 m0 h n, Pib rt σ0 m0 h n].getD (j - 46) (Pe rt σ0 m0 h) g d
  else if j < 128 then
    let i := (j - 51) / 7
    fun g d => 0 < h ∧ [Pil rt σ0 m0 h n i, Pk (innerK h n i) rt σ0 m0 n i,
      Pq (innerK h n i) rt σ0 m0 n i, Pc (innerK h n i) rt σ0 m0 n i, Piv rt σ0 m0 h n i,
      Pch rt σ0 m0 h n i, Pch rt σ0 m0 h n i].getD ((j - 51) % 7) (Pil rt σ0 m0 h n i) g d
  else fun _ _ => False

/-- The measure: the cuts left. -/
def μ (j : Nat) (_ : Nat → BitVec 64) (_ : MachineData) : Nat := 128 - j

/-- **From cut `j`**, the run returns, stops, or reaches a cut of smaller measure. -/
def Next [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (h : Nat) (n : Node) (m0 : MachineData)
    (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' => Done rt S σ0 h n m0 st' ∨ ∃ j' g',
    At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (node j') (fact rt σ0 m0 h n j') g' st' (rtRel σ0.own) ∧
      μ j' g' st'.data < μ j g st.data) st

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData}

/-- A later cut `j'`, its fact `R ∧ P`. -/
theorem goTo {j j' : Nat} (hj : j < j') (hj' : j' < 128) {c : Cut2} {R : Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hn : node j' = c)
    (hf : fact rt σ0 m0 h n j' = fun g d => R ∧ P g d) (hR : R) {g : Nat → BitVec 64} {g' : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g' st' (rtRel σ0.own)) :
    ∃ j'' g'', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (node j'') (fact rt σ0 m0 h n j'') g'' st' (rtRel σ0.own) ∧
      μ j'' g'' st'.data < μ j g st.data := by
  have hA' : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c (fun g d => R ∧ P g d) g' st' (rtRel σ0.own) :=
    { hA with p := ⟨hR, hA.p⟩ }
  exact ⟨j', g', by rw [hn, hf]; exact hA', by unfold μ; omega⟩

/-- No cut past the table. -/
theorem fact_past {j : Nat} (hj : 128 ≤ j) (g : Nat → BitVec 64) (d : MachineData) :
    ¬fact rt σ0 m0 h n j g d := by
  simp [fact, show j ≠ 0 by omega, show j ≠ 1 by omega, show ¬j < 46 by omega, show ¬j < 51 by omega,
    show ¬j < 128 by omega]

/-- A cut past the source's eleven keys holds nowhere. -/
theorem pil_11 (hpre : ClonePre rt S σ0 h par n m0) {g : Nat → BitVec 64} {d : MachineData}
    (hP : Pil rt σ0 m0 h n 11 g d) : False := by
  have := (nodeAt_len (pre_parts hpre).2.2.2.2.2.1).1
  have := hP.2.1
  omega

/-- A leaf loop's cut past the source's eleven keys holds nowhere. -/
theorem pl_11 (hpre : ClonePre rt S σ0 h par n m0) {g : Nat → BitVec 64} {d : MachineData}
    (hP : Pl rt σ0 m0 0 n 11 g d) : False := by
  have := (nodeAt_len (pre_parts hpre).2.2.2.2.2.1).1
  have := hP.2.2.1
  omega

/-- **Each cut of the table** reaches the return, a stop, or a cut of smaller measure. -/
theorem cut_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr)
    (hIH : 0 < h → CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (node j) (fact rt σ0 m0 h n j) g st (rtRel σ0.own)) :
    Next k rt S σ0 h n m0 j g st := by
  have hS : 192 ≤ S := by unfold cloneStack at hSr; omega
  have hSr' : Sr + 192 ≤ S := by unfold cloneStack at hSr; omega
  unfold Next
  match j, hA with
  | 0, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) lm (fun g d => h = 0 ∧ Pm rt σ0 m0 0 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lm_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 1) (by norm_num) (by norm_num) rfl rfl rfl h')
  | 1, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) lb (fun g d => h = 0 ∧ Pb rt σ0 m0 0 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lb_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo
        (j' := 2) (by norm_num) (by norm_num) rfl rfl rfl h'
  | 2, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 0) (fun g d => h = 0 ∧ Pl rt σ0 m0 0 n 0 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (ll0_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun h' => h'.elim
        (fun ⟨_, h'⟩ => goTo (j' := 6) (by norm_num) (by norm_num) rfl rfl rfl h') fun ⟨_, h'⟩ => goTo (j' := 3)
            (by norm_num) (by norm_num) rfl rfl rfl h'
  | 3, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 0)
        (fun g d => h = 0 ∧ Pk (leafK 0 n 0) rt σ0 m0 n 0 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lk0_step hp { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo (j' := 4)
        (by norm_num) (by norm_num) rfl rfl rfl h'
  | 4, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 0)
        (fun g d => h = 0 ∧ Pq (leafK 0 n 0) rt σ0 m0 n 0 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lq0_step hp hcpy hSr' hpre { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 5) (by norm_num) (by norm_num) rfl rfl rfl h')
  | 5, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 0)
        (fun g d => h = 0 ∧ Pc (leafK 0 n 0) rt σ0 m0 n 0 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lc0_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo
        (j' := 6) (by norm_num) (by norm_num) rfl rfl rfl h'
  | 6, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 1) (fun g d => h = 0 ∧ Pl rt σ0 m0 0 n 1 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (ll1_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun h' => h'.elim
        (fun ⟨_, h'⟩ => goTo (j' := 10) (by norm_num) (by norm_num) rfl rfl rfl h') fun ⟨_, h'⟩ => goTo (j' := 7)
            (by norm_num) (by norm_num) rfl rfl rfl h'
  | 7, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 1)
        (fun g d => h = 0 ∧ Pk (leafK 0 n 1) rt σ0 m0 n 1 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lk1_step hp { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo (j' := 8)
        (by norm_num) (by norm_num) rfl rfl rfl h'
  | 8, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 1)
        (fun g d => h = 0 ∧ Pq (leafK 0 n 1) rt σ0 m0 n 1 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lq1_step hp hcpy hSr' hpre { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 9) (by norm_num) (by norm_num) rfl rfl rfl h')
  | 9, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 1)
        (fun g d => h = 0 ∧ Pc (leafK 0 n 1) rt σ0 m0 n 1 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lc1_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo
        (j' := 10) (by norm_num) (by norm_num) rfl rfl rfl h'
  | 10, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 2) (fun g d => h = 0 ∧ Pl rt σ0 m0 0 n 2 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (ll2_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun h' => h'.elim
        (fun ⟨_, h'⟩ => goTo (j' := 14) (by norm_num) (by norm_num) rfl rfl rfl h') fun ⟨_, h'⟩ => goTo (j' := 11)
            (by norm_num) (by norm_num) rfl rfl rfl h'
  | 11, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 2)
        (fun g d => h = 0 ∧ Pk (leafK 0 n 2) rt σ0 m0 n 2 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lk2_step hp { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo (j' := 12)
        (by norm_num) (by norm_num) rfl rfl rfl h'
  | 12, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 2)
        (fun g d => h = 0 ∧ Pq (leafK 0 n 2) rt σ0 m0 n 2 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lq2_step hp hcpy hSr' hpre { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 13) (by norm_num) (by norm_num) rfl rfl rfl h')
  | 13, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 2)
        (fun g d => h = 0 ∧ Pc (leafK 0 n 2) rt σ0 m0 n 2 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lc2_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo
        (j' := 14) (by norm_num) (by norm_num) rfl rfl rfl h'
  | 14, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 3) (fun g d => h = 0 ∧ Pl rt σ0 m0 0 n 3 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (ll3_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun h' => h'.elim
        (fun ⟨_, h'⟩ => goTo (j' := 18) (by norm_num) (by norm_num) rfl rfl rfl h') fun ⟨_, h'⟩ => goTo (j' := 15)
            (by norm_num) (by norm_num) rfl rfl rfl h'
  | 15, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 3)
        (fun g d => h = 0 ∧ Pk (leafK 0 n 3) rt σ0 m0 n 3 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lk3_step hp { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo (j' := 16)
        (by norm_num) (by norm_num) rfl rfl rfl h'
  | 16, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 3)
        (fun g d => h = 0 ∧ Pq (leafK 0 n 3) rt σ0 m0 n 3 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lq3_step hp hcpy hSr' hpre { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 17) (by norm_num) (by norm_num) rfl rfl rfl h')
  | 17, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 3)
        (fun g d => h = 0 ∧ Pc (leafK 0 n 3) rt σ0 m0 n 3 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lc3_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo
        (j' := 18) (by norm_num) (by norm_num) rfl rfl rfl h'
  | 18, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 4) (fun g d => h = 0 ∧ Pl rt σ0 m0 0 n 4 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (ll4_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun h' => h'.elim
        (fun ⟨_, h'⟩ => goTo (j' := 22) (by norm_num) (by norm_num) rfl rfl rfl h') fun ⟨_, h'⟩ => goTo (j' := 19)
            (by norm_num) (by norm_num) rfl rfl rfl h'
  | 19, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 4)
        (fun g d => h = 0 ∧ Pk (leafK 0 n 4) rt σ0 m0 n 4 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lk4_step hp { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo (j' := 20)
        (by norm_num) (by norm_num) rfl rfl rfl h'
  | 20, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 4)
        (fun g d => h = 0 ∧ Pq (leafK 0 n 4) rt σ0 m0 n 4 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lq4_step hp hcpy hSr' hpre { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 21) (by norm_num) (by norm_num) rfl rfl rfl h')
  | 21, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 4)
        (fun g d => h = 0 ∧ Pc (leafK 0 n 4) rt σ0 m0 n 4 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lc4_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo
        (j' := 22) (by norm_num) (by norm_num) rfl rfl rfl h'
  | 22, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 5) (fun g d => h = 0 ∧ Pl rt σ0 m0 0 n 5 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (ll5_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun h' => h'.elim
        (fun ⟨_, h'⟩ => goTo (j' := 26) (by norm_num) (by norm_num) rfl rfl rfl h') fun ⟨_, h'⟩ => goTo (j' := 23)
            (by norm_num) (by norm_num) rfl rfl rfl h'
  | 23, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 5)
        (fun g d => h = 0 ∧ Pk (leafK 0 n 5) rt σ0 m0 n 5 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lk5_step hp { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo (j' := 24)
        (by norm_num) (by norm_num) rfl rfl rfl h'
  | 24, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 5)
        (fun g d => h = 0 ∧ Pq (leafK 0 n 5) rt σ0 m0 n 5 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lq5_step hp hcpy hSr' hpre { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 25) (by norm_num) (by norm_num) rfl rfl rfl h')
  | 25, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 5)
        (fun g d => h = 0 ∧ Pc (leafK 0 n 5) rt σ0 m0 n 5 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lc5_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo
        (j' := 26) (by norm_num) (by norm_num) rfl rfl rfl h'
  | 26, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 6) (fun g d => h = 0 ∧ Pl rt σ0 m0 0 n 6 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (ll6_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun h' => h'.elim
        (fun ⟨_, h'⟩ => goTo (j' := 30) (by norm_num) (by norm_num) rfl rfl rfl h') fun ⟨_, h'⟩ => goTo (j' := 27)
            (by norm_num) (by norm_num) rfl rfl rfl h'
  | 27, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 6)
        (fun g d => h = 0 ∧ Pk (leafK 0 n 6) rt σ0 m0 n 6 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lk6_step hp { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo (j' := 28)
        (by norm_num) (by norm_num) rfl rfl rfl h'
  | 28, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 6)
        (fun g d => h = 0 ∧ Pq (leafK 0 n 6) rt σ0 m0 n 6 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lq6_step hp hcpy hSr' hpre { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 29) (by norm_num) (by norm_num) rfl rfl rfl h')
  | 29, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 6)
        (fun g d => h = 0 ∧ Pc (leafK 0 n 6) rt σ0 m0 n 6 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lc6_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo
        (j' := 30) (by norm_num) (by norm_num) rfl rfl rfl h'
  | 30, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 7) (fun g d => h = 0 ∧ Pl rt σ0 m0 0 n 7 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (ll7_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun h' => h'.elim
        (fun ⟨_, h'⟩ => goTo (j' := 34) (by norm_num) (by norm_num) rfl rfl rfl h') fun ⟨_, h'⟩ => goTo (j' := 31)
            (by norm_num) (by norm_num) rfl rfl rfl h'
  | 31, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 7)
        (fun g d => h = 0 ∧ Pk (leafK 0 n 7) rt σ0 m0 n 7 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lk7_step hp { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo (j' := 32)
        (by norm_num) (by norm_num) rfl rfl rfl h'
  | 32, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 7)
        (fun g d => h = 0 ∧ Pq (leafK 0 n 7) rt σ0 m0 n 7 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lq7_step hp hcpy hSr' hpre { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 33) (by norm_num) (by norm_num) rfl rfl rfl h')
  | 33, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 7)
        (fun g d => h = 0 ∧ Pc (leafK 0 n 7) rt σ0 m0 n 7 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lc7_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo
        (j' := 34) (by norm_num) (by norm_num) rfl rfl rfl h'
  | 34, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 8) (fun g d => h = 0 ∧ Pl rt σ0 m0 0 n 8 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (ll8_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun h' => h'.elim
        (fun ⟨_, h'⟩ => goTo (j' := 38) (by norm_num) (by norm_num) rfl rfl rfl h') fun ⟨_, h'⟩ => goTo (j' := 35)
            (by norm_num) (by norm_num) rfl rfl rfl h'
  | 35, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 8)
        (fun g d => h = 0 ∧ Pk (leafK 0 n 8) rt σ0 m0 n 8 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lk8_step hp { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo (j' := 36)
        (by norm_num) (by norm_num) rfl rfl rfl h'
  | 36, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 8)
        (fun g d => h = 0 ∧ Pq (leafK 0 n 8) rt σ0 m0 n 8 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lq8_step hp hcpy hSr' hpre { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 37) (by norm_num) (by norm_num) rfl rfl rfl h')
  | 37, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 8)
        (fun g d => h = 0 ∧ Pc (leafK 0 n 8) rt σ0 m0 n 8 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lc8_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo
        (j' := 38) (by norm_num) (by norm_num) rfl rfl rfl h'
  | 38, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 9) (fun g d => h = 0 ∧ Pl rt σ0 m0 0 n 9 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (ll9_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun h' => h'.elim
        (fun ⟨_, h'⟩ => goTo (j' := 42) (by norm_num) (by norm_num) rfl rfl rfl h') fun ⟨_, h'⟩ => goTo (j' := 39)
            (by norm_num) (by norm_num) rfl rfl rfl h'
  | 39, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 9)
        (fun g d => h = 0 ∧ Pk (leafK 0 n 9) rt σ0 m0 n 9 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lk9_step hp { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo (j' := 40)
        (by norm_num) (by norm_num) rfl rfl rfl h'
  | 40, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 9)
        (fun g d => h = 0 ∧ Pq (leafK 0 n 9) rt σ0 m0 n 9 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lq9_step hp hcpy hSr' hpre { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 41) (by norm_num) (by norm_num) rfl rfl rfl h')
  | 41, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 9)
        (fun g d => h = 0 ∧ Pc (leafK 0 n 9) rt σ0 m0 n 9 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lc9_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo
        (j' := 42) (by norm_num) (by norm_num) rfl rfl rfl h'
  | 42, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 10) (fun g d => h = 0 ∧ Pl rt σ0 m0 0 n 10 g d) g st
        (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (ll10_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun h' => h'.elim
        (fun ⟨_, h'⟩ => (pl_11 hpre h'.p).elim) fun ⟨_, h'⟩ => goTo (j' := 43) (by norm_num)
            (by norm_num) rfl rfl rfl h'
  | 43, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk 10)
        (fun g d => h = 0 ∧ Pk (leafK 0 n 10) rt σ0 m0 n 10 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lk10_step hp { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo (j' := 44)
        (by norm_num) (by norm_num) rfl rfl rfl h'
  | 44, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq 10)
        (fun g d => h = 0 ∧ Pq (leafK 0 n 10) rt σ0 m0 n 10 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lq10_step hp hcpy hSr' hpre { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 45) (by norm_num) (by norm_num) rfl rfl rfl h')
  | 45, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc 10)
        (fun g d => h = 0 ∧ Pc (leafK 0 n 10) rt σ0 m0 n 10 g d) g st (rtRel σ0.own) := hA
    obtain ⟨rfl, -⟩ := hA.p
    exact Eventually.mono (lc10_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ =>
        (pl_11 hpre h'.p).elim
  | 46, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) ie (fun g d => 0 < h ∧ Pe rt σ0 m0 h g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ie_step hp (hIH hh) hSr hpre { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 47) (by norm_num) (by norm_num) rfl rfl hh h')
  | 47, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) ir
        (fun g d => 0 < h ∧ PC rt σ0 m0 h n (fun _ => []) g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ir_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 48) (by norm_num) (by norm_num) rfl rfl hh h')
  | 48, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) ia
        (fun g d => 0 < h ∧ PC rt σ0 m0 h n (fun _ => []) g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ia_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 49) (by norm_num) (by norm_num) rfl rfl hh h')
  | 49, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) im (fun g d => 0 < h ∧ Pim rt σ0 m0 h n g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (im_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 50) (by norm_num) (by norm_num) rfl rfl hh h')
  | 50, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) ib (fun g d => 0 < h ∧ Pib rt σ0 m0 h n g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ib_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.imp id fun ⟨_, h'⟩ => goTo
        (j' := 51) (by norm_num) (by norm_num) rfl rfl hh h'
  | 51, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 0) (fun g d => 0 < h ∧ Pil rt σ0 m0 h n 0 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (il0_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => .inr
        (h'.elim (fun ⟨_, h'⟩ => goTo (j' := 55) (by norm_num) (by norm_num) rfl rfl hh h') fun ⟨_, h'⟩ => goTo
            (j' := 52) (by norm_num) (by norm_num) rfl rfl hh h')
  | 52, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 0)
        (fun g d => 0 < h ∧ Pk (innerK h n 0) rt σ0 m0 n 0 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ik0_step hp { hA with p := hA.p.2 }) fun _ h' => h'.elim (fun h' => .inl (.inr h')) fun
        ⟨_, h'⟩ => .inr (goTo (j' := 53) (by norm_num) (by norm_num) rfl rfl hh h')
  | 53, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 0)
        (fun g d => 0 < h ∧ Pq (innerK h n 0) rt σ0 m0 n 0 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iq0_step hp hcpy hSr' hpre hh { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 54) (by norm_num) (by norm_num) rfl rfl hh h')
  | 54, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 0)
        (fun g d => 0 < h ∧ Pc (innerK h n 0) rt σ0 m0 n 0 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ic0_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 55) (by norm_num) (by norm_num) rfl rfl hh h')
  | 55, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 0) (fun g d => 0 < h ∧ Piv rt σ0 m0 h n 0 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iv0_step hp (hIH hh) hSr hpre { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 56) (by norm_num) (by norm_num) rfl rfl hh h')
  | 56, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 0) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 0 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ir20_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 57) (by norm_num) (by norm_num) rfl rfl hh h')
  | 57, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 0) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 0 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iy0_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun h' => h'.imp id
            (fun ⟨_, h'⟩ => goTo (j' := 58) (by norm_num) (by norm_num) rfl rfl hh h')
  | 58, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 1) (fun g d => 0 < h ∧ Pil rt σ0 m0 h n 1 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (il1_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => .inr
        (h'.elim (fun ⟨_, h'⟩ => goTo (j' := 62) (by norm_num) (by norm_num) rfl rfl hh h') fun ⟨_, h'⟩ => goTo
            (j' := 59) (by norm_num) (by norm_num) rfl rfl hh h')
  | 59, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 1)
        (fun g d => 0 < h ∧ Pk (innerK h n 1) rt σ0 m0 n 1 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ik1_step hp { hA with p := hA.p.2 }) fun _ h' => h'.elim (fun h' => .inl (.inr h')) fun
        ⟨_, h'⟩ => .inr (goTo (j' := 60) (by norm_num) (by norm_num) rfl rfl hh h')
  | 60, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 1)
        (fun g d => 0 < h ∧ Pq (innerK h n 1) rt σ0 m0 n 1 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iq1_step hp hcpy hSr' hpre hh { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 61) (by norm_num) (by norm_num) rfl rfl hh h')
  | 61, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 1)
        (fun g d => 0 < h ∧ Pc (innerK h n 1) rt σ0 m0 n 1 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ic1_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 62) (by norm_num) (by norm_num) rfl rfl hh h')
  | 62, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 1) (fun g d => 0 < h ∧ Piv rt σ0 m0 h n 1 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iv1_step hp (hIH hh) hSr hpre { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 63) (by norm_num) (by norm_num) rfl rfl hh h')
  | 63, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 1) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 1 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ir21_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 64) (by norm_num) (by norm_num) rfl rfl hh h')
  | 64, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 1) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 1 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iy1_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun h' => h'.imp id
            (fun ⟨_, h'⟩ => goTo (j' := 65) (by norm_num) (by norm_num) rfl rfl hh h')
  | 65, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 2) (fun g d => 0 < h ∧ Pil rt σ0 m0 h n 2 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (il2_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => .inr
        (h'.elim (fun ⟨_, h'⟩ => goTo (j' := 69) (by norm_num) (by norm_num) rfl rfl hh h') fun ⟨_, h'⟩ => goTo
            (j' := 66) (by norm_num) (by norm_num) rfl rfl hh h')
  | 66, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 2)
        (fun g d => 0 < h ∧ Pk (innerK h n 2) rt σ0 m0 n 2 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ik2_step hp { hA with p := hA.p.2 }) fun _ h' => h'.elim (fun h' => .inl (.inr h')) fun
        ⟨_, h'⟩ => .inr (goTo (j' := 67) (by norm_num) (by norm_num) rfl rfl hh h')
  | 67, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 2)
        (fun g d => 0 < h ∧ Pq (innerK h n 2) rt σ0 m0 n 2 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iq2_step hp hcpy hSr' hpre hh { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 68) (by norm_num) (by norm_num) rfl rfl hh h')
  | 68, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 2)
        (fun g d => 0 < h ∧ Pc (innerK h n 2) rt σ0 m0 n 2 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ic2_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 69) (by norm_num) (by norm_num) rfl rfl hh h')
  | 69, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 2) (fun g d => 0 < h ∧ Piv rt σ0 m0 h n 2 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iv2_step hp (hIH hh) hSr hpre { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 70) (by norm_num) (by norm_num) rfl rfl hh h')
  | 70, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 2) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 2 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ir22_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 71) (by norm_num) (by norm_num) rfl rfl hh h')
  | 71, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 2) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 2 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iy2_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun h' => h'.imp id
            (fun ⟨_, h'⟩ => goTo (j' := 72) (by norm_num) (by norm_num) rfl rfl hh h')
  | 72, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 3) (fun g d => 0 < h ∧ Pil rt σ0 m0 h n 3 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (il3_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => .inr
        (h'.elim (fun ⟨_, h'⟩ => goTo (j' := 76) (by norm_num) (by norm_num) rfl rfl hh h') fun ⟨_, h'⟩ => goTo
            (j' := 73) (by norm_num) (by norm_num) rfl rfl hh h')
  | 73, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 3)
        (fun g d => 0 < h ∧ Pk (innerK h n 3) rt σ0 m0 n 3 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ik3_step hp { hA with p := hA.p.2 }) fun _ h' => h'.elim (fun h' => .inl (.inr h')) fun
        ⟨_, h'⟩ => .inr (goTo (j' := 74) (by norm_num) (by norm_num) rfl rfl hh h')
  | 74, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 3)
        (fun g d => 0 < h ∧ Pq (innerK h n 3) rt σ0 m0 n 3 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iq3_step hp hcpy hSr' hpre hh { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 75) (by norm_num) (by norm_num) rfl rfl hh h')
  | 75, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 3)
        (fun g d => 0 < h ∧ Pc (innerK h n 3) rt σ0 m0 n 3 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ic3_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 76) (by norm_num) (by norm_num) rfl rfl hh h')
  | 76, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 3) (fun g d => 0 < h ∧ Piv rt σ0 m0 h n 3 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iv3_step hp (hIH hh) hSr hpre { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 77) (by norm_num) (by norm_num) rfl rfl hh h')
  | 77, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 3) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 3 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ir23_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 78) (by norm_num) (by norm_num) rfl rfl hh h')
  | 78, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 3) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 3 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iy3_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun h' => h'.imp id
            (fun ⟨_, h'⟩ => goTo (j' := 79) (by norm_num) (by norm_num) rfl rfl hh h')
  | 79, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 4) (fun g d => 0 < h ∧ Pil rt σ0 m0 h n 4 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (il4_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => .inr
        (h'.elim (fun ⟨_, h'⟩ => goTo (j' := 83) (by norm_num) (by norm_num) rfl rfl hh h') fun ⟨_, h'⟩ => goTo
            (j' := 80) (by norm_num) (by norm_num) rfl rfl hh h')
  | 80, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 4)
        (fun g d => 0 < h ∧ Pk (innerK h n 4) rt σ0 m0 n 4 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ik4_step hp { hA with p := hA.p.2 }) fun _ h' => h'.elim (fun h' => .inl (.inr h')) fun
        ⟨_, h'⟩ => .inr (goTo (j' := 81) (by norm_num) (by norm_num) rfl rfl hh h')
  | 81, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 4)
        (fun g d => 0 < h ∧ Pq (innerK h n 4) rt σ0 m0 n 4 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iq4_step hp hcpy hSr' hpre hh { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 82) (by norm_num) (by norm_num) rfl rfl hh h')
  | 82, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 4)
        (fun g d => 0 < h ∧ Pc (innerK h n 4) rt σ0 m0 n 4 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ic4_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 83) (by norm_num) (by norm_num) rfl rfl hh h')
  | 83, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 4) (fun g d => 0 < h ∧ Piv rt σ0 m0 h n 4 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iv4_step hp (hIH hh) hSr hpre { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 84) (by norm_num) (by norm_num) rfl rfl hh h')
  | 84, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 4) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 4 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ir24_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 85) (by norm_num) (by norm_num) rfl rfl hh h')
  | 85, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 4) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 4 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iy4_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun h' => h'.imp id
            (fun ⟨_, h'⟩ => goTo (j' := 86) (by norm_num) (by norm_num) rfl rfl hh h')
  | 86, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 5) (fun g d => 0 < h ∧ Pil rt σ0 m0 h n 5 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (il5_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => .inr
        (h'.elim (fun ⟨_, h'⟩ => goTo (j' := 90) (by norm_num) (by norm_num) rfl rfl hh h') fun ⟨_, h'⟩ => goTo
            (j' := 87) (by norm_num) (by norm_num) rfl rfl hh h')
  | 87, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 5)
        (fun g d => 0 < h ∧ Pk (innerK h n 5) rt σ0 m0 n 5 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ik5_step hp { hA with p := hA.p.2 }) fun _ h' => h'.elim (fun h' => .inl (.inr h')) fun
        ⟨_, h'⟩ => .inr (goTo (j' := 88) (by norm_num) (by norm_num) rfl rfl hh h')
  | 88, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 5)
        (fun g d => 0 < h ∧ Pq (innerK h n 5) rt σ0 m0 n 5 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iq5_step hp hcpy hSr' hpre hh { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 89) (by norm_num) (by norm_num) rfl rfl hh h')
  | 89, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 5)
        (fun g d => 0 < h ∧ Pc (innerK h n 5) rt σ0 m0 n 5 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ic5_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 90) (by norm_num) (by norm_num) rfl rfl hh h')
  | 90, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 5) (fun g d => 0 < h ∧ Piv rt σ0 m0 h n 5 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iv5_step hp (hIH hh) hSr hpre { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 91) (by norm_num) (by norm_num) rfl rfl hh h')
  | 91, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 5) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 5 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ir25_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 92) (by norm_num) (by norm_num) rfl rfl hh h')
  | 92, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 5) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 5 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iy5_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun h' => h'.imp id
            (fun ⟨_, h'⟩ => goTo (j' := 93) (by norm_num) (by norm_num) rfl rfl hh h')
  | 93, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 6) (fun g d => 0 < h ∧ Pil rt σ0 m0 h n 6 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (il6_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => .inr
        (h'.elim (fun ⟨_, h'⟩ => goTo (j' := 97) (by norm_num) (by norm_num) rfl rfl hh h') fun ⟨_, h'⟩ => goTo
            (j' := 94) (by norm_num) (by norm_num) rfl rfl hh h')
  | 94, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 6)
        (fun g d => 0 < h ∧ Pk (innerK h n 6) rt σ0 m0 n 6 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ik6_step hp { hA with p := hA.p.2 }) fun _ h' => h'.elim (fun h' => .inl (.inr h')) fun
        ⟨_, h'⟩ => .inr (goTo (j' := 95) (by norm_num) (by norm_num) rfl rfl hh h')
  | 95, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 6)
        (fun g d => 0 < h ∧ Pq (innerK h n 6) rt σ0 m0 n 6 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iq6_step hp hcpy hSr' hpre hh { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 96) (by norm_num) (by norm_num) rfl rfl hh h')
  | 96, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 6)
        (fun g d => 0 < h ∧ Pc (innerK h n 6) rt σ0 m0 n 6 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ic6_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 97) (by norm_num) (by norm_num) rfl rfl hh h')
  | 97, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 6) (fun g d => 0 < h ∧ Piv rt σ0 m0 h n 6 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iv6_step hp (hIH hh) hSr hpre { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 98) (by norm_num) (by norm_num) rfl rfl hh h')
  | 98, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 6) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 6 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ir26_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 99) (by norm_num) (by norm_num) rfl rfl hh h')
  | 99, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 6) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 6 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iy6_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun h' => h'.imp id
            (fun ⟨_, h'⟩ => goTo (j' := 100) (by norm_num) (by norm_num) rfl rfl hh h')
  | 100, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 7) (fun g d => 0 < h ∧ Pil rt σ0 m0 h n 7 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (il7_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => .inr
        (h'.elim (fun ⟨_, h'⟩ => goTo (j' := 104) (by norm_num) (by norm_num) rfl rfl hh h') fun ⟨_, h'⟩ => goTo
            (j' := 101) (by norm_num) (by norm_num) rfl rfl hh h')
  | 101, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 7)
        (fun g d => 0 < h ∧ Pk (innerK h n 7) rt σ0 m0 n 7 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ik7_step hp { hA with p := hA.p.2 }) fun _ h' => h'.elim (fun h' => .inl (.inr h')) fun
        ⟨_, h'⟩ => .inr (goTo (j' := 102) (by norm_num) (by norm_num) rfl rfl hh h')
  | 102, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 7)
        (fun g d => 0 < h ∧ Pq (innerK h n 7) rt σ0 m0 n 7 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iq7_step hp hcpy hSr' hpre hh { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 103) (by norm_num) (by norm_num) rfl rfl hh h')
  | 103, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 7)
        (fun g d => 0 < h ∧ Pc (innerK h n 7) rt σ0 m0 n 7 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ic7_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 104) (by norm_num) (by norm_num) rfl rfl hh h')
  | 104, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 7) (fun g d => 0 < h ∧ Piv rt σ0 m0 h n 7 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iv7_step hp (hIH hh) hSr hpre { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 105) (by norm_num) (by norm_num) rfl rfl hh h')
  | 105, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 7) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 7 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ir27_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 106) (by norm_num) (by norm_num) rfl rfl hh h')
  | 106, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 7) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 7 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iy7_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun h' => h'.imp id
            (fun ⟨_, h'⟩ => goTo (j' := 107) (by norm_num) (by norm_num) rfl rfl hh h')
  | 107, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 8) (fun g d => 0 < h ∧ Pil rt σ0 m0 h n 8 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (il8_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => .inr
        (h'.elim (fun ⟨_, h'⟩ => goTo (j' := 111) (by norm_num) (by norm_num) rfl rfl hh h') fun ⟨_, h'⟩ => goTo
            (j' := 108) (by norm_num) (by norm_num) rfl rfl hh h')
  | 108, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 8)
        (fun g d => 0 < h ∧ Pk (innerK h n 8) rt σ0 m0 n 8 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ik8_step hp { hA with p := hA.p.2 }) fun _ h' => h'.elim (fun h' => .inl (.inr h')) fun
        ⟨_, h'⟩ => .inr (goTo (j' := 109) (by norm_num) (by norm_num) rfl rfl hh h')
  | 109, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 8)
        (fun g d => 0 < h ∧ Pq (innerK h n 8) rt σ0 m0 n 8 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iq8_step hp hcpy hSr' hpre hh { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 110) (by norm_num) (by norm_num) rfl rfl hh h')
  | 110, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 8)
        (fun g d => 0 < h ∧ Pc (innerK h n 8) rt σ0 m0 n 8 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ic8_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 111) (by norm_num) (by norm_num) rfl rfl hh h')
  | 111, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 8) (fun g d => 0 < h ∧ Piv rt σ0 m0 h n 8 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iv8_step hp (hIH hh) hSr hpre { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 112) (by norm_num) (by norm_num) rfl rfl hh h')
  | 112, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 8) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 8 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ir28_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 113) (by norm_num) (by norm_num) rfl rfl hh h')
  | 113, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 8) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 8 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iy8_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun h' => h'.imp id
            (fun ⟨_, h'⟩ => goTo (j' := 114) (by norm_num) (by norm_num) rfl rfl hh h')
  | 114, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 9) (fun g d => 0 < h ∧ Pil rt σ0 m0 h n 9 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (il9_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => .inr
        (h'.elim (fun ⟨_, h'⟩ => goTo (j' := 118) (by norm_num) (by norm_num) rfl rfl hh h') fun ⟨_, h'⟩ => goTo
            (j' := 115) (by norm_num) (by norm_num) rfl rfl hh h')
  | 115, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 9)
        (fun g d => 0 < h ∧ Pk (innerK h n 9) rt σ0 m0 n 9 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ik9_step hp { hA with p := hA.p.2 }) fun _ h' => h'.elim (fun h' => .inl (.inr h')) fun
        ⟨_, h'⟩ => .inr (goTo (j' := 116) (by norm_num) (by norm_num) rfl rfl hh h')
  | 116, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 9)
        (fun g d => 0 < h ∧ Pq (innerK h n 9) rt σ0 m0 n 9 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iq9_step hp hcpy hSr' hpre hh { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 117) (by norm_num) (by norm_num) rfl rfl hh h')
  | 117, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 9)
        (fun g d => 0 < h ∧ Pc (innerK h n 9) rt σ0 m0 n 9 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ic9_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 118) (by norm_num) (by norm_num) rfl rfl hh h')
  | 118, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 9) (fun g d => 0 < h ∧ Piv rt σ0 m0 h n 9 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iv9_step hp (hIH hh) hSr hpre { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 119) (by norm_num) (by norm_num) rfl rfl hh h')
  | 119, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 9) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 9 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ir29_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 120) (by norm_num) (by norm_num) rfl rfl hh h')
  | 120, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 9) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 9 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iy9_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun h' => h'.imp id
            (fun ⟨_, h'⟩ => goTo (j' := 121) (by norm_num) (by norm_num) rfl rfl hh h')
  | 121, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 10) (fun g d => 0 < h ∧ Pil rt σ0 m0 h n 10 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (il10_step hp hmal hSr' hpre { hA with p := hA.p.2 }) fun _ h' => .inr
        (h'.elim (fun ⟨_, h'⟩ => goTo (j' := 125) (by norm_num) (by norm_num) rfl rfl hh h') fun ⟨_, h'⟩ => goTo
            (j' := 122) (by norm_num) (by norm_num) rfl rfl hh h')
  | 122, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik 10)
        (fun g d => 0 < h ∧ Pk (innerK h n 10) rt σ0 m0 n 10 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ik10_step hp { hA with p := hA.p.2 }) fun _ h' => h'.elim (fun h' => .inl (.inr h')) fun
        ⟨_, h'⟩ => .inr (goTo (j' := 123) (by norm_num) (by norm_num) rfl rfl hh h')
  | 123, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iq 10)
        (fun g d => 0 < h ∧ Pq (innerK h n 10) rt σ0 m0 n 10 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iq10_step hp hcpy hSr' hpre hh { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 124) (by norm_num) (by norm_num) rfl rfl hh h')
  | 124, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic 10)
        (fun g d => 0 < h ∧ Pc (innerK h n 10) rt σ0 m0 n 10 g d) g st (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ic10_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 125) (by norm_num) (by norm_num) rfl rfl hh h')
  | 125, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv 10) (fun g d => 0 < h ∧ Piv rt σ0 m0 h n 10 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iv10_step hp (hIH hh) hSr hpre { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun ⟨_, h'⟩ => .inr (goTo (j' := 126) (by norm_num) (by norm_num) rfl rfl hh h')
  | 126, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 10) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 10 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (ir210_step hp hpre hS { hA with p := hA.p.2 }) fun _ ⟨_, h'⟩ => .inr
        (goTo (j' := 127) (by norm_num) (by norm_num) rfl rfl hh h')
  | 127, hA =>
    have hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy 10) (fun g d => 0 < h ∧ Pch rt σ0 m0 h n 10 g d) g st
        (rtRel σ0.own) := hA
    have hh := hA.p.1
    exact Eventually.mono (iy10_step hp hpre hS { hA with p := hA.p.2 }) fun _ h' => h'.elim
        (fun h' => .inl (.inr h')) fun h' => h'.imp id (fun ⟨_, h'⟩ => (pil_11 hpre h'.p).elim)
  | j + 128, hA => exact absurd hA.p (fact_past (by omega) g st.data)

/-- **The contract at height `h`**, from the contract at `h - 1` for the children. -/
theorem clone_at (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr) (h : Nat)
    (hIH : 0 < h → CloneAt rt Sr (h - 1)) : CloneAt rt Sr h := by
  intro S σ0 par n hSr m0 hpre
  have hS : 192 ≤ S := by unfold cloneStack at hSr; omega
  have hSr' : Sr + 192 ≤ S := by unfold cloneStack at hSr; omega
  have hl : Kraken.label! cloneSubtreeLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hmal hSr' hpre) fun st h' => ?_
  rcases h' with ⟨g, hA⟩ | ⟨g, hA⟩
  · obtain ⟨-, rfl, -⟩ := hA.p
    exact Cfg.spec2 node (fun _ => Hp σ0 m0) (fact rt σ0 m0 0 n) μ
      (fun j g st hA => cut_step hp hmal hcpy hIH hSr hpre j g st hA)
      (j := 0) { hA with p := ⟨rfl, hA.p⟩ }
  · exact Cfg.spec2 node (fun _ => Hp σ0 m0) (fact rt σ0 m0 h n) μ
      (fun j g st hA => cut_step hp hmal hcpy hIH hSr hpre j g st hA)
      (j := 46) { hA with p := ⟨hA.p.2.1, hA.p⟩ }

/-- **`clone_subtree`'s contract**, with `malloc`'s and `memcpy`'s: by induction on the height. -/
theorem clone_subtree_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr) :
    CloneSubtreeSpec rt Sr := by
  have hall : ∀ h, CloneAt rt Sr h := fun h => by
    induction h with
    | zero => exact clone_at hp hmal hcpy 0 fun h0 => absurd h0 (by decide)
    | succ h ih => exact clone_at hp hmal hcpy (h + 1) fun _ => by simpa using ih
  exact fun S σ h par n => hall h S σ par n

end

end

#guard_axioms clone_subtree_spec

end ProverAsm.Bus.X64.LayoutTables.Clone
