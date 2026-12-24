module

public import ProverAsm.Heavy
public import ProverAsm.Commit.X64.RunLayers.Oct.Calls
public import ProverAsm.Commit.X64.RunLayers.Oct.Radix
public import ProverAsm.Commit.X64.RunLayers.Oct.Group
public import ProverAsm.Commit.X64.RunLayers.Oct.Loads
public import ProverAsm.Commit.X64.RunLayers.Oct.Stage1
public import ProverAsm.Commit.X64.RunLayers.Oct.Stage2
public import ProverAsm.Commit.X64.RunLayers.Oct.Stage3
public import ProverAsm.Commit.X64.RunLayers.Oct.Stage4
public import ProverAsm.Commit.X64.RunLayers.Oct.Stores
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS1982
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2937
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2045
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2102
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2183
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2200
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2349
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2238
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2360
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2411
public import ProverAsm.Commit.X64.RunLayers.Oct.TailStores

/-!
# The radix-8 closure's contract

`oct_spec`: the closure `s0` of `run_layers` (`ProverX64V3Clmul.Ntt.RunLayersClosure2.code`) meets
`OctSpec`, given `twiddle`'s and `memcpy`'s contracts. From the entry, the calls, `radix8`'s words
and the setup reach the loop's head `c302` or the return's block `c2940`; from `c302` the loop's
cuts form a table (`Cfg.spec2`) whose steps go down in the measure `μO` or end the closure.

The table's cuts are `ON`'s, numbered by `ON.num` (`ON.ofNum` back): the group's head `c302`, the
inner loop's cuts (`c492` … `c458`), the tail's head `c367`, the group's end `c287`, and the tail's
(`cW s`, `cL s k`, the schedule's cuts `c1982` … `c2411`, the outputs `c2454 s`/`c2454B s`, `cS s k`).
The measure: group `i`'s weight less the cut's position (`Oct/LoopKit`, "The measure"), the inner
loop's lane positions `16c + 1` to `16c + 15`, the tail's `16n + 16` (`cW`), `16n + 17 + k` (`cL s k`),
`16n + 33` to `16n + 42` (the schedule), `16n + 43`/`44` (the outputs), `16n + 45 + k` (`cS s k`), the
group's end `16n + 510`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2
open ProverAsm.Statement.Commit.X64 (TwiddleSpec)

set_option Elab.async false

@[expose] public section

/-- The table's cuts; `s`: the block has a source. -/
inductive ON where
  | g302
  | l492 (s : Bool)
  | l540 (s : Bool)
  | l569 (s : Bool)
  | l630 (s : Bool)
  | l695 (s : Bool)
  | l770 (s : Bool)
  | l776 (s : Bool)
  | l855 (s : Bool)
  | l900 (s : Bool)
  | l940 (s : Bool)
  | l977 (s : Bool)
  | l458 (s : Bool)
  | t367 (s : Bool)
  | t287 (s : Bool)
  | tW (s : Bool)
  | tL (s : Bool) (k : Nat)
  | t1982 (s : Bool)
  | t2937 (s : Bool)
  | t2045 (s : Bool)
  | t2102 (s : Bool)
  | t2183 (s : Bool)
  | t2200 (s : Bool)
  | t2349 (s : Bool)
  | t2238 (s : Bool)
  | t2360 (s : Bool)
  | t2411 (s : Bool)
  | t2454 (s : Bool) (big : Bool)
  | tS (s : Bool) (k : Nat)

namespace ON

/-- A cut from its tag, its source flag and its number. -/
def ofParts : Nat → Bool → Nat → ON
  | 1, s, _ => l492 s
  | 2, s, _ => l540 s
  | 3, s, _ => l569 s
  | 4, s, _ => l630 s
  | 5, s, _ => l695 s
  | 6, s, _ => l770 s
  | 7, s, _ => l776 s
  | 8, s, _ => l855 s
  | 9, s, _ => l900 s
  | 10, s, _ => l940 s
  | 11, s, _ => l977 s
  | 12, s, _ => l458 s
  | 13, s, _ => t367 s
  | 14, s, _ => t287 s
  | 15, s, _ => tW s
  | 16, s, k => tL s k
  | 17, s, _ => t1982 s
  | 18, s, _ => t2937 s
  | 19, s, _ => t2045 s
  | 20, s, _ => t2102 s
  | 21, s, _ => t2183 s
  | 22, s, _ => t2200 s
  | 23, s, _ => t2349 s
  | 24, s, _ => t2238 s
  | 25, s, _ => t2360 s
  | 26, s, _ => t2411 s
  | 27, s, k => t2454 s (k == 1)
  | 28, s, k => tS s k
  | _, _, _ => g302

/-- A cut's number in the table: its tag, `32` times its source flag, `64` times its number. -/
def num : ON → Nat
  | g302 => 0
  | l492 s => 1 + 32 * s.toNat
  | l540 s => 2 + 32 * s.toNat
  | l569 s => 3 + 32 * s.toNat
  | l630 s => 4 + 32 * s.toNat
  | l695 s => 5 + 32 * s.toNat
  | l770 s => 6 + 32 * s.toNat
  | l776 s => 7 + 32 * s.toNat
  | l855 s => 8 + 32 * s.toNat
  | l900 s => 9 + 32 * s.toNat
  | l940 s => 10 + 32 * s.toNat
  | l977 s => 11 + 32 * s.toNat
  | l458 s => 12 + 32 * s.toNat
  | t367 s => 13 + 32 * s.toNat
  | t287 s => 14 + 32 * s.toNat
  | tW s => 15 + 32 * s.toNat
  | tL s k => 16 + 32 * s.toNat + 64 * k
  | t1982 s => 17 + 32 * s.toNat
  | t2937 s => 18 + 32 * s.toNat
  | t2045 s => 19 + 32 * s.toNat
  | t2102 s => 20 + 32 * s.toNat
  | t2183 s => 21 + 32 * s.toNat
  | t2200 s => 22 + 32 * s.toNat
  | t2349 s => 23 + 32 * s.toNat
  | t2238 s => 24 + 32 * s.toNat
  | t2360 s => 25 + 32 * s.toNat
  | t2411 s => 26 + 32 * s.toNat
  | t2454 s big => 27 + 32 * s.toNat + 64 * big.toNat
  | tS s k => 28 + 32 * s.toNat + 64 * k

/-- The cut numbered `n`. -/
def ofNum (n : Nat) : ON := ofParts (n % 32) (n / 32 % 2 == 1) (n / 64)

theorem ofNum_parts {t : Nat} (ht : t < 32) (s : Bool) (k : Nat) :
    ofNum (t + 32 * s.toNat + 64 * k) = ofParts t s k := by
  have hs : s.toNat < 2 := by cases s <;> decide
  have h1 : (t + 32 * s.toNat + 64 * k) % 32 = t := by omega
  have h2 : ((t + 32 * s.toNat + 64 * k) / 32 % 2 == 1) = s := by
    rw [show (t + 32 * s.toNat + 64 * k) / 32 % 2 = s.toNat by omega]
    cases s <;> rfl
  have h3 : (t + 32 * s.toNat + 64 * k) / 64 = k := by omega
  unfold ofNum
  rw [h1, h2, h3]

theorem ofNum_num (X : ON) : ofNum (num X) = X := by
  cases X with
  | g302 => rfl
  | l492 s => exact ofNum_parts (t := 1) (by decide) s 0
  | l540 s => exact ofNum_parts (t := 2) (by decide) s 0
  | l569 s => exact ofNum_parts (t := 3) (by decide) s 0
  | l630 s => exact ofNum_parts (t := 4) (by decide) s 0
  | l695 s => exact ofNum_parts (t := 5) (by decide) s 0
  | l770 s => exact ofNum_parts (t := 6) (by decide) s 0
  | l776 s => exact ofNum_parts (t := 7) (by decide) s 0
  | l855 s => exact ofNum_parts (t := 8) (by decide) s 0
  | l900 s => exact ofNum_parts (t := 9) (by decide) s 0
  | l940 s => exact ofNum_parts (t := 10) (by decide) s 0
  | l977 s => exact ofNum_parts (t := 11) (by decide) s 0
  | l458 s => exact ofNum_parts (t := 12) (by decide) s 0
  | t367 s => exact ofNum_parts (t := 13) (by decide) s 0
  | t287 s => exact ofNum_parts (t := 14) (by decide) s 0
  | tW s => exact ofNum_parts (t := 15) (by decide) s 0
  | tL s k => exact ofNum_parts (t := 16) (by decide) s k
  | t1982 s => exact ofNum_parts (t := 17) (by decide) s 0
  | t2937 s => exact ofNum_parts (t := 18) (by decide) s 0
  | t2045 s => exact ofNum_parts (t := 19) (by decide) s 0
  | t2102 s => exact ofNum_parts (t := 20) (by decide) s 0
  | t2183 s => exact ofNum_parts (t := 21) (by decide) s 0
  | t2200 s => exact ofNum_parts (t := 22) (by decide) s 0
  | t2349 s => exact ofNum_parts (t := 23) (by decide) s 0
  | t2238 s => exact ofNum_parts (t := 24) (by decide) s 0
  | t2360 s => exact ofNum_parts (t := 25) (by decide) s 0
  | t2411 s => exact ofNum_parts (t := 26) (by decide) s 0
  | t2454 s big =>
    rw [num, ofNum_parts (t := 27) (by decide)]
    cases big <;> rfl
  | tS s k => exact ofNum_parts (t := 28) (by decide) s k

end ON



/-- The table's cuts. -/
def nodeO : ON → Cut2
  | ON.g302 => c302 | ON.l492 s => c492 s | ON.l540 s => if s then c515 else c540 | ON.l569 s => c569 s
  | ON.l630 s => c630 s | ON.l695 s => c695 s | ON.l770 s => c770 s | ON.l776 s => c776 s | ON.l855 s => c855 s
  | ON.l900 s => c900 s | ON.l940 s => c940 s | ON.l977 s => c977 s | ON.l458 s => c458 s | ON.t367 s => c367 s
  | ON.t287 s => c287 s | ON.tW s => cW s | ON.tL s k => cL s k
  | ON.t1982 s => tlCut 1982 s yIn (halfF 15) | ON.t2937 s => tlCut 2937 s yIn (halfF 15)
  | ON.t2045 s => tlCut 2045 s y2045 f2045 | ON.t2102 s => tlCut 2102 s y2102 f2102
  | ON.t2183 s => tlCut 2183 s y2183 f2183 | ON.t2200 s => tlCut 2200 s y2200 f2200
  | ON.t2349 s => tlCut 2349 s y2200 f2200 | ON.t2238 s => tlCut 2238 s y2238 f2238
  | ON.t2360 s => tlCut 2360 s y2360 f2238 | ON.t2411 s => tlCut 2411 s y2411 f2411
  | ON.t2454 s big => if big then c2454B s else c2454 s | ON.tS s k => cS s k

/-- The tail's positions past `16n`. -/
def tPos : ON → Nat
  | ON.tW _ => 16 | ON.tL _ k => 17 + k | ON.t1982 _ => 33 | ON.t2937 _ => 34 | ON.t2045 _ => 35 | ON.t2102 _ => 36
  | ON.t2183 _ => 37 | ON.t2200 _ => 38 | ON.t2349 _ => 39 | ON.t2238 _ => 40 | ON.t2360 _ => 41 | ON.t2411 _ => 42
  | ON.t2454 _ big => 43 + big.toNat | ON.tS _ k => 45 + k | _ => 0

/-- The table's measure. -/
def μO (a : OctArgs) : ON → (Nat → BitVec 64) → Nat
  | ON.g302, g => μ a g 0 | ON.l492 _, g => μLane 1 a g | ON.l540 _, g => μLane 2 a g
  | ON.l569 _, g => μLane 3 a g | ON.l630 _, g => μLane 4 a g | ON.l695 _, g => μLane 5 a g
  | ON.l770 _, g => μLane 5 a g | ON.l776 _, g => μLane 6 a g | ON.l855 _, g => μLane 7 a g
  | ON.l900 _, g => μLane 8 a g | ON.l940 _, g => μLane 9 a g | ON.l977 _, g => μLane 10 a g
  | ON.l458 _, g => μLane 11 a g | ON.t367 _, g => μLane 15 a g | ON.t287 _, g => μ a g (Wo a - 2)
  | X, g => μT (tPos X) a g

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- The table's facts; the tail's `memcpy` cuts only up to half-row `15`. -/
def factO (S : Nat) (a : OctArgs) (m0 : MachineData) : ON → (Nat → BitVec 64) → MachineData → Prop
  | ON.g302 => P302 S a m0 | ON.l492 s => P492 S a m0 s | ON.l540 s => P540 S a m0 s
  | ON.l569 s => PSt y569 f569 [] S a m0 s | ON.l630 s => PSt y630 f630 [] S a m0 s
  | ON.l695 s => PSt y695 f695 [] S a m0 s | ON.l770 s => PSt y770 f770 [1] S a m0 s
  | ON.l776 s => PSt y776 f776 [] S a m0 s | ON.l855 s => PSt y855 f855 [] S a m0 s
  | ON.l900 s => PSt y900 f900 [] S a m0 s | ON.l940 s => PSt y940 f940 [] S a m0 s
  | ON.l977 s => PSt y977 f977 [] S a m0 s | ON.l458 s => PSt y458 f458 [] S a m0 s
  | ON.t367 s => P367 S a m0 s | ON.t287 s => P287 S a m0 s | ON.tW s => PW S a m0 s
  | ON.tL s k => fun g d => k < 16 ∧ PL S a m0 s k g d
  | ON.t1982 s => PT yIn (halfF 15) [] S a m0 s | ON.t2937 s => PT yIn (halfF 15) [] S a m0 s
  | ON.t2045 s => PT y2045 f2045 [] S a m0 s | ON.t2102 s => PT y2102 f2102 [] S a m0 s
  | ON.t2183 s => PT y2183 f2183 [] S a m0 s | ON.t2200 s => PT y2200 f2200 [] S a m0 s
  | ON.t2349 s => PT y2200 f2200 [3] S a m0 s | ON.t2238 s => PT y2238 f2238 [4] S a m0 s
  | ON.t2360 s => PT y2360 f2238 [] S a m0 s | ON.t2411 s => PT y2411 f2411 [] S a m0 s
  | ON.t2454 s big => POut big S a m0 s | ON.tS s k => fun g d => k < 16 ∧ PStore S a m0 s k g d

/-- A cut's facts replaced by others that hold. -/
theorem At2.withP {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz Out H B P g st) (hP : P' g st.data) :
    At2 k m0 fsz Out H B P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hP⟩

/-- What a step of the table reaches: the closure's end, or a cut of smaller measure. -/
def Next (k S : Nat) (a : OctArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ ∃ X g', At2 k m0 48 (OutB S a m0) (HB a) (nodeO X) (factO S a m0 X) g' st ∧
    μO a X g' < M

/-- On to a cut of smaller measure. -/
theorem Next.go {M : Nat} {st : MachineState} (X : ON) {g' : Nat → BitVec 64}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (nodeO X) (factO S a m0 X) g' st) (hlt : μO a X g' < M) :
    Eventually (step1 Host.exe) (Next k S a m0 M) st :=
  .done _ (.inr ⟨X, g', hA, hlt⟩)

/-- On in the tail, from position `p` to cut `X` further on. -/
theorem Next.tail {p : Nat} {g : Nat → BitVec 64} {st : MachineState} (X : ON) {g' : Nat → BitVec 64}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (nodeO X) (factO S a m0 X) g' st) (e57 : g' 57 = g 57)
    (hX : μO a X g' = μT (tPos X) a g') (hp : p < tPos X) (hp' : tPos X < 500) :
    Eventually (step1 Host.exe) (Next k S a m0 (μT p a g)) st :=
  Next.go X hA (by rw [hX]; exact μT_same e57 hp hp')

/-- On to the group's end from the tail's position `p`. -/
theorem Next.grpEnd {p : Nat} {g : Nat → BitVec 64} {st : MachineState} {s : Bool} {g' : Nat → BitVec 64}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c287 s) (P287 S a m0 s) g' st) (e57 : g' 57 = g 57)
    (hp : p < 100) : Eventually (step1 Host.exe) (Next k S a m0 (μT p a g)) st :=
  Next.go (ON.t287 s) hA (by
    show μ a g' (Wo a - 2) < μ a g (16 * a.n + p)
    exact μ_same e57 (by unfold Wo; omega) (by unfold Wo; omega))

/-- On to the return's block, then the closure's end. -/
theorem Next.ret (hp : Placed code k) {M : Nat} {st : MachineState}
    (h : ∃ g, At2 k m0 48 (OutB S a m0) (HB a) c2940 (P2940 S a m0) g st) :
    Eventually (step1 Host.exe) (Next k S a m0 M) st :=
  let ⟨_, hA⟩ := h
  (c2940_step hp hA).mono fun _ hf => .inl hf

/-- A load's ends: the next `memcpy`'s cut, or the schedule's inputs `B` (`t1982` or `t2937`). -/
theorem Next.load {p : Nat} {g : Nat → BitVec 64} {st : MachineState} {s : Bool} {k' : Nat}
    {B : Cut2} (Y : ON) (hY : nodeO Y = B) (hYf : factO S a m0 Y = PT yIn (halfF 15) [] S a m0 s)
    (hYp : μO a Y = μT (tPos Y) a) (hk : p < 17 + k') (hpY : p < tPos Y) (hY5 : tPos Y < 500)
    (h : AfterL k S a m0 s k' B g st) : Eventually (step1 Host.exe) (Next k S a m0 (μT p a g)) st := by
  rcases h with ⟨hk', g', hA', e57⟩ | ⟨g', hA', e57⟩
  · exact Next.tail (ON.tL s k') (At2.withP hA' ⟨hk', hA'.p⟩) e57 rfl hk (by show 17 + k' < 500; omega)
  · exact Next.tail Y (by rw [hY, hYf]; exact At2.withP hA' (PIn.toPT hA'.p)) e57 (congrFun hYp g') hpY hY5

/-- A schedule cut's ends: one of `opts`, each a table cut further on. -/
theorem Next.sched {p : Nat} {g : Nat → BitVec 64} {st : MachineState} {s : Bool} {opts : List TOpt}
    (hopt : ∀ o ∈ opts, ∃ X : ON, nodeO X = tlCut o.1 s o.2.1 o.2.2.1 ∧
      factO S a m0 X = PT o.2.1 o.2.2.1 o.2.2.2 S a m0 s ∧ μO a X = μT (tPos X) a ∧ p < tPos X ∧
      tPos X < 500)
    (h : AfterT k S a m0 s opts g st) : Eventually (step1 Host.exe) (Next k S a m0 (μT p a g)) st := by
  obtain ⟨o, ho, g', hA', e57⟩ := h
  obtain ⟨X, hX, hXf, hXp, hp, hp'⟩ := hopt o ho
  exact Next.tail X (by rw [hX, hXf]; exact hA') e57 (congrFun hXp g') hp hp'

/-- A store's ends: the next store's cut, or the group's end. -/
theorem Next.store {p : Nat} {g : Nat → BitVec 64} {st : MachineState} {s : Bool} {k' : Nat}
    (hk : p < 45 + k') (hp : p < 100) (h : AfterS k S a m0 s k' g st) :
    Eventually (step1 Host.exe) (Next k S a m0 (μT p a g)) st := by
  rcases h with ⟨hk', g', hA', e57⟩ | ⟨g', hA', e57⟩
  · exact Next.tail (ON.tS s k') (At2.withP hA' ⟨hk', hA'.p⟩) e57 rfl hk (by show 45 + k' < 500; omega)
  · exact Next.grpEnd hA' e57 hp

/-- **A step of the table**: from cut `X`, the closure's end or a cut of smaller measure. -/
theorem table_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpec Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) (X : ON) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (nodeO X) (factO S a m0 X) g st) :
    Eventually (step1 Host.exe) (Next k S a m0 (μO a X g)) st := by
  match X, hA with
  | ON.g302, hA =>
    exact (c302_step hp h hS hA).mono fun _ h' => match h' with
      | .inl hf => .inl hf
      | .inr (.inl ⟨s, g', hA', hlt⟩) => .inr ⟨ON.l492 s, g', hA', hlt⟩
      | .inr (.inr ⟨s, g', hA', hlt⟩) => .inr ⟨ON.t367 s, g', hA', hlt⟩
  | ON.l492 s, hA =>
    exact (c492_step hp h hS hA).mono fun _ h' => match h' with
      | .inl hf => .inl hf
      | .inr (.inl ⟨g', hA', hlt⟩) => .inr ⟨ON.l540 false, g', hA', hlt⟩
      | .inr (.inr ⟨g', hA', hlt⟩) => .inr ⟨ON.l540 true, g', hA', hlt⟩
  | ON.l540 true, hA =>
    exact (c515_step hp h hS hA).mono fun _ ⟨g', hA', hlt⟩ => .inr ⟨ON.l569 true, g', hA', hlt⟩
  | ON.l540 false, hA =>
    exact (c540_step hp h hS hA).mono fun _ ⟨g', hA', hlt⟩ => .inr ⟨ON.l569 false, g', hA', hlt⟩
  | ON.l569 s, hA =>
    exact (c569_step hp h hS hA).mono fun _ h' => match h' with
      | .inl (.inl ⟨g', hA', hlt⟩) => .inr ⟨ON.l695 s, g', hA', hlt⟩
      | .inl (.inr ⟨g', hA', hlt⟩) => .inr ⟨ON.l770 s, g', hA', hlt⟩
      | .inr ⟨g', hA', hlt⟩ => .inr ⟨ON.l630 s, g', hA', hlt⟩
  | ON.l630 s, hA =>
    exact (c630_step hp h hS hA).mono fun _ h' => match h' with
      | .inl ⟨g', hA', hlt⟩ => .inr ⟨ON.l695 s, g', hA', hlt⟩
      | .inr ⟨g', hA', hlt⟩ => .inr ⟨ON.l770 s, g', hA', hlt⟩
  | ON.l695 s, hA => exact (c695_step hp h hS hA).mono fun _ ⟨g', hA', hlt⟩ => .inr ⟨ON.l776 s, g', hA', hlt⟩
  | ON.l770 s, hA => exact (c770_step hp h hS hA).mono fun _ ⟨g', hA', hlt⟩ => .inr ⟨ON.l776 s, g', hA', hlt⟩
  | ON.l776 s, hA => exact (c776_step hp h hS hA).mono fun _ ⟨g', hA', hlt⟩ => .inr ⟨ON.l855 s, g', hA', hlt⟩
  | ON.l855 s, hA => exact (c855_step hp h hS hA).mono fun _ ⟨g', hA', hlt⟩ => .inr ⟨ON.l900 s, g', hA', hlt⟩
  | ON.l900 s, hA => exact (c900_step hp h hS hA).mono fun _ ⟨g', hA', hlt⟩ => .inr ⟨ON.l940 s, g', hA', hlt⟩
  | ON.l940 s, hA => exact (c940_step hp h hS hA).mono fun _ ⟨g', hA', hlt⟩ => .inr ⟨ON.l977 s, g', hA', hlt⟩
  | ON.l977 s, hA => exact (c977_step hp h hS hA).mono fun _ ⟨g', hA', hlt⟩ => .inr ⟨ON.l458 s, g', hA', hlt⟩
  | ON.l458 s, hA =>
    exact (c458_step hp h hS hA).mono fun _ h' => match h' with
      | .inl ⟨g', hA', hlt⟩ => .inr ⟨ON.l492 s, g', hA', hlt⟩
      | .inr ⟨g', hA', hlt⟩ => .inr ⟨ON.t367 s, g', hA', hlt⟩
  | ON.t367 s, hA =>
    exact (c367_step hp hmc hSm h hS hA).mono fun _ h' => match h' with
      | .inl ⟨g', hA', hlt⟩ => .inr ⟨ON.t287 s, g', hA', hlt⟩
      | .inr (.inl ⟨g', hA', hlt⟩) => .inr ⟨ON.tW s, g', hA', hlt⟩
      | .inr (.inr ⟨g', hA', hlt⟩) => .inr ⟨ON.tL s 0, g', At2.withP hA' ⟨by decide, hA'.p⟩, hlt⟩
  | ON.t287 s, hA =>
    exact (c287_step hp h hS hA).bind fun _ h' => match h' with
      | .inl ⟨g', hA', hlt⟩ => Next.go ON.g302 hA' hlt
      | .inr hr => Next.ret hp hr
  | ON.tW true, hA =>
    exact (cW_walks hp hmc hSm h hS hA).bind fun _ h' =>
      Next.load (ON.t1982 true) rfl rfl rfl (by simp [tPos]) (by simp [tPos]) (by simp [tPos]) h'
  | ON.tW false, hA =>
    exact (cW_walkn hp hmc hSm h hS hA).bind fun _ h' =>
      Next.load (ON.t1982 false) rfl rfl rfl (by simp [tPos]) (by simp [tPos]) (by simp [tPos]) h'
  | ON.tL s kk, hA =>
    have hk := hA.p.1
    have hA1 := At2.withP hA hA.p.2
    have hstep : Eventually (step1 Host.exe) (AfterL k S a m0 s (nxtL kk) (inC s kk) g) st := by
      cases s
      · exact cL_walkn hp hmc hSm h hS hk hA1
      · exact cL_walks hp hmc hSm h hS hk hA1
    have hn : 17 + kk < 17 + nxtL kk := by unfold nxtL; split <;> omega
    refine hstep.bind fun _ h' => ?_
    unfold inC at h'
    split at h'
    · exact Next.load (ON.t1982 s) rfl rfl rfl hn (by show 17 + kk < 33; omega) (by simp [tPos]) h'
    · exact Next.load (ON.t2937 s) rfl rfl rfl hn (by show 17 + kk < 34; omega) (by simp [tPos]) h'
  | ON.t1982 s, hA =>
    exact (c1982_step hp h hS hA).bind fun _ h' => Next.sched (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      exacts [⟨ON.t2045 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩,
        ⟨ON.t2102 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩]) h'
  | ON.t2937 s, hA =>
    exact (c2937_step hp h hS hA).bind fun _ h' => Next.sched (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      exacts [⟨ON.t2045 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩,
        ⟨ON.t2102 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩]) h'
  | ON.t2045 s, hA =>
    exact (c2045_step hp h hS hA).bind fun _ h' => Next.sched (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho
      exact ⟨ON.t2102 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩) h'
  | ON.t2102 s, hA =>
    exact (c2102_step hp h hS hA).bind fun _ h' => Next.sched (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho
      exact ⟨ON.t2183 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩) h'
  | ON.t2183 s, hA =>
    exact (c2183_step hp h hS hA).bind fun _ h' => Next.sched (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      exacts [⟨ON.t2200 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩,
        ⟨ON.t2349 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩]) h'
  | ON.t2200 s, hA =>
    exact (c2200_step hp h hS hA).bind fun _ h' => Next.sched (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      exacts [⟨ON.t2238 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩,
        ⟨ON.t2360 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩]) h'
  | ON.t2349 s, hA =>
    exact (c2349_step hp h hS hA).bind fun _ h' => Next.sched (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      exacts [⟨ON.t2238 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩,
        ⟨ON.t2360 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩]) h'
  | ON.t2238 s, hA =>
    exact (c2238_step hp h hS hA).bind fun _ h' => Next.sched (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho
      exact ⟨ON.t2411 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩) h'
  | ON.t2360 s, hA =>
    exact (c2360_step hp h hS hA).bind fun _ h' => Next.sched (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho
      exact ⟨ON.t2411 s, rfl, rfl, rfl, by simp [tPos], by simp [tPos]⟩) h'
  | ON.t2411 s, hA =>
    exact (c2411_step hp h hS hA).bind fun _ h' => match h' with
      | .inl ⟨g', hA', e57⟩ => Next.tail (ON.t2454 s false) hA' e57 rfl (by simp [tPos]) (by simp [tPos])
      | .inr ⟨g', hA', e57⟩ => Next.tail (ON.t2454 s true) hA' e57 rfl (by simp [tPos]) (by simp [tPos])
  | ON.t2454 s false, hA =>
    exact (c2454_walk hp hmc hSm h hS hA).bind fun _ h' => Next.store (by simp [tPos]) (by simp [tPos]) h'
  | ON.t2454 s true, hA =>
    exact (c2454B_walk hp hmc hSm h hS hA).bind fun _ h' => Next.store (by simp [tPos]) (by simp [tPos]) h'
  | ON.tS s kk, hA =>
    have hk := hA.p.1
    exact (cS_walk hp hmc hSm h hS hk (At2.withP hA hA.p.2)).bind fun _ h' =>
      Next.store (by show 45 + kk < 45 + (kk + 2); omega) (by show 45 + kk < 100; omega) h'

end

/-- **The radix-8 closure's contract**, at the code's first label, given `twiddle`'s and `memcpy`'s
contracts, 1600 bytes of stack and 1464 more than `memcpy` needs. -/
theorem oct_spec [Host] {k S Sm : Nat} (hp : Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code k) {oct : Label}
    (hl : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[0]? = some (.label oct)) (htw : TwiddleSpec) (hmc : MemcpySpec Sm)
    (hSm : Sm + 1464 ≤ S) (hS : 1600 ≤ S) : OctSpec oct S := by
  intro a m0 h
  rw [hp.label hl, Nat.add_zero]
  have stop : ∀ {st : MachineState}, AtStop st → Eventually (step1 Host.exe) (Fin S a m0) st :=
    fun hs => .done _ (.inr hs)
  have loop : ∀ {st : MachineState}, AfterSu k S a m0 st → Eventually (step1 Host.exe) (Fin S a m0) st := by
    rintro st (hf | ⟨g, h302⟩ | ⟨g, h2940⟩)
    · exact .done _ hf
    · refine Cfg.spec2 (fun n => nodeO (ON.ofNum n)) (fun _ => HB a) (fun n => factO S a m0 (ON.ofNum n))
        (fun n g _ => μO a (ON.ofNum n) g) (Q := Fin S a m0) (fun j g st hA => ?_) (j := 0) h302
      refine (table_step hp hmc hSm h hS (ON.ofNum j) g st hA).mono fun st' h' => ?_
      rcases h' with hf | ⟨X, g', hA', hlt⟩
      · exact .inl hf
      · refine .inr ⟨ON.num X, g', ?_, ?_⟩
        · simpa only [ON.ofNum_num] using hA'
        · simpa only [ON.ofNum_num] using hlt
    · exact c2940_step hp h2940
  have h182 : ∀ {st : MachineState} {g : Nat → BitVec 64},
      At2 k m0 48 (Out 1384 S m0) NoH c182 (PS S a m0) g st → Eventually (step1 Host.exe) (Fin S a m0) st :=
    fun hA => (c182_step h hS hp hA).bind fun _ hsu => loop (to_loop h hS hsu)
  have h136 : ∀ {st : MachineState}, After136 k S a m0 st → Eventually (step1 Host.exe) (Fin S a m0) st := by
    rintro st (hs | ⟨_, h162⟩ | ⟨_, h181⟩)
    · exact stop hs
    · exact (c162_step hp h hS h162).bind fun _ ⟨_, h163⟩ =>
        (c163_step hp h hS h163).bind fun _ ⟨_, hA⟩ => h182 hA
    · exact (c181_step hp h hS h181).bind fun _ ⟨_, hA⟩ => h182 hA
  refine (entry_step hp h hS).bind fun _ ⟨_, h10⟩ => (c10_step hp h hS h10).bind
    fun _ ⟨_, h11⟩ => (c11_step hp htw h hS h11).bind fun _ h66 => ?_
  rcases h66 with ⟨_, h66⟩ | hs
  · refine (c66_step hp htw h hS h66).bind fun _ ⟨_, h71⟩ => (c71_step hp htw h hS h71).bind
      fun _ ⟨_, h78⟩ => (c78_step hp h hS h78).bind fun _ h98 => ?_
    rcases h98 with ⟨_, h98⟩ | hs
    · refine (c98_step hp h hS h98).bind fun _ h' => ?_
      rcases h' with hs | ⟨_, h135⟩ | ⟨_, h167⟩
      · exact stop hs
      · exact (c135_step hp h hS h135).bind fun _ ⟨_, hA⟩ => (c136_step hp h hS hA).bind fun _ => h136
      · exact (c167_step hp h hS h167).bind fun _ ⟨_, hA⟩ => (c168_step hp h hS hA).bind fun _ => h136
    · exact stop hs
  · exact stop hs

#guard_axioms oct_spec

end

end ProverAsm.Commit.X64.RunLayers.Oct
