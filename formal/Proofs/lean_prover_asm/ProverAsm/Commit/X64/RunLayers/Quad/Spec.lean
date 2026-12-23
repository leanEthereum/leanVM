module

public import ProverAsm.Commit.X64.RunLayers.Quad.Ret
public import ProverAsm.Commit.X64.RunLayers.Quad.Stage
public import ProverAsm.Commit.X64.RunLayers.Quad.TailHead
public import ProverAsm.Commit.X64.RunLayers.Quad.TailStages
public import ProverAsm.Commit.X64.RunLayers.Quad.TailStores
public import ProverAsm.Heavy

/-!
# The radix-4 closure's contract

`quad_spec`: the closure `s1` of `run_layers` (`ProverX64V3Clmul.Ntt.RunLayersClosure3.code`) meets `QuadSpec`, given
`twiddle`'s and `memcpy`'s contracts. From the entry, `entry_step` to `c30_step` and `setup_step`
reach the loop's head `c193` or the return `c1431`; from `c193` the loop's cuts form a table
(`Cfg.spec2`) whose steps go down in the measure `μQ` or end the closure.

The table's cuts are `QN`'s, numbered by `QN.num` (`QN.ofNum` back): the group's head, the inner
loop's cuts (`c306`, `c320`/`c330`, `c405`, `c432`), the tail's head `c229`, and the tail's (`c269`,
`cL s k`, the three stages, `c1181 s big`, `cS s k`). The measure: group `i`'s weight less the cut's
position (`Quad/LoopKit`, "The measure"), the tail's positions `4n + 6` (`c269`), `4n + 7 + k`
(`cL s k`), `4n + 16` to `4n + 19` (the stages and `c1181`), `4n + 20 + k` (`cS s k`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit.X64 (twiddleLabel TwiddlePre TwiddlePost TwiddleSpec OffStack nttRegions twiddleStack twiddleTables
  layersShuffleBytes reduceShuffleBytes)
open ProverAsm.Statement (TableAt TablesAt tableAlign)
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

/-- The table's cuts; `s`: the block has a source. -/
inductive QN where
  | g193
  | l306 (s : Bool)
  | l330 (s : Bool)
  | l405 (s : Bool)
  | l432 (s : Bool)
  | t229 (s : Bool)
  | t269 (s : Bool)
  | tL (s : Bool) (k : Nat)
  | t1043 (s : Bool)
  | t1098 (s : Bool)
  | t1145 (s : Bool)
  | t1181 (s big : Bool)
  | tS (s : Bool) (k : Nat)

namespace QN

/-- A cut from its tag, its source flag and its number. -/
def ofParts : Nat → Bool → Nat → QN
  | 1, s, _ => l306 s | 2, s, _ => l330 s | 3, s, _ => l405 s | 4, s, _ => l432 s
  | 5, s, _ => t229 s | 6, s, _ => t269 s | 7, s, k => tL s k | 8, s, _ => t1043 s
  | 9, s, _ => t1098 s | 10, s, _ => t1145 s | 11, s, k => t1181 s (k == 1) | 12, s, k => tS s k
  | _, _, _ => g193

/-- A cut's number in the table: its tag, `16` times its source flag, `32` times its number. -/
def num : QN → Nat
  | g193 => 0 | l306 s => 1 + 16 * s.toNat | l330 s => 2 + 16 * s.toNat
  | l405 s => 3 + 16 * s.toNat | l432 s => 4 + 16 * s.toNat | t229 s => 5 + 16 * s.toNat
  | t269 s => 6 + 16 * s.toNat | tL s k => 7 + 16 * s.toNat + 32 * k
  | t1043 s => 8 + 16 * s.toNat | t1098 s => 9 + 16 * s.toNat | t1145 s => 10 + 16 * s.toNat
  | t1181 s big => 11 + 16 * s.toNat + 32 * big.toNat | tS s k => 12 + 16 * s.toNat + 32 * k

/-- The cut numbered `n`. -/
def ofNum (n : Nat) : QN := ofParts (n % 16) (n / 16 % 2 == 1) (n / 32)

theorem ofNum_parts {t : Nat} (ht : t < 16) (s : Bool) (k : Nat) :
    ofNum (t + 16 * s.toNat + 32 * k) = ofParts t s k := by
  have hs : s.toNat < 2 := by cases s <;> decide
  have h1 : (t + 16 * s.toNat + 32 * k) % 16 = t := by omega
  have h2 : ((t + 16 * s.toNat + 32 * k) / 16 % 2 == 1) = s := by
    rw [show (t + 16 * s.toNat + 32 * k) / 16 % 2 = s.toNat by omega]
    cases s <;> rfl
  have h3 : (t + 16 * s.toNat + 32 * k) / 32 = k := by omega
  unfold ofNum
  rw [h1, h2, h3]

theorem ofNum_num (X : QN) : ofNum (num X) = X := by
  cases X with
  | g193 => rfl
  | tL s k => exact ofNum_parts (t := 7) (by decide) s k
  | t1181 s big =>
    rw [num, ofNum_parts (t := 11) (by decide)]
    cases big <;> rfl
  | tS s k => exact ofNum_parts (t := 12) (by decide) s k
  | l306 s => exact ofNum_parts (t := 1) (by decide) s 0
  | l330 s => exact ofNum_parts (t := 2) (by decide) s 0
  | l405 s => exact ofNum_parts (t := 3) (by decide) s 0
  | l432 s => exact ofNum_parts (t := 4) (by decide) s 0
  | t229 s => exact ofNum_parts (t := 5) (by decide) s 0
  | t269 s => exact ofNum_parts (t := 6) (by decide) s 0
  | t1043 s => exact ofNum_parts (t := 8) (by decide) s 0
  | t1098 s => exact ofNum_parts (t := 9) (by decide) s 0
  | t1145 s => exact ofNum_parts (t := 10) (by decide) s 0

end QN

open QN

/-- The table's cuts. -/
def nodeQ : QN → Cut2
  | g193 => c193 | l306 s => c306 s | l330 s => if s then c320 else c330 | l405 s => c405 s
  | l432 s => c432 s | t229 s => c229 s | t269 s => c269 s | tL s k => cL s k | t1043 s => c1043 s
  | t1098 s => c1098 s | t1145 s => c1145 s | t1181 s big => c1181 s big | tS s k => cS s k

/-- The table's measure. -/
def μQ (a : QuadArgs) : QN → (Nat → BitVec 64) → Nat
  | g193, g => grpM a g 0 | l306 _, g => μLane 1 a g | l330 _, g => μLane 2 a g
  | l405 _, g => μLane 3 a g | l432 _, g => μLane 4 a g | t229 _, g => μLane 5 a g
  | t269 _, g => μT 6 a g | tL _ k, g => μT (7 + k) a g | t1043 _, g => μT 16 a g
  | t1098 _, g => μT 17 a g | t1145 _, g => μT 18 a g | t1181 _ _, g => μT 19 a g
  | tS _ k, g => μT (20 + k) a g

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- The table's facts; the tail's `memcpy` cuts only up to half-row `7`. -/
def factQ (S : Nat) (a : QuadArgs) (m0 : MachineData) : QN → (Nat → BitVec 64) → MachineData → Prop
  | g193 => P193 S a m0 | l306 s => P306 S a m0 s | l330 s => P330 S a m0 s | l405 s => P405 S a m0 s
  | l432 s => P432 S a m0 s | t229 s => P229 S a m0 s | t269 s => P269 S a m0 s
  | tL s k => fun g d => k < 8 ∧ PL S a m0 s k g d | t1043 s => P1043 S a m0 s
  | t1098 s => PSt L1 S a m0 s | t1145 s => PSt L2 S a m0 s | t1181 s big => P1181 S a m0 s big
  | tS s k => fun g d => k < 8 ∧ POut S a m0 s k g d

/-- A cut's facts replaced by others that hold. -/
theorem At2.withP {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz Out H B P g st) (hP : P' g st.data) :
    At2 k m0 fsz Out H B P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hP⟩

/-- What a step of the table reaches: the closure's end, or a cut of smaller measure. -/
def Next (k S : Nat) (a : QuadArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ ∃ X g', At2 k m0 48 (OutB S a m0) (HB a) (nodeQ X) (factQ S a m0 X) g' st ∧
    μQ a X g' < M

/-- On to a cut of smaller measure. -/
theorem Next.go {M : Nat} {st : MachineState} (X : QN) {g' : Nat → BitVec 64}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (nodeQ X) (factQ S a m0 X) g' st) (hlt : μQ a X g' < M) :
    Eventually (step1 Host.exe) (Next k S a m0 M) st :=
  .done _ (.inr ⟨X, g', hA, hlt⟩)

/-- On to the return, then the closure's end. -/
theorem Next.ret (hp : Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code k) {M : Nat} {st : MachineState}
    (h : ∃ g, At2 k m0 48 (OutB S a m0) (HB a) c1431 (P1431 S a m0) g st) :
    Eventually (step1 Host.exe) (Next k S a m0 M) st :=
  let ⟨_, hA⟩ := h
  (c1431_step hp hA).mono fun _ hf => .inl hf

omit [Host] in
/-- The next `memcpy` cut's number: on, at most `8`. -/
theorem nxtL_le {kk : Nat} (hk : kk < 8) : nxtL kk ≤ 8 ∧ kk < nxtL kk := by
  unfold nxtL
  split <;> omega

/-- **A step of the table**: from cut `X`, the closure's end or a cut of smaller measure. -/
theorem table_step (hp : Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code k) {Sm : Nat} (hmc : MemcpySpec Sm)
    (hSm : Sm + 800 ≤ S) (h : QuadPre S a m0) (X : QN) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (nodeQ X) (factQ S a m0 X) g st) :
    Eventually (step1 Host.exe) (Next k S a m0 (μQ a X g)) st := by
  have hS : 800 ≤ S := by omega
  -- the tail's `memcpy` cuts, from a step with `k' < 8`
  have toL : ∀ {s : Bool} {kk : Nat} {M : Nat} {st' : MachineState} {g' : Nat → BitVec 64},
      kk < 8 → At2 k m0 48 (OutB S a m0) (HB a) (cL s kk) (PL S a m0 s kk) g' st' → μT (7 + kk) a g' < M →
      Eventually (step1 Host.exe) (Next k S a m0 M) st' := fun hk hA' hlt =>
    Next.go (tL _ _) (At2.withP hA' ⟨hk, hA'.p⟩) hlt
  have toS : ∀ {s : Bool} {kk : Nat} {M : Nat} {st' : MachineState} {g' : Nat → BitVec 64},
      kk < 8 → At2 k m0 48 (OutB S a m0) (HB a) (cS s kk) (POut S a m0 s kk) g' st' → μT (20 + kk) a g' < M →
      Eventually (step1 Host.exe) (Next k S a m0 M) st' := fun hk hA' hlt =>
    Next.go (tS _ _) (At2.withP hA' ⟨hk, hA'.p⟩) hlt
  -- the stores' ends
  have afterS : ∀ {s : Bool} {k' p : Nat} {g : Nat → BitVec 64} {st' : MachineState}, k' ≤ 8 → p < 20 + k' →
      AfterS k S a m0 s k' g st' → Eventually (step1 Host.exe) (Next k S a m0 (μT p a g)) st' :=
    fun hk8 hp' h' => match h' with
    | .inl ⟨hk, g', hA', e41⟩ => toS hk hA' (μT_same e41 hp' (by omega))
    | .inr (.inl ⟨g', hA', hlt⟩) => Next.go g193 hA' (hlt _)
    | .inr (.inr hr) => Next.ret hp hr
  match X, hA with
  | g193, hA =>
    exact (c193_step hp h hS hA).mono fun _ h' => match h' with
      | .inl hf => .inl hf
      | .inr (.inl ⟨s, g', hA', hlt⟩) => .inr ⟨l306 s, g', hA', hlt⟩
      | .inr (.inr ⟨s, g', hA', hlt⟩) => .inr ⟨t229 s, g', hA', hlt⟩
  | l306 s, hA =>
    exact (c306_step hp h hS hA).mono fun _ h' => match h' with
      | .inl hf => .inl hf
      | .inr (.inl ⟨g', hA', hlt⟩) => .inr ⟨l330 false, g', hA', hlt⟩
      | .inr (.inr ⟨g', hA', hlt⟩) => .inr ⟨l330 true, g', hA', hlt⟩
  | l330 true, hA =>
    exact (c320_step hp h hS hA).mono fun _ h' => match h' with
      | .inl ⟨g', hA', hlt⟩ => .inr ⟨l405 true, g', hA', hlt⟩
      | .inr ⟨g', hA', hlt⟩ => .inr ⟨l432 true, g', hA', hlt⟩
  | l330 false, hA =>
    exact (c330_step hp h hS hA).mono fun _ h' => match h' with
      | .inl ⟨g', hA', hlt⟩ => .inr ⟨l405 false, g', hA', hlt⟩
      | .inr ⟨g', hA', hlt⟩ => .inr ⟨l432 false, g', hA', hlt⟩
  | l405 s, hA =>
    exact (c405_step hp h hS hA).bind fun _ ⟨g', hA', hlt⟩ => Next.go (l432 s) hA' hlt
  | l432 s, hA =>
    exact (c432_step hp h hS hA).mono fun _ h' => match h' with
      | .inl ⟨g', hA', hlt⟩ => .inr ⟨l306 s, g', hA', hlt⟩
      | .inr ⟨g', hA', hlt⟩ => .inr ⟨t229 s, g', hA', hlt⟩
  | t229 s, hA =>
    exact (c229_step hp hmc hSm h hS hA).bind fun _ h' => match h' with
      | .inl hr => Next.ret hp hr
      | .inr (.inl ⟨g', hA', hlt⟩) => Next.go g193 hA' hlt
      | .inr (.inr (.inl ⟨g', hA', hlt⟩)) => Next.go (t269 s) hA' hlt
      | .inr (.inr (.inr ⟨g', hA', hlt⟩)) => toL (by decide) hA' hlt
  | t269 s, hA =>
    exact (c269_walk hp hmc hSm h hS hA).bind fun _ h' => match h' with
      | .inl ⟨hk, g', hA', e41⟩ => toL hk hA' (μT_same e41 (by decide) (by decide))
      | .inr ⟨g', hA', e41⟩ => Next.go (t1043 s) hA' (μT_same e41 (by decide) (by decide))
  | tL s kk, hA =>
    obtain ⟨hk8, hn⟩ := nxtL_le hA.p.1
    exact (cL_walk hp hmc hSm h hS hA.p.1 (At2.withP hA hA.p.2)).bind fun _ h' => match h' with
      | .inl ⟨hk, g', hA', e41⟩ => toL hk hA' (μT_same e41 (by omega) (by omega))
      | .inr ⟨g', hA', e41⟩ => Next.go (t1043 s) hA' (μT_same e41 (by have := hA.p.1; omega) (by decide))
  | t1043 s, hA =>
    exact (c1043_step hp h hS hA).bind fun _ ⟨g', hA', e41⟩ =>
      Next.go (t1098 s) hA' (μT_same e41 (by decide) (by decide))
  | t1098 s, hA =>
    exact (c1098_step hp h hS hA).bind fun _ ⟨g', hA', e41⟩ =>
      Next.go (t1145 s) hA' (μT_same e41 (by decide) (by decide))
  | t1145 s, hA =>
    exact (c1145_step hp h hS hA).bind fun _ ⟨b, g', hA', e41⟩ =>
      Next.go (t1181 s b) hA' (μT_same e41 (by decide) (by decide))
  | t1181 s big, hA =>
    exact (c1181_walk hp hmc hSm h hS hA).bind fun _ h' =>
      afterS (by cases big <;> decide) (by cases big <;> decide) h'
  | tS s kk, hA =>
    obtain ⟨hk8, hn⟩ := nxtL_le hA.p.1
    exact (cS_walk hp hmc hSm h hS hA.p.1 (At2.withP hA hA.p.2)).bind fun _ h' => afterS hk8 (by omega) h'

end

/-- **The radix-4 closure's contract**, at the code's first label, given `twiddle`'s and `memcpy`'s
contracts and 800 bytes of stack more than `memcpy` needs. -/
theorem quad_spec [Host] {k S Sm : Nat} (hp : Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code k)
    {quad : Label}
    (hl : ProverX64V3Clmul.Ntt.RunLayersClosure3.code[0]? = some (.label quad)) (htw : TwiddleSpec) (hmc : MemcpySpec Sm)
    (hSm : Sm + 800 ≤ S) : QuadSpec quad S := by
  intro a m0 h
  have hS : 800 ≤ S := by omega
  rw [hp.label hl, Nat.add_zero]
  refine (entry_step hp h hS).bind fun _ ⟨_, h10⟩ => (c10_step hp h hS h10).bind
    fun _ ⟨_, h11⟩ => (c11_step hp htw h hS h11).bind fun _ ⟨_, h24⟩ => (c24_step hp htw h hS h24).bind
    fun _ ⟨_, h30⟩ => (c30_step hp htw h hS h30).bind fun _ ⟨_, h36⟩ =>
    (setup_step hp h hS h36).bind fun _ hsu => ?_
  rcases hsu with hf | ⟨g, h193⟩ | ⟨g, h1431⟩
  · exact .done _ hf
  · refine Cfg.spec2 (fun n => nodeQ (ofNum n)) (fun _ => HB a) (fun n => factQ S a m0 (ofNum n))
      (fun n g _ => μQ a (ofNum n) g) (Q := Fin S a m0) (fun j g st hA => ?_) (j := 0) h193
    refine (table_step hp hmc hSm h (ofNum j) g st hA).mono fun st' h' => ?_
    rcases h' with hf | ⟨X, g', hA', hlt⟩
    · exact .inl hf
    · refine .inr ⟨num X, g', ?_, ?_⟩
      · simpa only [ofNum_num] using hA'
      · simpa only [ofNum_num] using hlt
  · exact (c1431_step hp h1431).mono fun _ hf => hf

#guard_axioms quad_spec

end

end ProverAsm.Commit.X64.RunLayers.Quad
