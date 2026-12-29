module

public import ProverAsm.Bus.X64.Sort.IpnKey.Scan

/-!
# An `ipnsort`'s scan: its cuts as a table

The cuts after the entry, for `Cfg.spec2`: `c0` (node `0`), the scan (`1` down, `2` up), `fin` (`3`), then the
monomorph's reverse cuts (`n + 4`, `tail n`, facts `tfact n`, measure `tμ n` below `2^65`). `scan_cut_step`: the steps
of nodes `0` to `2`, each to a node of smaller measure or the function's end. Each monomorph proves `fin`'s and its
reverse's.
-/

namespace ProverAsm.Bus.X64.Sort.IpnKey

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

variable {α : Type} {sz : Nat}

/-- The cuts after the entry. -/
def node (C : ScanElem α sz) (tail : Nat → Cut2) : Nat → Cut2
  | 0 => c0 C.H sz | 1 => scanCut C.H true | 2 => scanCut C.H false | 3 => fin C.H | n + 4 => tail n

/-- The measure. -/
def μ (tμ : Nat → (Nat → BitVec 64) → MachineData → Nat) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => 2 ^ 70
  | 1, g, _ | 2, g, _ => 2 ^ 69 + (2 ^ 64 - (g 20).toNat)
  | 3, _, _ => 2 ^ 65
  | n + 4, g, d => tμ n g d

/-- The cuts' facts. -/
def fact (C : ScanElem α sz) (rt : Runtime) (σ : RtState) (xs : List α) (m0 : MachineData)
    (tfact : Nat → (Nat → BitVec 64) → MachineData → Prop) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PC0 C rt σ xs m0 | 1 => PScan C rt σ xs m0 true | 2 => PScan C rt σ xs m0 false
  | 3 => PFin C rt σ xs m0 | n + 4 => tfact n

/-- The scan's node. -/
def scanNode : Bool → Nat
  | true => 1
  | false => 2

section
variable [Host] {Stp : MachineState → Prop} {C : ScanElem α sz} {Cd : ScanCode C} {k : Nat} {rt : Runtime} {S : Nat}
  {σ : RtState}
  {xs : List α} {m0 : MachineData} {tail : Nat → Cut2} {tfact : Nat → (Nat → BitVec 64) → MachineData → Prop}
  {tμ : Nat → (Nat → BitVec 64) → MachineData → Nat}

omit [Host] in
theorem scan_node (down : Bool) : node C tail (scanNode down) = scanCut C.H down ∧
    fact C rt σ xs m0 tfact (scanNode down) = PScan C rt σ xs m0 down := by cases down <;> exact ⟨rfl, rfl⟩

omit [Host] in
theorem μ_scan (down : Bool) (g : Nat → BitVec 64) (d : MachineData) :
    μ tμ (scanNode down) g d = 2 ^ 69 + (2 ^ 64 - (g 20).toNat) := by cases down <;> rfl

/-- What a node's step reaches: the function's end or `Stp`, or a node of smaller measure. -/
abbrev NextS (Stp : MachineState → Prop) (C : ScanElem α sz) (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List α)
    (m0 : MachineData) (tail : Nat → Cut2) (tfact : Nat → (Nat → BitVec 64) → MachineData → Prop)
    (tμ : Nat → (Nat → BitVec 64) → MachineData → Nat) (b : Nat) (st' : MachineState) : Prop :=
  DonePS Stp C rt S σ xs m0 st' ∨ ∃ n' g', AtP C k S xs m0 (node C tail n') (fact C rt σ xs m0 tfact n') g' st' ∧
    μ tμ n' g' st'.data < b

/-- What a node's step reaches: the function's end, or a node of smaller measure. -/
abbrev Next (C : ScanElem α sz) (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List α) (m0 : MachineData)
    (tail : Nat → Cut2) (tfact : Nat → (Nat → BitVec 64) → MachineData → Prop)
    (tμ : Nat → (Nat → BitVec 64) → MachineData → Nat) (b : Nat) (st' : MachineState) : Prop :=
  DoneP C rt S σ xs m0 st' ∨ ∃ n' g', AtP C k S xs m0 (node C tail n') (fact C rt σ xs m0 tfact n') g' st' ∧
    μ tμ n' g' st'.data < b

/-- **The scan's steps**: nodes `0` to `2`. -/
theorem scan_cut_step (hq : QuicksortS Stp Cd.ql rt S C.At sz C.Le 127) (hp : Placed Cd.code k)
    (hpre : Pre C rt S σ xs m0) (hS : C.H.F ≤ S) {n : Nat} (hn : n < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP C k S xs m0 (node C tail n) (fact C rt σ xs m0 tfact n) g st) :
    Eventually (step1 Host.exe) (NextS Stp C k S rt σ xs m0 tail tfact tμ (μ tμ n g st.data)) st := by
  have h20 : ∀ g' : Nat → BitVec 64, (g' 20).toNat < 2 ^ 64 := fun g' => (g' 20).isLt
  have toScan : ∀ (down : Bool) (g' : Nat → BitVec 64) (st' : MachineState),
      AtP C k S xs m0 (scanCut C.H down) (PScan C rt σ xs m0 down) g' st' →
      AtP C k S xs m0 (node C tail (scanNode down)) (fact C rt σ xs m0 tfact (scanNode down)) g' st' :=
    fun down _ _ h => by
      rw [(scan_node (tail := tail) (C := C) (rt := rt) (σ := σ) (xs := xs) (m0 := m0) (tfact := tfact) down).1,
        (scan_node (tail := tail) (C := C) (rt := rt) (σ := σ) (xs := xs) (m0 := m0) (tfact := tfact) down).2]
      exact h
  have scan : ∀ down, AtP C k S xs m0 (scanCut C.H down) (PScan C rt σ xs m0 down) g st →
      Eventually (step1 Host.exe) (NextS Stp C k S rt σ xs m0 tail tfact tμ (2 ^ 69 + (2 ^ 64 - (g 20).toNat))) st :=
    fun down hA => Eventually.mono (scan_step hq hp hpre hS hA) fun st' h => by
      rcases h with h | ⟨g', h, hl⟩ | ⟨g', h⟩
      · exact .inl h
      · exact .inr ⟨scanNode down, g', toScan down g' st' h, by rw [μ_scan]; have := h20 g'; omega⟩
      · exact .inr ⟨3, g', h, by show 2 ^ 65 < _; have := h20 g; omega⟩
  match n, hA with
  | 0, hA =>
    exact Eventually.mono (c0_step hp hpre hS hA) fun st' ⟨down, g', h⟩ =>
      .inr ⟨scanNode down, g', toScan down g' st' h, by rw [μ_scan]; show _ < 2 ^ 70; have := h20 g'; omega⟩
  | 1, hA => exact scan true hA
  | 2, hA => exact scan false hA

/-- **From the entry to the table**: given each node's step, the function's end. -/
theorem table_spec (hp : Placed Cd.code k) (hpre : Pre C rt S σ xs m0) (hS : C.H.F ≤ S)
    (hstep : ∀ n g st, AtP C k S xs m0 (node C tail n) (fact C rt σ xs m0 tfact n) g st →
      Eventually (step1 Host.exe) (NextS Stp C k S rt σ xs m0 tail tfact tμ (μ tμ n g st.data)) st) :
    Eventually (step1 Host.exe) (DonePS Stp C rt S σ xs m0) ⟨m0, Host.addrOf k⟩ :=
  Eventually.bind (entry_step (Cd := Cd) hp hpre hS) fun _ ⟨_, hA⟩ =>
    Cfg.spec2 (node C tail) (fun _ => Hs m0 sz xs.length) (fact C rt σ xs m0 tfact) (μ tμ) hstep (j := 0) hA

end

end

end ProverAsm.Bus.X64.Sort.IpnKey
