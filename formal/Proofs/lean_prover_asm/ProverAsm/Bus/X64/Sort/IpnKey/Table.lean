module

public import ProverAsm.Bus.X64.Sort.IpnKey.Scan

/-!
# An `ipnsort` by a key word: its cuts as a table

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

/-- The cuts after the entry. -/
def node (sz : Nat) (tail : Nat → Cut2) : Nat → Cut2
  | 0 => c0 sz | 1 => scanCut true | 2 => scanCut false | 3 => fin | n + 4 => tail n

/-- The measure. -/
def μ (tμ : Nat → (Nat → BitVec 64) → MachineData → Nat) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => 2 ^ 70
  | 1, g, _ | 2, g, _ => 2 ^ 69 + (2 ^ 64 - (g 20).toNat)
  | 3, _, _ => 2 ^ 65
  | n + 4, g, d => tμ n g d

/-- The cuts' facts. -/
def fact {α : Type} {sz ko : Nat} (K : KeyElem α sz ko) (rt : Runtime) (σ : RtState) (xs : List α)
    (m0 : MachineData) (tfact : Nat → (Nat → BitVec 64) → MachineData → Prop) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PC0 K rt σ xs m0 | 1 => PScan K rt σ xs m0 true | 2 => PScan K rt σ xs m0 false
  | 3 => PFin K rt σ xs m0 | n + 4 => tfact n

/-- The scan's node. -/
def scanNode : Bool → Nat
  | true => 1
  | false => 2

section
variable [Host] {α : Type} {sz ko : Nat} {K : KeyElem α sz ko} {C : ScanCode sz ko} {k : Nat} {rt : Runtime}
  {S : Nat} {σ : RtState} {xs : List α} {m0 : MachineData} {tail : Nat → Cut2}
  {tfact : Nat → (Nat → BitVec 64) → MachineData → Prop} {tμ : Nat → (Nat → BitVec 64) → MachineData → Nat}

omit [Host] in
theorem scan_node (down : Bool) : node sz tail (scanNode down) = scanCut down ∧
    fact K rt σ xs m0 tfact (scanNode down) = PScan K rt σ xs m0 down := by cases down <;> exact ⟨rfl, rfl⟩

omit [Host] in
theorem μ_scan (down : Bool) (g : Nat → BitVec 64) (d : MachineData) :
    μ tμ (scanNode down) g d = 2 ^ 69 + (2 ^ 64 - (g 20).toNat) := by cases down <;> rfl

/-- What a node's step reaches: the function's end, or a node of smaller measure. -/
abbrev Next (K : KeyElem α sz ko) (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List α) (m0 : MachineData)
    (tail : Nat → Cut2) (tfact : Nat → (Nat → BitVec 64) → MachineData → Prop)
    (tμ : Nat → (Nat → BitVec 64) → MachineData → Nat) (b : Nat) (st' : MachineState) : Prop :=
  DoneP K rt S σ xs m0 st' ∨ ∃ n' g', AtP sz k S xs m0 (node sz tail n') (fact K rt σ xs m0 tfact n') g' st' ∧
    μ tμ n' g' st'.data < b

/-- **The scan's steps**: nodes `0` to `2`. -/
theorem scan_cut_step (hq : QuicksortSpec C.ql rt S K.At sz K.Le 127) (hp : Placed C.code k)
    (hpre : Pre K rt S σ xs m0) {n : Nat} (hn : n < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP sz k S xs m0 (node sz tail n) (fact K rt σ xs m0 tfact n) g st) :
    Eventually (step1 Host.exe) (Next K k S rt σ xs m0 tail tfact tμ (μ tμ n g st.data)) st := by
  have h20 : ∀ g' : Nat → BitVec 64, (g' 20).toNat < 2 ^ 64 := fun g' => (g' 20).isLt
  have toScan : ∀ (down : Bool) (g' : Nat → BitVec 64) (st' : MachineState),
      AtP sz k S xs m0 (scanCut down) (PScan K rt σ xs m0 down) g' st' →
      AtP sz k S xs m0 (node sz tail (scanNode down)) (fact K rt σ xs m0 tfact (scanNode down)) g' st' :=
    fun down _ _ h => by
      rw [(scan_node (tail := tail) (K := K) (rt := rt) (σ := σ) (xs := xs) (m0 := m0) (tfact := tfact) down).1,
        (scan_node (tail := tail) (K := K) (rt := rt) (σ := σ) (xs := xs) (m0 := m0) (tfact := tfact) down).2]
      exact h
  have scan : ∀ down, AtP sz k S xs m0 (scanCut down) (PScan K rt σ xs m0 down) g st →
      Eventually (step1 Host.exe) (Next K k S rt σ xs m0 tail tfact tμ (2 ^ 69 + (2 ^ 64 - (g 20).toNat))) st :=
    fun down hA => Eventually.mono (scan_step hq hp hpre hA) fun st' h => by
      rcases h with h | ⟨g', h, hl⟩ | ⟨g', h⟩
      · exact .inl h
      · exact .inr ⟨scanNode down, g', toScan down g' st' h, by rw [μ_scan]; have := h20 g'; omega⟩
      · exact .inr ⟨3, g', h, by show 2 ^ 65 < _; have := h20 g; omega⟩
  match n, hA with
  | 0, hA =>
    exact Eventually.mono (c0_step hp hpre hA) fun st' ⟨down, g', h⟩ =>
      .inr ⟨scanNode down, g', toScan down g' st' h, by rw [μ_scan]; show _ < 2 ^ 70; have := h20 g'; omega⟩
  | 1, hA => exact scan true hA
  | 2, hA => exact scan false hA

/-- **From the entry to the table**: given each node's step, the function's end. -/
theorem table_spec (hp : Placed C.code k) (hpre : Pre K rt S σ xs m0)
    (hstep : ∀ n g st, AtP sz k S xs m0 (node sz tail n) (fact K rt σ xs m0 tfact n) g st →
      Eventually (step1 Host.exe) (Next K k S rt σ xs m0 tail tfact tμ (μ tμ n g st.data)) st) :
    Eventually (step1 Host.exe) (DoneP K rt S σ xs m0) ⟨m0, Host.addrOf k⟩ :=
  Eventually.bind (entry_step (C := C) hp hpre) fun _ ⟨_, hA⟩ =>
    Cfg.spec2 (node sz tail) (fun _ => Hs m0 sz xs.length) (fact K rt σ xs m0 tfact) (μ tμ) hstep (j := 0) hA

end

end

end ProverAsm.Bus.X64.Sort.IpnKey
