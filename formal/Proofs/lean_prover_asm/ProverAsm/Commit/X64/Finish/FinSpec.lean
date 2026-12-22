module

public import ProverAsm.Commit.X64.Finish.FinRv

/-!
# `MerkleBuilder::finish`'s contract

`finish_spec`: the ingested code placed on the host meets `FinishSpec`, given `realloc`'s contract
with `Sr` bytes of stack and `Sr + 64` bytes for `finish`, and `drop_in_place::<Progress>`'s contract
(`DropSpec`, proved by `drop_spec` from `free`'s) on `finish`'s stack. The cuts as a table
(`fnode`, `ffact`), each step strictly decreasing `fμ`: three per flag left and the cut's phase.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleBuilderFinish

set_option Elab.async false

@[expose] public section

/-- The cuts. -/
def fnode : Nat → Cut2
  | 0 => fH | 1 => fL | _ => fRv

/-- The cuts' facts. -/
def ffact [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (st : Builder) (np : BitVec 64) (fp : Option (BitVec 64 × Nat))
    (m0 : MachineData) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PFh rt σ0 st np fp m0 | 1 => PFl rt σ0 st np fp m0 | _ => PFrv rt σ0 st np fp m0

/-- The measure: three per flag left, and the cut's phase. -/
def fμ : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ => 3 * ((g 20).toNat - (g 21).toNat) + 2
  | 1, g, _ => 3 * ((g 20).toNat - (g 21).toNat) + 1
  | _, _, _ => 0

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat}

/-- **`MerkleBuilder::finish` meets its contract**, with `realloc`'s contract for `Sr` bytes of stack,
`Sr + 64` bytes for `finish`, and `drop_in_place::<Progress>`'s on `finish`'s stack, for a batch width
`lanes` between `1` and `512` (the flags give a tree, `flagsAt_finish`). At the tier's concrete width
(`Merkle.Theorems`; x86v3's `Lane::WIDTH` is `4`) `decide` discharges `0 < lanes` and `lanes ≤ 512`. -/
theorem finish_spec (hp : Placed code k) (hreal : ReallocSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hdrop : DropSpec rt S) {lanes : Nat} (hl0 : 0 < lanes) (hl512 : lanes ≤ 512) : FinishSpec rt S lanes := by
  intro σ0 st np up ups fp m0 hpre
  have hS : 64 ≤ S := by omega
  have hl : Kraken.label! finishLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (fentry_step hp hpre hS) fun s hs => ?_
  rcases hs with hs | ⟨g, hA⟩
  · exact .done _ (.inr hs)
  refine Eventually.mono (Cfg.spec2 fnode (fun _ _ _ => False) (ffact rt σ0 st np fp m0) fμ
    (Q := FDone rt S σ0 st np up ups fp m0) (fun j g s hA => ?_) (j := 0) hA) fun _ h => h
  match j, hA with
  | 0, hA =>
    obtain ⟨-, -, -, -, hle, -⟩ := hA.p
    exact Eventually.mono (fh_step hp hpre hl0 hl512 hreal hSr hdrop hA) fun s' h => by
      rcases h with h | ⟨g', h⟩ | ⟨g', h, e20, e21⟩
      · exact .inl h
      · exact .inr ⟨2, g', h, by simp only [fμ]; omega⟩
      · exact .inr ⟨1, g', h, by simp only [fμ, e20, e21]; omega⟩
  | 1, hA =>
    obtain ⟨-, hlt, -⟩ := hA.p
    exact Eventually.mono (fl_step hp hpre hS hA) fun s' h => by
      rcases h with h | ⟨g', h, e20, e21⟩
      · exact .inl (.inr h)
      · exact .inr ⟨0, g', h, by simp only [fμ]; rw [e20, e21]; omega⟩
  | j + 2, hA =>
    exact Eventually.mono (frv_step hp hpre hS hdrop hA) fun s' h => .inl h

end

end

/-- info: 'ProverAsm.Commit.X64.Finish.finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finish_spec

end ProverAsm.Commit.X64.Finish
