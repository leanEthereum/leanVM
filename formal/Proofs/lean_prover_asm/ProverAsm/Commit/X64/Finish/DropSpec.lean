module

public import ProverAsm.Commit.X64.Finish.DropLoop

/-!
# `drop_in_place::<Progress>`'s contract

`drop_spec`: the ingested code placed on the host meets `DropSpec`, given `free`'s contract with `Sr`
bytes of stack and `Sr + 48` bytes for the function. The cuts as a table (`dnode`, `dfact`), each step
strictly decreasing `dμ`: three per level left and the cut's phase.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Commit.MerkleProgressProgress

set_option Elab.async false

@[expose] public section

/-- The cuts. -/
def dnode : Nat → Cut2
  | 0 => dA | 1 => dH | _ => dC

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat}

/-- The cuts' facts. -/
def dfact [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (up : BitVec 64) (ups : List (BitVec 64))
    (cnt : Nat → Nat) (fp : BitVec 64) (n : Nat) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PdA rt σ0 m0 ups cnt fp n | 1 => PdH rt σ0 m0 up ups cnt fp n
  | _ => PdC rt σ0 m0 up ups cnt fp n

/-- The measure: three per level left, and the cut's phase. -/
def dμ (ups : List (BitVec 64)) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => 3 * ups.length + 3
  | 1, g, _ => 3 * (ups.length - dj g) + 2
  | _, g, _ => 3 * (ups.length - dj g) + 1

/-- **`drop_in_place::<Progress>` meets its contract**, with `free`'s contract for `Sr` bytes of
stack and `Sr + 48` bytes for the function. -/
theorem drop_spec (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 48 ≤ S) :
    DropSpec rt S := by
  intro σ0 up ups cnt fp n m0 hpre
  have hS : 48 ≤ S := by omega
  have hl : Kraken.label! dropLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (dentry_step hp hfree hSr hpre) fun st ⟨g, hA⟩ => ?_
  refine Eventually.mono (Cfg.spec2 dnode (fun _ _ _ => False) (dfact rt σ0 m0 up ups cnt fp n) (dμ ups)
    (Q := DDone rt S σ0 up ups cnt fp n m0) (fun j g st hA => ?_) (j := 0) hA) fun _ h => h
  match j, hA with
  | 0, hA =>
    exact Eventually.mono (da_step hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h⟩ => ⟨1, g', h, by
        obtain ⟨-, h20, j, hj, h19, -⟩ := h.p
        simp only [dμ]; omega⟩
  | 1, hA =>
    obtain ⟨-, h20, j, hj, h19, -⟩ := hA.p
    have hJ := dj_eq hpre hj h20 h19
    exact Eventually.mono (dh_step hp hpre hfree hSr hA) fun st' h => by
      rcases h with h | ⟨g', h, he⟩ | ⟨g', h, he⟩
      · exact .inl h
      · obtain ⟨-, h20', j', hj', h19', -⟩ := h.p
        have := dj_eq hpre hj' h20' h19'
        exact .inr ⟨1, g', h, by simp only [dμ]; omega⟩
      · exact .inr ⟨2, g', h, by simp only [dμ]; omega⟩
  | j + 2, hA =>
    obtain ⟨-, h20, j, hj, h19, -⟩ := hA.p
    have hJ := dj_eq hpre hj h20 h19
    exact Eventually.mono (dc_step hp hpre hfree hSr hA) fun st' h => by
      rcases h with h | ⟨g', h, he⟩
      · exact .inl h
      · obtain ⟨-, h20', j', hj', h19', -⟩ := h.p
        have := dj_eq hpre hj' h20' h19'
        exact .inr ⟨1, g', h, by simp only [dμ]; omega⟩

end

end

/-- info: 'ProverAsm.Commit.X64.Finish.drop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop_spec

end ProverAsm.Commit.X64.Finish
