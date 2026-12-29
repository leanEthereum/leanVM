module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Cuts
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort.Next

/-!
# `drift::sort`: the memory it reads and writes

`drift::sort` is a sort of `v` with a scratch (`ScratchSort`), its frame the 816 bytes below the
return address. It only reads `sizes`, the closure and the captured `sizes`' pointer and length
(`rsMine`): its precondition is a `ScratchSort.Base` over them (`pre_base`), and they are at every
cut as at the entry (`sizes_of`, `clos_of`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ScratchSort (Base VS Hv Mine Keeps BornApart)

set_option Elab.async false

@[expose] public section

/-- The function's outer memory. -/
abbrev Out (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop := ScratchSort.Out 816 σ S m0 a

/-- A cut whose frame is its first region, 824 bytes, its dirty range the 816 below the return
address. -/
abbrev FrameCut (c : Cut2) : Prop := ScratchSort.FrameCut 816 c

/-- Every region of the cut is `RegionOk`. -/
abbrev RegsOk (σ : RtState) (S : Nat) (m0 : MachineData) (B : Cut2) (g : Nat → BitVec 64) : Prop :=
  ScratchSort.RegsOk 816 σ S m0 B g

/-- A cut's facts. -/
abbrev Pq [Kraken.Labels] (rt : Runtime) (σ : RtState) (S : Nat) (m0 : MachineData) (B : Cut2)
    (Q : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ScratchSort.Pq 816 rt σ S m0 B Q g d

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 816 (gotLabs syms)

/-- The regions of `drift::sort`'s precondition that it only reads: `sizes`, the closure, the
captured `sizes`' pointer and length. -/
def rsMine (sizes : List Nat) (sp e c : BitVec 64) : List (BitVec 64 × Nat) :=
  [(sp, 8 * sizes.length), (e, 8), (c, 16)]

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **`drift::sort`'s precondition as a sort with a scratch.** -/
theorem pre_base (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) :
    Base rt S σ xs (rsMine sizes sp (reg m0 .r9) c) m0 := by
  obtain ⟨hrt, hv, hn, -, -, hms, -, -, -, ⟨he, hcs, hcl, hsz⟩, hreg, hdf, hend, -⟩ := hpre
  refine ⟨hrt, hv, hn, hms, fun x hx => ?_, hreg, hdf, hend⟩
  simp only [rsMine, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact StackOffsets.usizes_mapped hsz
  · exact fun j hj => by rw [ProverAsm.Bus.X64.bytes_of_usizeAt he j hj]; rfl
  · intro j hj
    rcases Nat.lt_or_ge j 8 with h | h
    · rw [ProverAsm.Bus.X64.bytes_of_usizeAt hcs j h]; rfl
    · have := ProverAsm.Bus.X64.bytes_of_usizeAt hcl (j - 8) (by omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
      rw [this]; rfl

/-- **The closure**, where the function's own bytes are kept. -/
theorem clos_of (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) {d : DataMem}
    (hk : Keeps σ S m0 d) : ClosAt d (reg m0 .r9) c sp sizes := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨he, hcs, hcl, hsz⟩, -⟩ := hpre
  have hk' := fun (x : BitVec 64 × Nat) (hx : x ∈ rsMine sizes sp (reg m0 .r9) c) i (hi : i < x.2) =>
    ScratchSort.Keeps.mem hb hk hx hi
  refine ⟨ProverAsm.Bus.X64.UsizeAt.of_eq he fun i hi => hk' (reg m0 .r9, 8) (by simp [rsMine]) i hi,
    ProverAsm.Bus.X64.UsizeAt.of_eq hcs fun i hi => hk' (c, 16) (by simp [rsMine]) i (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hcl fun i hi => ?_,
    StackOffsets.UsizesAt.of_eq hsz fun i hi => hk' (sp, _) (by simp [rsMine]) i hi⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk' (c, 16) (by simp [rsMine]) (8 + i) (by omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
