module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Facts
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort.Next

/-!
# `quicksort`: from cut to cut

Every region of a cut after the entry is the frame (region 0), a read-only region of the function's
own bytes, or a born region in `v` or the scratch (`RegionOk`), the born ones pairwise apart
(`BornApart`). Each cut's facts (`Pq`) carry that with the direction flag and the runtime's
invariant, so that a leaf at the next cut needs only the next cut's regions and its own facts
(`next_at`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- A region of a cut: the frame; a read-only region of the function's own bytes; a born region in
`v` or the scratch. -/
abbrev RegionOk (σ : RtState) (S : Nat) (m0 : MachineData) (B : Cut2) (r : Nat) (b : BitVec 64)
    (n : Nat) : Prop :=
  ScratchSort.RegionOk 128 σ S m0 B r b n

/-- Every region of the cut is `RegionOk`. -/
abbrev RegsOk (σ : RtState) (S : Nat) (m0 : MachineData) (B : Cut2) (g : Nat → BitVec 64) : Prop :=
  ScratchSort.RegsOk 128 σ S m0 B g

export ScratchSort (BornApart RegsOk.bornVS ww_of_edgeOkF)

/-- A cut's facts: the direction flag clear, the runtime's invariant, the regions, the cut's own
facts `Q`. -/
abbrev Pq [Kraken.Labels] (rt : Runtime) (σ : RtState) (S : Nat) (m0 : MachineData) (B : Cut2)
    (Q : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ScratchSort.Pq 128 rt σ S m0 B Q g d

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat} {e c sp : BitVec 64}
  {m0 : MachineData} {k : Nat}

/-- A byte of `v` or the scratch is data memory at the entry. -/
theorem VS.mapped (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {a : BitVec 64} (h : VS m0 a) :
    (m0.dmem.get? a).isSome :=
  ScratchSort.VS.mapped (pre_base hpre) h

/-- **A cut's new regions**, from `p` on: its regions are `RegionOk`, the born ones apart. -/
theorem fresh_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {d : MachineData} (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hreg : RegsOk σ S m0 B g') (hba : BornApart B g') : Fresh2 m0 d (Out σ S m0) B g' p :=
  ScratchSort.fresh_of (pre_base hpre) hS hk hreg hba

/-- A byte of the frame below the return address is in a frame cut's dirty range. -/
theorem frameByte_dirty (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {B : Cut2}
    (hcB : FrameCut B) (hdB : (0, 0, 128) ∈ B.dirty) {g' : Nat → BitVec 64} {d : MachineData}
    (e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128) {a : BitVec 64} (ha : FrameByte m0 a) :
    InLim (B.envAt k g' d) B.dirty a :=
  ScratchSort.frameByte_dirty (pre_base hpre) hS hcB hdB e17 ha

/-- **A leaf at the next cut**, given the next cut's regions, its aliases and its own facts. -/
theorem next_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hcB : FrameCut B) (hdB : (0, 0, 128) ∈ B.dirty)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' A B p Sy (writable A) = true)
    (hreg : RegsOk σ S m0 B (gOf σ' (A.envAt k g st.data)))
    (hba : BornApart B (gOf σ' (A.envAt k g st.data)))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ' (A.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') (gOf σ' (A.envAt k g st.data)) st' (rtRel σ.own) :=
  ScratchSort.next_at (pre_base hpre) hS hA hcA hcB hdB hm hpc hok hreg hba hal hbd hQ

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
