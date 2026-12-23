module

public import ProverAsm.Commit.X64.Keep.SegXadd

/-!
# A sink call's return, from cuts that read nothing of the model

After a `lock xadd` that does not fill its unit the claim's task is done, and other claims may still add into
that unit's counter, so memory no longer holds the model's builder as `complete`'s cut `cXa` states it (`PA`).
The run from there to the sink call's return reads only the frames on the call's stack, so these walks take
cuts whose facts are only the direction flag:

- `cXa_exitR`: from `complete`'s `cXa`, the counter's old value plus the arrival short of the unit, the machine
  reaches `complete`'s return, its callee-saved registers and memory off its stack kept (`cXa_stepR`'s first
  leaf, without the model);
- `cC_exitR`: from `absorb`'s `cC` with any outer memory `X`, the epilogue returns, memory changed only on
  `absorb`'s stack (`Absorb.absorb_exit_wR`'s walk, without the model);
- `ret_tail`: `absorb`'s return is the sink closure's, after its tail jump (`Sink.Tail`);
- `At2.weakenOut`: a cut holds with more outer memory, its regions still outside it.

`cXa_exitIn` and `cC_exitIn` are the walks confined to sets that hold `complete`'s and `absorb`'s own accesses.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW)
open ProverAsm.Commit.X64.Finish (AtF)
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open LeanVM.Parameters

@[expose] public section

section
variable [Host] {k fsz : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {C : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut with more outer memory**: `Out'` holds `Out` and no byte of a region the cut does not bear. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.weakenOut (hA : At2 k m0 fsz Out H C P g st)
    {Out' : BitVec 64 → Prop} (hO : ∀ a, Out a → Out' a)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (C.regions g)[r]? = some (b, n) → r ∉ C.born →
      ∀ i < n, ¬ Out' (b + BitVec.ofNat 64 i)) :
    At2 k m0 fsz Out' H C P g st :=
  { hA with
    frame := hA.frame.mono fun _ h ↦ h.elim .inl fun h ↦ h.elim (.inr ∘ .inl) fun h ↦
      h.elim (fun h ↦ .inr (.inr (.inl (hO _ h)))) (.inr ∘ .inr ∘ .inr)
    outer := hout
    born := fun r hr b n hb i hi ↦ (hA.born r hr b n hb i hi).imp_left (hO _) }

end

/-! ## `complete`'s return, the unit not filled -/

section
variable [Host] {k : Nat} {c : Complete.Call}
open ProverAsm.Commit.X64.Complete ProverX64V3Clmul.Commit.MerkleBuilderComplete

/-- **`complete`'s return after an arrival that does not fill its unit**: from `cXa` with any facts but a clear
direction flag, the counter's old value (ghost `44`) plus the arrival (`38`) below `2^64` and short of the unit
(`31`), the machine reaches `complete`'s return, its callee-saved registers and mapped memory kept and memory
off its stack as at `cXa`; under any step relation that takes the steps within `complete`'s accesses. -/
theorem cXa_exitR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : PreC c) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out c.Hx cXa P g st) (hdf : st.data.df = false)
    (h64 : (g 44).toNat + (g 38).toNat < 2 ^ 64) (hne : (g 44).toNat + (g 38).toNat ≠ (g 31).toNat) :
    Eventually tr (fun s ↦ s.pc = retOf c.m0 ∧ rspOf s.data = rspOf c.m0 + 8#64 ∧ Saved c.m0 s.data ∧
      s.data.df = false ∧ ∀ a, ¬ scratch c.m0 c.S a → s.data.dmem.get? a = st.data.dmem.get? a) st := by
  have hcond : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31) =
      decide ((g 44).toNat + (g 38).toNat = (g 31).toNat) := by
    rw [eq_toNat, add_toNat (by omega), Nat.add_comm]
  refine At2.walkR hlift hk hA (hp.cut_in2 hA rfl (by decide)) (cuts := cuts) (jt := jumpTable code) wXa
    ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => ?_, fun s ⟨_, hc, _⟩ => ?_, fun s ⟨_, hc, _⟩ => ?_, trivial⟩
  · obtain ⟨hpc', hrsp, hsv, -⟩ := At2.exit hA hm hpc eXa_exit
    exact .done _ ⟨hpc', hrsp, hsv, (df_leaf hm).trans hdf, hp.frame_leaf hA rfl hm wXa_ww.1⟩
  · have hc2 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31))) = false := hc.2.1
    rw [hcond] at hc2
    exact absurd (by simpa using hc2) hne
  · have hc2 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31))) = false := hc.2.1
    rw [hcond] at hc2
    exact absurd (by simpa using hc2) hne

/-- **`complete`'s return after an arrival that does not fill its unit, confined** (`cXa_exitR`), each step within
`Rd` and `Wr`, which hold `complete`'s own code's accesses. -/
theorem cXa_exitIn {rt : Runtime} {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, completeRd c q → Rd q)
    (hWr : ∀ q, completeWr c q → Wr q) (hk : Placed code k) (hp : PreC c)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out c.Hx cXa P g st) (hdf : st.data.df = false)
    (h64 : (g 44).toNat + (g 38).toNat < 2 ^ 64) (hne : (g 44).toNat + (g 38).toNat ≠ (g 31).toNat) :
    Eventually (step0In Host.exe rt Rd Wr) (fun s ↦ s.pc = retOf c.m0 ∧ rspOf s.data = rspOf c.m0 + 8#64 ∧
      Saved c.m0 s.data ∧ s.data.df = false ∧
      ∀ a, ¬ scratch c.m0 c.S a → s.data.dmem.get? a = st.data.dmem.get? a) st :=
  cXa_exitR (lift_step0In hRd hWr) hk hp hA hdf h64 hne

end

/-! ## `absorb`'s return from `cC` -/

section
variable [Host] {ka : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m1 : MachineData}

/-- **`absorb`'s return from `cC`, without the model**: from `cC` with any outer memory `X` and any facts but a
clear direction flag, the epilogue reaches `absorb`'s return, its callee-saved registers and mapped memory kept
and memory off `absorb`'s stack as at `cC`; `absorb`'s precondition at its entry `m1` (which reads only the
entry) places its frame; under any step relation that takes the steps within `absorb`'s accesses. -/
theorem cC_exitR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Absorb.Lift σ0 S m1 st np first xs tr)
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1) (hS : Absorb.fsz ≤ S)
    {X : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s0 : MachineState} (hA : AtF ka m1 Absorb.fsz σ0 S X Absorb.cC P g s0) (hdf : s0.data.df = false) :
    Eventually tr (fun s ↦ s.pc = retOf m1 ∧ rspOf s.data = rspOf m1 + 8#64 ∧ Saved m1 s.data ∧
      s.data.df = false ∧ SameOutside s0.data.dmem s.data.dmem (scratchRet m1 S)) s0 := by
  refine At2.walkR hlift hpa hA (Absorb.cut_in h hS hA rfl rfl rfl) (cuts := Absorb.cuts)
    (jt := jumpTable ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code) Absorb.wC ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  obtain ⟨hpc', hrsp', hsv, -⟩ := hA.exit hm hpc (lim := Absorb.limF) Absorb.eR_ok
  exact ⟨hpc', hrsp', hsv, (df_leaf hm).trans hdf,
    Absorb.same_leaf (Absorb.apre_rt h) hS hA rfl hm Absorb.eR_ww⟩

/-- **`absorb`'s return from `cC`, confined** (`cC_exitR`), each step within `Rd` and `Wr`, which hold
`absorb`'s accesses. -/
theorem cC_exitIn {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, Absorb.absorbRd σ0 S m1 st np first xs q → Rd q)
    (hWr : ∀ q, Absorb.absorbWr σ0 S m1 st np first xs q → Wr q)
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1) (hS : Absorb.fsz ≤ S)
    {X : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s0 : MachineState} (hA : AtF ka m1 Absorb.fsz σ0 S X Absorb.cC P g s0) (hdf : s0.data.df = false) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun s ↦ s.pc = retOf m1 ∧ rspOf s.data = rspOf m1 + 8#64 ∧
      Saved m1 s.data ∧ s.data.df = false ∧ SameOutside s0.data.dmem s.data.dmem (scratchRet m1 S)) s0 :=
  cC_exitR (Absorb.lift_segIn hRd hWr) hpa h hS hA hdf

end

/-! ## The sink closure's return -/

section

/-- **`absorb`'s return is the sink closure's**: from the closure's entry `m`, whose tail jump enters `absorb`
at `m1` (`Sink.Tail`), a return from `m1` with its callee-saved registers and mapped memory kept returns from
the closure, keeping them. -/
theorem ret_tail {m m1 : MachineData} (ht : Sink.Tail m m1) {s : MachineState}
    (h : s.pc = retOf m1 ∧ rspOf s.data = rspOf m1 + 8#64 ∧ Saved m1 s.data ∧ s.data.df = false) :
    s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Saved m s.data ∧ s.data.df = false := by
  obtain ⟨hpc, hrsp, ⟨hsv, hkept⟩, hdf⟩ := h
  refine ⟨hpc.trans (Sink.retOf_tail ht), hrsp.trans (by rw [Sink.rspOf_tail ht]), ⟨fun r hr => ?_, ?_⟩, hdf⟩
  · rw [hsv r hr]
    exact ht.2.2.2 r (by rintro rfl; exact absurd hr (by decide))
  · rw [← ht.1]; exact hkept

end

end

#guard_axioms cXa_exitR
#guard_axioms cC_exitR
#guard_axioms ret_tail

end ProverAsm.Commit.X64.Keep
