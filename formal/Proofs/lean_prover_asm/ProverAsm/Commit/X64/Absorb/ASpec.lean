module

public import ProverAsm.Commit.X64.Absorb.AW
public import ProverAsm.Commit.X64.Absorb.AExit
public import ProverAsm.Commit.X64.Absorb.OnceInit
public import ProverAsm.Heavy

/-!
# `MerkleBuilder::absorb`'s contract

The cut tree's chunks' loop as a table of cuts (`anode`, `afact`), each step strictly decreasing `aμ`: per
chunk left `L = 2 cut + 6`, per level left of the chunk's climb two (`absorb_loop`, from chunk `0`'s head to
the call of `complete`, `IntoComplete`). `absorb_spec`: from the entry through the block's checks and claim to
the flag's swap (`to_xchg`), the uncut tree's leaves or the cut tree's loop to `complete`'s call (`cS_into`),
`complete` (`IntoComplete.run`), then the return (`absorb_exit`); `#guard_axioms` checks its axioms.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Statement.Keccak (HashManySpec hashManyStack LeafHashSpec leafHashStack)
open LeanVM.Parameters LeanVM.Semantics

set_option Elab.async false

@[expose] public section

/-- The loop's cuts. -/
def anode : Nat → Cut2
  | 0 => cH | 1 => cL | 2 => cI | 3 => cK | _ => cM

/-- The loop's facts: the chunk's index from ghost 33 (46 after its tops), the climb's level from the levels
left (ghost 43). -/
def afact [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (m0 : MachineData) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0, g => PH rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs
      (g 33).toNat g
  | 1, g => PL rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs
      (g 33).toNat g
  | 2, g => PI rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs
      (g 33).toNat (st.cut - (g 43).toNat) g
  | 3, g => PK rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs
      (g 33).toNat (st.cut - (g 43).toNat) g
  | _, g => PM rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs
      ((g 46).toNat - 1) g

theorem afact_H [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} {g : Nat → BitVec 64} {d : MachineData} :
    afact rt S lanes σ0 st np up ups fp done first xs m0 0 g d ↔
      PH rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs (g 33).toNat g d := Iff.rfl
theorem afact_L [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} {g : Nat → BitVec 64} {d : MachineData} :
    afact rt S lanes σ0 st np up ups fp done first xs m0 1 g d ↔
      PL rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs (g 33).toNat g d := Iff.rfl
theorem afact_I [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} {g : Nat → BitVec 64} {d : MachineData} :
    afact rt S lanes σ0 st np up ups fp done first xs m0 2 g d ↔
      PI rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs (g 33).toNat (st.cut - (g 43).toNat) g d := Iff.rfl
theorem afact_K [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} {g : Nat → BitVec 64} {d : MachineData} :
    afact rt S lanes σ0 st np up ups fp done first xs m0 3 g d ↔
      PK rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs (g 33).toNat (st.cut - (g 43).toNat) g d := Iff.rfl
theorem afact_M [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} {g : Nat → BitVec 64} {d : MachineData} {j : Nat} :
    afact rt S lanes σ0 st np up ups fp done first xs m0 (j + 4) g d ↔
      PM rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs ((g 46).toNat - 1) g d := Iff.rfl

/-- The block's chunks, `n / c`. -/
abbrev aChunks (st : Builder) (xs : List K) : Nat :=
  8 * xs.length / st.leaves.rowBytes / min (8 * xs.length / st.leaves.rowBytes) 256

/-- The measure: `L = 2 cut + 6` per chunk left, two per level left of a chunk's climb, and the cut's phase. -/
def aμ (st : Builder) (xs : List K) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ => (aChunks st xs - (g 33).toNat) * (2 * st.cut + 6) + 2
  | 1, g, _ => (aChunks st xs - (g 33).toNat) * (2 * st.cut + 6) + 1
  | 2, g, _ => (aChunks st xs - ((g 33).toNat + 1)) * (2 * st.cut + 6) + 2 * (g 43).toNat + 4
  | 3, g, _ => (aChunks st xs - ((g 33).toNat + 1)) * (2 * st.cut + 6) + 2 * (g 43).toNat + 3
  | _, g, _ => (aChunks st xs - (g 46).toNat) * (2 * st.cut + 6) + 3

/-- The chunks' count from the ghosts. -/
theorem aChunks_eq {st : Builder} {xs : List K} {g : Nat → BitVec 64} (hsh : Shape st xs g) :
    (g 20).toNat / (g 23).toNat = aChunks st xs := by
  obtain ⟨-, -, h20, h23, -⟩ := hsh
  rw [h23, h20]

/-- A chunk more of the measure. -/
theorem chunk_mul (M kc L : Nat) (h : kc < M) : (M - kc) * L = (M - (kc + 1)) * L + L := by
  rw [← Nat.succ_mul]; congr 1; omega

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **The chunks' loop**: from chunk `0`'s head, every chunk's leaves, climb and tops, to the cut tree's call
of `complete`, every return in its contract at `cC`, or a stop; under any step relation that takes the steps within `absorb`'s accesses. -/
theorem absorb_loopR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hC : HashedOk st first xs) (hS : fsz ≤ S) {Sl Sh Sm Sc : Nat}
    (hleaf : LeafR σ0 S m0 st np first xs tr Sl) (hSl : leafHashStack Sl + fsz ≤ S) (hhm : HashManyR σ0 S m0 st np first xs tr Sh)
    (hSh : hashManyStack Sh + fsz ≤ S) (hmc : MemcpyR σ0 S m0 st np first xs tr Sm) (hSm : Sm + fsz ≤ S)
    (hSc : Sc + fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cH
      (PH rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs 0) g s0) :
    Eventually tr (fun s => AtStop s ∨ IntoComplete Sc lanes (fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s)
        (BackW k m0 σ0 S (Xa m0 st np up ups fp)) s)
      s0 := by
  have h33 : (g 33).toNat = 0 := hA.p.2.1.1
  refine Cfg.spec2R anode (fun _ _ _ => False) (afact rt S lanes σ0 st np up ups fp done first xs m0) (aμ st xs)
    (fun j g s hA => ?_) (j := 0) { hA with p := afact_H.2 (by rw [h33]; exact hA.p) }
  match j, hA with
  | 0, hA =>
    exact Eventually.monoR (cL_stepR hlift hp h hS hSl hleaf (kc := (g 33).toNat) (g := g) { hA with p := afact_H.1 hA.p })
      fun s' ⟨g', h'⟩ => by
        have e := h'.p.1.2.1.1
        refine .inr ⟨1, g', { h' with p := afact_L.2 (by rw [e]; exact h'.p) }, ?_⟩
        simp only [aμ]; rw [e]; omega
  | 1, hA =>
    have hP := afact_L.1 hA.p
    have hkn := hP.1.2.2
    rw [aChunks_eq hP.1.1.2.2.2.1] at hkn
    exact Eventually.monoR (cI0_stepR hlift hp h hS (kc := (g 33).toNat) (g := g) { hA with p := hP })
      fun s' ⟨g', h'⟩ => by
        have e := h'.p.1.2.1.1
        have e43 := h'.p.2.2.1
        refine .inr ⟨2, g', { h' with p := afact_I.2 (by rw [e, e43, Nat.sub_zero, Nat.sub_self]; exact h'.p) }, ?_⟩
        simp only [aμ]; rw [e, e43, Nat.sub_zero, chunk_mul _ _ _ hkn]; omega
  | 2, hA =>
    have hP := afact_I.1 hA.p
    have e43 := hP.2.2.1
    exact Eventually.monoR (cK_stepR hlift hp h hS hSh hhm (kc := (g 33).toNat) (t := st.cut - (g 43).toNat) (g := g)
      { hA with p := hP }) fun s' ⟨g', h'⟩ => by
        have e := h'.p.1.2.1.1
        have e43' := h'.p.2.2.1
        refine .inr ⟨3, g', { h' with p := afact_K.2 (by
          rw [e, show st.cut - (g' 43).toNat = st.cut - (g 43).toNat by omega]; exact h'.p) }, ?_⟩
        simp only [aμ]; rw [e]; omega
  | 3, hA =>
    have hP := afact_K.1 hA.p
    have htc := hP.2.1
    have e43 := hP.2.2.1
    exact Eventually.monoR (cK_nextR hlift hp h hS hSm hmc (kc := (g 33).toNat) (t := st.cut - (g 43).toNat) (g := g)
      { hA with p := hP }) fun s' h' => by
        rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
        · have e := h'.p.1.2.1.1
          have e43' := h'.p.2.2.1
          have htc' := h'.p.2.1
          refine .inr ⟨2, g', { h' with p := afact_I.2 (by
            rw [e, show st.cut - (g' 43).toNat = st.cut - (g 43).toNat + 1 by omega]; exact h'.p) }, ?_⟩
          simp only [aμ]; rw [e]; omega
        · have e := h'.p.2.1.1
          refine .inr ⟨4, g', { h' with p := (afact_M (j := 0)).2 (by rw [e, Nat.add_sub_cancel]; exact h'.p) }, ?_⟩
          simp only [aμ]; rw [e]; omega
  | j + 4, hA =>
    have hP := afact_M.1 hA.p
    have e46 := hP.2.1.1
    exact Eventually.monoR (cM_nextR hlift hp h hC hS hSc (kc := (g 46).toNat - 1) (g := g) { hA with p := hP })
      fun s' h' => by
        rcases h' with h' | ⟨g', h'⟩ | h'
        · exact .inl (.inl h')
        · have e := h'.p.2.1.1
          refine .inr ⟨0, g', { h' with p := afact_H.2 (by rw [e]; exact h'.p) }, ?_⟩
          simp only [aμ]; rw [e, ← e46]; omega
        · exact .inl (.inr h')

/-- **The chunks' loop** (`absorb_loopR`). -/
theorem absorb_loop (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hC : HashedOk st first xs) (hS : fsz ≤ S) {Sl Sh Sm Sc : Nat}
    (hleaf : LeafHashSpec Sl) (hSl : leafHashStack Sl + fsz ≤ S) (hhm : HashManySpec Sh)
    (hSh : hashManyStack Sh + fsz ≤ S) (hmc : MemcpySpec Sm) (hSm : Sm + fsz ≤ S)
    (hSc : Sc + fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cH
      (PH rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs 0) g s0) :
    Eventually (step1 Host.exe) (fun s => AtStop s ∨ IntoComplete Sc lanes (fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s)
        (BackW k m0 σ0 S (Xa m0 st np up ups fp)) s)
      s0 :=
  absorb_loopR lift_step1 hp h hC hS hleaf.toR hSl hhm.toAbsorbR hSh hmc.toR hSm hSc hA

/-- **To the claim's swap**: from `absorb`'s entry, for a block that fits (`MerkleFits`), through the block's
checks and claim (`OnceLock`'s initialization the first time) to `cX`, the block's flag's `xchgb`, or a stop in
`OnceLock::initialize` (a failed allocation); under any step relation that takes the steps within `absorb`'s
accesses. -/
theorem to_xchgR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sr : Nat} (honce : OnceR rt σ0 S m0 st np first xs tr Sr) (hSr : Sr + fsz ≤ S)
    (hfit : ∃ kb, MerkleFits (reg m0 .rdi) kb first xs.length m0.dmem) :
    Eventually tr (fun s => AtStop s ∨ ∃ g, AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cX
      (PX rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨kb, hfit⟩ := hfit
  refine (aentry_stepR hlift hp h hS).bindR fun s ⟨g, hA⟩ => ?_
  refine (c4_stepR hlift hp h hS hA hfit).bindR fun s ⟨g, hA⟩ => ?_
  refine (c8_stepR hlift hp h hS honce hSr hA hfit).bindR fun s hs => ?_
  rcases hs with hs | ⟨g, hA | hA⟩
  · exact .done _ (.inl hs)
  · exact (cO_stepR hlift hp h hS hA).bindR fun s ⟨g, hA⟩ => (c13_stepR hlift hp h hS hA hfit).monoR
      fun _ h => .inr h
  · exact (c13_stepR hlift hp h hS hA hfit).monoR fun _ h => .inr h

/-- **To the claim's swap** (`to_xchgR`). -/
theorem to_xchg (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sr : Nat} (honce : OnceInitSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (hfit : ∃ kb, MerkleFits (reg m0 .rdi) kb first xs.length m0.dmem) :
    Eventually (step1 Host.exe) (fun s => AtStop s ∨ ∃ g, AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cX
      (PX rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s)
      ⟨m0, Host.addrOf k⟩ :=
  to_xchgR lift_step1 hp h hS honce.toR hSr hfit

/-- **From the claimed block to `complete`**: from `cS`, the uncut tree's leaves or the cut tree's chunks, to
the call of `complete`, every return in its contract at `cC`, or a stop; under any step relation that takes the steps within `absorb`'s accesses. -/
theorem cS_intoR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hC : HashedOk st first xs) (hS : fsz ≤ S) {Sl Sh Sm Sc : Nat}
    (hleaf : LeafR σ0 S m0 st np first xs tr Sl) (hSl : leafHashStack Sl + fsz ≤ S) (hhm : HashManyR σ0 S m0 st np first xs tr Sh)
    (hSh : hashManyStack Sh + fsz ≤ S) (hmc : MemcpyR σ0 S m0 st np first xs tr Sm) (hSm : Sm + fsz ≤ S)
    (hSc : Sc + fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0) :
    Eventually tr (fun s => AtStop s ∨ IntoComplete Sc lanes (fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s)
        (BackW k m0 σ0 S (Xa m0 st np up ups fp)) s)
      s0 := by
  refine (cS_stepR hlift hp h hS hSl hleaf hA).bindR fun s hs => ?_
  rcases hs with ⟨g, hA | hA⟩
  · exact cU_intoR hlift hp h hC hS hSc hA
  · exact (c28_stepR hlift hp h hS hA).bindR fun s ⟨g, hA⟩ =>
      absorb_loopR hlift hp h hC hS hleaf hSl hhm hSh hmc hSm hSc hA

/-- **From the claimed block to `complete`** (`cS_intoR`). -/
theorem cS_into (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hC : HashedOk st first xs) (hS : fsz ≤ S) {Sl Sh Sm Sc : Nat}
    (hleaf : LeafHashSpec Sl) (hSl : leafHashStack Sl + fsz ≤ S) (hhm : HashManySpec Sh)
    (hSh : hashManyStack Sh + fsz ≤ S) (hmc : MemcpySpec Sm) (hSm : Sm + fsz ≤ S)
    (hSc : Sc + fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0) :
    Eventually (step1 Host.exe) (fun s => AtStop s ∨ IntoComplete Sc lanes (fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s)
        (BackW k m0 σ0 S (Xa m0 st np up ups fp)) s)
      s0 :=
  cS_intoR lift_step1 hp h hC hS hleaf.toR hSl hhm.toAbsorbR hSh hmc.toR hSm hSc hA

/-- **`MerkleBuilder::absorb` meets its contract**, given the contracts of the functions it calls, each with its
stack below `absorb`'s frame: `OnceLock::initialize` (`initStack So` bytes; `once_init_spec`, from its code and
its closure's, placed at `ki` and `kc`, `Once::call`'s contract and `calloc`'s), `LeafHasher::hash` (`Sl`),
`hash_many_from_state_uninit` (`Sh`), `memcpy` (`Sm`) and `MerkleBuilder::complete` (`Sc`), and a batch width
between `1` and `512` (`complete`'s climb; `Merkle.Theorems` discharges it, x86v3's `Lane::WIDTH` is `4`). -/
theorem absorb_spec (hp : Placed code k) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {ki kc So Sl Sh Sm Sc : Nat}
    (hpi : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpc : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc)
    (hcall : OnceCallSpec rt (So + Once.closureFrame)) (hcal : CallocSpec rt So)
    (hSo : OnceInit.initStack So + fsz ≤ S) (hleaf : LeafHashSpec Sl)
    (hSl : leafHashStack Sl + fsz ≤ S) (hhm : HashManySpec Sh) (hSh : hashManyStack Sh + fsz ≤ S)
    (hmc : MemcpySpec Sm) (hSm : Sm + fsz ≤ S) (hcomp : CompleteSpec Sc lanes) (hSc : Sc + fsz ≤ S) :
    AbsorbSpec rt S lanes := by
  intro σ0 st np up ups fp done first xs m0 h0
  have hF := h0.2.2.2.2.2.1
  have h := AbsorbPre.weak h0
  have hS : fsz ≤ S := by omega
  have hlab : Kraken.label! absorbLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hlab, Nat.add_zero]
  obtain ⟨kb, hfit, hnd⟩ := AbsorbPre.fits h0
  refine (to_xchg hp h hS
    (OnceInit.once_init_spec hpi hcall (Once.closure_spec hpc hcal)) hSo ⟨kb, hfit⟩).bind fun s hs => ?_
  rcases hs with hs | ⟨g, hA⟩
  · exact .done _ (.inr hs)
  refine (cX_step hp h hS hA hfit hnd).bind fun s ⟨g, hA⟩ => ?_
  refine (cS_into hp h (hashedOk_of_flags h hF hl0 hl hA.p) hS hleaf hSl hhm hSh hmc hSm hSc hA).bind fun s hs => ?_
  rcases hs with hs | hs
  · exact .done _ (.inr hs)
  refine (hs.run hcomp).bind fun s ⟨g, hA⟩ => ?_
  exact (absorb_exit hp h hF hS hl0 hl hA).mono fun _ h => .inl h

end

#guard_axioms absorb_spec

end

end ProverAsm.Commit.X64.Absorb
