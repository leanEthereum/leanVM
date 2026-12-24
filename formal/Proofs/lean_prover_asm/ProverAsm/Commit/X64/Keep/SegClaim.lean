module

public import ProverAsm.Commit.X64.Keep.SegAbsorb
public import ProverAsm.Commit.X64.Keep.SegXadd

/-!
# A sink call's first segment, on the machine

The machine side of a sink call's first segment (`Keep/BlockSegs.lean`), in two runs, the first ending right
after the block's flag's swap (`xchg_atomic`), the second right after `complete`'s first `lock xadd`
(`xadd_atomic`):

- `claim_seg`: from the closure's entry to `absorb`'s `xchgb` on the block's flag (`closure_to_xchg`), then that
  one instruction to right after it (`Absorb.cX_xchg`, cut `Absorb.cXs`): the model's claim step (`cstep_claim`);
- `start_seg`: from right after the `xchgb`, the flag's test (`Absorb.cXs_step`), the block's leaves or chunks
  and `complete`'s first climb (`cS_to_xadd`) to `complete`'s first `lock xadd`, in a call `c` pinned to its
  entry's builder: the model's start, climb and arrival steps up to the arrival's access; or `absorb`'s return
  when `complete` returns without one.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PX PXs PS PC)
open ProverAsm.Commit.X64.Finish (AtF)
open LeanVM.Parameters

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}

/-- **The claim segment**: from the closure's entry `m`, the machine reaches a stop, or `absorb`'s `xchgb` on the
block's flag (`Absorb.cX`, its access `xchg_atomic`) from which one step reaches right after it (`Absorb.cXs`). -/
theorem claim_seg {kc ka lanes : Nat} (hpc : Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {m : MachineData}
    (hrm : Mapped m.dmem (rspOf m) 8) (hrnw : NoWrap (rspOf m) 8) (hdm : Mapped m.dmem (reg m .rdi) 8)
    (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hS : Absorb.fsz ≤ S) {Sr : Nat} (honce : OnceInitSpec rt Sr) (hSr : Sr + Absorb.fsz ≤ S)
    (hfit : ∀ m1, Sink.Tail m m1 → ∃ kb, MerkleFits (reg m1 .rdi) kb first xs.length m1.dmem) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ ∃ m1, Sink.Tail m m1 ∧ ∃ g,
      AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cX
        (PX rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s ∧
      step1 Host.exe s (fun s' ↦ ∃ g', AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cXs
        (PXs rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g' s'))
      ⟨m, Kraken.label! Sink.closureLabel⟩ :=
  (closure_to_xchg hpc hkc hpa hrm hrnw hdm hdnw hpre hS honce hSr hfit).mono fun _ h ↦
    h.imp_right fun ⟨m1, ht, g, hA⟩ ↦ ⟨m1, ht, g, hA,
      step1_mono (Absorb.cX_xchg hpa (hpre m1 ht) hS hA) fun _ ⟨g', h', _⟩ ↦ ⟨g', h'⟩⟩

/-- **The start segment**: from right after the `xchgb` (`Absorb.cXs`), the machine reaches a stop, `absorb`'s
return (`AbsorbRet`: `complete` returned without a `lock xadd`), or `complete`'s first `lock xadd`
(`Complete.cX`, its access `xadd_atomic`) in a call `c` from its entry, `Sc` bytes of stack and
`hash_many_from_state_uninit`'s `S0`, its builder pinned to the entry's, its group's ghosts `20`, `21`, `22` the call's `n`, `level` and `first` (the model's place `.node 64 level first n`), from whose every return in its contract
the machine is at `absorb`'s epilogue; the block's `complete` safe (`Absorb.HashedOk`), in place of the entry's
flags, and its flag clear at the entry (`hnd`). -/
theorem start_seg {ka kq : Nat} (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {m0 : MachineData}
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hS : Absorb.fsz ≤ S) {Sl Sh Sm Sc S0 : Nat}
    (hleaf : LeafHashSpec Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hhm : HashManySpec Sh)
    (hSh : hashManyStack Sh + Absorb.fsz ≤ S) (hmc : MemcpySpec Sm) (hSm : Sm + Absorb.fsz ≤ S)
    (hSc : Sc + Absorb.fsz ≤ S) (hHM : HashManySpec S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cXs
      (PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0)
    (hnd : done (first >>> (g 25).toNat) = false) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ AbsorbRet rt S σ0 st np up ups fp m0 s ∨
      ∃ c : Complete.Call, c.S = Sc ∧ c.S0 = S0 ∧ c.pin = (· = c.st) ∧ Complete.PreC c ∧
        (∀ s2, c.Done s2 → ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
          (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s2) ∧
        (∀ s2 : MachineState, s2.pc = retOf c.m0 → rspOf s2.data = rspOf c.m0 + 8#64 →
          Absorb.BackW ka m0 σ0 S (Xa m0 st np up ups fp) c.m0 s2) ∧
        ∃ g', At2 kq c.m0 Complete.fsz c.Out c.Hx Complete.cX c.PX g' s ∧
          (g' 20).toNat = c.n ∧ (g' 21).toNat = c.level ∧ (g' 22).toNat = c.first) s0 := by
  refine (Absorb.cXs_step hpa h hS hA hnd).bind fun s ⟨g1, hA1⟩ ↦ ?_
  refine (cS_to_xadd hpa hpq h hC hS hleaf hSl hhm hSh hmc hSm hSc hHM hS0 hA1).bind fun s hs ↦ ?_
  rcases hs with hs | ⟨g2, hA2⟩ | hs
  · exact .done _ (.inl hs)
  · exact (Absorb.absorb_exit_w hpa h hS hA2).mono fun _ h ↦ .inr (.inl ⟨_, h⟩)
  · exact .done _ (.inr (.inr hs))

end

end

#guard_axioms claim_seg
#guard_axioms start_seg

end ProverAsm.Commit.X64.Keep
