module

public import ProverAsm.Commit.X64.Absorb.ASpec
public import ProverAsm.Commit.X64.Keep.Sink
public import ProverAsm.Commit.X64.Keep.SegComplete
public import Elf.X64.Sym.Cfg.InstrAt

/-!
# The sink call's runs to its atomic accesses

The machine side of the claim's and the start's segments of a sink call (`Keep/SinkSteps.lean`):

- `closure_to_xchg`: from the closure's entry, through its tail jump (`Sink.closure_tail`) and `absorb`'s
  checks and claim (`Absorb.to_xchg`), to `absorb`'s `xchgb` on the block's flag (`Absorb.cX`), for an entry
  whose state at `absorb`'s entry meets `AbsorbPreW`;
- `cS_to_xadd`: from the claimed block (`Absorb.cS`), through its leaves or chunks to `complete`'s call
  (`Absorb.cS_into`), `complete`'s entry (`Complete.entry_step`) and its first climb (`to_xadd`), to its
  `lock xadd` (`Complete.cX`) in a call `c` from that entry, its builder pinned to the one it was entered
  with; or to `absorb`'s epilogue (`Absorb.cC`) after `complete` returns without one.

The atomic accesses themselves (the pool's `AtomicAt`): at `absorb`'s `cX` the instruction is an `xchg` of a byte
with memory at the flag (`xchg_atomic`, region `3`, ghost `29`), at `complete`'s `cX` a `lock`-prefixed
read-modify-write of a word at the counter (`xadd_atomic`, region `3`, ghost `39`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PX PS PC IntoComplete)
open ProverAsm.Commit.X64.Finish (AtF)
open LeanVM.Parameters

@[expose] public section

section
variable [Host] {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}

/-- **`absorb`'s claim is an atomic access to the block's flag**: at `cX`, `absorb` placed at `ka`, the machine is
at an `xchg` of a byte with the memory at the flag (ghost `29`). -/
theorem xchg_atomic {ka : Nat} (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hA : At2 ka m0 fsz Out H Absorb.cX P g s) :
    ∃ k' sz e r, Host.exe.program[k']? =
        some { directive := .instr (.regular .W64 .W8 (.xchg (.mem e) r)), size := sz } ∧ 0 < sz ∧
      Host.exe.addrOf k' = s.pc ∧
      (e.interp (address_size := ⟨.W64⟩) s.data.regs ⟨Host.exe.addrOf k', Host.exe.addrOf (k' + 1)⟩).zeroExtend 64 =
        g 29 := by
  obtain ⟨e, r, hi, hx⟩ : ∃ e r, ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code[Absorb.cX.i]? =
      some (.instr (.regular .W64 .W8 (.xchg (.mem e) r))) ∧
      Absorb.cX.S.addr e = some (.bin .add .W64 (.var 26) (.var 27)) := ⟨_, _, rfl, rfl⟩
  obtain ⟨k', sz, h1, h2, h3, h4⟩ := hA.instrAddr hpa hi hx
  refine ⟨k', sz, e, r, h1, h2, h3, h4.trans ?_⟩
  have hal := hA.m.aliases (.bin .add .W64 (.var 26) (.var 27)) 3 0 rfl
  rw [Env.base_eq (show (Absorb.cX.envAt ka g s.data).regions[3]? = some (g 29, 1) from rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
  exact hal

/-- **`complete`'s arrival is an atomic access to the unit's counter**: at `cX`, `complete` placed at `kq`, the
machine is at a `lock`-prefixed read-modify-write of the word at the counter (ghost `39`). -/
theorem xadd_atomic {kq : Nat} (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hA : At2 kq m0 fsz Out H Complete.cX P g s) :
    ∃ k' sz o e, Host.exe.program[k']? =
        some { directive := .instr (.regular .W64 .W64 (.lock o e)), size := sz } ∧ 0 < sz ∧
      Host.exe.addrOf k' = s.pc ∧
      (e.interp (address_size := ⟨.W64⟩) s.data.regs ⟨Host.exe.addrOf k', Host.exe.addrOf (k' + 1)⟩).zeroExtend 64 =
        g 39 := by
  obtain ⟨o, e, hi, hx⟩ : ∃ o e, ProverX64V3Clmul.Commit.MerkleBuilderComplete.code[Complete.cX.i]? =
      some (.instr (.regular .W64 .W64 (.lock o e))) ∧
      Complete.cX.S.addr e = some (.bin .add .W64 (.var 37) (.bin .mul .W64 (.var 40) (.lit 8))) :=
    ⟨_, _, rfl, rfl⟩
  obtain ⟨k', sz, h1, h2, h3, h4⟩ := hA.instrAddr hpq hi hx
  refine ⟨k', sz, o, e, h1, h2, h3, h4.trans ?_⟩
  have hal := hA.m.aliases (.bin .add .W64 (.var 37) (.bin .mul .W64 (.var 40) (.lit 8))) 3 0 rfl
  rw [Env.base_eq (show (Complete.cX.envAt kq g s.data).regions[3]? = some (g 39, 8) from rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
  exact hal

end

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}

/-- **The closure's run to the claim's swap**: from the closure's entry `m`, placed at `kc`, `absorb` placed
at `ka`, when the state at `absorb`'s entry meets `AbsorbPreW`, the machine reaches `absorb`'s `xchgb` on the
block's flag, or a stop. -/
theorem closure_to_xchg {kc ka : Nat} (hpc : Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {m : MachineData}
    (hrm : Mapped m.dmem (rspOf m) 8) (hrnw : NoWrap (rspOf m) 8) (hdm : Mapped m.dmem (reg m .rdi) 8)
    (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hS : Absorb.fsz ≤ S) {Sr : Nat} (honce : OnceInitSpec rt Sr) (hSr : Sr + Absorb.fsz ≤ S)
    (hfit : ∀ m1, Sink.Tail m m1 → ∃ kb, MerkleFits (reg m1 .rdi) kb first xs.length m1.dmem) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ ∃ m1, Sink.Tail m m1 ∧ ∃ g,
      AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cX
        (PX rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s)
      ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  have hlab : Kraken.label! absorbLabel = Host.addrOf (ka + 0) := hpa.label (j := 0) rfl
  refine (Sink.closure_tail hpc hkc hrm hrnw hdm hdnw).bind fun ⟨m1, pc⟩ ⟨hpc1, ht⟩ ↦ ?_
  simp only at hpc1
  rw [hpc1, hlab, Nat.add_zero]
  exact (Absorb.to_xchg hpa (hpre m1 ht) hS honce hSr (hfit m1 ht)).mono fun s h ↦ h.imp_right fun h ↦ ⟨m1, ht, h⟩

/-- **From the claimed block to `complete`'s `lock xadd`**: from `cS`, `absorb` placed at `ka` and `complete`
at `kq`, the machine reaches a stop, `absorb`'s epilogue `cC` (after `complete` returned), or `complete`'s
`lock xadd` in a call `c` of `complete` from its entry, `Sc` bytes of stack and `hash_many_from_state_uninit`'s
`S0`, its builder pinned to the one at the entry, its group's ghosts `20`, `21`, `22` the call's `n`, `level` and
`first`, from whose every return in its contract the machine is at `cC`, and from whose every weak return
(`Absorb.BackW`) at `cC` with only the direction flag known. -/
theorem cS_to_xadd {ka kq : Nat} (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {m0 : MachineData}
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hS : Absorb.fsz ≤ S) {Sl Sh Sm Sc S0 : Nat}
    (hleaf : LeafHashSpec Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hhm : HashManySpec Sh)
    (hSh : hashManyStack Sh + Absorb.fsz ≤ S) (hmc : MemcpySpec Sm) (hSm : Sm + Absorb.fsz ≤ S)
    (hSc : Sc + Absorb.fsz ≤ S) (hHM : HashManySpec S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨
      (∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
        (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s) ∨
      ∃ c : Complete.Call, c.S = Sc ∧ c.S0 = S0 ∧ c.pin = (· = c.st) ∧ Complete.PreC c ∧
        (∀ s2, c.Done s2 → ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
          (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s2) ∧
        (∀ s2 : MachineState, s2.pc = retOf c.m0 → rspOf s2.data = rspOf c.m0 + 8#64 →
          Absorb.BackW ka m0 σ0 S (Xa m0 st np up ups fp) c.m0 s2) ∧
        ∃ g', At2 kq c.m0 Complete.fsz c.Out c.Hx Complete.cX c.PX g' s ∧
          (g' 20).toNat = c.n ∧ (g' 21).toNat = c.level ∧ (g' 22).toNat = c.first) s0 := by
  refine (Absorb.cS_into hpa h hC hS hleaf hSl hhm hSh hmc hSm hSc hA).bind
    fun ⟨m, pc⟩ hs ↦ ?_
  rcases hs with hs | ⟨hpc, ⟨st1, np1, up1, ups1, fp1, level, f, n, hP, hK⟩, hKw⟩
  · exact .done _ (.inl hs)
  simp only at hpc
  let c : Complete.Call := ⟨Sc, S0, m, st1, np1, up1, ups1, fp1, level, f, n, (· = st1)⟩
  have hp : Complete.Pre c := Complete.Pre.of hP hS0 rfl
  have hl : Kraken.label! completeLabel = Host.addrOf (kq + 0) := hpq.label (j := 0) rfl
  have hdone : ∀ s2, c.Done s2 → ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s2 :=
    fun s2 h ↦ hK s2 h.1 h.2.1 h.2.2.1
  rw [hpc, hl, Nat.add_zero]
  refine (Complete.entry_step hpq hp).bind fun s hs ↦ ?_
  have hx : ∀ j, j ≠ 5 → ∀ g s, At2 kq c.m0 Complete.fsz c.Out c.Hx (Complete.node j) (Complete.fact c j) g s →
      (j ≤ 4 → (g 20).toNat = c.n ∧ (g 21).toNat = c.level ∧ (g 22).toNat = c.first) →
      Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨
        (∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
          (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s) ∨
        ∃ c : Complete.Call, c.S = Sc ∧ c.S0 = S0 ∧ c.pin = (· = c.st) ∧ Complete.PreC c ∧
          (∀ s2, c.Done s2 → ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
            (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s2) ∧
          (∀ s2 : MachineState, s2.pc = retOf c.m0 → rspOf s2.data = rspOf c.m0 + 8#64 →
            Absorb.BackW ka m0 σ0 S (Xa m0 st np up ups fp) c.m0 s2) ∧
          ∃ g', At2 kq c.m0 Complete.fsz c.Out c.Hx Complete.cX c.PX g' s ∧
            (g' 20).toNat = c.n ∧ (g' 21).toNat = c.level ∧ (g' 22).toNat = c.first) s :=
    fun j hj g s hA hg ↦ (to_xadd hpq hp.toPreC hHM hj hA).mono fun s h ↦ by
      rcases h with h | h | h
      · exact .inr (.inl (hdone s h.2))
      · exact .inl h
      · obtain ⟨g', hX, hj4, h20, h21, -, h22⟩ := h
        obtain ⟨e20, e21, e22⟩ := hg hj4
        exact .inr (.inr ⟨c, rfl, rfl, rfl, hp.toPreC, hdone, hKw, g', hX, by rw [h20]; exact e20,
          by rw [h21]; exact e21, by rw [h22]; exact e22⟩)
  rcases hs with ⟨g, hA, hg⟩ | ⟨g, hA⟩
  · exact hx 0 (by decide) g s hA fun _ ↦ hg
  · exact hx 6 (by decide) g s hA (by omega)

end

end

#guard_axioms closure_to_xchg
#guard_axioms cS_to_xadd
#guard_axioms xchg_atomic
#guard_axioms xadd_atomic

end ProverAsm.Commit.X64.Keep
