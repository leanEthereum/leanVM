module

public import X86.Cfg.PoolSitesW
public import X86.Code.F.Stable_parallel_dispatch_b14088d6

/-!
# `dispatch`'s shared accesses on the disciplined machine

`dispatch` placed at `k` (`Placed code k`): its accesses to the pool's words, by directive index, as `dexec` steps of
the dispatcher's thread `i`.

* `d_load` (`started` 34, `sleeping` 98, `counter` 108 and 121, `running` 162 and 178), the dispatcher clean.
* `d_store`, `d_storeImm`: the plain stores of `publish` (job 90..93, `counter` 94, `running` 96, `started` 86), the
  dispatcher dirty after.
* `d_lockAcq` (31): `lock cmpxchg` of the lock, on a match the dispatcher's bytes `A` given to `ro`.
* `d_publish` (97): `lock incl published`, the dispatcher's bytes `A` (the outputs) given to `shared`.
* `d_claim` (142): `lock xadd` on `counter`, the bytes `A` taken from `shared`.
* `d_panic` (182), `d_unlock` (184): `release`'s two `xchg`s, the bytes `A` (every output) taken from `shared` at the
  first.
-/

namespace X86.Conc.SitesD

open X86 X86.Conc.SitesW X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem code31 : code.drop 31 =
    .instr (.regular .W64 .W32 (.cmpxchg true (.mem (ripAdd poolL 48)) (.low .rcx .W32))) :: code.drop 32 := by rfl

theorem code97 : code.drop 97 = .instr (.regular .W64 .W32 (.lockInc (.mem (ripAdd poolL 52)))) :: code.drop 98 := by
  rfl

theorem code142 : code.drop 142 =
    .instr (.regular .W64 .W64 (.xadd true (.mem (ripAdd poolL 32)) (.low .rsi .W64))) :: code.drop 143 := by rfl

theorem code182 : code.drop 182 =
    .instr (.regular .W64 .W64 (.xchg (.mem (ripAdd poolL 40)) (.low .rbx .W64))) :: code.drop 183 := by rfl

theorem code184 : code.drop 184 =
    .instr (.regular .W64 .W32 (.xchg (.mem (ripAdd poolL 48)) (.low .rax .W32))) :: code.drop 185 := by rfl

variable [Host]

/-- A directive of `dispatch`, as an infix of the program. -/
theorem at_ {k : Nat} (hp : Placed code k) {d : Directive} {j : Nat} (h : code.drop j = d :: code.drop (j + 1)) :
    (d :: code.drop (j + 1)).IsInfixAt Host.prog (k + j) :=
  List.IsInfixAt.trans (show (d :: code.drop (j + 1)).IsInfixAt code j from ⟨[], by rw [List.append_nil, ← h]⟩)
    hp.1 (List.cons_ne_nil _ _)

section
variable {k : Nat} (hp : Placed code k) {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread}
  {P : CState × Ghost → Prop}
include hp

/-- **A load of a pool word** by the clean dispatcher. -/
theorem d_load {idx : Nat} {w : Width} {r : Reg w} {off : Int64}
    (hc : code.drop idx = .instr (.regular .W64 w (.mov (.reg r) (.regOrMem (.mem (ripAdd poolL off))))) ::
      code.drop (idx + 1))
    (hx : ¬ O.isExt (Host.addrOf (k + idx))) (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf (k + idx))
    (hd : g.dirty i = false) (hsh : ∀ q, InRange (poolA off) w.bytes q → g.own q = .shared) {v : Int}
    (hv : Mem.loadInt σ.mem (poolA off) w.bytes = some v)
    (hP : P (σ.after i t ⟨({ t.cpu with dmem := σ.mem } : MachineData).setReg r (BitVec.ofInt _ v),
      Host.addrOf (k + idx + 1)⟩, g)) :
    dexec O σ g i P :=
  dexec_load ht hpc (at_ hp hc) hx (addrIs_pool off)
    (fun q hq ↦ accOf_clean hpc (at_ hp hc) hd (hsh q hq)) hv hP

/-- **A plain store of a register to a pool word** (aligned): the dispatcher dirty after. -/
theorem d_store {idx : Nat} {w : Width} {r : Reg w} {off : Int64}
    (hc : code.drop idx = .instr (.regular .W64 w (.mov (.mem (ripAdd poolL off)) (.regOrMem (.reg r)))) ::
      code.drop (idx + 1))
    (hx : ¬ O.isExt (Host.addrOf (k + idx))) (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf (k + idx))
    (hsh : ∀ q, InRange (poolA off) w.bytes q → g.own q = .shared) (hal : (poolA off).toNat % 8 + w.bytes ≤ 8)
    (hm : (Mem.loadInt σ.mem (poolA off) w.bytes).isSome)
    (hP : P (σ.after i t ⟨{ t.cpu with dmem := Mem.storeInt σ.mem (poolA off) w.bytes (t.cpu.regs.get r).toInt },
      Host.addrOf (k + idx + 1)⟩, { g with dirty := fun j ↦ if j = i then true else g.dirty j })) :
    dexec O σ g i P :=
  dexec_storeReg ht hpc (at_ hp hc) hx (addrIs_pool off) hsh hal hm hP

/-- **A plain store of an immediate to a pool word** (aligned): the dispatcher dirty after. -/
theorem d_storeImm {idx : Nat} {w : Width} {v : Int64} {off : Int64}
    (hc : code.drop idx = .instr (.regular .W64 w (.mov (.mem (ripAdd poolL off)) (.imm (.int64 v)))) ::
      code.drop (idx + 1))
    (hx : ¬ O.isExt (Host.addrOf (k + idx))) (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf (k + idx))
    (hsh : ∀ q, InRange (poolA off) w.bytes q → g.own q = .shared) (hal : (poolA off).toNat % 8 + w.bytes ≤ 8)
    (hm : (Mem.loadInt σ.mem (poolA off) w.bytes).isSome)
    (hP : P (σ.after i t ⟨{ t.cpu with
        dmem := Mem.storeInt σ.mem (poolA off) w.bytes (v.toBitVec.truncate w.bits).toInt },
      Host.addrOf (k + idx + 1)⟩, { g with dirty := fun j ↦ if j = i then true else g.dirty j })) :
    dexec O σ g i P :=
  dexec_storeImm ht hpc (at_ hp hc) hx (addrIs_pool off) hsh hal hm hP

/-- **The lock's acquisition** (`lock cmpxchg %ecx, lock`): on a match ECX stored and the dispatcher's bytes `A` given
to `ro`, else the word loaded into EAX and nothing moved; the dispatcher clean. -/
theorem d_lockAcq (hx : ¬ O.isExt (Host.addrOf (k + 31))) (ht : σ.threads i = some t)
    (hpc : t.pc = Host.addrOf (k + 31)) (hsh : ∀ q, InRange (poolA 48) 4 q → g.own q = .shared) {v : Int}
    (hv : Mem.loadInt σ.mem (poolA 48) 4 = some v) {A : BitVec 64 → Prop} (hA : ∀ q, A q → g.own q = .thread i)
    (heq : t.cpu.regs.get (.low .rax .W32) = BitVec.ofInt 32 v → ∀ f : StatusFlags, f.zf = true →
      P (σ.after i t ⟨{ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem (poolA 48) 4 (t.cpu.regs.get (.low .rcx .W32)).toInt }, Host.addrOf (k + 31 + 1)⟩,
        moveG g i A .ro))
    (hne : t.cpu.regs.get (.low .rax .W32) ≠ BitVec.ofInt 32 v → ∀ f : StatusFlags, f.zf = false →
      P (σ.after i t ⟨({ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem (poolA 48) 4 (BitVec.ofInt 32 v).toInt } : MachineData).setReg (.low .rax .W32)
          (BitVec.ofInt _ v), Host.addrOf (k + 31 + 1)⟩, moveG g i (fun _ ↦ False) .shared)) :
    dexec O σ g i P :=
  dexec_cmpxchg ht hpc (at_ hp code31) hx (addrIs_pool 48) hsh hv
    (fun e f hf ↦ ⟨_, lockedGhost_move (fun q h ↦ .inl (hA q h)) (.inr (.inr rfl)), heq e f hf⟩)
    (fun e f hf ↦ ⟨_, lockedGhost_move (fun _ h ↦ h.elim) (.inr (.inl rfl)), hne e f hf⟩)

/-- **The publication** (`lock incl published`): the dispatcher's bytes `A` given to `shared`. -/
theorem d_publish (hx : ¬ O.isExt (Host.addrOf (k + 97))) (ht : σ.threads i = some t)
    (hpc : t.pc = Host.addrOf (k + 97)) (hsh : ∀ q, InRange (poolA 52) 4 q → g.own q = .shared) {v : Int}
    (hv : Mem.loadInt σ.mem (poolA 52) 4 = some v) {A : BitVec 64 → Prop} (hA : ∀ q, A q → g.own q = .thread i)
    (hP : ∀ f : StatusFlags, f.zf = (BitVec.ofInt 32 v + 1 == BitVec.zero _) →
      P (σ.after i t ⟨{ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem (poolA 52) 4 (BitVec.ofInt 32 v + 1).toInt }, Host.addrOf (k + 97 + 1)⟩,
        moveG g i A .shared)) :
    dexec O σ g i P :=
  dexec_lockInc ht hpc (at_ hp code97) hx (addrIs_pool 52) hsh hv fun f hf ↦
    ⟨_, lockedGhost_move (fun q hq ↦ .inl (hA q hq)) (.inr (.inl rfl)), hP f hf⟩

/-- **The dispatcher's claim** (`lock xadd %rsi, counter`): the bytes `A` taken from `shared`. -/
theorem d_claim (hx : ¬ O.isExt (Host.addrOf (k + 142))) (ht : σ.threads i = some t)
    (hpc : t.pc = Host.addrOf (k + 142)) (hsh : ∀ q, InRange (poolA 32) 8 q → g.own q = .shared) {v : Int}
    (hv : Mem.loadInt σ.mem (poolA 32) 8 = some v) {A : BitVec 64 → Prop} (hA : ∀ q, A q → g.own q = .shared)
    (hP : ∀ f : StatusFlags, f.zf = (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 v == BitVec.zero _) →
      P (σ.after i t ⟨({ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem (poolA 32) 8 (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 v).toInt } :
          MachineData).setReg (.low .rsi .W64) (BitVec.ofInt _ v), Host.addrOf (k + 142 + 1)⟩,
        moveG g i A (.thread i))) :
    dexec O σ g i P :=
  dexec_xadd ht hpc (at_ hp code142) hx (addrIs_pool 32) hsh hv fun f hf ↦
    ⟨_, lockedGhost_move (fun q hq ↦ .inr (.inl (hA q hq))) (.inl rfl), hP f hf⟩

/-- **`release`'s first `xchg`** (the panic slot): the bytes `A` (every output) taken from `shared`. -/
theorem d_panic (hx : ¬ O.isExt (Host.addrOf (k + 182))) (ht : σ.threads i = some t)
    (hpc : t.pc = Host.addrOf (k + 182)) (hsh : ∀ q, InRange (poolA 40) 8 q → g.own q = .shared) {v : Int}
    (hv : Mem.loadInt σ.mem (poolA 40) 8 = some v) {A : BitVec 64 → Prop} (hA : ∀ q, A q → g.own q = .shared)
    (hP : P (σ.after i t ⟨({ t.cpu with
        dmem := Mem.storeInt σ.mem (poolA 40) 8 (t.cpu.regs.get (.low .rbx .W64)).toInt } : MachineData).setReg
          (.low .rbx .W64) (BitVec.ofInt _ v), Host.addrOf (k + 182 + 1)⟩, moveG g i A (.thread i))) :
    dexec O σ g i P :=
  dexec_xchg ht hpc (at_ hp code182) hx (addrIs_pool 40) hsh hv
    ⟨_, lockedGhost_move (fun q hq ↦ .inr (.inl (hA q hq))) (.inl rfl), hP⟩

/-- **`release`'s second `xchg`** (the lock): nothing moved. -/
theorem d_unlock (hx : ¬ O.isExt (Host.addrOf (k + 184))) (ht : σ.threads i = some t)
    (hpc : t.pc = Host.addrOf (k + 184)) (hsh : ∀ q, InRange (poolA 48) 4 q → g.own q = .shared) {v : Int}
    (hv : Mem.loadInt σ.mem (poolA 48) 4 = some v)
    (hP : P (σ.after i t ⟨({ t.cpu with
        dmem := Mem.storeInt σ.mem (poolA 48) 4 (t.cpu.regs.get (.low .rax .W32)).toInt } : MachineData).setReg
          (.low .rax .W32) (BitVec.ofInt _ v), Host.addrOf (k + 184 + 1)⟩, moveG g i (fun _ ↦ False) .shared)) :
    dexec O σ g i P :=
  dexec_xchg ht hpc (at_ hp code184) hx (addrIs_pool 48) hsh hv
    ⟨_, lockedGhost_move (fun _ h ↦ h.elim) (.inr (.inl rfl)), hP⟩

end

end

end X86.Conc.SitesD
