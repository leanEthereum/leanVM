module

public import X86.Cfg.PoolDexecU
public import X86.Cfg.PoolGhost
public import X86.Code.F.Stable_parallel_worker_main_b52f9916

/-!
# `worker_main`'s shared accesses on the disciplined machine

`worker_main` placed at `k` (`Placed code k`): its accesses to the pool's words, by directive index, as `dexec` steps
of the worker's thread `j`. The words are `POOL + off` (`poolA`), `shared` in the ghost.

* `w_load`: a load of a word (`spin` 16, `check` 35, `pickup` 38..43, the drain's 55), the worker clean.
* `w_sleepInc` (25), `w_sleepDec` (33): `lock incl/decl sleeping`, nothing moved.
* `w_claim` (76): `lock xadd` of the batch on `counter`, the claimed bytes `A` taken from `shared`.
* `w_fin` (94): `lock decl running`, the worker's bytes `A` (its range's outputs) given back to `shared`.

The site lemmas of the refinement apply these with the protocol's action.
-/

namespace X86.Conc.SitesW

open X86 X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

/-- The pool's static. -/
def poolL : Label := "_RNvCs6Asrera4wPK_15stable_parallel4POOL"

/-- The pool's word at offset `off`. -/
def poolA [Labels] (off : Int64) : BitVec 64 := (Labels.label poolL + off).toBitVec

theorem addrIs_pool [Labels] (off : Int64) : AddrIs (ripAdd poolL off) (poolA off) := addrIs_rip poolL off

theorem code25 : code.drop 25 = .instr (.regular .W64 .W32 (.lockInc (.mem (ripAdd poolL 56)))) :: code.drop 26 := by
  rfl

theorem code33 : code.drop 33 = .instr (.regular .W64 .W32 (.lockDec (.mem (ripAdd poolL 56)))) :: code.drop 34 := by
  rfl

theorem code76 : code.drop 76 =
    .instr (.regular .W64 .W64 (.xadd true (.mem (ripAdd poolL 32)) (.low .rsi .W64))) :: code.drop 77 := by rfl

theorem code94 : code.drop 94 = .instr (.regular .W64 .W32 (.lockDec (.mem (ripAdd poolL 60)))) :: code.drop 95 := by
  rfl

variable [Host]

/-- A directive of `worker_main`, as an infix of the program. -/
theorem at_ {k : Nat} (hp : Placed code k) {d : Directive} {j : Nat} (h : code.drop j = d :: code.drop (j + 1)) :
    (d :: code.drop (j + 1)).IsInfixAt Host.prog (k + j) :=
  List.IsInfixAt.trans (show (d :: code.drop (j + 1)).IsInfixAt code j from ⟨[], by rw [List.append_nil, ← h]⟩)
    hp.1 (List.cons_ne_nil _ _)

section
variable {k : Nat} (hp : Placed code k) {O : Oracle} {σ : CState} {g : Ghost} {j : Nat} {t : Thread}
  {P : CState × Ghost → Prop}
include hp

/-- **A load of a pool word** by the clean worker. -/
theorem w_load {idx : Nat} {w : Width} {r : Reg w} {off : Int64}
    (hc : code.drop idx = .instr (.regular .W64 w (.mov (.reg r) (.regOrMem (.mem (ripAdd poolL off))))) ::
      code.drop (idx + 1))
    (hx : ¬ O.isExt (Host.addrOf (k + idx))) (ht : σ.threads j = some t) (hpc : t.pc = Host.addrOf (k + idx))
    (hd : g.dirty j = false) (hsh : ∀ q, InRange (poolA off) w.bytes q → g.own q = .shared) {v : Int}
    (hv : Mem.loadInt σ.mem (poolA off) w.bytes = some v)
    (hP : P (σ.after j t ⟨({ t.cpu with dmem := σ.mem } : MachineData).setReg r (BitVec.ofInt _ v),
      Host.addrOf (k + idx + 1)⟩, g)) :
    dexec O σ g j P :=
  dexec_load ht hpc (at_ hp hc) hx (addrIs_pool off)
    (fun q hq ↦ accOf_clean hpc (at_ hp hc) hd (hsh q hq)) hv hP

/-- **Going to sleep** (`lock incl sleeping`): nothing moved, the worker clean. -/
theorem w_sleepInc (hx : ¬ O.isExt (Host.addrOf (k + 25))) (ht : σ.threads j = some t)
    (hpc : t.pc = Host.addrOf (k + 25)) (hsh : ∀ q, InRange (poolA 56) 4 q → g.own q = .shared) {v : Int}
    (hv : Mem.loadInt σ.mem (poolA 56) 4 = some v)
    (hP : ∀ f : StatusFlags, f.zf = (BitVec.ofInt 32 v + 1 == BitVec.zero _) →
      P (σ.after j t ⟨{ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem (poolA 56) 4 (BitVec.ofInt 32 v + 1).toInt }, Host.addrOf (k + 25 + 1)⟩,
        moveG g j (fun _ ↦ False) .shared)) :
    dexec O σ g j P :=
  dexec_lockInc ht hpc (at_ hp code25) hx (addrIs_pool 56) hsh hv fun f hf ↦
    ⟨_, lockedGhost_move (fun _ h ↦ h.elim) (.inr (.inl rfl)), hP f hf⟩

/-- **Waking up** (`lock decl sleeping`): nothing moved, the worker clean. -/
theorem w_sleepDec (hx : ¬ O.isExt (Host.addrOf (k + 33))) (ht : σ.threads j = some t)
    (hpc : t.pc = Host.addrOf (k + 33)) (hsh : ∀ q, InRange (poolA 56) 4 q → g.own q = .shared) {v : Int}
    (hv : Mem.loadInt σ.mem (poolA 56) 4 = some v)
    (hP : ∀ f : StatusFlags, f.zf = (BitVec.ofInt 32 v - 1 == BitVec.zero _) →
      P (σ.after j t ⟨{ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem (poolA 56) 4 (BitVec.ofInt 32 v - 1).toInt }, Host.addrOf (k + 33 + 1)⟩,
        moveG g j (fun _ ↦ False) .shared)) :
    dexec O σ g j P :=
  dexec_lockDec ht hpc (at_ hp code33) hx (addrIs_pool 56) hsh hv fun f hf ↦
    ⟨_, lockedGhost_move (fun _ h ↦ h.elim) (.inr (.inl rfl)), hP f hf⟩

/-- **The claim** (`lock xadd %rsi, counter`): the batch added, the old `counter` in RSI, the bytes `A` taken from
`shared` by the worker. -/
theorem w_claim (hx : ¬ O.isExt (Host.addrOf (k + 76))) (ht : σ.threads j = some t)
    (hpc : t.pc = Host.addrOf (k + 76)) (hsh : ∀ q, InRange (poolA 32) 8 q → g.own q = .shared) {v : Int}
    (hv : Mem.loadInt σ.mem (poolA 32) 8 = some v) {A : BitVec 64 → Prop} (hA : ∀ q, A q → g.own q = .shared)
    (hP : ∀ f : StatusFlags, f.zf = (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 v == BitVec.zero _) →
      P (σ.after j t ⟨({ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem (poolA 32) 8 (t.cpu.regs.get (.low .rsi .W64) + BitVec.ofInt 64 v).toInt } :
          MachineData).setReg (.low .rsi .W64) (BitVec.ofInt _ v), Host.addrOf (k + 76 + 1)⟩,
        moveG g j A (.thread j))) :
    dexec O σ g j P :=
  dexec_xadd ht hpc (at_ hp code76) hx (addrIs_pool 32) hsh hv fun f hf ↦
    ⟨_, lockedGhost_move (fun q hq ↦ .inr (.inl (hA q hq))) (.inl rfl), hP f hf⟩

/-- **The end of the worker's drain** (`lock decl running`): the worker's bytes `A` given back to `shared`. -/
theorem w_fin (hx : ¬ O.isExt (Host.addrOf (k + 94))) (ht : σ.threads j = some t)
    (hpc : t.pc = Host.addrOf (k + 94)) (hsh : ∀ q, InRange (poolA 60) 4 q → g.own q = .shared) {v : Int}
    (hv : Mem.loadInt σ.mem (poolA 60) 4 = some v) {A : BitVec 64 → Prop} (hA : ∀ q, A q → g.own q = .thread j)
    (hP : ∀ f : StatusFlags, f.zf = (BitVec.ofInt 32 v - 1 == BitVec.zero _) →
      P (σ.after j t ⟨{ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem (poolA 60) 4 (BitVec.ofInt 32 v - 1).toInt }, Host.addrOf (k + 94 + 1)⟩,
        moveG g j A .shared)) :
    dexec O σ g j P :=
  dexec_lockDec ht hpc (at_ hp code94) hx (addrIs_pool 60) hsh hv fun f hf ↦
    ⟨_, lockedGhost_move (fun q hq ↦ .inl (hA q hq)) (.inr (.inl rfl)), hP f hf⟩

end

end

end X86.Conc.SitesW
