module

public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Bus.X64.Coarsen.Exit
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure02

/-!
# The closure that allocates the Merkle builder's flags (x86-64)

`call_once_force`'s closure in `OnceLock<Box<[AtomicBool]>>::initialize`, the `call_mut` of the vtable
`claimOnceVtableLabel` that `Once::call` calls, ingested as `ProverX64V3Clmul.Commit.MerkleProgressClosure02`.
Its data at RDI points to `c`, the `Option` of the initializer's captures: the pointer `nptr` to the flags'
count `n` and the `OnceLock`'s value slot `lock`. It takes the `Option` (`c`'s first word `0`), allocates
`n` clear bytes (`calloc(n, 1)` through the GOT) and writes the box (pointer, `n`) to `lock`.

- `b0`: three pushes, the loads through RDI, the store of `0`, the test of `nptr` (`b9`, `unwrap_failed`,
  on `0`);
- `b1`: the load of `n`, its sign (`b2`, `capacity_overflow`, when negative); `b3`: `n = 0` (`b7`, the
  dangling pointer `1`, which `0 < n` excludes);
- `b4`: `calloc(n, 1)`; `b5`: its result (`b6`, `handle_error`, on `0`);
- `b8`: the box written to `lock`, the pops, `ret`.

`closure_run` is its run under any step relation that confines each step to what the closure reads
(`closureRd`) and writes (`closureWr`) and in which `calloc` meets its contract: `closure_spec` proves its
contract (`ClosureSpec`) from `calloc`'s (`CallocSpec`), `closure_specIn` its confined contract
(`ClosureSpecIn`), `calloc` one step within them (`LeafCallIn`). The direction flag is the entry's at each
block, its environment's (`Match.df`).
-/

namespace ProverAsm.Commit.X64.Once

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Runtime
open ProverAsm.Bus.X64.Coarsen (usize_leaf load_usize)
open ProverAsm.Bus.X64 (bytes_of_usizeAt gotAt_of_regions UsizeAt.of_eq)
open ProverX64V3Clmul.Commit.MerkleProgressClosure02

@[expose] public section

/-- The closure's stack above `calloc`'s: three pushes and `calloc`'s return slot. -/
def closureFrame : Nat := 32

/-- The closure's entry state, with the runtime at `σ` and `Sc` bytes of stack for `calloc`: the direction flag
clear; at RDI the pointer to `c`, the `Option` of the captures, which holds `nptr` (the flags' count `n > 0`)
and `lock` (the `OnceLock`'s 16-byte value slot, data memory). The data word, `c`'s 16 bytes, `n` and `lock`
are apart, off the stack, none of the runtime's and apart from its GOT slots. -/
def ClosurePre [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (c nptr lock : BitVec 64) (n : Nat)
    (m : MachineData) : Prop :=
  RtPre rt (Sc + closureFrame) σ m ∧ m.df = false ∧
    UsizeAt m.dmem (reg m .rdi) c.toNat ∧ UsizeAt m.dmem c nptr.toNat ∧ UsizeAt m.dmem (off c 8) lock.toNat ∧
    UsizeAt m.dmem nptr n ∧ 0 < n ∧ Mapped m.dmem lock 16 ∧
    Regions σ m (Sc + closureFrame) [(reg m .rdi, 8), (c, 16), (nptr, 8), (lock, 16)]

/-- The closure's return: the direction flag clear; the runtime from `σ` to `σ'`, given nothing, memory
changed only in its memory, the scratch stack, `c`'s first word and `lock`; a fresh live block of `n` clear
bytes at `p`, which `lock` holds with `n`. -/
def ClosurePost [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (c lock : BitVec 64) (n : Nat)
    (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ σ' p, RtPost rt (Sc + closureFrame) σ σ' (fun q ↦ InRange c 8 q ∨ InRange lock 16 q) m m' ∧
    NoGift σ σ' m ∧ Handed (Sc + closureFrame) σ σ' (fun _ ↦ False) m m' p n ∧ σ'.live = (p, n) :: σ.live ∧
    (∀ g < n, m'.dmem.get? (p + BitVec.ofNat 64 g) = some 0) ∧
    UsizeAt m'.dmem lock p.toNat ∧ UsizeAt m'.dmem (off lock 8) n

/-- **The closure's contract.** -/
def ClosureSpec [Host] (rt : Runtime) (Sc : Nat) : Prop :=
  ∀ σ c nptr lock n, SpecOrStop (Kraken.label! claimOnceClosureLabel) (ClosurePre rt Sc σ c nptr lock n)
    (ClosurePost rt Sc σ c lock n)

/-- **What the closure writes**, entered at `m` with the runtime at `σ`: the runtime's memory and the bytes
that are not data memory (`calloc`'s), its stack and `calloc`'s (`Sc + closureFrame` bytes and the return
address), `c` and `lock`. -/
def closureWr (σ : RtState) (Sc : Nat) (c lock : BitVec 64) (m : MachineData) (q : BitVec 64) : Prop :=
  σ.own q ∨ (m.dmem.get? q).isNone ∨ scratchRet m (Sc + closureFrame) q ∨ InRange c 16 q ∨ InRange lock 16 q

/-- **What the closure reads**: what it writes, the data word at RDI, the count at `nptr` and `calloc`'s GOT
slot. -/
def closureRd [Kraken.Labels] (σ : RtState) (Sc : Nat) (c nptr lock : BitVec 64) (m : MachineData)
    (q : BitVec 64) : Prop :=
  closureWr σ Sc c lock m q ∨ InRange (reg m .rdi) 8 q ∨ InRange nptr 8 q ∨ InRange (gotAddr "calloc") 8 q

/-- **The closure's contract, its accesses confined**: `ClosureSpec`, each step of the run reading only
`closureRd` and writing only `closureWr` of the entry state, `calloc` taken as one step within them
(`step0In`), as `Once::call`'s contract runs a closure (`OnceCallIn`). -/
def ClosureSpecIn [Host] (rt : Runtime) (Sc : Nat) : Prop :=
  ∀ σ c nptr lock n m, ClosurePre rt Sc σ c nptr lock n m →
    Eventually (step0In Host.exe rt (closureRd σ Sc c nptr lock m) (closureWr σ Sc c lock m))
      (fun st ↦ RetOf (ClosurePost rt Sc σ c lock n) m st ∨ AtStop st) ⟨m, Kraken.label! claimOnceClosureLabel⟩

/-- `step0In` within `Rd` and `Wr` is `step0In` within any larger sets. -/
theorem step0In_mono [Kraken.Labels] {exe : Executable} {rt : Runtime} {Rd Wr Rd' Wr' : BitVec 64 → Prop}
    (hRd : ∀ q, Rd q → Rd' q) (hWr : ∀ q, Wr q → Wr' q) {st : MachineState} {post : MachineState → Prop}
    (h : step0In exe rt Rd Wr st post) : step0In exe rt Rd' Wr' st post := by
  rcases h with h | ⟨S, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨S, σ, h1, h2, h3, h4, h5, h6⟩
  · exact .inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono hRd hWr (step1Acc_iff.mpr h)))
  · exact .inr (.inl ⟨S, h1, h2, h3, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩)
  · exact .inr (.inr (.inl ⟨S, h1, h2, h3, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩))
  · exact .inr (.inr (.inr ⟨S, σ, h1, h2, h3, h4, fun q hq ↦ ⟨hRd q (h5 q hq).1, hWr q (h5 q hq).2⟩, h6⟩))

/-- A run under `step0In` within `Rd` and `Wr` is one within any larger sets. -/
theorem _root_.Eventually.step0InMono [Kraken.Labels] {exe : Executable} {rt : Runtime}
    {Rd Wr Rd' Wr' : BitVec 64 → Prop} {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (step0In exe rt Rd Wr) P s) (hRd : ∀ q, Rd q → Rd' q) (hWr : ∀ q, Wr q → Wr' q) :
    Eventually (step0In exe rt Rd' Wr') P s :=
  Eventually.of_imp (fun _ _ h ↦ step0In_mono hRd hWr h) h

/-- The state at entry: region 0 the frame (the pushes, `calloc`'s return slot, the return address), 1 the
data word at RDI, 2 `c`, 3 `n`, 4 `lock`, 5 `calloc`'s GOT slot, the closure writing neither 1, 3 nor 5; the
words the closure loads known. -/
def entryS : SState :=
  (((({ init [40, 8, 16, 8, 16, 8] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)] [] []
    [(.label "calloc@GOTPCREL", 5, 0)] with roRegions := [1, 3, 5] }).withKnownBytes 5 0 8
    (.label "calloc")).withKnownBytes 1 0 8
    (.ptr 2 0)).withKnownBytes 2 0 8 (.ptr 3 0)).withKnownBytes 2 8 8 (.ptr 4 0)

/-- The state at `calloc`'s return: region 0 the frame, RSP 8 into it, 1 `lock` in R14. -/
def backS : SState := init [40, 16] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

end

set_option Elab.async false

sym_part q0 := exec b0 entryS
sym_part q1 := exec b1 q0.out
sym_part q3 := exec b3 q1.out
sym_part q4 := exec b4 q3.out
sym_part q5 := exec b5 backS
sym_part q8 := exec b8 q5.out

sym_walk w2 := run code (jumpTable code) [] b2Offset stopS
sym_walk w6 := run code (jumpTable code) [] b6Offset stopS
sym_walk w9 := run code (jumpTable code) [] b9Offset stopS

public section

theorem q0_exit : q0.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.ptr 3 0) (.ptr 3 0)) (.lit 0)) label_6 := by
  decide +kernel
theorem q0_rsp : q0.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem q1_rsp : q1.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem q0_mem : q0.out.mem = [⟨2, 0, 8, .lit 0⟩, ⟨0, 8, 8, .reg .rax⟩, ⟨0, 16, 8, .reg .rbx⟩,
    ⟨0, 24, 8, .reg .r14⟩] := by decide +kernel
theorem q1_exit : q1.exit = .cond (.not (.msb .W64 (.bin .and .W64 (.load 3 0 8) (.load 3 0 8)))) label_2 := by
  decide +kernel
theorem q1_mem : q1.out.mem = q0.out.mem := by decide +kernel
theorem q3_exit : q3.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 3 0 8) (.load 3 0 8)) (.lit 0)) label_3 := by
  decide +kernel
theorem q4_exit : q4.exit = .call "calloc" := by decide +kernel
theorem q4_mem : q4.out.mem = ⟨0, 0, 8, .retAddr⟩ :: q0.out.mem := by decide +kernel
theorem q4_regs : q4.out.reg .rsp = some (.ptr 0 0) ∧ q4.out.reg .rdi = some (.load 3 0 8) ∧
    q4.out.reg .rsi = some (.lit 1) ∧ q4.out.reg .rbx = some (.load 3 0 8) ∧
    q4.out.reg .r14 = some (.ptr 4 0) := by decide +kernel
theorem q4_keeps : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], q4.out.reg r = some (.reg r) := by decide +kernel
theorem q5_rsp : q5.out.reg .rsp = some (.ptr 0 8) ∧ q5.out.mem = [] := by decide +kernel
theorem q5_exit : q5.exit = .cond (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)))
    label_5 := by decide +kernel
theorem q8_exit : q8.exit = .ret (.load 0 32 8) := by decide +kernel
theorem q8_mem : q8.out.mem = [⟨1, 8, 8, .reg .rbx⟩, ⟨1, 0, 8, .reg .rax⟩] := by decide +kernel
theorem q8_regs : q8.out.reg .rsp = some (.ptr 0 40) ∧ q8.out.reg .rbx = some (.load 0 16 8) ∧
    q8.out.reg .r14 = some (.load 0 24 8) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], q8.out.reg r = some (.reg r) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b3Offset := by decide +kernel
theorem label_3_eq : label_3Offset = b7Offset := by decide +kernel
theorem label_5_eq : label_5Offset = b8Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b9Offset := by decide +kernel

end

/-! ## The proof -/

public section

/-- `x & x = 0`, the test of a register against itself. -/
theorem test_eval [Kraken.Labels] (env : Env) (x : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = (x.eval env == 0) := by
  simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext]

/-- `x & x ≠ 0`. -/
theorem ntest_eval [Kraken.Labels] (env : Env) (x : Sym) :
    (SBool.not (.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0))).eval env = !(x.eval env == 0) := by
  simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext]

/-- The sign of `x & x` clear. -/
theorem nsign_eval [Kraken.Labels] (env : Env) (x : Sym) :
    (SBool.not (.msb .W64 (.bin .and .W64 x x))).eval env = !(x.eval env).msb := by
  simp [SBool.eval, Sym.eval, BinOp.apply, low, ext]

/-- A known word read from a `usize` in the entry memory. -/
theorem known_usize [Kraken.Labels] {env : Env} {r o : Nat} {v : Sym} {x : BitVec 64} (hv : v.eval env = x)
    (h : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 o) x.toNat) :
    ∀ i < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i)) = some (byteOf (v.eval env) i) := by
  intro i hi
  rw [← addr_add, bytes_of_usizeAt h i hi, hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable [Host] {k : Nat}

/-- **The closure's run**, under any step relation `tr` that takes each step within `closureRd` and
`closureWr` (`hlift`) and in which `calloc` meets its contract when called within them (`hcal`). -/
theorem closure_run (hp : Placed code k) {rt : Runtime} {Sc : Nat} {σ : RtState} {c nptr lock : BitVec 64}
    {n : Nat} {m : MachineData} (hpre : ClosurePre rt Sc σ c nptr lock n m)
    {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (closureRd σ Sc c nptr lock m) (closureWr σ Sc c lock m) Host.exe s P → tr s P)
    (hcal : SpecR tr (Kraken.label! "calloc")
      (fun m' ↦ RtPre rt Sc σ m' ∧ 0 < (reg m' .rdi).toNat * (reg m' .rsi).toNat ∧ m'.df = false ∧
        ∀ q, σ.own q ∨ (m'.dmem.get? q).isNone ∨ scratchRet m' Sc q →
          closureRd σ Sc c nptr lock m q ∧ closureWr σ Sc c lock m q)
      (fun m m' ↦ CallocPost rt Sc σ m m' ∧ m'.df = false)) :
    Eventually tr (fun st ↦ RetOf (ClosurePost rt Sc σ c lock n) m st ∨ AtStop st)
      ⟨m, Kraken.label! claimOnceClosureLabel⟩ := by
  obtain ⟨hrt, hdf, hwd, hwc, hwl, hwn, hn0, hlm, hreg⟩ := hpre
  rw [show claimOnceClosureLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  set S := Sc + closureFrame with hSdef
  have hst := hrt.1
  have hS : S ≤ (rspOf m).toNat := hst.1
  have htop : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hcf : closureFrame = 32 := rfl
  have hS32 : 32 ≤ S := by omega
  set F0 := stackBelow m 32 with hF0def
  have hF0 : F0.toNat = (rspOf m).toNat - 32 := stackBelow_toNat (by omega)
  have hRS : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := toNat_sub_of_le hS
  -- the regions
  have hfil : ([(reg m .rdi, 8), (c, 16), (nptr, 8), (lock, 16)] : List (BitVec 64 × Nat)).filter
      (fun r ↦ 0 < r.2) = [(reg m .rdi, 8), (c, 16), (nptr, 8), (lock, 16)] := rfl
  obtain ⟨hgot, -⟩ := gotAt_of_regions (syms := ["calloc"]) hrt hreg (by decide)
  rw [hfil] at hgot
  have hgl : ("calloc" : Label) ∈ ["calloc"] := List.mem_singleton_self _
  obtain ⟨-, hgnw, hgs, hga⟩ := hgot.1 "calloc" hgl
  obtain ⟨hrs, hpw⟩ := hreg
  have hoff : ∀ r ∈ ([(reg m .rdi, 8), (c, 16), (nptr, 8), (lock, 16)] : List (BitVec 64 × Nat)),
      r.1.toNat + r.2 ≤ 2 ^ 64 ∧ (r.1.toNat + r.2 ≤ (rspOf m).toNat - S ∨ (rspOf m).toNat + 8 ≤ r.1.toNat) := by
    intro r hr
    obtain ⟨⟨hnw, hap⟩, -⟩ := hrs r hr
    unfold NoWrap at hnw; unfold Apart at hap; rw [hRS] at hap
    exact ⟨hnw, by omega⟩
  have musz : ∀ {a : BitVec 64} {v : Nat}, UsizeAt m.dmem a v → Mapped m.dmem a 8 := fun h i hi ↦ by
    rw [bytes_of_usizeAt h i hi]; rfl
  have hfm : Mapped m.dmem F0 40 := fun i hi ↦ by
    have := hst.2.2 (S - 32 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 32 + i) = F0 + BitVec.ofNat 64 i from
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_of_lt (by rw [hRS]; omega), hRS, toNat_add_of_lt (by rw [hF0]; omega), hF0]
        omega)] at this
  have hcm : Mapped m.dmem c 16 := fun i hi ↦ by
    rcases Nat.lt_or_ge i 8 with h | h
    · exact musz hwc i h
    · have := musz hwl (i - 8) (by omega)
      rwa [off, addr_add, show 8 + (i - 8) = i by omega] at this
  -- the environment at the entry
  let rest : List (BitVec 64 × Nat) :=
    [(reg m .rdi, 8), (c, 16), (nptr, 8), (lock, 16), (gotAddr "calloc", 8)]
  let env : Env := { Env.ofMachine m ((F0, 40) :: rest) (fun _ ↦ 0)
    (Host.addrOf (k + b4Offset + b4.length)).toBitVec with roRegions := [1, 3, 5] }
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hfm, ?_⟩, ⟨musz hwd, (hoff _ (by simp)).1⟩, ⟨hcm, (hoff _ (by simp)).1⟩,
      ⟨musz hwn, (hoff _ (by simp)).1⟩, ⟨hlm, (hoff _ (by simp)).1⟩, ⟨hgot.mapped hgl, hgnw⟩, trivial⟩ ?_
    · show F0.toNat + 40 ≤ 2 ^ 64; omega
    refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, ?_⟩
    · show F0.toNat + 40 ≤ e.1.toNat ∨ e.1.toNat + e.2 ≤ F0.toNat
      simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · have := (hoff (reg m .rdi, 8) (by simp)).2; dsimp only at this ⊢; omega
      · have := (hoff (c, 16) (by simp)).2; dsimp only at this ⊢; omega
      · have := (hoff (nptr, 8) (by simp)).2; dsimp only at this ⊢; omega
      · have := (hoff (lock, 16) (by simp)).2; dsimp only at this ⊢; omega
      · have := hgs; unfold Apart at this; rw [hRS] at this; dsimp only; omega
    · show List.Pairwise _ ([(reg m .rdi, 8), (c, 16), (nptr, 8), (lock, 16)] ++ [(gotAddr "calloc", 8)])
      refine List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      exact Or.symm (hga a ha)
  have hm : Match env entryS m := by
    have hb := match_ofMachine_ro (m := m) (regions := (F0, 40) :: rest) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + b4Offset + b4.length)).toBitVec) (ro := [1, 3, 5]) (sregions := [40, 8, 16, 8, 16, 8])
      (known := [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.label "calloc@GOTPCREL", 5, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨by
        show rspOf m = stackBelow m 32 + BitVec.ofInt 64 32
        rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 by decide, stackBelow, BitVec.sub_add_cancel],
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine (((hb.withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_).withKnownBytes ?_
    · intro i hi
      show m.dmem.get? (gotAddr "calloc" + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (Kraken.label! "calloc").toBitVec i)
      rw [Nat.zero_add]
      exact hgot.byte hgl hi
    · exact known_usize (x := c) (by show c + BitVec.ofInt 64 0 = c; simp)
        (by show UsizeAt m.dmem (reg m .rdi + BitVec.ofNat 64 0) c.toNat; rw [BitVec.add_zero]; exact hwd)
    · exact known_usize (x := nptr) (by show nptr + BitVec.ofInt 64 0 = nptr; simp)
        (by show UsizeAt m.dmem (c + BitVec.ofNat 64 0) nptr.toNat; rw [BitVec.add_zero]; exact hwc)
    · exact known_usize (x := lock) (by show lock + BitVec.ofInt 64 0 = lock; simp) hwl
  -- the regions, within what the closure reads and writes
  have hscr : ∀ q, scratchRet m S q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 :=
    fun q ↦ scratchRet_iff hS htop
  have hfr : ∀ i < 40, closureWr σ Sc c lock m (F0 + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inl ((hscr _).mpr (by rw [toNat_add_of_lt (by rw [hF0]; omega), hF0]; omega))))
  have hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ i < n,
      closureWr σ Sc c lock m (b + BitVec.ofNat 64 i) := fun r b n hb hr i hi ↦ by
    match r, hb with
    | 0, hb => cases hb; exact hfr i hi
    | 1, _ => exact (hr (by show (1 : Nat) ∈ [1, 3, 5]; decide)).elim
    | 2, hb => cases hb; exact .inr (.inr (.inr (.inl (inRange_base_add hi))))
    | 3, _ => exact (hr (by show (3 : Nat) ∈ [1, 3, 5]; decide)).elim
    | 4, hb => cases hb; exact .inr (.inr (.inr (.inr (inRange_base_add hi))))
    | 5, _ => exact (hr (by show (5 : Nat) ∈ [1, 3, 5]; decide)).elim
    | _ + 6, hb => simp [env, rest] at hb
  have hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      closureRd σ Sc c nptr lock m (b + BitVec.ofNat 64 i) := fun r b n hb i hi ↦ by
    match r, hb with
    | 0, hb => cases hb; exact .inl (hfr i hi)
    | 1, hb => cases hb; exact .inr (.inl (inRange_base_add hi))
    | 2, hb => exact .inl (hWr 2 b n hb (by show (2 : Nat) ∉ [1, 3, 5]; decide) i hi)
    | 3, hb => cases hb; exact .inr (.inr (.inl (inRange_base_add hi)))
    | 4, hb => exact .inl (hWr 4 b n hb (by show (4 : Nat) ∉ [1, 3, 5]; decide) i hi)
    | 5, hb => cases hb; exact .inr (.inr (.inr (inRange_base_add hi)))
    | _ + 6, hb => simp [env, rest] at hb
  -- `b0`: the pushes, the loads, the test of `nptr`
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine (exec_thenAcc (R := fun st ↦ Match env q0.out st.data ∧
      PcOk env q0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 q0.run hwf.toWFRo
    (fun _ h ↦ by rw [q0_exit] at h; cases h) hm hRd hWr fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift
    fun st1 ⟨hm1, hpc1⟩ ↦ ?_
  rw [q0_exit] at hpc1
  simp only [PcOk, test_eval] at hpc1
  have hk01 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hrsp1 : rspOf st1.data = F0 + 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ q0_rsp]; rfl
  have hF8 : (F0 + 8#64).toNat = F0.toNat + 8 := toNat_add_of_lt (by omega)
  -- a stop call from RSP 8 into the frame
  have hstk : ∀ st : MachineState, rspOf st.data = F0 + 8#64 → Kept m.dmem st.data.dmem →
      8 ≤ (rspOf st.data).toNat ∧ Mapped st.data.dmem (rspOf st.data - 8#64) 8 := fun st hr hk ↦ by
    rw [hr, BitVec.add_sub_cancel]
    exact ⟨by rw [hF8]; omega, fun i hi ↦ hk _ (hfm i (by omega))⟩
  have hstop : ∀ {d d' : Nat} {lv : List Leaf}, run code (jumpTable code) [] d stopS = some lv →
      (∀ lf ∈ lv, ∃ l ∈ stopEntries, lf.stop = .call l d') → ∀ st : MachineState,
      st.pc = Host.addrOf (k + d) → rspOf st.data = F0 + 8#64 → Kept m.dmem st.data.dmem →
      Eventually tr (fun st ↦ RetOf (ClosurePost rt Sc σ c lock n) m st ∨ AtStop st) st :=
    fun hw hl st hpc hr hk ↦ by
      obtain ⟨h8, hmap⟩ := hstk st hr hk
      have hb : ∀ i < 8, closureWr σ Sc c lock m (rspOf st.data - 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
        rw [hr, BitVec.add_sub_cancel]; exact hfr i (by omega)
      exact ((stop_callAcc hp hw hl hpc h8 hmap (fun i hi ↦ .inl (hb i hi)) hb).of_imp hlift).monoR
        fun _ h ↦ .inr h
  have e3 : (Sym.ptr 3 0).eval env = nptr := by show nptr + BitVec.ofInt 64 0 = nptr; simp
  by_cases hz : nptr = 0
  · -- `unwrap_failed`
    have hpc : st1.pc = Host.addrOf (k + b9Offset) := by
      rw [hpc1, e3, hz]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hp.label label_6_at, label_6_eq]
    exact hstop w9 (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) st1 hpc hrsp1 hk01
  have hpc1' : st1.pc = Host.addrOf (k + b1Offset) := by
    rw [hpc1, e3]; simp only [beq_iff_eq, hz, ↓reduceIte]; rw [Nat.add_assoc, b0_next]
  -- `b1`: `n` and its sign
  have en : (Sym.load 3 0 8).eval env = BitVec.ofNat 64 n :=
    load_usize (b := nptr) (n := 8) rfl
      (by show UsizeAt m.dmem (nptr + BitVec.ofNat 64 0) n; simpa using hwn)
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine (exec_atAcc (R := fun st ↦ Match env q1.out st.data ∧
      PcOk env q1.exit (Host.addrOf (k + b1Offset + b1.length)) st) hk1 q1.run hwf.toWFRo
    (fun _ h ↦ by rw [q1_exit] at h; cases h) hpc1' hm1 hRd hWr fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift
    fun st2 ⟨hm2, hpc2⟩ ↦ ?_
  rw [q1_exit] at hpc2
  simp only [PcOk, nsign_eval, en] at hpc2
  by_cases hneg : (BitVec.ofNat 64 n).msb = true
  · -- `capacity_overflow`
    have hpc : st2.pc = Host.addrOf (k + b2Offset) := by
      rw [hpc2]; simp only [hneg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [Nat.add_assoc, b1_next]
    have hrsp2 : rspOf st2.data = F0 + 8#64 := by
      show st2.data.regs.get64 .rsp = _
      rw [hm2.regs _ _ q1_rsp]; rfl
    exact hstop w2 (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) st2 hpc hrsp2
      (hm2.kept hwf)
  have hpc2' : st2.pc = Host.addrOf (k + b3Offset) := by
    rw [hpc2]; simp only [hneg, Bool.not_false, ↓reduceIte]; rw [hp.label label_2_at, label_2_eq]
  have hn64 : n < 2 ^ 64 := hwn.1
  have hnz : (BitVec.ofNat 64 n == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
    have h0 : BitVec.toNat (0 : BitVec 64) = 0 := rfl
    omega
  -- `b3`: `n ≠ 0`
  have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine (exec_atAcc (R := fun st ↦ Match env q3.out st.data ∧
      PcOk env q3.exit (Host.addrOf (k + b3Offset + b3.length)) st) hk3 q3.run hwf.toWFRo
    (fun _ h ↦ by rw [q3_exit] at h; cases h) hpc2' hm2 hRd hWr fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift
    fun st3 ⟨hm3, hpc3⟩ ↦ ?_
  rw [q3_exit] at hpc3
  simp only [PcOk, test_eval, en, hnz, Bool.false_eq_true, ↓reduceIte] at hpc3
  rw [Nat.add_assoc, b3_next] at hpc3
  -- `b4`: `calloc(n, 1)`
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine (exec_atAcc (R := fun st ↦ Match env q4.out st.data ∧
      PcOk env q4.exit (Host.addrOf (k + b4Offset + b4.length)) st) hk4 q4.run hwf.toWFRo
    (fun _ _ ↦ rfl) hpc3 hm3 hRd hWr fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift
    fun st4 ⟨hm4, hpc4⟩ ↦ ?_
  rw [q4_exit] at hpc4
  obtain ⟨hrsp4, hrdi4, hrsi4, hrbx4, hr144⟩ := q4_regs
  have hk04 : Kept m.dmem st4.data.dmem := hm4.kept hwf
  have ersp4 : rspOf st4.data = F0 := by
    show st4.data.regs.get64 .rsp = _
    rw [hm4.regs _ _ hrsp4]; exact BitVec.add_zero _
  have erdi4 : reg st4.data .rdi = BitVec.ofNat 64 n := by
    show st4.data.regs.get64 .rdi = _
    rw [hm4.regs _ _ hrdi4]; exact en
  have ersi4 : reg st4.data .rsi = 1#64 := by
    show st4.data.regs.get64 .rsi = _
    rw [hm4.regs _ _ hrsi4]; rfl
  have er144 : reg st4.data .r14 = lock := by
    show st4.data.regs.get64 .r14 = _
    rw [hm4.regs _ _ hr144]; show lock + BitVec.ofInt 64 0 = lock; simp
  have hb0 : env.regions[0]? = some (F0, 40) := rfl
  -- what the blocks wrote: the frame and `c`'s first word
  have hso4 : SameOutside m.dmem st4.data.dmem (fun q ↦ InRange F0 32 q ∨ InRange c 8 q) := by
    intro q hq
    refine hm4.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q4_mem, q0_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl <;> cases hbs <;> simp only at h1 h2
    all_goals first
      | exact .inl ((inRange_num hF0 (by omega)).mpr (by omega))
      | exact .inr ((inRange_num rfl (by have := (hoff (c, 16) (by simp)).1; simp only at this; omega)).mpr
          (by omega))
  -- numbers: the stack, `c`, `lock`
  have hsmap : ∀ q, scratchRet m S q → (m.dmem.get? q).isSome = true := fun q hq ↦ by
    have := hst.2.2 (q.toNat - ((rspOf m).toNat - S)) (by rw [hscr] at hq; omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (q.toNat - ((rspOf m).toNat - S)) = q from
      BitVec.eq_of_toNat_eq (by rw [hscr] at hq; rw [toNat_add_of_lt (by rw [hRS]; omega), hRS]; omega)] at this
  have hsown : ∀ q, scratchRet m S q → ¬σ.own q := hrt.2.2.2.1
  have hcN := hoff (c, 16) (by simp)
  have hlN := hoff (lock, 16) (by simp)
  simp only at hcN hlN
  have hInR : ∀ {a q : BitVec 64} {len : Nat}, InRange a len q → ∃ i < len, q = off a i := fun {a q len} h ↦
    ⟨(q - a).toNat, h, by
      show q = a + BitVec.ofNat 64 (q - a).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  have hcown : ∀ q, InRange c 8 q → ¬σ.own q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := hInR hq; exact (hrs (c, 16) (by simp)).2.1 i (by omega)
  have hlown : ∀ q, InRange lock 16 q → ¬σ.own q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := hInR hq; exact (hrs (lock, 16) (by simp)).2.1 i hi
  have hlmap : ∀ q, InRange lock 16 q → (m.dmem.get? q).isSome = true := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := hInR hq; exact hlm i hi
  have hcR : ∀ q, InRange c 8 q ↔ c.toNat ≤ q.toNat ∧ q.toNat < c.toNat + 8 := fun q ↦ inRange_num rfl (by omega)
  have hlR : ∀ q, InRange lock 16 q ↔ lock.toNat ≤ q.toNat ∧ q.toNat < lock.toNat + 16 :=
    fun q ↦ inRange_num rfl (by omega)
  have hFR : ∀ q, InRange F0 32 q ↔ F0.toNat ≤ q.toNat ∧ q.toNat < F0.toNat + 32 :=
    fun q ↦ inRange_num rfl (by omega)
  have hcgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InRange c 8 (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi h ↦
    (hrs (c, 16) (by simp)).2.2 l hl i hi (show InRange c 16 _ by unfold InRange at h ⊢; omega)
  have hlgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InRange lock 16 (gotAddr l + BitVec.ofNat 64 i) :=
    (hrs (lock, 16) (by simp)).2.2
  -- `calloc`
  have hpre4 : RtPre rt Sc σ st4.data :=
    RtPre.of_pushW (j := 32) hrt (by rw [ersp4]; rfl) hk04 hso4 hcown hcgot
  have hnn : (reg st4.data .rdi).toNat * (reg st4.data .rsi).toNat = n := by
    rw [erdi4, ersi4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]; exact Nat.mul_one n
  have hsr4 : ∀ q, scratchRet st4.data Sc q → scratchRet m S q := fun q hq ↦ by
    rw [scratchRet_iff (by rw [ersp4, hF0]; simp only [hSdef, closureFrame] at hS; omega)
      (by rw [ersp4, hF0]; omega), ersp4, hF0] at hq
    exact (hscr q).mpr (by simp only [hSdef, closureFrame]; omega)
  refine call_thenR hpc4 hcal ⟨hpre4, by rw [hnn]; exact hn0, hm4.df.trans hdf, fun q hq ↦ ?_⟩
    fun st5 hpc5 hrsp5 ⟨hcp, hdf5⟩ ↦ ?_
  · have hw : closureWr σ Sc c lock m q := by
      rcases hq with h | h | h
      · exact .inl h
      · exact .inr (.inl (isNone_of_kept hk04 h))
      · exact .inr (.inr (.inl (hsr4 q h)))
    exact ⟨.inl hw, hw⟩
  obtain ⟨σ', ⟨hpost, halloc⟩, hzero⟩ := hcp
  simp only [hnn] at halloc hzero
  have hk45 : Kept st4.data.dmem st5.data.dmem := hpost.1.2
  have hk05 : Kept m.dmem st5.data.dmem := hk04.trans hk45
  have hsc4 : ∀ q, scratch st4.data Sc q → F0.toNat - Sc ≤ q.toNat ∧ q.toNat < F0.toNat := fun q hq ↦ by
    rw [scratch_iff (by rw [ersp4, hF0]; simp only [hSdef, closureFrame] at hS; omega), ersp4] at hq
    exact hq
  -- a byte of `m`'s stack, `c` or `lock` the runtime's call left as it was
  have hsame45 : ∀ q, (m.dmem.get? q).isSome = true → ¬σ.own q → ¬(F0.toNat - Sc ≤ q.toNat ∧ q.toNat < F0.toNat) →
      st5.data.dmem.get? q = st4.data.dmem.get? q := fun q hm ho hs ↦ hpost.2.2.2.1 q fun h ↦ by
    rcases h with h | h | h | h
    · exact ho h
    · exact hs (hsc4 q h)
    · exact h
    · exact not_isNone_of_isSome (hk04 q hm) h
  -- `b5`: the result tested
  let env2 := frameEnv m st5.data 32 [(lock, 16)]
  have hwf2 : env2.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hk05 _ (hfm i hi), by show F0.toNat + 40 ≤ 2 ^ 64; omega⟩,
      ⟨fun i hi ↦ hk05 _ (hlm i hi), show lock.toNat + 16 ≤ 2 ^ 64 by omega⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    show F0.toNat + 40 ≤ lock.toNat ∨ lock.toNat + 16 ≤ F0.toNat
    omega
  have hWr2 : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env2.regions[r]? = some (b, n) → r ∉ env2.roRegions → ∀ i < n,
      closureWr σ Sc c lock m (b + BitVec.ofNat 64 i) := fun r b n hb _ i hi ↦ by
    match r, hb with
    | 0, hb => cases hb; exact hfr i hi
    | 1, hb => cases hb; exact .inr (.inr (.inr (.inr (inRange_base_add hi))))
    | _ + 2, hb => simp [env2] at hb
  have hRd2 : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env2.regions[r]? = some (b, n) → ∀ i < n,
      closureRd σ Sc c nptr lock m (b + BitVec.ofNat 64 i) := fun r b n hb i hi ↦
    .inl (hWr2 r b n hb List.not_mem_nil i hi)
  have er145 : reg st5.data .r14 = lock := (hpost.1.1 .r14 rfl).trans er144
  have hm5 : Match env2 backS st5.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf st5.data = stackBelow m 32 + BitVec.ofInt 64 8
      rw [hrsp5, ersp4, show BitVec.ofInt 64 8 = 8#64 by decide]
    · show reg st5.data .r14 = lock + BitVec.ofInt 64 0
      rw [er145]; simp
  have hpc5' : st5.pc = Host.addrOf (k + b5Offset) := by rw [hpc5, Nat.add_assoc, b4_next]
  have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine (exec_atAcc (R := fun st ↦ Match env2 q5.out st.data ∧
      PcOk env2 q5.exit (Host.addrOf (k + b5Offset + b5.length)) st) hk5 q5.run hwf2.toWFRo
    (fun _ h ↦ by rw [q5_exit] at h; cases h) hpc5' hm5 hRd2 hWr2 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift
    fun st6 ⟨hm6, hpc6⟩ ↦ ?_
  rw [q5_exit] at hpc6
  simp only [PcOk, ntest_eval] at hpc6
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq hwf2 q5_rsp.2
  set pp := reg st5.data .rax with hpp
  by_cases hp0 : pp = 0
  · -- `handle_error`
    have hpc : st6.pc = Host.addrOf (k + b6Offset) := by
      rw [hpc6]
      simp only [show (Sym.reg .rax).eval env2 = pp from rfl, hp0, beq_self_eq_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_assoc, b5_next]
    have hrsp6 : rspOf st6.data = F0 + 8#64 := by
      show st6.data.regs.get64 .rsp = _
      rw [hm6.regs _ _ q5_rsp.1]; rfl
    exact hstop w6 (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) st6 hpc hrsp6
      fun q hq ↦ by rw [hd6]; exact hk05 q hq
  -- `b8`: the box written to `lock`, `ret`
  have hpc6' : st6.pc = Host.addrOf (k + b8Offset) := by
    have hc : (!((Sym.reg .rax).eval env2 == 0)) = true := by
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hp0
    rw [hpc6]; simp only [hc, ↓reduceIte]
    rw [hp.label label_5_at, label_5_eq]
  have hm6' : Match env2 q5.out st6.data := hm6
  have hk8 : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine (exec_atAcc (R := fun st ↦ Match env2 q8.out st.data ∧
      PcOk env2 q8.exit (Host.addrOf (k + b8Offset + b8.length)) st) hk8 q8.run hwf2.toWFRo
    (fun _ h ↦ by rw [q8_exit] at h; cases h) hpc6' hm6' hRd2 hWr2 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩).thenR hlift
    fun st7 ⟨hm7, hpc7⟩ ↦ .done _ (.inl ?_)
  rw [q8_exit] at hpc7
  simp only [PcOk] at hpc7
  obtain ⟨hrsp8, hrbx8, hr148, hkeep8⟩ := q8_regs
  have hk57 : Kept st5.data.dmem st7.data.dmem := hm7.kept hwf2
  have hso57 : SameOutside st5.data.dmem st7.data.dmem (InRange lock 16) := by
    intro q hq
    refine hm7.get?_mem0 hwf2 fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q8_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;> cases hbs <;> simp only at h1 h2 <;> exact (hlR q).mpr (by omega)
  rcases halloc with ⟨h0, -⟩ | ⟨-, hhand, -, hlive⟩
  · exact absurd h0 hp0
  obtain ⟨-, hz5⟩ := hzero hp0
  -- the runtime's memory is what it was, or was not data memory
  have hown' : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone = true := fun q hq ↦ by
    rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact .inl h
    · exact .inr (isNone_of_kept hk04 h)
    · exact h.elim
  have hlown' : ∀ q, InRange lock 16 q → ¬σ'.own q := fun q hq ho ↦ by
    rcases hown' q ho with h | h
    · exact hlown q hq h
    · exact not_isNone_of_isSome (hlmap q hq) h
  -- the frame's bytes: neither the runtime's nor `calloc`'s stack
  have hfr57 : ∀ q, (rspOf m).toNat - 32 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      st7.data.dmem.get? q = st4.data.dmem.get? q := fun q h1 h2 ↦ by
    have hs : scratchRet m S q := (hscr q).mpr (by omega)
    rw [hso57 q (fun h ↦ by rw [hlR] at h; omega)]
    exact hsame45 q (hsmap q hs) (hsown q hs) (by omega)
  -- a word `b0` pushed, read back
  have hpush : ∀ o, o + 8 ≤ 32 → 8 ≤ o → ∀ {v : Sym}, (∀ t < 8, findWrite 0 (o + t) q4.out.mem = some (v, t)) →
      env2.load 0 o 8 = v.eval env := fun o ho ho' v hw ↦ by
    have h4 := usize_leaf hm4 hb0 (off := o) (by omega) hw
    have h7 : UsizeAt st5.data.dmem (F0 + BitVec.ofNat 64 o) (v.eval env).toNat :=
      UsizeAt.of_eq h4 fun i hi ↦ by
        rw [addr_add]
        have hq : (F0 + BitVec.ofNat 64 (o + i)).toNat = F0.toNat + (o + i) := toNat_add_of_lt (by omega)
        have hs : scratchRet m S (F0 + BitVec.ofNat 64 (o + i)) := (hscr _).mpr (by omega)
        exact hsame45 _ (hsmap _ hs) (hsown _ hs) (by omega)
    rw [load_usize (b := F0) (n := 40) rfl h7, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsv : ∀ r, calleeSaved r = true → st7.data.regs.get64 r = m.regs.get64 r := by
    intro r hr
    have hkr : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], st7.data.regs.get64 r = m.regs.get64 r := fun r hr' ↦ by
      rw [hm7.regs _ _ (hkeep8 r hr'), show (Sym.reg r).eval env2 = st5.data.regs.get64 r from rfl,
        hpost.1.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl | rfl | rfl <;> rfl),
        hm4.regs _ _ (q4_keeps r hr')]
      rfl
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · rw [hm7.regs _ _ hrbx8]; exact hpush 16 (by omega) (by omega) (v := .reg .rbx) (by rw [q4_mem, q0_mem]; decide)
    · exact hkr _ (by simp)
    · exact hkr _ (by simp)
    · exact hkr _ (by simp)
    · rw [hm7.regs _ _ hr148]; exact hpush 24 (by omega) (by omega) (v := .reg .r14) (by rw [q4_mem, q0_mem]; decide)
    · exact hkr _ (by simp)
  refine ⟨?_, ?_, hm7.df.trans hdf5, σ', pp,
    ⟨⟨hsv, (hk05.trans hk57)⟩, ?_, LiveApart.of_kept hpost.2.2.1 hk57, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the return address
    rw [hpc7]
    exact load_ret (F := 32) (rest := [(lock, 16)]) (StackOk.mono hst (by omega)) fun j hj ↦ by
      have hq : (rspOf m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat + j := toNat_add_of_lt (by omega)
      have hs : scratchRet m S (rspOf m + BitVec.ofNat 64 j) := (hscr _).mpr (by omega)
      rw [hsame45 _ (hsmap _ hs) (hsown _ hs) (by omega)]
      exact hso4 _ fun h ↦ h.elim (fun h ↦ by rw [hFR] at h; omega) fun h ↦ by rw [hcR] at h; omega
  · show st7.data.regs.get64 .rsp = _
    rw [hm7.regs _ _ hrsp8]
    exact frame_rsp (m := st5.data) (rest := [(lock, 16)]) 32 8
  · exact rt.inv_frame σ' _ _ hpost.2.1 fun q hq ↦ hso57 q fun hl ↦ hlown' q hl hq
  · -- memory: the runtime's, the scratch stack, `c`, `lock`, the unmapped
    intro q hq
    rw [hso57 q fun h ↦ hq (.inr (.inr (.inl (.inr h))))]
    refine (hpost.2.2.2.1 q fun h ↦ ?_).trans (hso4 q fun h ↦ ?_)
    · rcases h with h | h | h | h
      · exact hq (.inl h)
      · have := hsc4 q h
        exact hq (.inr (.inl ((scratch_iff hS).mpr (by omega))))
      · exact h.elim
      · exact hq (.inr (.inr (.inr (isNone_of_kept hk04 h))))
    · rcases h with h | h
      · rw [hFR] at h
        exact hq (.inr (.inl ((scratch_iff hS).mpr (by omega))))
      · exact hq (.inr (.inr (.inl (.inl h))))
  · exact fun q ho ↦ (hown' q ho).elim .inl fun h ↦ .inr (.inl h)
  · exact GotSlots.of_sameOutside hpost.2.2.2.2.2 hso57 hlgot
  · exact hown'
  · -- the block, handed out
    obtain ⟨hmap, hnw, hall⟩ := hhand
    refine ⟨fun i hi ↦ hk57 _ (hmap i hi), hnw, fun i hi ↦ ?_⟩
    obtain ⟨h1, h2, -⟩ := hall i hi
    have h1' : σ.own (pp + BitVec.ofNat 64 i) ∨ (m.dmem.get? (pp + BitVec.ofNat 64 i)).isNone = true := by
      rcases h1 with h | h | h
      · exact .inl h
      · exact .inr (isNone_of_kept hk04 h)
      · exact h.elim
    refine ⟨h1'.elim .inl fun h ↦ .inr (.inl h), h2, fun hs ↦ ?_⟩
    rcases h1' with h | h
    · exact hsown _ hs h
    · exact not_isNone_of_isSome (hsmap _ hs) h
  · exact hlive
  · -- its bytes clear
    intro g hg
    obtain ⟨-, -, hall⟩ := hhand
    rw [hso57 _ fun hl ↦ ?_]
    · have := hz5 g (by simp only [List.length_replicate]; exact hg)
      simpa using this
    · rcases (hall g hg).1 with h | h | h
      · exact hlown _ hl h
      · exact not_isNone_of_isSome (hk04 _ (hlmap _ hl)) h
      · exact h
  · -- `lock` holds the block
    have := usize_leaf hm7 (r := 1) (b := lock) (n := 16) (off := 0) (v := .reg .rax) rfl (by omega)
      (by rw [q8_mem]; decide)
    rwa [show lock + BitVec.ofNat 64 0 = lock from BitVec.add_zero lock] at this
  · have := usize_leaf hm7 (r := 1) (b := lock) (n := 16) (off := 8) (v := .reg .rbx) rfl (by omega)
      (by rw [q8_mem]; decide)
    have hb : (Sym.reg .rbx).eval env2 = BitVec.ofNat 64 n := by
      show st5.data.regs.get64 .rbx = _
      rw [hpost.1.1 .rbx rfl]
      show st4.data.regs.get64 .rbx = _
      rw [hm4.regs _ _ hrbx4]; exact en
    rw [hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
    exact this

/-- **The closure meets its contract**, using `calloc`'s. -/
theorem closure_spec (hp : Placed code k) {rt : Runtime} {Sc : Nat} (hcal : CallocSpec rt Sc) :
    ClosureSpec rt Sc :=
  fun σ _ _ _ _ _ hpre ↦ closure_run hp hpre (fun _ _ h ↦ Kraken.Effects.AllAcc.all h)
    fun m' ⟨h1, h2, h3, _⟩ ↦ hcal σ m' ⟨h1, h2, h3⟩

/-- **The closure meets its contract, its accesses confined**: `calloc`, called within them, one step. -/
theorem closure_specIn (hp : Placed code k) {rt : Runtime} {Sc : Nat} : ClosureSpecIn rt Sc :=
  fun σ _ _ _ _ _ hpre ↦ closure_run hp hpre (fun _ _ h ↦ .inl (step1Acc_iff.mp h))
    fun _ ⟨h1, h2, h3, h4⟩ ↦ .step _ _ (.inr (.inr (.inr ⟨Sc, σ, rfl, h1, h2, h3, h4, fun _ h ↦ h⟩)))
      fun _ h ↦ .done _ h

end

end ProverAsm.Commit.X64.Once
