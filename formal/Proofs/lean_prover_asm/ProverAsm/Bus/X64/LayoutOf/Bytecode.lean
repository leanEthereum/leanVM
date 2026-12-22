module

public import Elf.X64.Sym.Cfg.Got
<<<<<<< HEAD
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.RawVec
||||||| merged common ancestors
public import ProverAsm.Bus.X64.LayoutOf.Reserve
=======
public import ProverAsm.Bus.X64.LayoutOf.Reserve
public import ProverAsm.Bus.X64.Coarsen.Kit
>>>>>>> cody/prover-fv/a-merkle-int
public import NativeRustcX64.Hasher.Bytes
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.X64.GotSlots
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Bus.X64.Kit
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Runtime.Common
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutOfClosure2
public meta import Bridge.ProverX64V3Clmul.Code.Witness.LayoutOfClosure2

namespace ProverAsm.Bus.X64.LayoutOf.Bytecode

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutOfClosure2

set_option Elab.async false

@[expose] public section

/-- The entry: the frame (3 pushes, 32 bytes, the callee's return slot: 64 bytes), region 1 the
`Block` (RDI, 40 bytes), region 2 the count (RDX, 32 bytes), region 3 `malloc`'s GOT slot; the call
returns to directive 10. -/
def entry : Cut2 := Cut2.entryGot 64 [(5, 40), (3, 32)] ["malloc"] 10

/-- The callee-saved registers the closure does not touch. -/
def keep : List (Reg64 × Sym) := [.rbp, .r12, .r13].map fun r => (r, .var r.idx)

/-- The frame's words: the return address, the pushed R15, R14, RBX. -/
def frameWords : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 15⟩, ⟨0, 48, 8, .var 14⟩, ⟨0, 40, 8, .var 1⟩]

/-- After `malloc`: RAX its result (ghost 19); the call to `handle_alloc_error` returns to 75. -/
def post : Cut2 where
  i := 10
  rs := [(17, 72), (5, 40), (3, 32)]
  regs := ([(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 4), (.r15, .ptr 2 0), (.rax, .var 19)] :
    List (Reg64 × Sym)) ++ keep
  words := frameWords
  dirty := [(0, 0, 64)]
  ret := 75

/-- The block `malloc` handed out (region 3, born, base ghost 19); `do_reserve_and_handle` returns
to 27. -/
def blk : Cut2 where
  i := 12
  rs := [(17, 72), (5, 40), (3, 32), (19, 96)]
  regs := ([(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 4), (.r15, .ptr 2 0), (.rax, .ptr 3 0)] :
    List (Reg64 × Sym)) ++ keep
  words := frameWords
  dirty := [(0, 0, 64), (3, 0, 96)]
  born := [3]
  ret := 27

/-- After `do_reserve_and_handle`: the `Vec`'s capacity (ghost 20) and its new block (region 3,
born, base ghost 21, its first 512 bytes), which holds the old block's first 96: the separator, the
index's tag and the count. -/
def post2 : Cut2 where
  i := 27
  rs := [(17, 72), (5, 40), (3, 32), (21, 512)]
  regs := ([(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 4), (.r15, .ptr 2 0)] :
    List (Reg64 × Sym)) ++ keep
  words := frameWords ++ [⟨0, 16, 8, .var 20⟩, ⟨0, 24, 8, .ptr 3 0⟩, ⟨0, 32, 8, .lit 3⟩,
    ⟨3, 0, 8, .lit 0⟩, ⟨3, 8, 8, .lit 4⟩, ⟨3, 32, 8, .lit 4⟩, ⟨3, 64, 8, .load 2 0 8⟩,
    ⟨3, 72, 8, .load 2 8 8⟩, ⟨3, 80, 8, .load 2 16 8⟩, ⟨3, 88, 8, .load 2 24 8⟩]
  dirty := [(0, 0, 64), (3, 0, 512)]
  born := [3]

sym_walk wEntry := run code (jumpTable code) [12] entry.i entry.S

sym_walk wPost := run code (jumpTable code) [12] post.i post.S

sym_walk wBlk := run code (jumpTable code) [12] blk.i blk.S

sym_walk wPost2 := run code (jumpTable code) [12] post2.i post2.S

end

/-! ## The contract -/

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.RawVec

/-- `layout_of`'s closure `bytecode_block`. -/
def blockLabel : Label :=
  "_RNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout9layout_ofs0_0B7_"

section
variable [Host]

/-- `bytecode_block(count)`'s entry state, with `S` bytes of stack and the runtime at `σ`: the
`Block`'s 40 bytes at RDI, `log_bytecode` in RSI, the count's 32 bytes `cnt` at RDX (moved in),
<<<<<<< HEAD
neither the runtime's nor on the stack nor holding a byte of the runtime's GOT slots (`Regions`);
the return address not the runtime's. The GOT slot of `malloc` is `RtPre`'s (`GotSlots`,
`GotOffStack`). -/
||||||| merged common ancestors
neither the runtime's nor on the stack; the return address not the runtime's; the GOT slots of
`malloc` and of what `do_reserve_and_handle` calls. -/
=======
neither the runtime's nor on the stack; the return address not the runtime's; the direction flag
clear (`malloc` needs it). The GOT slots it calls through are the runtime's (`RtPre`'s `GotSlots`). -/
>>>>>>> cody/prover-fv/a-merkle-int
def BlockPre (rt : Runtime) (S : Nat) (σ : RtState) (lb : Nat) (cnt : List UInt8)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ (∀ i < 8, ¬ σ.own (off (rspOf m) i)) ∧ (reg m .rsi).toNat = lb ∧ lb < 64 ∧
    cnt.length = 32 ∧ BytesAt m.dmem (reg m .rdx) cnt ∧ Mapped m.dmem (reg m .rdi) 40 ∧
<<<<<<< HEAD
    Mapped m.dmem (reg m .rdx) 32 ∧ Regions σ m S [(reg m .rdi, 40), (reg m .rdx, 32)] ∧
    m.df = false
||||||| merged common ancestors
    Mapped m.dmem (reg m .rdx) 32 ∧ Regions σ m S [(reg m .rdi, 40), (reg m .rdx, 32)] ∧
    LayoutOf.GotOwn σ S [(reg m .rdi, 40), (reg m .rdx, 32)] LayoutOf.reserveGot m
=======
    Mapped m.dmem (reg m .rdx) 32 ∧ Regions σ m S [(reg m .rdi, 40), (reg m .rdx, 32)] ∧ m.df = false
>>>>>>> cody/prover-fv/a-merkle-int

/-- The coordinates `[Const(SEP_BYTECODE), Index, count, Public(3), .., Public(15)]` from `q`, 32
bytes each: a tag word, then the separator `4`, the count's bytes `cnt`, a public column's slot. -/
def BlockCoordsAt (d : DataMem) (q : BitVec 64) (cnt : List UInt8) : Prop :=
  UsizeAt d q 0 ∧ UsizeAt d (off q 8) 4 ∧ UsizeAt d (off q 32) 4 ∧ BytesAt d (off q 64) cnt ∧
    ∀ s < 13, UsizeAt d (off q (96 + 32 * s)) 5 ∧ UsizeAt d (off q (104 + 32 * s)) (3 + s)

/-- `bytecode_block(count)`'s return: memory changed only in the `Block`, the runtime's memory, the
stack and what was unmapped; the `Block` of 40 bytes at RDI holds its coordinates' `Vec` (capacity
`cap ≥ 16`, the block `q`, length `16`), `kappa = log_bytecode` and `rows = 2^log_bytecode`; the
`Vec`'s block, `32 · cap` bytes handed out during the call, is the one new live block. -/
def BlockPost (rt : Runtime) (S : Nat) (σ : RtState) (lb : Nat) (cnt : List UInt8)
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  ∃ (σ' : RtState) (cap : Nat) (q : BitVec 64),
    RtPost rt S σ σ' (InRange a 40) m m' ∧ σ'.live = (q, 32 * cap) :: σ.live ∧
    Handed S σ σ' (fun _ ↦ False) m m' q (32 * cap) ∧
    UsizeAt m'.dmem a cap ∧ UsizeAt m'.dmem (off a 8) q.toNat ∧ UsizeAt m'.dmem (off a 16) 16 ∧
    16 ≤ cap ∧ 32 * cap < 2 ^ 63 ∧ q ≠ 0 ∧ q.toNat % 8 = 0 ∧
    UsizeAt m'.dmem (off a 24) lb ∧ UsizeAt m'.dmem (off a 32) (2 ^ lb) ∧ BlockCoordsAt m'.dmem q cnt

end

/-! ## The facts -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The function's outer memory: the runtime's memory at the entry and the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 64) a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

<<<<<<< HEAD
||||||| merged common ancestors
/-- The runtime at `σ` in `d`: its invariant, its live blocks apart from its memory, which is what
it owned at the entry or was not data memory then. -/
def RtAt (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop :=
  rt.Inv σ d.dmem ∧ LiveApart σ ∧ ∀ a, σ.own a → σ0.own a ∨ Unm m0 a

/-- A block the runtime handed out during the call: data memory, not wrapping, each byte the
runtime's at the entry or not data memory then, and not the runtime's now. -/
def NewBlk (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) (b : BitVec 64)
    (n : Nat) : Prop :=
  Mapped d.dmem b n ∧ NoWrap b n ∧
    ∀ i < n, (σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i)) ∧
      ¬σ.own (b + BitVec.ofNat 64 i)

=======
/-- The runtime at `σ` in `d`: its invariant, its live blocks apart from its memory and mapped, its
GOT slots, its memory what it owned at the entry or was not data memory then. -/
def RtAt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ d.dmem ∧ LiveApart σ d.dmem ∧ GotSlots σ d.dmem ∧ ∀ a, σ.own a → σ0.own a ∨ Unm m0 a

/-- A block the runtime handed out during the call: data memory, not wrapping, each byte the
runtime's at the entry or not data memory then, and not the runtime's now. -/
def NewBlk (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) (b : BitVec 64)
    (n : Nat) : Prop :=
  Mapped d.dmem b n ∧ NoWrap b n ∧
    ∀ i < n, (σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i)) ∧
      ¬σ.own (b + BitVec.ofNat 64 i)

>>>>>>> cody/prover-fv/a-merkle-int
/-- After `malloc`: the runtime at some `σ1`, and RAX (ghost 19) null with the live blocks as they
were, or the new live block of 96 bytes. -/
def Ppost (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ ((g 19 = 0 ∧ σ1.live = σ0.live) ∨
    (g 19 ≠ 0 ∧ σ1.live = (g 19, 96) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 19) 96))

/-- At `blk`: the new block of 96 bytes at ghost 19. -/
def Pblk (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ σ1.live = (g 19, 96) :: σ0.live ∧
    NewBlk σ0 m0 σ1 d (g 19) 96

/-- After `do_reserve_and_handle`: the `Vec`'s block of `32 · cap` bytes at ghost 21 (capacity ghost
20), the one new live block. -/
def Ppost2 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ2, RtAt rt σ0 m0 σ2 d ∧ σ2.live = (g 21, (g 20).toNat * 32) :: σ0.live ∧
    NewBlk σ0 m0 σ2 d (g 21) ((g 20).toNat * 32) ∧ 16 ≤ (g 20).toNat ∧
    (g 20).toNat * 32 < 2 ^ 63 ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0

/-! ## The entry -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 64 (gotLabs ["malloc"])

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 64 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_5 : g0 m0 5 = reg m0 .rdi := by
  rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 64 .rdi

theorem g0_3 : g0 m0 3 = reg m0 .rdx := by
  rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 64 .rdx

theorem g0_18 : g0 m0 18 = gotAddr "malloc" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
  rfl

/-- The entry's regions: the frame, the `Block`, the count, the GOT slot. -/
theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 72) ∨ (r = 1 ∧ b = g 5 ∧ n = 40) ∨ (r = 2 ∧ b = g 3 ∧ n = 32) ∨
      (r = 3 ∧ b = g 18 ∧ n = 8) := by
  have hr : (entry.envAt k g d).regions = [(g 17, 72), (g 5, 40), (g 3, 32), (g 18, 8)] := rfl
  rw [hr] at h
  rcases r with _ | _ | _ | _ | r <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp

/-- A byte the function owns at the entry: data memory, not the runtime's, not the outer memory. -/
def Ent (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a

/-- The stack's bounds at the entry. -/
theorem stack_facts {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

/-- **The frame's bytes are the function's**: the 64 bytes below RSP and the return address. -/
theorem frame_ent {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S)
    {a : BitVec 64} (h1 : (rspOf m0).toNat - 64 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    Ent σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  have hlo64 := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  have hai : (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - S + i := by
    rw [toNat_add_ofNat _ _ (by omega), hlo]
  refine ⟨hpre.1.1.2.2 i hi, fun ho => ?_, fun ho => ?_⟩
  · by_cases hlt : i < S
    · exact hpre.1.2.2.2.1 _ (by unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; omega) ho
    · have := hpre.2.1 (i - S) (by omega)
      apply this
      have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i =
          off (rspOf m0) (i - S) := by
        apply BitVec.eq_of_toNat_eq
        rw [hai, off, toNat_add_ofNat _ _ (by omega)]
        omega
      rw [← he]; exact ho
  · rcases ho with ho | ho
    · exact absurd ho (by
        by_cases hlt : i < S
        · exact hpre.1.2.2.2.1 _ (by unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; omega)
        · intro ho'
          apply hpre.2.1 (i - S) (by omega)
          have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i =
              off (rspOf m0) (i - S) := by
            apply BitVec.eq_of_toNat_eq
            rw [hai, off, toNat_add_ofNat _ _ (by omega)]
            omega
          rw [← he]; exact ho')
    · unfold InRange at ho
      rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)] at ho
      omega

/-- **An argument's bytes are the function's**: data memory, none the runtime's, apart from the
stack. -/
theorem arg_ent {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S)
    {b : BitVec 64} {n : Nat} (hnw : NoWrap b n)
    (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (hmap : Mapped m0.dmem b n)
    (hown : ∀ i < n, ¬σ0.own (off b i)) {i : Nat} (hi : i < n) :
    Ent σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  refine ⟨hmap i hi, hown i hi, fun ho => ho.elim (hown i hi) fun ho => ?_⟩
  unfold InRange at ho
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [hlo] at hap
  have hb := toNat_add_ofNat b i (by omega)
  rw [BitVec.toNat_sub, hb, hlo] at ho
  omega

/-- The entry's regions, as the arguments and the loader give them: each does not wrap, is the
function's at the entry, and they are pairwise apart. -/
theorem entry_facts {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S) :
    let rs : List (BitVec 64 × Nat) := [(rspOf m0 - BitVec.ofNat 64 64, 72), (reg m0 .rdi, 40),
      (reg m0 .rdx, 32), (gotAddr "malloc", 8)]
    (∀ x ∈ rs, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧
      rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  intro rs
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
<<<<<<< HEAD
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  have hlo64 := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  obtain ⟨hrs, hpw⟩ := hpre.2.2.2.2.2.2.2.2.1
||||||| merged common ancestors
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hlo64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  obtain ⟨⟨hrs, hpw⟩, ⟨hgot, hgown⟩⟩ := And.intro hpre.2.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2
=======
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hlo64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  have hreg := hpre.2.2.2.2.2.2.2.2.1
  obtain ⟨hgot, hgown⟩ := ProverAsm.Bus.X64.Coarsen.gotAt_of_regions hpre.1 hreg (syms := ["malloc"])
    (by decide)
  obtain ⟨hrs, hpw⟩ := hreg
>>>>>>> cody/prover-fv/a-merkle-int
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.pairwise_cons] at hrs hpw
<<<<<<< HEAD
  obtain ⟨⟨⟨hnwo, hapo⟩, hono, hgar⟩, ⟨⟨hnwc, hapc⟩, honc, hgac⟩⟩ := hrs
  obtain ⟨hgot, hgown⟩ := RtPre.gotAt hpre.1 (syms := ["malloc"]) (by decide)
    (areas := [(reg m0 .rdi, 40), (reg m0 .rdx, 32)]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨hnwo, by decide, hgar⟩, ⟨hnwc, by decide, hgac⟩⟩)
  have hgm : ∀ j < 8, ¬σ0.own (off (gotAddr "malloc") j) := hgown "malloc" (by simp)
  obtain ⟨hbg, hnwg, hapg, hareas⟩ := hgot.1 "malloc" (by simp)
||||||| merged common ancestors
  obtain ⟨⟨⟨hnwo, hapo⟩, hono⟩, ⟨⟨hnwc, hapc⟩, honc⟩⟩ := hrs
  obtain ⟨hbg, hnwg, hapg, hareas⟩ := hgot.1 "malloc" (by simp [LayoutOf.reserveGot])
=======
  obtain ⟨⟨⟨hnwo, hapo⟩, hono, -⟩, ⟨⟨hnwc, hapc⟩, honc, -⟩⟩ := hrs
  obtain ⟨hbg, hnwg, hapg, hareas⟩ := hgot.1 "malloc" (by simp)
>>>>>>> cody/prover-fv/a-merkle-int
  have hgo := hareas (reg m0 .rdi, 40) (by simp)
  have hgc := hareas (reg m0 .rdx, 32) (by simp)
  unfold Apart at hapo hapc hapg hgo hgc hpw
  simp only at hgo hgc hpw
  unfold NoWrap at hnwo hnwc hnwg
  rw [hlo] at hapo hapc hapg
  refine ⟨?_, ?_⟩
  · simp only [rs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hlo64]; omega, fun i hi => frame_ent hpre hS ?_ ?_⟩,
      ⟨hnwo, fun i hi => arg_ent hpre hS hnwo (by unfold Apart; rw [hlo]; exact hapo)
        hpre.2.2.2.2.2.2.1 hono hi⟩,
      ⟨hnwc, fun i hi => arg_ent hpre hS hnwc (by unfold Apart; rw [hlo]; exact hapc)
        hpre.2.2.2.2.2.2.2.1 honc hi⟩,
      ⟨hnwg, fun i hi => arg_ent hpre hS hnwg (by unfold Apart; rw [hlo]; exact hapg)
<<<<<<< HEAD
        (fun j hj => GotAt.mapped hgot (by simp) j hj) hgm hi⟩⟩
||||||| merged common ancestors
        (fun j hj => GotAt.mapped hgot (by simp [LayoutOf.reserveGot]) j hj)
        (hgown "malloc" (by simp [LayoutOf.reserveGot])) hi⟩⟩
=======
        (fun j hj => GotAt.mapped hgot (by simp) j hj)
        (hgown "malloc" (by simp)) hi⟩⟩
>>>>>>> cody/prover-fv/a-merkle-int
    · rw [toNat_add_ofNat _ _ (by omega), hlo64]; omega
    · rw [toNat_add_ofNat _ _ (by omega), hlo64]; omega
  · simp only [rs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Apart, false_implies, implies_true, List.Pairwise.nil, and_true]
    omega

/-- **The entry's environment is well formed.** -/
theorem entry_wf {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨h1, h2⟩ := entry_facts hpre hS
  have hr : (entry.envAt k (g0 m0) m0).regions = [(rspOf m0 - BitVec.ofNat 64 64, 72),
      (reg m0 .rdi, 40), (reg m0 .rdx, 32), (gotAddr "malloc", 8)] := by
    show [(g0 m0 17, 72), (g0 m0 5, 40), (g0 m0 3, 32), (g0 m0 18, 8)] = _
    rw [g0_17, g0_5, g0_3, g0_18]
  refine wfro_of (by rw [hr]; exact fun x hx => (h1 x hx).1)
    (by rw [hr]; exact fun x hx i hi => (h1 x hx).2 i hi |>.1) (by rw [hr]; exact h2)

/-- The entry's regions are the function's bytes at the entry, not wrapping. -/
theorem entry_region_ent {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0)
    (hS : 64 ≤ S) {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k (g0 m0) d).regions[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨h1, -⟩ := entry_facts hpre hS
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h1
  rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [g0_17]; exact h1.1
  · rw [g0_5]; exact h1.2.1
  · rw [g0_3]; exact h1.2.2.1
  · rw [g0_18]; exact h1.2.2.2

/-- The scratch stack of a callee entered with RSP `64` bytes below the entry's, `Sr` bytes, is
outer memory. -/
theorem scratch_below {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0)
    (hS : Sr + 64 ≤ S) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    {a : BitVec 64} (ha : scratch d Sr a) :
    InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 64) a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratch at ha
  rw [hd] at ha
  have h2 := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 64 - Sr :=
    by rw [toNat_sub_ofNat (by omega), h2]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

theorem scratch_out {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0)
    (hS : Sr + 64 ≤ S) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    {a : BitVec 64} (ha : scratch d Sr a) : Out σ0 S m0 a :=
  .inr (scratch_below hpre hS hd ha)

/-- **The call of `malloc`**: from the entry, through the GOT slot, `malloc`'s contract reaches the
cut after the call. -/
theorem entry_call (hp : Placed code k) (hmal : MallocSpec rt Sr) (hS : Sr + 64 ≤ S) {lb : Nat}
    {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0)
    (hA : At2 k m0 64 (Out σ0 S m0) NoH entry (fun _ _ => True) (g0 m0) ⟨m0, Host.addrOf k⟩) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 64 (Out σ0 S m0) NoH post (Ppost rt σ0 m0) g' st')
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine At2.walk hp hA (cuts := [12]) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st1 ⟨hm, hc, hpc⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := entry.envAt k (g0 m0) m0) (b := g0 m0 17) (n := 72) rfl, g0_17]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 : SameOutside m0.dmem st1.data.dmem (InLim (entry.envAt k (g0 m0) m0) [(0, 0, 64)]) :=
    hm.sameOutside_within hA.wf (by decide +kernel)
  have hlim : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 64)] a → Ent σ0 S m0 a := by
    intro a ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    simp only at h1 h2
    obtain ⟨hnw, hent⟩ := entry_region_ent (k := k) hpre (by omega) hb
    have hsz : sz = 72 := by
      rcases entry_regions hb with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp_all
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact hent i hi
<<<<<<< HEAD
  have h64 := toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  have hscr : ∀ a, scratchRet st1.data Sr a → scratchRet m0 S a := fun a ha => by
    unfold scratchRet at ha ⊢
    rw [hrsp] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr).toNat =
        (rspOf m0).toNat - 64 - Sr := by rw [toNat_sub_ofNat (by omega), h64]
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  -- the walk writes the frame, on the stack, which holds no byte of the runtime's GOT slots
  have hfr : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 64)] a → scratchRet m0 S a := by
    intro a ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    simp only at h1 h2
    rcases entry_regions hb with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> try cases h
    rw [g0_17, h64] at h1 h2
    unfold scratchRet
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  have hPc : RtPre rt Sr σ0 st1.data :=
    ⟨⟨by rw [hrsp, toNat_sub_ofNat (by omega)]; omega, by rw [hrsp, toNat_sub_ofNat (by omega)]; omega,
      fun i hi => by
        have := hk1 _ (hpre.1.1.2.2 (S - 64 - Sr + i) (by omega))
        have he : rspOf m0 - 64#64 - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i =
            rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 - Sr + i) := by
          bv_omega
        rw [hrsp, he]
        exact this⟩,
      rt.inv_frame σ0 _ _ hpre.1.2.1 fun a ha => hso1 a fun h => (hlim a h).2.1 ha,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hpre.1.2.2.1 hk1,
      fun a ha ho => hpre.1.2.2.2.1 a (hscr a ha) ho,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.1.2.2.2.2.1 hso1
        fun l hl i hi h => hpre.1.2.2.2.2.2 l hl i hi (hfr _ h),
      fun l hl i hi h => hpre.1.2.2.2.2.2 l hl i hi (hscr _ h)⟩
  have hdf1 : st1.data.df = false := hm.df.trans hpre.2.2.2.2.2.2.2.2.2
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, hdf1⟩ rfl (σ := []) (res := [(.rax, 19)])
||||||| merged common ancestors
  have hPc : RtPre rt Sr σ0 st1.data := by
    refine ⟨⟨by rw [hrsp, rsp_sub (by omega)]; omega, by rw [hrsp, rsp_sub (by omega)]; omega,
      fun i hi => ?_⟩, rt.inv_frame σ0 _ _ hpre.1.2.1 fun a ha => ?_, hpre.1.2.2.1, fun a ha ho => ?_⟩
    · have := hk1 _ (hpre.1.1.2.2 (S - 64 - Sr + i) (by omega))
      have he : rspOf m0 - 64#64 - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i =
          rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 - Sr + i) := by
        bv_omega
      rw [hrsp, he]
      exact this
    · exact hso1 a fun h => (hlim a h).2.1 ha
    · have hb := scratch_below (Sr := Sr) hpre hS hrsp ha
      refine hpre.1.2.2.2 a ?_ ho
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at hb ⊢
      omega
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0) hPc rfl (σ := []) (res := [(.rax, 19)])
=======
  have hlimS : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 64)] a → scratchRet m0 S a := by
    intro a ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    simp only at h1 h2
    rcases entry_regions hb with ⟨-, rfl, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [g0_17, rsp_sub (by omega)] at h1 h2
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    all_goals simp at h
  have hretS : ∀ a, scratchRet st1.data Sr a → scratchRet m0 S a := by
    intro a ha
    unfold scratchRet at ha ⊢
    rw [hrsp] at ha
    have h2 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
    have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 64 - Sr := by
      rw [rsp_sub (by omega), h2]
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  have hPc : RtPre rt Sr σ0 st1.data := by
    refine ⟨⟨by rw [hrsp, rsp_sub (by omega)]; omega, by rw [hrsp, rsp_sub (by omega)]; omega,
      fun i hi => ?_⟩, rt.inv_frame σ0 _ _ hpre.1.2.1 fun a ha => ?_,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hpre.1.2.2.1 hk1, fun a ha ho => ?_,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.1.2.2.2.2.1 hso1
        fun l hl i hi h => hpre.1.2.2.2.2.2 l hl i hi (hlimS _ h),
      fun l hl i hi h => hpre.1.2.2.2.2.2 l hl i hi (hretS _ h)⟩
    · have := hk1 _ (hpre.1.1.2.2 (S - 64 - Sr + i) (by omega))
      have he : rspOf m0 - 64#64 - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i =
          rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 - Sr + i) := by
        bv_omega
      rw [hrsp, he]
      exact this
    · exact hso1 a fun h => (hlim a h).2.1 ha
    · exact hpre.1.2.2.2.1 a (hretS a ha) ho
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, by rw [hm.df]; exact hpre.2.2.2.2.2.2.2.2.2⟩ rfl (σ := []) (res := [(.rax, 19)])
>>>>>>> cody/prover-fv/a-merkle-int
    (resM := []) (p := 3) (lim := [(0, 0, 64)]) (clim := []) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
<<<<<<< HEAD
  intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
||||||| merged common ancestors
  intro st2 ⟨σ1, hal⟩
=======
  intro st2 ⟨⟨σ1, hal⟩, _⟩
>>>>>>> cody/prover-fv/a-merkle-int
  have hpost := hal.1
  refine ⟨CallEff.of_rtpost hpost hk1 (fun a h => .inl (.inl h))
      (fun a h => .inl (scratch_out hpre hS hrsp h)) (fun a h => h.elim)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 3),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [(.rax, 19)] []) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)), ?_⟩
  · have he := (entry_region_ent (k := k) hpre (by omega) hr).2 i hi
    rcases h with h | h | h
    · exact he.2.1 h
    · exact he.2.2 (scratch_out hpre hS hrsp h)
    · exact h
  · have h19 : gC [] [(.rax, 19)] [] (entry.envAt k (g0 m0) m0) st2.data 19 = reg st2.data .rax := rfl
<<<<<<< HEAD
    refine ⟨hdf2, σ1, ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩, ?_⟩
    · rcases hpost.2.2.2.2.1 a h with h | h | h
||||||| merged common ancestors
    refine ⟨σ1, ⟨hpost.2.1, hpost.2.2.1, fun a h => ?_⟩, ?_⟩
    · rcases hpost.2.2.2.2 a h with h | h | h
=======
    refine ⟨σ1, ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a h => ?_⟩, ?_⟩
    · rcases hpost.2.2.2.2.1 a h with h | h | h
>>>>>>> cody/prover-fv/a-merkle-int
      · exact .inl h
      · exact .inr (unm_of_kept hk1 h)
      · exact h.elim
    · rw [h19]
      rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, -, hl⟩
      · exact .inl ⟨h0, hl⟩
      · have hrdi : (reg st1.data .rdi).toNat = 96 := by
          rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 96) rfl]; rfl
        rw [hrdi] at hl hH
        refine .inr ⟨h0, hl, hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
        rcases (hH.2.2 i hi).1 with h | h | h
        · exact .inl h
        · exact .inr (unm_of_kept hk1 h)
        · exact h.elim

/-- **The fixed regions are the function's**: the frame, the `Block` and the count, at the ghosts
the entry fixed. -/
theorem fixed_ent {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S)
    {g : Nat → BitVec 64} (hf : Fixed m0 64 g) {b : BitVec 64} {n : Nat}
    (h : (b, n) = (g 17, 72) ∨ (b, n) = (g 5, 40) ∨ (b, n) = (g 3, 32)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨h1, -⟩ := entry_facts hpre hS
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h1
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hf.base]; bv_omega
  have h5 : g 5 = reg m0 .rdi := hf.regs .rdi
  have h3 : g 3 = reg m0 .rdx := hf.regs .rdx
  rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · rw [h17]; exact h1.1
  · rw [h5]; exact h1.2.1
  · rw [h3]; exact h1.2.2.1

omit [Host] in
/-- A block of bytes each the runtime's at the entry or not data memory then is apart from a range
of the function's bytes. -/
theorem apart_of_ent {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n)
    (hb : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i))
    (hn2 : 0 < n2) (he : ∀ i < n2, Ent σ0 S m0 (b2 + BitVec.ofNat 64 i)) :
    Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  have hE := he j hj
  rw [← hj'] at hE
  rcases hb i hi with h | h
  · exact hE.2.1 h
  · have := hE.1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

<<<<<<< HEAD
||||||| merged common ancestors
omit [Host] in
/-- `NewBlk` in a state with the same memory. -/
theorem NewBlk.of_eq {σ : RtState} {d d' : MachineData} {b : BitVec 64} {n : Nat}
    (h : NewBlk σ0 m0 σ d b n) (he : ∀ a, d'.dmem.get? a = d.dmem.get? a) : NewBlk σ0 m0 σ d' b n :=
  ⟨fun i hi => by rw [he]; exact h.1 i hi, h.2.1, h.2.2⟩

omit [Host] in
/-- `RtAt` in a state with the same memory. -/
theorem RtAt.of_eq {σ : RtState} {d d' : MachineData} (h : RtAt rt σ0 m0 σ d)
    (he : ∀ a, d'.dmem.get? a = d.dmem.get? a) : RtAt rt σ0 m0 σ d' :=
  ⟨rt.inv_frame σ _ _ h.1 fun a _ => he a, h.2.1, h.2.2⟩

=======
omit [Host] in
/-- `NewBlk` in a state with the same memory. -/
theorem NewBlk.of_eq {σ : RtState} {d d' : MachineData} {b : BitVec 64} {n : Nat}
    (h : NewBlk σ0 m0 σ d b n) (he : ∀ a, d'.dmem.get? a = d.dmem.get? a) : NewBlk σ0 m0 σ d' b n :=
  ⟨fun i hi => by rw [he]; exact h.1 i hi, h.2.1, h.2.2⟩

/-- `RtAt` in a state with the same memory. -/
theorem RtAt.of_eq {σ : RtState} {d d' : MachineData} (h : RtAt rt σ0 m0 σ d)
    (he : ∀ a, d'.dmem.get? a = d.dmem.get? a) : RtAt rt σ0 m0 σ d' :=
  ⟨rt.inv_frame σ _ _ h.1 fun a _ => he a,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept h.2.1 fun a ha => by rw [he]; exact ha,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside (W := fun _ => False) h.2.2.1
      (fun a _ => he a) fun _ _ _ _ h => h, h.2.2.2⟩

>>>>>>> cody/prover-fv/a-merkle-int
/-- **After `malloc`**: a null result ends at `handle_alloc_error`, a stop entry; a block is the cut
`blk`, the block its born region 3. -/
theorem post_step (hp : Placed code k) {lb : Nat} {cnt : List UInt8}
    (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ0 S m0) NoH post (Ppost rt σ0 m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => (∃ g', At2 k m0 64 (Out σ0 S m0) NoH blk (Pblk rt σ0 m0) g' st') ∨ AtStop st')
      st := by
  refine At2.walk hp hA (cuts := [12]) (jt := jumpTable code) wPost ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · intro st' ⟨hm, hc, hpc⟩
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hg : gOf [] (post.envAt k g st.data) = g := rfl
    obtain ⟨hdf, σ1, hrt, hcase⟩ := hA.p
    have h19 : g 19 ≠ 0 := by
      intro h0
      have hc1 : (SBool.cmp CmpOp.eq Width.W64 (.bin BinOp.and Width.W64 (.var 19) (.var 19))
        (.lit 0)).eval (post.envAt k g st.data) = false := hc.1
      have hv : (post.envAt k g st.data).vars 19 = g 19 := rfl
      simp only [SBool.eval, Sym.eval, hv, h0, BinOp.apply, CmpOp.apply] at hc1
      revert hc1
      decide
    obtain ⟨-, hl, hnb⟩ := hcase.resolve_left fun h => h19 h.1
    have hnb' := hnb.of_eq hsame
    refine .done _ (.inl ⟨_, hA.next (B := blk) hm hpc (σ := []) (p := 3) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (l := post.dirty) (fun _ _ => rfl) (by decide +kernel)
        (h.elim (fun h => by rw [List.append_nil] at h; exact h) False.elim))) ?_⟩)
    · rw [hg]
      refine fresh2_new (by decide) (by decide) (b := g 19) (n := 96) rfl hnb'.1 hnb'.2.1
        (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
      · have hr2 : r2 < 3 := by
          have := regions_lt (B := blk.toCut) hb2
          have : blk.rs.length = 4 := rfl
          omega
        have hb2' : (b2, n2) = (g 17, 72) ∨ (b2, n2) = (g 5, 40) ∨ (b2, n2) = (g 3, 32) := by
          rcases r2 with _ | _ | _ | r2
          iterate 3 · simp [blk, Cut.regions] at hb2; simp [hb2]
          omega
        obtain ⟨hnw2, he2⟩ := fixed_ent hpre hS hA.fixed hb2'
        have hn2 : 0 < n2 := by rcases hb2' with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
        exact apart_of_ent (by decide) (fun i hi => (hnb'.2.2 i hi).1) hn2 he2
      · rcases (hnb'.2.2 i hi).1 with h | h
        · exact .inl (.inl h)
        · exact .inr (Option.isNone_iff_eq_none.mp h)
    · rw [hg]
      exact ⟨hm.df.trans hdf, σ1, hrt.of_eq hsame, hl, hnb'⟩

<<<<<<< HEAD
||||||| merged common ancestors
omit [Host] in
/-- The word whose bytes are `x`'s is `x`. -/
theorem word_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : word d a = x := by
  unfold word
  rw [loadInt_of_get? d a 8 (byteOf x) h]
  have := ofBytes_byteOf x 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  simp only [Option.getD_some, this]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt x.isLt]

omit [Host] in
theorem toUInt64_eq (n : Nat) : n.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 n) := rfl

omit [Host] in
/-- A `usize` from its bytes. -/
theorem usizeAt_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : UsizeAt d a x.toNat := by
  refine ⟨x.isLt, fun i hi => ?_⟩
  simp only [toUInt64_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] at hi ⊢
  rw [List.getElem_map, List.getElem_range]
  exact h i hi

omit [Host] in
/-- A `usize`'s bytes. -/
theorem bytes_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 n) i) := by
  intro i hi
  have h2 := h.2
  simp only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, BytesAt, List.length_map,
    List.length_range, List.getElem_map, List.getElem_range] at h2
  exact h2 i hi

/-- A word of a region the leaf's writes give. -/
theorem word_at {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r : Nat}
    {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n)) (hoff : off + 8 ≤ n)
    (hw : ∀ t < 8, findWrite r (off + t) S.mem = some (v, t)) :
    ∀ t < 8, m.dmem.get? (b + BitVec.ofNat 64 off + BitVec.ofNat 64 t) = some (byteOf (v.eval env) t) := by
  intro t ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
  unfold memByte
  rw [hw t ht]

omit [Host] in
=======
omit [Host] in
/-- The word whose bytes are `x`'s is `x`. -/
theorem word_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : word d a = x := by
  unfold word
  rw [loadInt_of_get? d a 8 (byteOf x) h]
  have := ofBytes_byteOf x 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  simp only [Option.getD_some, this]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt x.isLt]

omit [Host] in
theorem toUInt64_eq (n : Nat) : n.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 n) := rfl

omit [Host] in
/-- A `usize` from its bytes. -/
theorem usizeAt_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : UsizeAt d a x.toNat := by
  refine ⟨x.isLt, fun i hi => ?_⟩
  simp only [toUInt64_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] at hi ⊢
  rw [List.getElem_map, List.getElem_range]
  exact h i hi

omit [Host] in
/-- A `usize`'s bytes. -/
theorem bytes_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 n) i) := by
  intro i hi
  have h2 := h.2
  simp only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, BytesAt, List.length_map,
    List.length_range, List.getElem_map, List.getElem_range] at h2
  exact h2 i hi

/-- A word of a region the leaf's writes give. -/
theorem word_at {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r : Nat}
    {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n)) (hoff : off + 8 ≤ n)
    (hw : ∀ t < 8, findWrite r (off + t) S.mem = some (v, t)) :
    ∀ t < 8, m.dmem.get? (b + BitVec.ofNat 64 off + BitVec.ofNat 64 t) = some (byteOf (v.eval env) t) := by
  intro t ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
  unfold memByte
  rw [hw t ht]

>>>>>>> cody/prover-fv/a-merkle-int
/-- The runtime owns none of the function's bytes. -/
theorem RtAt.not_own {σ : RtState} {d : MachineData} (h : RtAt rt σ0 m0 σ d) {a : BitVec 64}
    (he : Ent σ0 S m0 a) : ¬σ.own a := fun ho => by
  rcases h.2.2.2 a ho with h | h
  · exact he.2.1 h
  · have := he.1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this

/-- The stack below the frame is data memory at the entry, not the runtime's. -/
theorem below_ok {lb : Nat} {cnt : List UInt8} (hpre : BlockPre rt S σ0 lb cnt m0) (hS : 64 ≤ S)
    {a : BitVec 64} (h : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 64) a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hpre.1.1.2.2 i hi, hpre.1.2.2.2.1 _ ?_⟩
  unfold scratchRet
  rw [inRange_iff (by omega), hlo]
  rw [toNat_add_ofNat _ _ (by omega), hlo] at h ⊢
  omega

end

end ProverAsm.Bus.X64.LayoutOf.Bytecode
