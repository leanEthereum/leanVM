module

public import ProverAsm.Bus.X64.Flush.Quad
public import Elf.X64.Sym.VecMem
import all Kraken.Mem

/-!
# `vertical::Message::flush`: the entry, the scalars and the return

`flush` (`gkr.rs`) starts by moving its four sums' twelve registers into `ymm` registers (`lProg`) and zeroing
them in the message (`zProg`), reads the block and the `SplitEq`'s `hi` (`sProg`, the bounds check never failing), and ends by
`vzeroupper` and `ret` (`tProg`). `l_spec`, `z_spec`, `s_spec`, `t_spec` run them on Kraken's semantics.
-/

namespace ProverAsm.Bus.X64.Flush

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldE ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqX4
  ProverAsm.FieldLanes64.SeqEBase ProverAsm.FieldLanes64.SeqX4Mul ProverAsm.FieldLanes64
  ProverAsm.FieldLanes64.SeqE ProverAsm.FieldLanes64.Tactic

@[expose] public section

/-- Directives 0 to 12 of `MessageFlush.code`: the label and the sums' twelve registers loaded. -/
def lProg : Program :=
  .label "_RNvMNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr8verticalNtB2_7Message5flush" :: ⸨prog|
  vmovdqa (%rdi), %ymm4
  vmovdqa 32(%rdi), %ymm3
  vmovdqa 64(%rdi), %ymm6
  vmovdqa 96(%rdi), %ymm8
  vmovdqa 128(%rdi), %ymm7
  vmovdqa 160(%rdi), %ymm9
  vmovdqa 192(%rdi), %ymm10
  vmovdqa 224(%rdi), %ymm5
  vmovdqa 256(%rdi), %ymm2
  vmovdqa 288(%rdi), %ymm11
  vmovdqa 320(%rdi), %ymm1
  vmovdqa 352(%rdi), %ymm0⸩

/-- Directives 13 to 25: the sums' 384 bytes zeroed. -/
def zProg : Program := ⸨prog|
  vxorps %xmm12, %xmm12, %xmm12
  vmovaps %ymm12, (%rdi)
  vmovaps %ymm12, 32(%rdi)
  vmovaps %ymm12, 64(%rdi)
  vmovaps %ymm12, 96(%rdi)
  vmovaps %ymm12, 128(%rdi)
  vmovaps %ymm12, 160(%rdi)
  vmovaps %ymm12, 192(%rdi)
  vmovaps %ymm12, 224(%rdi)
  vmovaps %ymm12, 256(%rdi)
  vmovaps %ymm12, 288(%rdi)
  vmovaps %ymm12, 320(%rdi)
  vmovaps %ymm12, 352(%rdi)⸩

/-- Directives 26 to 32: the block and `eq`'s address, `hi`'s length, the bounds check, `hi`'s buffer, `3 block`. -/
def sProg : Program := ⸨prog|
  movq 480(%rdi), %rax
  movq 488(%rdi), %rcx
  movq 40(%rcx), %rsi
  cmpq %rsi, %rax
  jae .LBB404_2
  movq 32(%rcx), %rcx
  leaq (%rax,%rax,2), %rax⸩

/-- Directives 234 and 235: the return. -/
def tProg : Program := ⸨prog|
  vzeroupper
  retq⸩

/-- `zst d a j`: `d` with the `j` 32-byte words from `a` zeroed, one store at a time. -/
def zst (d : DataMem) (a : BitVec 64) : Nat → DataMem
  | 0 => d
  | j + 1 => Mem.storeInt (zst d a j) (a + BitVec.ofNat 64 (32 * j)) 32 0

/-- A store adds or overwrites bytes: a load that read before still reads. -/
theorem isSome_loadInt_storeInt {d : DataMem} {q : BitVec 64} {k : Nat} (p : BitVec 64) {n : Nat} (v : Int)
    (hn : n ≤ 2 ^ 64) (h : (Mem.loadInt d q k).isSome) : (Mem.loadInt (Mem.storeInt d p n v) q k).isSome := by
  have hs := NativeRustcX64.Sym.get?_isSome_of_loadInt h
  let D := Mem.storeInt d p n v
  have hD : ∀ i < k, D.get? (q + BitVec.ofNat 64 i) = some ((D.get? (q + BitVec.ofNat 64 i)).getD 0) := by
    intro i hi
    have : (D.get? (q + BitVec.ofNat 64 i)).isSome := by
      simp only [D, Mem.storeInt]
      rw [NativeRustcX64.Sym.get?_storeBytes d p _ (Int.toBytes n v) (by rw [Int.toBytes_length]; exact hn)]
      split
      · rename_i h'
        rw [List.getElem?_eq_getElem h']
        rfl
      · exact hs i hi
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
    rw [hb]
    rfl
  rw [NativeRustcX64.Sym.loadInt_of_get? D q k _ hD]
  rfl

theorem take_zero_256 : BitVec.take (BitVec.zeroExtend 512 (0#128)) 256 = 0#256 := by
  simp [BitVec.take]

set_option maxHeartbeats 1000000 in
/-- **The loads.** With the message at RDI, 32-aligned, its twelve registers `w`, the 13 directives end with `w` in
YMM4, 3, 6, 8, 7, 9, 10, 5, 2, 11, 1, 0 (`k` in the register the reductions take sum `k / 3`'s coefficient `k % 3`
in). -/
theorem l_spec [Kraken.Labels] (n : Fin 13 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (w : Fin 12 → BitVec 256)
    (hw0 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 0) 32 = some ((w 0).toNat : Int))
    (hw1 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 32) 32 = some ((w 1).toNat : Int))
    (hw2 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 64) 32 = some ((w 2).toNat : Int))
    (hw3 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 96) 32 = some ((w 3).toNat : Int))
    (hw4 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 128) 32 = some ((w 4).toNat : Int))
    (hw5 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 160) 32 = some ((w 5).toNat : Int))
    (hw6 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 192) 32 = some ((w 6).toNat : Int))
    (hw7 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 224) 32 = some ((w 7).toNat : Int))
    (hw8 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 256) 32 = some ((w 8).toNat : Int))
    (hw9 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 288) 32 = some ((w 9).toNat : Int))
    (hw10 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 320) 32 = some ((w 10).toNat : Int))
    (hw11 : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 352) 32 = some ((w 11).toNat : Int))
    (hal : s.regs.rdi.toBitVec.toNat % 32 = 0)
    (hpost : ∀ z : RegZmms, z.zmm4 = BitVec.zeroExtend 512 (w 0) → z.zmm3 = BitVec.zeroExtend 512 (w 1) →
      z.zmm6 = BitVec.zeroExtend 512 (w 2) → z.zmm8 = BitVec.zeroExtend 512 (w 3) →
      z.zmm7 = BitVec.zeroExtend 512 (w 4) → z.zmm9 = BitVec.zeroExtend 512 (w 5) →
      z.zmm10 = BitVec.zeroExtend 512 (w 6) → z.zmm5 = BitVec.zeroExtend 512 (w 7) →
      z.zmm2 = BitVec.zeroExtend 512 (w 8) → z.zmm11 = BitVec.zeroExtend 512 (w 9) →
      z.zmm1 = BitVec.zeroExtend 512 (w 10) → z.zmm0 = BitVec.zeroExtend 512 (w 11) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc) { s with zmms := z }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk lProg (List.ofFn n)) s pc ret).All post := by
  simp only [lProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  have hA : ∀ k : BitVec 64, isAligned 32 (s.regs.rdi.toBitVec + k) = isAligned 32 k := isAligned_add_of hal
  iterate 13
    field_step_e [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hA, isAligned_zero32,
      isAligned_lit, Nat.reducePow, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [Directives.interp]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  refine hpost _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

set_option maxHeartbeats 1000000 in
/-- **The zeroing.** With RDI 32-aligned and its 384 bytes data memory, the 13 directives end with the 384 bytes
zeroed (`zst`), the twelve registers the loads wrote unchanged. -/
theorem z_spec [Kraken.Labels] (n : Fin 13 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop)
    (hm : ∀ k : BitVec 64, (Mem.loadInt s.dmem (s.regs.rdi.toBitVec + k) 32).isSome)
    (hal : s.regs.rdi.toBitVec.toNat % 32 = 0)
    (hpost : ∀ z : RegZmms, z.zmm4 = s.zmms.zmm4 → z.zmm3 = s.zmms.zmm3 → z.zmm6 = s.zmms.zmm6 →
      z.zmm8 = s.zmms.zmm8 → z.zmm7 = s.zmms.zmm7 → z.zmm9 = s.zmms.zmm9 → z.zmm10 = s.zmms.zmm10 →
      z.zmm5 = s.zmms.zmm5 → z.zmm2 = s.zmms.zmm2 → z.zmm11 = s.zmms.zmm11 → z.zmm1 = s.zmms.zmm1 →
      z.zmm0 = s.zmms.zmm0 →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with zmms := z, dmem := zst s.dmem s.regs.rdi.toBitVec 12 }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk zProg (List.ofFn n)) s pc ret).All post := by
  simp only [zProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  have hA : ∀ k : BitVec 64, isAligned 32 (s.regs.rdi.toBitVec + k) = isAligned 32 k := isAligned_add_of hal
  field_loop
    (refine All_storeAvx' (by rw [hA]; decide)
      (by
        repeat apply isSome_loadInt_storeInt _ _ (by decide)
        exact hm _) ?_)
    (field_step_e [BitVec.xor_self, take_zero_256])
  rw [Directives.interp]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  refine hpost _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

/-- `lea (%rax,%rax,2)`: `3 x`. -/
theorem lea_triple (x : BitVec 64) :
    BitVec.ofInt 64 (x.toInt + x.toInt * 2 + (0 : Int64).toInt) = x * 3 := by
  rw [Int64.toInt_zero, Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt,
    show BitVec.ofInt 64 2 = 2 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
    show (3 : BitVec 64).toNat = 3 from rfl]
  omega

/-- `cmp` of `a < b` sets the carry. -/
theorem cmp_carry {a b : BitVec 64} (h : a.toNat < b.toNat) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = true := by
  simp only [BitVec.unsigned, bne_iff_ne, ne_eq]
  omega

set_option maxHeartbeats 1000000 in
/-- **The scalars.** With the block `blk` at RDI + 480, `eq`'s address `e` at RDI + 488, `hi`'s buffer `p` and
length `len` at `e + 32` and `e + 40`, and `blk < len`, the seven directives end with `p` in RCX and `3 blk` in RAX, the
other general registers, the vector registers and memory unchanged. -/
theorem s_spec [Kraken.Labels] (n : Fin 7 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (blk e p len : BitVec 64)
    (hb : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 480) 8 = some (blk.toNat : Int))
    (he : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + 488) 8 = some (e.toNat : Int))
    (hl : Mem.loadInt s.dmem (e + 40) 8 = some (len.toNat : Int))
    (hp : Mem.loadInt s.dmem (e + 32) 8 = some (p.toNat : Int)) (hlt : blk.toNat < len.toNat)
    (hpost : ∀ (regs : Reg64s) (st : StatusFlags), regs.rax.toBitVec = blk * 3 → regs.rcx.toBitVec = p →
      (∀ r : Reg64, r ≠ .rax → r ≠ .rcx → r ≠ .rsi → regs.get64 r = s.regs.get64 r) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc) { s with regs := regs, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk sProg (List.ofFn n)) s pc ret).All post := by
  simp only [sProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  iterate 7
    field_step_e [hb, he, hl, hp, BitVec.ofInt_natCast, BitVec.ofNat_toNat, lea_triple, CondCode.interp,
      StatusFlags.from_result, cmp_carry hlt]
  rw [Directives.interp]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  exact hpost _ _ rfl rfl fun r h1 h2 h3 ↦ by cases r <;> first | exact absurd rfl ‹_› | rfl

/-- **The return.** With the return address's eight bytes `v` at RSP, `vzeroupper` and `ret` go to it, RSP 8 up. -/
theorem t_spec [Kraken.Labels] (n : Fin 2 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (v : Int)
    (hv : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some v)
    (hpost : (ret (Int64.ofBitVec (BitVec.ofInt 64 v))
      { s with regs := s.regs.set64 .rsp (s.regs.rsp.toBitVec + 8), zmms := s.zmms.zeroUpper }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk tProg (List.ofFn n)) s pc ret).All post := by
  simp only [tProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  iterate 2 field_step_e [hv]
  exact hpost

end

end ProverAsm.Bus.X64.Flush
