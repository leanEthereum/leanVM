module

public import X86.Pilot.TfBDefs

/-!
# `transform_block`: the cuts

Region 0 of the walks is the stack from `Bm m`, 176 below the entry's RSP (`TfBWalks`). The function's frame words
are at 48..128 of it, the caller's (`ws`: the pushes, the return address, the four stack arguments) at 128..216.
Every point keeps `MemT`: the caller's words, every byte outside `Fr` as at the entry, the registry's entries at
data memory.

Path B's numbers: `g = min(r, 3)`, `2^g` chunks of `sub = num_ntts 2^(r - g)` words, `rows >> g = 2^(r - g)`
digests each.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TransformCache X86.Pilot.LeafHash

@[expose] public section

/-- Region 0's base. -/
def Bm (m : MachineData) : BitVec 64 := rspOf m - 176#64

/-- The caller's words: the pushes, the return address, the stack arguments. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(128, reg m .rbx), (136, reg m .r12), (144, reg m .r13), (152, reg m .r14), (160, reg m .r15), (168, reg m .rbp),
    (176, word m.dmem (rspOf m)), (184, word m.dmem (rspOf m + 8#64)), (192, idxOf m), (200, cloOf m),
    (208, vtOf m)]

def gOf (m : MachineData) : Nat := min (rOf m) 3
def cnt (m : MachineData) : Nat := 2 ^ gOf m
def subOf (m : MachineData) : Nat := nnOf m * 2 ^ (rOf m - gOf m)
def rowsC (m : MachineData) : Nat := 2 ^ (rOf m - gOf m)

/-- The top `g` layers' output, `layers`' result. -/
def F1 (m : MachineData) : Nat → BitVec 64 :=
  tic (tw m) (subOf m) (gOf m) (layOf m) (idxOf m) (fun i => word m.dmem (blkAt m i))

/-- The frame words written before 65. -/
def fwA (m : MachineData) : List (Nat × BitVec 64) :=
  [(48, BitVec.ofNat 64 (2 ^ rOf m)), (56, idxOf m), (64, BitVec.ofNat 64 (layOf m)),
    (72, BitVec.ofNat 64 (2 ^ rOf m)), (80, selfOf m), (88, BitVec.ofNat 64 (gOf m)), (104, vtOf m), (120, cloOf m)]

/-- The frame words of the recursive calls' loop. -/
def fw135 (m : MachineData) : List (Nat × BitVec 64) :=
  [(48, BitVec.ofNat 64 (rowsC m)), (56, BitVec.ofNat 64 (32 * rowsC m)), (64, idxOf m <<< gOf m),
    (72, BitVec.ofNat 64 (subOf m)), (88, BitVec.ofNat 64 (8 * subOf m)), (96, BitVec.ofNat 64 (cnt m)),
    (104, vtOf m), (120, cloOf m)]

/-- The frame words of the slices' loop and `layers`' call: the count and the block too. -/
def fwB (m : MachineData) : List (Nat × BitVec 64) := fwA m ++ [(96, BitVec.ofNat 64 (cnt m)), (112, blkOf m)]

variable [AllocModel] [XHostV]

/-- What every point keeps. -/
structure MemT (m : MachineData) (d : MachineData) : Prop where
  cf : CallFrame m (Bm m) (ws m) d
  f : SameOutside m.dmem d.dmem (Fr m)
  lv : ∀ q, (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q ∨ live d.dmem q = none

/-- The entry's environment: region 0 the stack, the return address after the call to `transform_in_cache`. -/
def E0 (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(Bm m, 216)] (fun _ => 0) (Host.addrOf (k + 33)).toBitVec

/-- At 65, the division `len / sub`, in the entry's environment (walk `w22`'s leaf 1): a block larger than `CHUNK`
words with more than one row. The allocation step reads the registers and frame words off `w22.S1`. -/
structure At65 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 65)
  big : 16384 < lenOf m
  r1 : 1 ≤ rOf m
  hm : Match (E0 k m) w22.S1 st.data

/-- The slices' `Vec` at `v`: a fresh live block of `16 cnt` bytes, its first `j` slices the chunks. -/
structure VecAt (m : MachineData) (v : BitVec 64) (j : Nat) (d : MachineData) : Prop where
  nz : v ≠ 0
  fresh : Fresh m.dmem d.dmem v (16 * cnt m)
  lvv : live d.dmem v = some (16 * cnt m)
  lv : ∀ q, (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q ∨ live d.dmem q = none
  sl : ∀ c < j, word d.dmem (v + BitVec.ofNat 64 (16 * c)) = blkAt m (subOf m * c) ∧
    word d.dmem (v + BitVec.ofNat 64 (16 * c + 8)) = BitVec.ofNat 64 (subOf m)

/-- The stack below the return address, the registry, bytes not data memory at the entry: what the function changes
before `layers`. -/
def FrS (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (W m) (wsz m) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- What every point with the `Vec` live keeps. -/
structure MemV (m : MachineData) (v : BitVec 64) (j : Nat) (d : MachineData) : Prop where
  cf : CallFrame m (Bm m) (ws m) d
  f : SameOutside m.dmem d.dmem (fun q => Fr m q ∨ InRange v (16 * cnt m) q)
  vec : VecAt m v j d

/-- At 89, the slices' loop head: slices `0..j` written, `j < cnt`. -/
structure At89 (k : Nat) (m : MachineData) (v : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 89)
  big : 16384 < lenOf m
  r1 : 1 ≤ rOf m
  lt : j < cnt m
  rsp : rspOf st.data = Bm m + 40#64
  rax : reg st.data .rax = v
  rbx : reg st.data .rbx = outOf m
  rcx : reg st.data .rcx = BitVec.ofNat 64 (layOf m)
  rdx : reg st.data .rdx = BitVec.ofNat 64 j
  rdi : reg st.data .rdi = selfOf m
  r8 : reg st.data .r8 = idxOf m
  r9 : reg st.data .r9 = BitVec.ofNat 64 (8 * subOf m)
  r10 : reg st.data .r10 = v + BitVec.ofNat 64 (16 * j + 8)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (subOf m)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (lenOf m - subOf m * j)
  r14 : reg st.data .r14 = blkAt m (subOf m * j)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nnOf m)
  fw : WordsAt st.data.dmem (Bm m) (fwB m)
  mem : MemV m v j st.data
  fs : SameOutside m.dmem st.data.dmem (fun q => FrS m q ∨ InRange v (16 * cnt m) q)

/-- After `layers`: the block the top layers' output. -/
structure At104 (k : Nat) (m : MachineData) (v : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 104)
  big : 16384 < lenOf m
  r1 : 1 ≤ rOf m
  rsp : rspOf st.data = Bm m + 40#64
  rbp : reg st.data .rbp = BitVec.ofNat 64 (subOf m)
  r13 : reg st.data .r13 = v
  r14 : reg st.data .r14 = outOf m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nnOf m)
  fw : WordsAt st.data.dmem (Bm m) (fwB m)
  mem : MemV m v (cnt m) st.data
  blk : ∀ i < lenOf m, word st.data.dmem (blkAt m i) = F1 m i

/-- The final words of chunk `c`'s word `t`: `tic` of the chunk at layer `layer + g`, index `index 2^g + c`. -/
def TC (m : MachineData) (c : Nat) : Nat → BitVec 64 :=
  tic (tw m) (nnOf m) (rOf m - gOf m) (layOf m + gOf m)
    (idxOf m * BitVec.ofNat 64 (2 ^ gOf m) + BitVec.ofNat 64 c) (fun t => F1 m (c * subOf m + t))

/-- What the recursive calls' loop has done by turn `j`: chunks `0..j` final with their digests, the others the top
layers' output. -/
structure Done (m : MachineData) (j : Nat) (d : DataMem) : Prop where
  fin : ∀ c < j, ∀ t < subOf m, word d (blkAt m (c * subOf m + t)) = TC m c t
  rest : ∀ i < lenOf m, j * subOf m ≤ i → word d (blkAt m i) = F1 m i
  dig : ∀ i < j * rowsC m, ∀ q < 4, word d (outOf m + BitVec.ofNat 64 (32 * i + 8 * q)) =
    (X86.Model.Keccak.lane (leafH d (hsOf m) (blkOf m) i) q).toBitVec

/-- At 135, the recursive calls' loop head, turn `j < cnt`. -/
structure At135 (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 135)
  big : 16384 < lenOf m
  r1 : 1 ≤ rOf m
  lt : j < cnt m
  rsp : rspOf st.data = Bm m + 40#64
  rbx : reg st.data .rbx = selfOf m
  r10 : reg st.data .r10 = BitVec.ofNat 64 (layOf m + gOf m)
  r11 : reg st.data .r11 = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = BitVec.ofNat 64 (nnOf m)
  r13 : reg st.data .r13 = blkAt m (j * subOf m)
  r14 : reg st.data .r14 = outOf m + BitVec.ofNat 64 (32 * (j * rowsC m))
  fw : WordsAt st.data.dmem (Bm m) (fw135 m)
  mem : MemT m st.data
  done : Done m j st.data.dmem

end

end X86.Pilot.TfB
