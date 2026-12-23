module

public import NativeRustcVmX64.Sumcheck.RowsLeaf.Exec
public import NativeRustcVmX64.Sumcheck.InsD
public import NativeRustcVmX64.Spec.Sumcheck
public import NativeRustcVm.Transcript.Bytes
public meta import NativeRustcVmX64.Sumcheck.RowsLeaf.Exec

/-!
# `Rows::leaf` on x86-64: the state its blocks keep

The model's leaf words (`leafWord_zero`, `leafWord_row`: a word of the row is the proof's bytes'
word at `start + 8 j`, `start` the row's first byte) and the search (`findIdx_some`,
`findIdx_none`). What every state keeps (`Cm`): the frame and no byte changed outside the output
and the frame (`Foot`). The bytes the blocks read, kept from the entry (`keepB`), and the
environments' regions (`wfR`, `wfW`, `wfWR`). A block of registers only or with reads only keeps
`Cm` (`blk`); one writing the output keeps it too (`blkW`).
-/

namespace NativeRustcVmX64.Sumcheck.RowsLeaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.RowsLeaf
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVmX64.Sumcheck.InsD (add64 mul64 add_mul8 ofNat_neg lt_ofNat eq_ofNat keep_reg)

public section

/-! ## The model -/

theorem leafWord_zero {r : RowsW} {k i : Nat} (h : i < r.zeros) : r.leafWord k i = 0 := by
  simp [RowsW.leafWord, h]

/-- The `k`-th row ends `k` rows before the bytes' end. -/
theorem rowEnd_le {r : RowsW} {k : Nat} (hk : k < r.positions.size)
    (hlen : r.bytes.length = 8 * r.row * r.positions.size) :
    (k + 1) * (8 * r.row) ≤ r.bytes.length := by
  rw [hlen, Nat.mul_comm (8 * r.row)]
  exact Nat.mul_le_mul_right _ hk

/-- **A word of the row**: the proof's bytes' word at the row's start plus `8 (i - zeros)`. -/
theorem leafWord_row {r : RowsW} {k i : Nat} (hk : k < r.positions.size)
    (hlen : r.bytes.length = 8 * r.row * r.positions.size) (h1 : r.zeros ≤ i)
    (h2 : i < r.zeros + r.row) :
    r.leafWord k i = wordAt r.bytes (r.bytes.length - (k + 1) * (8 * r.row) + 8 * (i - r.zeros)) := by
  have hkk := rowEnd_le hk hlen
  rw [Nat.add_mul] at hkk
  simp only [RowsW.leafWord, show ¬ i < r.zeros by omega, ↓reduceIte, RowsW.rowBytes, wordAt]
  apply NativeVm.Equiv.littleEndianLane_congr
  intro t ht
  simp only [Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_take]
  have hlt : r.bytes.length - k * (8 * r.row) - 8 * r.row + (8 * (i - r.zeros) + t) <
      r.bytes.length - k * (8 * r.row) := by omega
  simp only [hlt, ↓reduceIte]
  congr 2
  rw [Nat.add_mul]
  omega

theorem findIdx_some {ps : Array UInt64} {x : UInt64} {j : Nat} (hj : j < ps.size)
    (hne : ∀ i (h : i < j), ps[i] ≠ x) (heq : ps[j] = x) : ps.findIdx? (· == x) = some j := by
  rw [Array.findIdx?_eq_some_iff_getElem]
  exact ⟨hj, by simp [heq], fun i hi ↦ by simp [hne i hi]⟩

theorem findIdx_none {ps : Array UInt64} {x : UInt64} (hne : ∀ i (h : i < ps.size), ps[i] ≠ x) :
    ps.findIdx? (· == x) = none := by
  rw [Array.findIdx?_eq_none_iff]
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hy
  simp [hne i hi]

theorem leafAt_getElem {r : RowsW} {k j : Nat} (h : j < (r.leafAt k).size) :
    (r.leafAt k)[j] = r.leafWord k j := by
  simp [RowsW.leafAt]

theorem leafAt_size (r : RowsW) (k : Nat) : (r.leafAt k).size = r.zeros + r.row := by
  simp [RowsW.leafAt]

/-! ## Arithmetic -/

theorem toBitVec_toUInt64 (n : Nat) : n.toUInt64.toBitVec = BitVec.ofNat 64 n := rfl

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; omega

theorem shl3 {x : Nat} (hx : 8 * x < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  have hc : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by native_decide
  simp only [BinOp.apply, low_W64, ext_W64, hc, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]
  omega

theorem shr3 {x : Nat} (hx : 8 * x < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 (8 * x)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [InsD.shr_eval _ _ (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]
  omega

theorem sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem add_ofNat (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod]

theorem mul_ofNat (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [← Nat.mul_mod]

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) :=
  lt_ofNat ha hb

theorem beq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) :=
  eq_ofNat ha hb

theorem and_self_ofNat (a : Nat) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  simp [BinOp.apply]

end

/-! ## The state -/

public section
variable (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData)

@[expose] public section

/-- The bytes a run may change: the output's and the frame's. -/
def Foot (p : BitVec 64) : Prop :=
  NativeRustcVm.InRange (reg m0 .rdx) 512 p ∨ NativeRustcVm.InRange (stackBelow m0 40) 40 p

/-- What every state from the prologue on keeps: the frame, and the bytes outside `Foot`. -/
structure Cm (d : MachineData) : Prop where
  frame : Frame m0 40 slots 0 d
  so : NativeRustcVm.SameOutside m0.dmem d.dmem (Foot m0)

/-- The postcondition, reached. -/
abbrev Goal (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ RowsLeafPost rows m0 st.data

/-- The precondition, its parts named. -/
structure Geo : Prop where
  stk : StackOk m0 40
  rows : RowsAt m0.dmem (reg m0 .rdi) a q rows
  nwR : NativeRustcVm.NoWrap (reg m0 .rdi) 48
  nwQ : NativeRustcVm.NoWrap q 1808
  apR : NativeRustcVm.Apart (reg m0 .rdi) 48 (stackBelow m0 40) 48
  apA : NativeRustcVm.Apart a.addr a.size (stackBelow m0 40) 48
  nwA : NativeRustcVm.NoWrap a.addr a.size
  apQ : NativeRustcVm.Apart q 1808 (stackBelow m0 40) 48
  mO : NativeRustcVm.Mapped m0.dmem (reg m0 .rdx) 512
  nwO : NativeRustcVm.NoWrap (reg m0 .rdx) 512
  apO : NativeRustcVm.Apart (reg m0 .rdx) 512 (stackBelow m0 40) 48
  apOR : NativeRustcVm.Apart (reg m0 .rdx) 512 (reg m0 .rdi) 48
  apOA : NativeRustcVm.Apart (reg m0 .rdx) 512 a.addr a.size
  apOQ : NativeRustcVm.Apart (reg m0 .rdx) 512 q 1808

end

variable {a q rows m0}

theorem geo (h : RowsLeafPre a q rows m0) : Geo a q rows m0 :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 40 := by native_decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide

theorem frame_nw (g : Geo a q rows m0) : NativeRustcVm.NoWrap (stackBelow m0 40) 48 :=
  frame_noWrap g.stk le_rfl

/-- The bytes of a range apart from the output and the frame are outside `Foot`. -/
theorem notFoot (g : Geo a q rows m0) {x : BitVec 64} {n : Nat} (hnw : NativeRustcVm.NoWrap x n)
    (h1 : NativeRustcVm.Apart x n (reg m0 .rdx) 512)
    (h2 : NativeRustcVm.Apart x n (stackBelow m0 40) 48) {i : Nat} (hi : i < n) :
    ¬ Foot m0 (x + BitVec.ofNat 64 i) := by
  have hin : NativeRustcVm.InRange x n (off x i) :=
    inRange_off_self hi (by unfold NativeRustcVm.NoWrap at hnw; omega)
  rintro (h | h)
  · exact not_inRange_of_apart h1 hnw g.nwO hin h
  · exact not_inRange_of_apart h2 hnw (frame_nw g) hin (inRange_mono h (by omega))

/-- **Bytes read** from a range apart from the output and the frame: the entry's. -/
theorem keepB (g : Geo a q rows m0) {d : MachineData} (hc : Cm m0 d) {x : BitVec 64} {n : Nat}
    (hnw : NativeRustcVm.NoWrap x n) (h1 : NativeRustcVm.Apart x n (reg m0 .rdx) 512)
    (h2 : NativeRustcVm.Apart x n (stackBelow m0 40) 48) {o : Nat} {bs : List UInt8}
    (hle : o + bs.length ≤ n) (h : NativeRustcVm.BytesAt m0.dmem (off x o) bs) :
    NativeRustcVm.BytesAt d.dmem (off x o) bs :=
  bytesAt_congr h fun i hi ↦ hc.so _ (by
    rw [off_add]
    exact notFoot g hnw h1 h2 (by omega))

theorem mapped_of_word {d : Mem 64} {x : BitVec 64} {w : UInt64}
    (h : NativeRustcVm.WordAt d x w) : NativeRustcVm.Mapped d x 8 := fun i hi ↦ by
  rw [h i (by rw [length_wordBytes]; exact hi)]
  rfl

theorem mapped_of_bytes {d : Mem 64} {x : BitVec 64} {bs : List UInt8}
    (h : NativeRustcVm.BytesAt d x bs) : NativeRustcVm.Mapped d x bs.length := fun i hi ↦ by
  rw [h i hi]
  rfl

/-- Six words mapped: 48 bytes. -/
theorem mapped48 {d : Mem 64} {x : BitVec 64}
    (h : ∀ j < 6, ∃ w, NativeRustcVm.WordAt d (off x (8 * j)) w) : NativeRustcVm.Mapped d x 48 :=
  fun i hi ↦ by
    obtain ⟨w, hw⟩ := h (i / 8) (by omega)
    have := mapped_of_word hw (i % 8) (by omega)
    rwa [off_add, show 8 * (i / 8) + i % 8 = i by omega] at this

/-! ## Environments -/

theorem frame_ok (g : Geo a q rows m0) {d : MachineData} (hf : Frame m0 40 slots 0 d) :
    NativeRustcVm.Mapped d.dmem (stackBelow m0 40) 48 ∧ NativeRustcVm.NoWrap (stackBelow m0 40) 48 :=
  ⟨Mapped.keeps (frame_mapped g.stk le_rfl) hf.kept, frame_nw g⟩

theorem wf0 (g : Geo a q rows m0) {d : MachineData} (hf : Frame m0 40 slots 0 d) :
    (frameEnv m0 d 40 []).WF :=
  frame_wf (frame_ok g hf) (by simp) (List.pairwise_singleton _ _)

theorem wf1 (g : Geo a q rows m0) {d : MachineData} (hf : Frame m0 40 slots 0 d) {x : BitVec 64}
    {n : Nat} (hm : NativeRustcVm.Mapped d.dmem x n) (hnw : NativeRustcVm.NoWrap x n)
    (hap : NativeRustcVm.Apart x n (stackBelow m0 40) 48) : (frameEnv m0 d 40 [(x, n)]).WF :=
  frame_wf (frame_ok g hf) (fun y hy ↦ by rw [List.mem_singleton] at hy; subst hy; exact ⟨hm, hnw⟩)
    (List.pairwise_pair.mpr (Apart.symm' hap))

theorem wf2 (g : Geo a q rows m0) {d : MachineData} (hf : Frame m0 40 slots 0 d) {x y : BitVec 64}
    {n n' : Nat} (hm : NativeRustcVm.Mapped d.dmem x n) (hnw : NativeRustcVm.NoWrap x n)
    (hap : NativeRustcVm.Apart x n (stackBelow m0 40) 48) (hm' : NativeRustcVm.Mapped d.dmem y n')
    (hnw' : NativeRustcVm.NoWrap y n') (hap' : NativeRustcVm.Apart y n' (stackBelow m0 40) 48)
    (hxy : NativeRustcVm.Apart x n y n') : (frameEnv m0 d 40 [(x, n), (y, n')]).WF :=
  frame_wf (frame_ok g hf) (fun z hz ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨hm, hnw⟩
      · exact ⟨hm', hnw'⟩)
    (pairwise3 (Apart.symm' hap) (Apart.symm' hap') hxy)

/-! ## Blocks -/

theorem regS_some : ∀ r ∈ allRegs, (regS.reg r).isSome := by native_decide

/-- Bytes the output's chunk at `o` covers, at offsets `[lo, hi)` of it, are the output's. -/
theorem touch_out {o sz lo hi : Nat} {p : BitVec 64} (hle : o + sz ≤ 512)
    (h : Touch (off (reg m0 .rdx) o) sz (fun j ↦ lo ≤ j ∧ j < hi) p) :
    NativeRustcVm.InRange (reg m0 .rdx) 512 p := by
  obtain ⟨j, hj, -, rfl⟩ := h
  rw [off_off]
  exact inRange_off_self (by omega) (by omega)

/-- A word of the output kept by a block writing other bytes of it. -/
theorem wordKeep (g : Geo a q rows m0) {d d' : Mem 64} {o sz lo hi j : Nat} {w : UInt64}
    (hle : o + sz ≤ 512) (hj : 8 * j + 8 ≤ 512) (hout : 8 * j + 8 ≤ o + lo ∨ o + hi ≤ 8 * j)
    (hs : NativeRustcVm.SameOutside d d' (Touch (off (reg m0 .rdx) o) sz (fun j ↦ lo ≤ j ∧ j < hi)))
    (h : NativeRustcVm.WordAt d (off (reg m0 .rdx) (8 * j)) w) :
    NativeRustcVm.WordAt d' (off (reg m0 .rdx) (8 * j)) w :=
  bytesAt_congr h fun i hi' ↦ hs _ (by
    rintro ⟨j', hj', hW, he⟩
    rw [length_wordBytes] at hi'
    rw [off_add, off_off] at he
    have := off_inj g.nwO (by omega) (by omega) he
    omega)

variable [Labels]

/-- **A block without writes** keeps `Cm`, the memory and the registers outside `rs`. -/
theorem blk {d d' : MachineData} {rest : List (BitVec 64 × Nat)}
    {S0 S : SState} {rs : List Reg64} (hc : Cm m0 d) (hwf : (frameEnv m0 d 40 rest).WF)
    (hm0 : Match (frameEnv m0 d 40 rest) S0 d) (hm : Match (frameEnv m0 d 40 rest) S d')
    (hmid : MidOk 40 0 slots S = true) (hmem : S.mem = [])
    (hsome : ∀ r ∈ allRegs, (S0.reg r).isSome)
    (hr : ∀ r ∈ allRegs, rs.contains r = false → S.reg r = S0.reg r) :
    Cm m0 d' ∧ d'.dmem = d.dmem ∧ ∀ r, rs.contains r = false → reg d' r = reg d r := by
  have hd : d'.dmem = d.dmem := hm.dmem_eq hwf hmem
  refine ⟨⟨Frame.of_block hc.frame hwf hm hmid slots_le, ?_⟩, hd, fun r hr' ↦
    keep_reg hm0 hm (hr r (mem_allRegs r) hr') (hsome r (mem_allRegs r))⟩
  rw [show d'.dmem = d.dmem from hd]
  exact hc.so

theorem match_reg {d : MachineData} (hf : Frame m0 40 slots 0 d) :
    Match (frameEnv m0 d 40 []) regS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial

/-- **A block of registers only.** -/
theorem blkR (g : Geo a q rows m0) {d d' : MachineData} {S : SState} {rs : List Reg64}
    (hc : Cm m0 d) (hm : Match (frameEnv m0 d 40 []) S d') (hok : RegsOk regS S rs) :
    Cm m0 d' ∧ d'.dmem = d.dmem ∧ ∀ r, rs.contains r = false → reg d' r = reg d r :=
  blk hc (wf0 g hc.frame) (match_reg hc.frame) hm hok.1 hok.2.1 regS_some hok.2.2

/-- **A block writing the output's chunk at `o`**, at offsets `[lo, hi)` of it: `Cm` kept, the
bytes outside those offsets kept. -/
theorem blkW {d d' : MachineData} {rest : List (BitVec 64 × Nat)}
    {S : SState} {o sz lo hi : Nat} (hc : Cm m0 d)
    (hwf : (frameEnv m0 d 40 ((off (reg m0 .rdx) o, sz) :: rest)).WF)
    (hm : Match (frameEnv m0 d 40 ((off (reg m0 .rdx) o, sz) :: rest)) S d')
    (hmid : MidOk 40 0 slots S = true) (hle : o + sz ≤ 512) (hhi : hi ≤ sz)
    (hS : ∀ w ∈ S.mem, w.r = 1 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) :
    Cm m0 d' ∧ NativeRustcVm.SameOutside d.dmem d'.dmem
      (Touch (off (reg m0 .rdx) o) sz (fun j ↦ lo ≤ j ∧ j < hi)) := by
  have hs := sameOutside_touch hwf hm (r := 1) rfl hhi hS
  refine ⟨⟨Frame.of_block hc.frame hwf hm hmid slots_le, fun p hp ↦ ?_⟩, hs⟩
  rw [hs p fun ht ↦ hp (Or.inl (touch_out hle ht))]
  exact hc.so p hp

end

end NativeRustcVmX64.Sumcheck.RowsLeaf
