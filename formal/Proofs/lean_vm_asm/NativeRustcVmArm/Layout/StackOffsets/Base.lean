module

public import Bridge.NativeRustcVmArm.Code.Vm.StackOffsets.Names
public import NativeRustcVmArm.Layout.StackOffsets.Exec
public import NativeRustcVmArm.Layout.Frame
public import NativeRustcVmArm.Layout.InsertionSort
public import NativeRustcVm.Layout.StackOffsets

/-!
# `stack_offsets` on AArch64: the sizes, the frame, the registers

- The model: `NativeRustcVm.Layout.StackOffsets`' order `ord` and layouts `P`, for the `n`
  log-sizes the code reads (`sizes`).
- Memory: the order array's address (`ob`) and `offsets`' (`out`, of `cap` words), the arguments
  of the model's `Ords` and `OutAt`.
- The frame (`Fr`: `Frame` with the offsets as output, `848` bytes, all the stack): a block
  writing only into one region (`Frame.of_region`), a block of registers only (`run_regs`).
- The callee-saved registers the body reads (`Regs`).
-/

namespace NativeRustcVmArm.Layout.StackOffsets

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Layout
open NativeRustcVmArm.Arrays (calleeRegs inSlots keepsAll regs_eq_of mem_calleeRegs inSlots_false)

@[expose] public section

/-! ## The sizes -/

/-- The number of blocks. -/
abbrev n (m : MachineData) : Nat := m.regs.X1.toNat
/-- The sizes. -/
abbrev sizes (m : MachineData) : Array Nat := natsOf m m.regs.X0 m.regs.X1.toNat

theorem size_sizes (m : MachineData) : (sizes m).size = n m := by
  simp [sizes, natsOf, NativeRustcVm.wordsOf]

/-! ## Memory -/

/-- The frame's base. -/
abbrev fb (m : MachineData) : BitVec 64 := fbase m 848
/-- The order array starts at the frame's base. -/
abbrev ob (m : MachineData) : BitVec 64 := fb m
/-- `offsets`. -/
abbrev out (m : MachineData) : BitVec 64 := m.regs.X2.toBitVec
/-- `offsets`' length. -/
abbrev cap (m : MachineData) : Nat := m.regs.X3.toNat

/-! ## The frame -/

/-- **The body's frame**: `Frame` with the offsets as output, the 848 bytes of stack. -/
abbrev Fr (m0 : MachineData) : MachineData → Prop :=
  Frame m0 848 848 slots (InRange (out m0) (8 * cap m0))

/-- **A block writing only into region 0** (`b`, `len`), inside the outputs or the stack and apart
from the slots, keeps a frame. -/
theorem Frame.of_region [Labels] {m0 st st' : MachineData} {F S : Nat} {sl : List (Nat × XReg)}
    {R : BitVec 64 → Prop} {b : BitVec 64} {len : Nat} {rs : List (BitVec 64 × Nat)}
    {S₀ S₁ : SState} (hb : Frame m0 F S sl R st)
    (hm₀ : Match (Env.ofMachine st ((b, len) :: rs)) S₀ st)
    (hm : Match (Env.ofMachine st ((b, len) :: rs)) S₁ st')
    (hwf : (Env.ofMachine st ((b, len) :: rs)).WF)
    (hk : keepsAll S₀ { S₁ with mem := [] } (calleeRegs.filter fun r ↦ !inSlots sl r) = true)
    (hw : ∀ w ∈ S₁.mem, w.r = 0 ∧ w.off + w.n ≤ len)
    (hR : ∀ p, InRange b len p → R p ∨ InRange (stackBelow m0 S) S p)
    (hslot : ∀ q ∈ sl, ∀ i < 8,
      ¬InRange b len (fbase m0 F + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 i)) :
    Frame m0 F S sl R st' := by
  simp only [keepsAll, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨hr, hsp⟩, -⟩ := hk
  have hsame := same_of_region hm hwf (r := 0) rfl hw
  refine ⟨?_, fun q hq i hi ↦ ?_, fun r hr' hn ↦ ?_, fun p hp ↦ ?_,
    fun p hp ↦ hm.kept hwf _ (hb.kept p hp)⟩
  · rw [Match.sp_eq hm₀ hm hsp]; exact hb.sp
  · simp only [List.length_map, List.length_range] at hi
    rw [hsame _ (hslot q hq i (by simpa using hi))]; exact hb.frame q hq i hi
  · obtain ⟨hs, he⟩ := hr r (List.mem_filter.mpr ⟨mem_calleeRegs hr', by
      rw [inSlots_false hn]; rfl⟩)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    rw [Match.reg_eq hm₀ hm hv (he.trans hv)]
    exact hb.regs r hr' hn
  · rw [hsame p fun h ↦ hp (hR p h)]; exact hb.same p hp

theorem mem_nil_of_keepsAll {S₀ S₁ : SState} {rs : List XReg} (h : keepsAll S₀ S₁ rs = true) :
    S₁.mem = [] := by
  simp only [keepsAll, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.2

theorem with_mem_nil {S₁ : SState} (h : S₁.mem = []) : { S₁ with mem := [] } = S₁ := by
  cases S₁; cases h; rfl

theorem slots_bounds : ∀ q ∈ slots, 784 ≤ q.1 ∧ q.1 + 8 ≤ 848 := by decide

theorem fb_noWrap {m0 : MachineData} (hS : StackOk m0 848) : NativeRustcVm.NoWrap (fb m0) 848 :=
  (Arrays.frame_ok hS (Nat.le_refl _)).2.1

/-- **A block writing only into the order array** (`len` bytes from its byte `o`) keeps the
frame. -/
theorem Fr.of_ords [Labels] {m0 st st' : MachineData} (hS : StackOk m0 848) {o len : Nat}
    (hol : o + len ≤ 784) {S₀ S₁ : SState} (hb : Fr m0 st)
    (hm₀ : Match (Env.ofMachine st [(ob m0 + BitVec.ofNat 64 o, len)]) S₀ st)
    (hm : Match (Env.ofMachine st [(ob m0 + BitVec.ofNat 64 o, len)]) S₁ st')
    (hwf : (Env.ofMachine st [(ob m0 + BitVec.ofNat 64 o, len)]).WF)
    (hk : keepsAll S₀ { S₁ with mem := [] } keptRegs = true)
    (hw : ∀ w ∈ S₁.mem, w.r = 0 ∧ w.off + w.n ≤ len) : Fr m0 st' := by
  have hnw := fb_noWrap hS
  refine Frame.of_region hb hm₀ hm hwf hk hw (fun p h ↦ Or.inr (frame_in_stack hS (Nat.le_refl _)
    (NativeRustcVm.InRange.of_sub h hnw (by omega)))) fun q hq i hi ↦ ?_
  obtain ⟨h1, h2⟩ := slots_bounds q hq
  rw [NativeRustcVm.addr_add]
  exact NativeRustcVm.not_inRange_sub hnw (by omega) (by omega) (by omega)

/-- A `Nat` value of a word. -/
theorem u64_eq {v : BitVec 64} {t : Nat} (h : v.toNat = t) : UInt64.ofBitVec v = t.toUInt64 := by
  have := v.isLt
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofBitVec, InsertionSort.toNat_toUInt64 (by omega), h]

theorem add_lit {x : BitVec 64} {a c : Nat} (h : x.toNat = a) (hc : a + c < 2 ^ 64) :
    (x + BitVec.ofNat 64 c).toNat = a + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h]; omega

theorem sub_lit {x : BitVec 64} {a c : Nat} (h : x.toNat = a) (hc : c ≤ a) :
    (x - BitVec.ofNat 64 c).toNat = a - c := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, h]
  rw [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]
  omega

/-- A branch on a condition the executor evaluates to `decide P`. -/
theorem pc_of {pc a b : Int64} {c : Bool} {P : Prop} [Decidable P]
    (h : pc = if c = true then a else b) (hc : c = decide P) : (P → pc = a) ∧ (¬P → pc = b) := by
  subst hc
  exact ⟨fun hp ↦ by simpa [hp] using h, fun hp ↦ by simpa [hp] using h⟩

/-! ## The registers -/

/-- **The callee-saved registers the body reads**: `offsets`' length (X19), `offsets` (X20),
`n` (X21), `sizes` (X22), the order array (X24). -/
structure Regs (m0 st : MachineData) : Prop where
  x19 : st.regs.X19 = m0.regs.X3
  x20 : st.regs.X20 = m0.regs.X2
  x21 : st.regs.X21 = m0.regs.X1
  x22 : st.regs.X22 = m0.regs.X0
  x24 : st.regs.X24.toBitVec = ob m0

/-- The registers `Regs` reads. -/
def regsList : List XReg := [.X19, .X20, .X21, .X22, .X24]

theorem Regs.of {m0 st st' : MachineData} (h : Regs m0 st)
    (he : ∀ r ∈ regsList, st'.regs.getXReg r = st.regs.getXReg r) : Regs m0 st' where
  x19 := (he .X19 (by simp [regsList])).trans h.x19
  x20 := (he .X20 (by simp [regsList])).trans h.x20
  x21 := (he .X21 (by simp [regsList])).trans h.x21
  x22 := (he .X22 (by simp [regsList])).trans h.x22
  x24 := by rw [show st'.regs.X24 = st.regs.X24 from he .X24 (by simp [regsList])]; exact h.x24

theorem Regs.call {m0 st st' : MachineData} (h : Regs m0 st) (hs : Saved st st') : Regs m0 st' :=
  h.of fun r hr ↦ hs.1 r (by
    simp [regsList] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)

theorem fb_toNat {m0 : MachineData} (hS : StackOk m0 848) :
    (fb m0).toNat + 848 ≤ 2 ^ 64 := fb_noWrap hS

theorem fb_add {m0 : MachineData} (hS : StackOk m0 848) {c : Nat} (hc : c < 848) :
    (fb m0 + BitVec.ofNat 64 c).toNat = (fb m0).toNat + c := by
  have := fb_toNat hS
  exact Arrays.toNat_add_ofNat' (by omega)

theorem ob_noWrap {m0 : MachineData} (hS : StackOk m0 848) : NativeRustcVm.NoWrap (ob m0) 784 :=
  (fb_noWrap hS).mono (by decide)

theorem ob_add {m0 : MachineData} (hS : StackOk m0 848) {c : Nat} (hc : c ≤ 784) :
    (ob m0 + BitVec.ofNat 64 c).toNat = (ob m0).toNat + c := by
  exact fb_add hS (by omega)

theorem ord_readable {m0 st : MachineData} (hS : StackOk m0 848) (hfr : Fr m0 st)
    {o k : Nat} (h : o + k ≤ 784) : Readable st (ob m0 + BitVec.ofNat 64 o) k := by
  exact frame_readable hS (Nat.le_refl _) hfr (o := o) (k := k) (by omega)

theorem lit_toNat {c : Nat} (h : c < 2 ^ 64) : (BitVec.ofNat 64 c).toNat = c :=
  NativeRustcVm.toNat_ofNat_of_lt h

theorem beq_dec {x y : BitVec 64} {a b : Nat} (hx : x.toNat = a) (hy : y.toNat = b) :
    (x == y) = decide (a = b) := by
  rw [← hx, ← hy]
  by_cases h : x = y
  · subst h; simp
  · simp only [beq_eq_false_iff_ne.mpr h]
    exact (decide_eq_false fun h' ↦ h (BitVec.eq_of_toNat_eq h')).symm

theorem ult_dec {x y : BitVec 64} {a b : Nat} (hx : x.toNat = a) (hy : y.toNat = b) :
    x.ult y = decide (a < b) := by
  rw [← hx, ← hy]; rfl

theorem nbeq_dec {x y : BitVec 64} {a b : Nat} (hx : x.toNat = a) (hy : y.toNat = b) :
    (!(x == y)) = decide (a ≠ b) := by
  rw [beq_dec hx hy]
  by_cases h : a = b <;> simp [h]

/-- `lsl #3` of a shifted register operand. -/
theorem shl3 (x : BitVec 64) : x <<< 3 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

variable [Host]

variable {k : Nat}

open NativeRustcVmArm.Vm.StackOffsets (code)

theorem lbl_entry (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b0Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.entryOffset) NativeRustcVmArm.Vm.StackOffsets.entry_at
theorem lbl_2 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.label_2 = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b2Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.b2Offset) NativeRustcVmArm.Vm.StackOffsets.label_2_at
theorem lbl_5 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.label_5 = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b6Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.b6Offset) NativeRustcVmArm.Vm.StackOffsets.label_5_at
theorem lbl_6 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.label_6 = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b7Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.b7Offset) NativeRustcVmArm.Vm.StackOffsets.label_6_at
theorem lbl_7 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.label_7 = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b8Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.b8Offset) NativeRustcVmArm.Vm.StackOffsets.label_7_at
theorem lbl_9 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.label_9 = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b10Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.b10Offset) NativeRustcVmArm.Vm.StackOffsets.label_9_at
theorem lbl_10 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.label_10 = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b11Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.b11Offset) NativeRustcVmArm.Vm.StackOffsets.label_10_at
theorem lbl_11 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.label_11 = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b12Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.b12Offset) NativeRustcVmArm.Vm.StackOffsets.label_11_at
theorem lbl_12 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.label_12 = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b13Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.b13Offset) NativeRustcVmArm.Vm.StackOffsets.label_12_at
theorem lbl_14 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.label_14 = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b16Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.b16Offset) NativeRustcVmArm.Vm.StackOffsets.label_14_at
theorem lbl_15 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.label_15 = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b17Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.b17Offset) NativeRustcVmArm.Vm.StackOffsets.label_15_at
theorem lbl_19 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.label_19 = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b21Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.b21Offset) NativeRustcVmArm.Vm.StackOffsets.label_19_at
theorem lbl_20 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.StackOffsets.label_20 = Host.addrOf (k + NativeRustcVmArm.Vm.StackOffsets.b22Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.StackOffsets.b22Offset) NativeRustcVmArm.Vm.StackOffsets.label_20_at

/-- **A block of registers only** from a fresh state keeps the frame and memory. -/
theorem run_regs {m0 : MachineData} (hS : StackOk m0 848) {ds : List Directive} {kk : Nat}
    {S1 : SState} {x : Exit} (hk : ds.IsInfixAt Host.prog kk) (hx : exec ds regsS = some (S1, x))
    (hkeep : keepsAll regsS S1 keptRegs = true) {st : MachineState} (hpc : st.pc = Host.addrOf kk)
    (hb : Fr m0 st.data) {R : MachineState → Prop}
    (cont : ∀ st', Match (Env.ofMachine st.data []) S1 st'.data →
      PcOk (Env.ofMachine st.data []) x (Host.addrOf (kk + ds.length)) st' →
      Fr m0 st'.data → st'.data.dmem = st.data.dmem → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  exec_at hk hx (Env.wf_nil _) hpc (match_nil _) fun st' hm hpc' ↦ by
    have hmem := mem_nil_of_keepsAll hkeep
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq (Env.wf_nil _) hmem
    refine cont st' hm hpc' (Frame.of_block hb hS (by decide) (match_nil _) hm (Env.wf_nil _)
      (by rw [with_mem_nil hmem]; exact hkeep) (fun p _ ↦ by rw [hd])
      (fun q _ i _ ↦ by rw [hd])) hd

end

end NativeRustcVmArm.Layout.StackOffsets
