module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head64Exec
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadLoop

/-!
# `fold_group::<64>`'s head: the slot loop (x86-64)

From the entry to the slot loop's end:

- `stepA64`: the prologue, the columns zeroed, to the slot loop's head with no slot done (`wA64`).
- `Inv64 i`: the loop's invariant at slot `i`: the columns of the slots below `i` stored.
- `stepL1`: slot `i`'s bounds checks (`wL1`): a stop, or the first load with its 64 words inside
  `committed`.
- `stepL2`: slot `i`'s 8 columns (`wL2`), to the loop's head with slot `i + 1`, or past the loop
  after the last.
- `loop64`: from the loop's head with slot `i`, a stop or past the loop with the 8 slots' columns.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit (KsAt UsizeAt off)

@[expose] public section

/-- The frame's base: `5824` below the entry's RSP. -/
def base64 (m0 : MachineData) : BitVec 64 := rspOf m0 - 5824#64

/-- Slot `i`'s word index. -/
def idx64 (slots : List Nat) (n start i : Nat) : Nat := slots.getD i 0 * n + start

/-- **The slot loop's invariant** at its head with slot `i` next, from the entry `m0`: RSP the
frame's offset `8`, R14 `i`, RBX the frame's offset `632 + 512 i` (slot `i`'s columns' end less
`32`), R10 the loop's bound `8`, R11 `start`, the other registers the entry's; the pushes stored;
the columns of the slots below `i` stored at frame offset `152`; memory the entry's outside the
frame. -/
structure Inv64 [Host] (S : Nat) (ws : List E) (cs : List K) (n : Nat) (slots : List Nat)
    (start : Nat) (out : BitVec 64) (m0 : MachineData) (i : Nat) (st : MachineState) : Prop where
  pre : FoldGroupPre 64 S ws cs n slots start out m0
  frameLe : 5824 ≤ S
  rsp : rspOf st.data = base64 m0 + 8#64
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  rbx : reg st.data .rbx = base64 m0 + BitVec.ofNat 64 (632 + 512 * i)
  r10 : reg st.data .r10 = 8#64
  r11 : reg st.data .r11 = BitVec.ofNat 64 start
  regs : ∀ r ∈ loopRegs, reg st.data r = reg m0 r
  pushes : ∀ q ∈ pushWrites64,
    WordAt st.data.dmem (base64 m0 + BitVec.ofNat 64 q.2) 8 (reg m0 q.1).toNat
  cols : ∀ j < 8 * i, ∀ q < 64,
    st.data.dmem.get? (base64 m0 + BitVec.ofNat 64 (152 + 64 * j + q)) =
      some (colsOf 64 cs.toArray n slots start j q)
  same : SameOutside m0.dmem st.data.dmem (InRange (base64 m0) 5824)
  mapped : Kept m0.dmem st.data.dmem
  df : st.data.df = false

end

public section

theorem frame64_le {S S' : Nat} (hS : frame 64 + S' ≤ S) : 5824 + S' ≤ S := by
  simp only [frame] at hS
  omega

theorem base64_toNat {m0 : MachineData} {S : Nat} (hst : StackOk m0 S) (hS : 5824 ≤ S) :
    (base64 m0).toNat = (rspOf m0).toNat - 5824 :=
  KeccakGkr.toNat_sub_of_le (by have := hst.1; omega)

/-- An offset from the frame's base past `5824`, from the entry's RSP. -/
theorem base64_add_rsp (m0 : MachineData) (x : Nat) :
    base64 m0 + BitVec.ofNat 64 (5824 + x) = rspOf m0 + BitVec.ofNat 64 x := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, base64, BitVec.sub_add_cancel]

/-- An offset from the frame's offset `8`. -/
theorem base64_add8 (m0 : MachineData) (x : Nat) :
    base64 m0 + 8#64 + BitVec.ofNat 64 x = base64 m0 + BitVec.ofNat 64 (8 + x) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The frame's bytes are the call's. -/
theorem frame64_scratchRet {m0 : MachineData} {S : Nat} (hst : StackOk m0 S) (hS : 5824 ≤ S)
    {n : Nat} (hn : n ≤ 5832) {p : BitVec 64} (hp : InRange (base64 m0) n p) : scratchRet m0 S p :=
  scratchRet_of_below hst hS (by
    unfold InRange at hp ⊢
    show (p - base64 m0).toNat < 5824 + 8
    omega)

/-- **The frame is mapped**: its `5832` bytes on the stack and the two stack arguments. -/
theorem frame64_mapped {m0 : MachineData} {S : Nat} (hst : StackOk m0 S) (hS : 5824 ≤ S)
    {a b : Nat} (ha : WordAt m0.dmem (rspOf m0 + 8#64) 8 a)
    (hb : WordAt m0.dmem (rspOf m0 + 16#64) 8 b) : Mapped m0.dmem (base64 m0) 5848 := fun i hi ↦ by
  by_cases h1 : i < 5832
  · exact stack_mapped hst (a := 5824) (n := 5832) hS (by omega) i h1
  have e : base64 m0 + BitVec.ofNat 64 i = rspOf m0 + BitVec.ofNat 64 (i - 5824) := by
    rw [← base64_add_rsp, Nat.add_sub_cancel' (by omega)]
  rw [e]
  by_cases h2 : i < 5840
  · have := ha.1 (i - 5832) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 5832) = i - 5824 by omega] at this
  · have := hb.1 (i - 5840) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 5840) = i - 5824 by omega] at this

/-- The pushes are the frame's top 32 bytes. -/
theorem pushWrites64_range : ∀ q ∈ pushWrites64, 5792 ≤ q.2 ∧ q.2 + 8 ≤ 5824 := by decide

/-- A `usize` at a region's base is its 8-byte load. -/
theorem load_of_usizeAt [Kraken.Labels] {env : Env} {r v : Nat}
    (h : UsizeAt env.mem0 (env.base r) v) : env.load r 0 8 = BitVec.ofNat 64 v := by
  apply load_of_wordAt
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h.1]
  exact UsizeAt.wordAt h

/-- A register as the number it holds. -/
theorem bv_of_toNat {x : BitVec 64} {v : Nat} (h : x.toNat = v) : x = BitVec.ofNat 64 v := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable [Host] {k S S' : Nat} {ws : List E} {cs : List K} {n : Nat} {slots : List Nat}
  {start : Nat} {out : BitVec 64} {m0 : MachineData}

/-- Outside the call's stack, memory in the loop is the entry's. -/
theorem Inv64.get?_of_not {i : Nat} {st : MachineState}
    (h : Inv64 S ws cs n slots start out m0 i st) {p : BitVec 64} (hp : ¬ scratchRet m0 S p) :
    st.data.dmem.get? p = m0.dmem.get? p := by
  obtain ⟨_, hst, -⟩ := h.pre
  exact h.same p fun hin ↦ hp (frame64_scratchRet hst h.frameLe (by decide) hin)

/-- The invariant holds of a machine with the same registers, memory and flag. -/
theorem Inv64.transfer {i : Nat} {st st' : MachineState}
    (h : Inv64 S ws cs n slots start out m0 i st)
    (hreg : ∀ r ∈ [Reg64.rsp, .rbx, .r14, .r10, .r11] ++ loopRegs, reg st'.data r = reg st.data r)
    (hmem : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a) (hdf : st'.data.df = st.data.df) :
    Inv64 S ws cs n slots start out m0 i st' where
  pre := h.pre
  frameLe := h.frameLe
  rsp := (hreg .rsp (by simp)).trans h.rsp
  r14 := (hreg .r14 (by simp)).trans h.r14
  rbx := (hreg .rbx (by simp)).trans h.rbx
  r10 := (hreg .r10 (by simp)).trans h.r10
  r11 := (hreg .r11 (by simp)).trans h.r11
  regs r hr := (hreg r (List.mem_append_right _ hr)).trans (h.regs r hr)
  pushes q hq := (h.pushes q hq).of_agree fun _ _ ↦ hmem _
  cols j hj q hq := (hmem _).trans (h.cols j hj q hq)
  same p hp := (hmem p).trans (h.same p hp)
  mapped p hp := by rw [hmem]; exact h.mapped p hp
  df := hdf.trans h.df

/-- **From the entry to the slot loop's head**: the prologue, the columns zeroed, no slot done. -/
theorem stepA64 (hp : Placed C64 k) (hdk : DfKept) (hS : frame 64 + S' ≤ S)
    (hpre : FoldGroupPre 64 S ws cs n slots start out m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 146) ∧
      Inv64 S ws cs n slots start out m0 0 st) ⟨m0, Kraken.label! (label 64)⟩ := by
  obtain ⟨nib, hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, hmask, hgot, hgotN, houtM,
    houtN, houtAp, hrd, hargD, houtS⟩ := id hpre
  obtain ⟨hlen, htop24, hr9, hnw, hsl, hstart, hout⟩ := hargs
  have hS8 : 5824 ≤ S := by have := frame64_le hS; omega
  have hbase := base64_toNat hst hS8
  have hrspS : S ≤ (rspOf m0).toNat := hst.1
  let env : Env := { Env.ofMachine m0 [(base64 m0, 5848)] with roRegions := [] }
  have hBN : NoWrap (base64 m0) 5848 := by unfold NoWrap; omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨frame64_mapped hst hS8 hstart hout, hBN⟩, trivial⟩ ?_
    intro q q' b b' z z' _ hne h1 h2
    have hq : q < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have hq' : q' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hr9' : reg m0 .r9 = 8#64 := bv_of_toNat (by rw [hr9, hlen])
  have hm : Match env sA64 m0 := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, hr9', trivial⟩ trivial trivial trivial
    show rspOf m0 = base64 m0 + BitVec.ofInt 64 5824
    rw [show BitVec.ofInt 64 5824 = 5824#64 from rfl, base64, BitVec.sub_add_cancel]
  have hst0 : start < 2 ^ 64 := by
    have h0 : 0 < slots.length := by rw [hlen]; decide
    have := hslot (slots.getD 0 0)
      (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0])
    omega
  have hpc0 : Kraken.label! (label 64) = Host.addrOf (k + 0) :=
    hp.label (l := label 64) (j := 0) (by decide)
  refine (walk_df hp hdk wA64 hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    subst hlf; trivial) hpc0 hm).mono fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := hh
  obtain ⟨hpush, hwr, hrsp1, hrbx1, hr141, hr101, hr111, hkeep1⟩ := wA64_head
  refine ⟨hpc1, hpre, hS8, rsp_ptr8 hm1 hrsp1, hm1.regs .r14 _ hr141, ?_, hm1.regs .r10 _ hr101, ?_,
    fun r hr ↦ Match.reg_kept hm1 hkeep1 hr, ?_, fun j hj ↦ absurd hj (by omega), ?_,
    hm1.kept_ro hwf, by rw [hdf1]; exact hdf⟩
  · rw [reg_ptr0 hm1 hrbx1]
    rfl
  · refine (hm1.regs .r11 _ hr111).trans (load_of_wordAt ?_)
    show WordAt m0.dmem (base64 m0 + BitVec.ofNat 64 (5824 + 8)) 8 (BitVec.ofNat 64 start).toNat
    rw [base64_add_rsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst0]
    exact hstart
  · intro q hq
    have hq8 : q.2 + 8 ≤ 5848 := by have := pushWrites64_range q hq; omega
    exact wordAt_of_byteOfs (hm1.bytesAt_write (b := base64 m0) (sz := 5848) rfl hq8 (hpush q hq))
  · intro a ha
    refine hm1.get?_mem0_ro hwf fun hw ↦ ha ?_
    obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
    obtain ⟨hr, hn⟩ := hwr w hw
    rw [hr] at hb
    cases hb
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega

/-- **Slot `i`'s bounds checks**: a stop, or the first load, RAX the slot's word index, its 64 words
inside `committed`. -/
theorem stepL1 (hp : Placed C64 k) (hdk : DfKept) {i : Nat} (hi : i < 8) {st : MachineState}
    (h : Inv64 S ws cs n slots start out m0 i st) (hpc : st.pc = Host.addrOf (k + 146)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 155) ∧
      Inv64 S ws cs n slots start out m0 i st' ∧
      reg st'.data .rax = BitVec.ofNat 64 (idx64 slots n start i) ∧
      idx64 slots n start i + 64 ≤ cs.length)) st := by
  obtain ⟨nib, hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, -, -, -, -, -, -, hrd, -, -⟩ :=
    id h.pre
  obtain ⟨hlen, htop24, hr9, hnw, hsl, hstart, hout⟩ := hargs
  have hS8 := h.frameLe
  have hbase := base64_toNat hst hS8
  have hrspS : S ≤ (rspOf m0).toNat := hst.1
  have hil : i < slots.length := by rw [hlen]; exact hi
  have hnw' : (reg m0 .r8).toNat + 64 ≤ 2 ^ 64 := by
    have := hnw; unfold NoWrap at this; rw [hlen] at this; exact this
  have hA : (off (reg m0 .r8) (8 * i)).toNat = (reg m0 .r8).toNat + 8 * i := addN (by omega)
  -- the slot, outside the call's stack, is the entry's
  have hU : UsizeAt st.data.dmem (off (reg m0 .r8) (8 * i)) (slots.getD i 0) := by
    refine ⟨(hsl i hil).1, fun j hj ↦ ?_⟩
    have hj8 : j < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hj
    rw [h.get?_of_not fun hs ↦ (hrd _ (.inr (.inr ⟨by decide, ?_⟩))).1 hs]
    · exact (hsl i hil).2 j hj
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), addN (by omega), hA]
      omega
  let env : Env := { Env.ofMachine st.data [(off (reg m0 .r8) (8 * i), 8)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨UsizeAt.mapped hU, show (off (reg m0 .r8) (8 * i)).toNat + 8 ≤ 2 ^ 64 by
      omega⟩, trivial⟩ ?_
    intro q q' b b' z z' hq hne h1 h2
    have hq1 : q < 1 := (List.getElem?_eq_some_iff.mp h1).1
    obtain rfl : q = 0 := by omega
    exact absurd (List.mem_singleton_self 0) hq
  have hm : Match env sL1 st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show slotAddr.eval env = off (reg m0 .r8) (8 * i) + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [slotAddr, Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg st.data .r8 + reg st.data .r14 * 8#64 = _
    rw [h.regs .r8 (by simp [loopRegs]), h.r14, show (8#64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_mul, Nat.mul_comm]
  have hfrM : Mapped st.data.dmem (base64 m0) 5832 := fun j hj ↦
    h.mapped _ (stack_mapped hst (a := 5824) (n := 5832) hS8 (by omega) j hj)
  have hBN : NoWrap (base64 m0) 5832 := by unfold NoWrap; omega
  have hrspK : ∀ {S1 : SState} {st1 : MachineState}, Match env S1 st1.data →
      keeps S1 [.rsp] = true → rspOf st1.data = base64 m0 + 8#64 :=
    fun hm1 hk ↦ (Match.reg_kept hm1 hk List.mem_cons_self).trans h.rsp
  refine Eventually.bind (walk_df hp hdk wL1 hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> trivial) hpc hm)
    fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl <;> obtain ⟨hm1, hc, hpc1⟩ := hh
  · exact (stopAt hp wPan16 (by simp [stopEntries]) (by decide) hBN hpc1
      (hrspK hm1 wL1_stops.1) fun j hj ↦ hm1.kept_ro hwf _ (hfrM j hj)).mono fun _ h ↦ .inl h
  · exact (stopAt hp wPan19 (by simp [stopEntries]) (by decide) hBN hpc1
      (hrspK hm1 wL1_stops.2) fun j hj ↦ hm1.kept_ro hwf _ (hfrM j hj)).mono fun _ h ↦ .inl h
  obtain ⟨hmem1, hrax1, hkeep1⟩ := wL1_load
  have hidxLt : idx64 slots n start i < 2 ^ 64 :=
    hslot _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil])
  have hidxE : idxS64.eval env = BitVec.ofNat 64 (idx64 slots n start i) := by
    have hload : env.load 0 0 8 = BitVec.ofNat 64 (slots.getD i 0) := load_of_usizeAt hU
    simp only [idxS64, Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg st.data .r11 + env.load 0 0 8 * reg st.data .rcx = _
    rw [hload, h.r11, h.regs .rcx (by simp [loopRegs]), bv_of_toNat hrcx, ← BitVec.ofNat_mul,
      ← BitVec.ofNat_add, idx64, Nat.add_comm]
  have hcsLt : cs.length < 2 ^ 64 := by rw [← hrdx]; exact (reg m0 .rdx).isLt
  have hrdxE : (Sym.reg .rdx).eval env = BitVec.ofNat 64 cs.length :=
    (h.regs .rdx (by simp [loopRegs])).trans (bv_of_toNat hrdx)
  have hsame : ∀ a, st1.data.dmem.get? a = st.data.dmem.get? a := fun a ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, _⟩ ↦ by rw [hmem1] at hw; cases hw
  refine .done _ (.inr ⟨hpc1, h.transfer (fun r hr ↦ Match.reg_kept hm1 hkeep1 hr) hsame hdf1,
    (hm1.regs .rax _ hrax1).trans hidxE, fits_of_conds (a := .reg .rdx) (b := idxS64) hrdxE hidxE
      hcsLt hidxLt hc⟩)

/-- **Slot `i`'s columns**: from the first load, its 8 columns stored, to the loop's head with slot
`i + 1` or past the loop after the last slot. -/
theorem stepL2 (hp : Placed C64 k) (hdk : DfKept) {i : Nat} (hi : i < 8) {st : MachineState}
    (h : Inv64 S ws cs n slots start out m0 i st) (hpc : st.pc = Host.addrOf (k + 155))
    (hrax : reg st.data .rax = BitVec.ofNat 64 (idx64 slots n start i))
    (hfit : idx64 slots n start i + 64 ≤ cs.length) :
    Eventually (step1 Host.exe) (fun st' ↦
      (i + 1 < 8 ∧ st'.pc = Host.addrOf (k + 146) ∧ Inv64 S ws cs n slots start out m0 (i + 1) st') ∨
      (i + 1 = 8 ∧ st'.pc = Host.addrOf (k + 267) ∧ Inv64 S ws cs n slots start out m0 (i + 1) st'))
      st := by
  obtain ⟨nib, hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, -, -, -, -, -, -, hrd, -, -⟩ :=
    id h.pre
  obtain ⟨hlen, htop24, hr9, hnw, hsl, hstart, hout⟩ := hargs
  have hS8 := h.frameLe
  have hbase := base64_toNat hst hS8
  have hrspS : S ≤ (rspOf m0).toNat := hst.1
  have htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  set cp := reg m0 .rsi with hcp
  set idx := idx64 slots n start i with hidx
  have hcsN : cp.toNat + 8 * cs.length ≤ 2 ^ 64 := by have := hks.1; unfold NoWrap at this; omega
  obtain ⟨W, hWdef⟩ : ∃ W, W = cp + BitVec.ofNat 64 (8 * idx) := ⟨_, rfl⟩
  have hWN : W.toNat = cp.toNat + 8 * idx := by rw [hWdef]; exact addN (by omega)
  obtain ⟨B1, hB1⟩ : ∃ B1, B1 = base64 m0 + BitVec.ofNat 64 (152 + 512 * i) := ⟨_, rfl⟩
  have hB1N : B1.toNat = (base64 m0).toNat + 152 + 512 * i := by
    rw [hB1, addN (by omega)]
    omega
  -- the slot's words are not the call's stack
  have hWd : ∀ j < 512, ¬ scratchRet m0 S (W + BitVec.ofNat 64 j) := fun j hj ↦
    (hrd _ (.inl (.inr (.inr (.inl (by
      rw [hWdef, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off (by omega) (by omega))))))).1
  have hfrM : Mapped m0.dmem (base64 m0) 5832 := stack_mapped hst (a := 5824) (n := 5832) hS8 (by omega)
  have hWM : Mapped m0.dmem W 512 := fun j hj ↦ by
    have := ks_get hks (i := idx + j / 8) (c := j % 8) (by omega) (Nat.mod_lt _ (by decide))
    rw [show 8 * (idx + j / 8) + j % 8 = 8 * idx + j by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, ← hWdef] at this
    rw [this]
    rfl
  let env : Env :=
    { Env.ofMachine st.data [(base64 m0, 152), (B1, 512), (W, 512)] with roRegions := [2] }
  have hwf : env.WFRo := by
    have hN0 : NoWrap (base64 m0) 152 := by unfold NoWrap; omega
    have hN1 : NoWrap B1 512 := by unfold NoWrap; omega
    have hN2 : NoWrap W 512 := by unfold NoWrap; omega
    refine Env.wf_of_ro ⟨⟨fun j hj ↦ h.mapped _ (hfrM j (by omega)), hN0⟩,
      ⟨fun j hj ↦ h.mapped _ (by
          rw [hB1, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hfrM _ (by omega)), hN1⟩,
      ⟨fun j hj ↦ h.mapped _ (hWM j hj), hN2⟩, trivial⟩ ?_
    intro q q' b b' z z' hq hne h1 h2
    have hq3 : q < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hq3' : q' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hq2 : q ≠ 2 := fun e ↦ hq (by subst e; simp [env])
    rcases (show (q = 0 ∧ q' = 1) ∨ (q = 0 ∧ q' = 2) ∨ (q = 1 ∧ q' = 0) ∨ (q = 1 ∧ q' = 2) by
      omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2 <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
    · unfold Apart; omega
    · exact apart_of_bytes (by decide) (by decide) fun j hj hin ↦ hWd j hj
        (frame64_scratchRet hst hS8 (n := 5832) (le_refl _) (by unfold InRange at hin ⊢; omega))
    · unfold Apart; omega
    · exact apart_of_bytes (by decide) (by decide) fun j hj hin ↦ hWd j hj
        (frame64_scratchRet hst hS8 (le_refl _)
          (inRange_of_sub (x := 152 + 512 * i) (by omega) (by omega) (hB1 ▸ hin)))
  have hm : Match env sL2 st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
      ⟨?_, trivial⟩
    · show rspOf st.data = base64 m0 + BitVec.ofInt 64 8
      rw [h.rsp]
      rfl
    · show reg st.data .rbx = B1 + BitVec.ofInt 64 480
      rw [h.rbx, hB1, show BitVec.ofInt 64 480 = BitVec.ofNat 64 480 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add, show 152 + 512 * i + 480 = 632 + 512 * i by omega]
    · show wordsAddr.eval env = W + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hWdef]
      simp only [wordsAddr, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg st.data .rsi + reg st.data .rax * 8#64 = _
      rw [h.regs .rsi (by simp [loopRegs]), hrax, show (8#64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_mul, Nat.mul_comm]
  obtain ⟨hcols, hwr, hrsp1, hrbx1, hr141, hkeep1⟩ := wL2_next
  -- the bytes the walk writes: the spills and the slot's columns
  have hW : ∀ a, Written env wL2.S0 a →
      ((base64 m0).toNat ≤ a.toNat ∧ a.toNat < (base64 m0).toNat + 152) ∨
        (B1.toNat ≤ a.toNat ∧ a.toNat < B1.toNat + 512) := by
    rintro a ⟨w, hw, b, sz, hb, h1, h2⟩
    rcases hwr w hw with ⟨hr, hn⟩ | ⟨hr, hn⟩ <;> rw [hr] at hb <;> cases hb
    · left; omega
    · right; omega
  have hinv : ∀ st1 : MachineState, Match env wL2.S0 st1.data → st1.data.df = st.data.df →
      Inv64 S ws cs n slots start out m0 (i + 1) st1 := by
    intro st1 hm1 hdf1
    have hsame : ∀ a, ¬ (((base64 m0).toNat ≤ a.toNat ∧ a.toNat < (base64 m0).toNat + 152) ∨
        (B1.toNat ≤ a.toNat ∧ a.toNat < B1.toNat + 512)) →
        st1.data.dmem.get? a = st.data.dmem.get? a :=
      fun a ha ↦ hm1.get?_mem0_ro hwf fun hw ↦ ha (hW a hw)
    have hkeep : ∀ r ∈ [Reg64.r10, .r11] ++ loopRegs, reg st1.data r = reg st.data r :=
      fun r hr ↦ Match.reg_kept hm1 hkeep1 hr
    refine ⟨h.pre, hS8, rsp_ptr8 hm1 hrsp1, ?_, ?_, (hkeep .r10 (by simp)).trans h.r10,
      (hkeep .r11 (by simp)).trans h.r11,
      fun r hr ↦ (hkeep r (List.mem_append_right _ hr)).trans (h.regs r hr), ?_, ?_, ?_,
      fun p hp ↦ hm1.kept_ro hwf p (h.mapped p hp), hdf1.trans h.df⟩
    · have := hm1.regs .r14 _ hr141
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
      refine this.trans ?_
      show reg st.data .r14 + BitVec.ofNat 64 1 = _
      rw [h.r14, ← BitVec.ofNat_add]
    · refine (hm1.regs .rbx _ hrbx1).trans ?_
      show B1 + BitVec.ofInt 64 992 = _
      rw [hB1, show BitVec.ofInt 64 992 = BitVec.ofNat 64 992 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add, show 152 + 512 * i + 992 = 632 + 512 * (i + 1) by omega]
    · intro q hq
      have hq8 := pushWrites64_range q hq
      refine (h.pushes q hq).of_agree fun j hj ↦ hsame _ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, addN (by omega)]
      omega
    · intro j hj q hq
      by_cases hj' : j < 8 * i
      · refine (hsame _ ?_).trans (h.cols j hj' q hq)
        rw [addN (by omega)]
        omega
      obtain ⟨c, rfl⟩ : ∃ c, j = 8 * i + c := ⟨j - 8 * i, by omega⟩
      have hc : c < 8 := by omega
      rw [show base64 m0 + BitVec.ofNat 64 (152 + 64 * (8 * i + c) + q) =
          B1 + BitVec.ofNat 64 (0 + 64 * c + q) by
        rw [hB1, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega]
      rw [cols_of_colsOk hm1 (r := 1) (o := 0) (w := 2) (b := B1) (sz := 512) rfl (by omega) hcols
        (x := fun s ↦ cs.toArray.getD (idx + s) 0) (fun s hs c' hc' ↦ ?_) hc hq,
        colsOf_slot (by rw [hlen]; omega) (by omega) hc hq]
      · rfl
      · show st.data.dmem.get? (W + BitVec.ofNat 64 (8 * s + c')) = _
        rw [h.get?_of_not (hWd _ (by omega)), hWdef]
        exact ks_window hks hfit hs hc'
    · intro p hp
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
      exact (hsame p (by omega)).trans (h.same p (by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
        exact hp))
  have hv10 : (Sym.reg .r10).eval env = 8#64 := h.r10
  have hv14 : (Sym.bin .add .W64 (.reg .r14) (.lit 1)).eval env = BitVec.ofNat 64 (i + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg st.data .r14 + BitVec.ofNat 64 1 = _
    rw [h.r14, ← BitVec.ofNat_add]
  refine (walk_df hp hdk wL2 hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) hpc hm).mono fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hlf with rfl | rfl <;> obtain ⟨hm1, hc, hpc1⟩ := hh <;>
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, and_true, hv10, hv14] at hc <;>
    first
    | exact .inl ⟨by decide, hpc1, hinv st1 hm1 hdf1⟩
    | exact .inr ⟨rfl, hpc1, hinv st1 hm1 hdf1⟩
    | exact absurd hc (by decide)

/-- **The slot loop**: from its head with slot `i` next, a stop, or past the loop with the 8 slots'
columns. -/
theorem loop64 (hp : Placed C64 k) (hdk : DfKept) :
    ∀ d i (st : MachineState), i + d = 8 → i < 8 → Inv64 S ws cs n slots start out m0 i st →
      st.pc = Host.addrOf (k + 146) →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        (st'.pc = Host.addrOf (k + 267) ∧ Inv64 S ws cs n slots start out m0 8 st')) st
  | 0, _, _, hd, hi, _, _ => absurd hi (by omega)
  | d + 1, i, st, hd, hi, h, hpc => by
    refine (stepL1 hp hdk hi h hpc).bind fun st1 h1 ↦ ?_
    rcases h1 with hs | ⟨hpc1, h1, hrax, hfit⟩
    · exact .done _ (.inl hs)
    refine (stepL2 hp hdk hi h1 hpc1 hrax hfit).bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨hlt, hpc2, h2⟩ | ⟨heq, hpc2, h2⟩
    · exact loop64 hp hdk d (i + 1) st2 (by omega) hlt h2 hpc2
    · exact .done _ (.inr ⟨hpc2, heq ▸ h2⟩)

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
