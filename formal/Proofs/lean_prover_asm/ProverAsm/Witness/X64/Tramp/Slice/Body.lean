module

public import ProverAsm.Witness.X64.Tramp.Slice.Steps
public import ProverAsm.Model.KeccakGkr.Witness.Rounds

/-!
# A word of the slice's loops

`block`'s first loop in `run`'s trampoline, from directive `98` in the state `m0` (`SlicePre`):
for each lane `l < 25` and word `w < 8`, the 64 rows of instances `64 w + c` at lane `l`, gathered,
transposed and stored into the state's words `8·(64·l + z) + w` (`slot`). Their values are the
model's (`sliceWord`, `transpose64` of the input lanes).

- `Base m0 m`: what every point of the loops keeps (RSP, RBX, RBP, R13, the direction flag, the
  memory kept mapped and the same outside the state and the frame's bytes from `160`);
- `Done m0 t m`: the state's words of the first `t` lanes and words (`8 l + w < t`) are the model's;
- `WordInv m0 l w m`, `LaneInv m0 l m`: the word loop's head (`126`) and the lane loop's head
  (`119`);
- `word_mid`: from the word loop's head through the gather and the transpose to the scatter
  (`484`), where the frame's 64 words from `256` are the lane and word's `sliceWord`.
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Witness.X64.Transpose (FrameRange StageOk ConstsIn)
open ProverAsm.Witness.X64.Lanes (Table TablesIn InTables tableAddr)
open ProverAsm.Model.KeccakGkr.Witness (inputLane transpose64 sliceIn)

@[expose] public section

/-- The state's word of lane `l`, word `w`, row `z`: word `8·(64·l + z) + w` from R13. -/
def slot (m0 : MachineData) (l w z : Nat) : BitVec 64 :=
  reg m0 .r13 + BitVec.ofNat 64 (8 * (8 * (64 * l + z) + w))

/-- The block's inputs, as the model takes them. -/
def inputsOf (m0 : MachineData) : Array LeanVM.Semantics.KeccakState :=
  decodeInputs (sliceInputs m0) (reg m0 .rbx).toNat m0.dmem

/-- **The model's word** of lane `l`, word `w`, row `z`: `transpose64` of the lane of the 64
instances from `64 w`. -/
def sliceWord (m0 : MachineData) (l w z : Nat) : BitVec 64 :=
  (transpose64 (fun i ↦ inputLane (inputsOf m0) (64 * w + i) l) z).toBitVec

/-- The bytes the loops write: the state and the frame's bytes from `160`. -/
def Written (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (reg m0 .r13) stateBytes p ∨ FrameRange (rspOf m0) 160 frameBytes p

/-- **What the loops keep.** -/
structure Base (m0 m : MachineData) : Prop where
  rsp : rspOf m = rspOf m0
  rbx : reg m .rbx = reg m0 .rbx
  rbp : reg m .rbp = reg m0 .rbp
  r13 : reg m .r13 = reg m0 .r13
  df : m.df = m0.df
  mem : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (Written m0)

/-- **The words done**: the state's words of the lanes and words before `t` are the model's. -/
def Done (m0 : MachineData) (t : Nat) (m : MachineData) : Prop :=
  ∀ l w z, 8 * l + w < t → w < 8 → z < 64 → word m.dmem (slot m0 l w z) = sliceWord m0 l w z

/-- **The lane loop's head** (`119`) for lane `l`. -/
structure LaneInv (m0 : MachineData) (l : Nat) (m : MachineData) : Prop extends Base m0 m where
  rcx : reg m .rcx = BitVec.ofNat 64 l
  rax : reg m .rax = reg m0 .r13 + BitVec.ofNat 64 (192 + 4096 * l)
  r14 : reg m .r14 = sliceInputs m0 + BitVec.ofNat 64 (8 * l)
  done : Done m0 (8 * l) m

/-- **The loops' start**, `SlicePre` by its parts. -/
structure Pre [Kraken.Labels] (m0 : MachineData) : Prop where
  align : (rspOf m0).toNat % 32 = 0
  frame : Mapped m0.dmem (rspOf m0) frameBytes
  frameNoWrap : NoWrap (rspOf m0) frameBytes
  nr : (reg m0 .rbx).toNat ≤ 512
  state : Mapped m0.dmem (reg m0 .r13) stateBytes
  stateNoWrap : NoWrap (reg m0 .r13) stateBytes
  inputs : Mapped m0.dmem (sliceInputs m0) (200 * (reg m0 .rbx).toNat)
  inputsNoWrap : NoWrap (sliceInputs m0) (200 * (reg m0 .rbx).toNat)
  stFrame : Apart (reg m0 .r13) stateBytes (rspOf m0) frameBytes
  inSt : Apart (sliceInputs m0) (200 * (reg m0 .rbx).toNat) (reg m0 .r13) stateBytes
  inFrame : Apart (sliceInputs m0) (200 * (reg m0 .rbx).toNat) (rspOf m0) frameBytes
  tables : TablesIn m0.dmem runTables
  tablesOff : ∀ p, InTables runTables p →
    ¬ InRange (reg m0 .r13) stateBytes p ∧ ¬ InRange (rspOf m0) frameBytes p

/-- **The word loop's head** (`126`) for lane `l` and word `w`. -/
structure WordInv (m0 : MachineData) (l w : Nat) (m : MachineData) : Prop extends Base m0 m where
  rcx : reg m .rcx = BitVec.ofNat 64 (l + 1)
  rax : reg m .rax = reg m0 .r13 + BitVec.ofNat 64 (192 + 4096 * l)
  r14 : reg m .r14 = sliceInputs m0 + BitVec.ofNat 64 (8 * l)
  rdx : reg m .rdx = reg m0 .r13 + BitVec.ofNat 64 (192 + 4096 * l + 8 * w)
  rsi : reg m .rsi = BitVec.ofNat 64 (64 * w)
  r8 : reg m .r8 = sliceInputs m0 + BitVec.ofNat 64 (8 * l + 12800 * w)
  r9 : reg m .r9 = BitVec.ofNat 64 w
  done : Done m0 (8 * l + w) m

end

/-! ## The model -/

public section

/-- **`sliceIn` at a word**: word `8·(64·l + z) + w` is `transpose64` of lane `l` of the 64
instances from `64 w`, at `z`. -/
theorem sliceIn_at (inputs : Array LeanVM.Semantics.KeccakState) {l w z : Nat} (hl : l < 25) (hw : w < 8)
    (hz : z < 64) :
    sliceIn inputs (8 * (64 * l + z) + w) =
      transpose64 (fun i ↦ inputLane inputs (64 * w + i) l) z := by
  have hW : ProverAsm.Model.KeccakGkr.Witness.Writes
      (fun p ↦ ∃ lane < 25, ∃ w < 8, ∃ z < 64, p = 8 * (64 * lane + z) + w)
      (fun p ↦ transpose64 (fun i ↦ inputLane inputs (64 * (p % 8) + i) (p / 8 / 64)) (p / 8 % 64))
      (fun b ↦ (List.range 25).foldl (fun st lane ↦ (List.range 8).foldl (fun st w ↦
        (List.range 64).foldl (fun st z ↦ ProverAsm.Model.KeccakGkr.Witness.upd st
          (8 * (64 * lane + z) + w)
          (transpose64 (fun i ↦ inputLane inputs (64 * w + i) lane) z)) st) st) b) := by
    refine (ProverAsm.Model.KeccakGkr.Witness.Writes.range _ _ 25 fun lane hl ↦
      (ProverAsm.Model.KeccakGkr.Witness.Writes.range _ _ 8 fun w hw ↦
      ProverAsm.Model.KeccakGkr.Witness.writes_range_upd 64 _ _ fun z hz ↦ ?_)).congr
      fun p ↦ Iff.rfl
    rw [show (8 * (64 * lane + z) + w) % 8 = w by omega,
      show (8 * (64 * lane + z) + w) / 8 / 64 = lane by omega,
      show (8 * (64 * lane + z) + w) / 8 % 64 = z by omega]
  have h := hW.hit (fun _ ↦ 0) (p := 8 * (64 * l + z) + w) ⟨l, hl, w, hw, z, hz, rfl⟩
  have e : sliceIn inputs = (List.range 25).foldl (fun st lane ↦ (List.range 8).foldl (fun st w ↦
      (List.range 64).foldl (fun st z ↦ ProverAsm.Model.KeccakGkr.Witness.upd st
        (8 * (64 * lane + z) + w)
        (transpose64 (fun i ↦ inputLane inputs (64 * w + i) lane) z)) st) st) (fun _ ↦ 0) := rfl
  rw [e, h, show (8 * (64 * l + z) + w) % 8 = w by omega,
    show (8 * (64 * l + z) + w) / 8 / 64 = l by omega,
    show (8 * (64 * l + z) + w) / 8 % 64 = z by omega]

end

/-! ## Facts of the start -/

public section

variable [Kraken.Labels] {m0 : MachineData}

theorem pre_of (h : SlicePre m0) : Pre m0 :=
  let ⟨⟨a, b, c⟩, d, e, f, g, i, j, k, l, n, o⟩ := h
  ⟨a, b, c, d, e, f, g, i, j, k, l, n, o⟩

omit [Kraken.Labels] in
/-- `Base` carried along a step that keeps RSP, RBX, RBP, R13 and the direction flag and writes
only where the loops write. -/
theorem Base.step {m d : MachineData} (h : Base m0 m) (hrsp : rspOf d = rspOf m)
    (hrbx : reg d .rbx = reg m .rbx) (hrbp : reg d .rbp = reg m .rbp)
    (hr13 : reg d .r13 = reg m .r13) (hdf : d.df = m.df) (hk : Kept m.dmem d.dmem)
    {R : BitVec 64 → Prop} (hs : SameOutside m.dmem d.dmem R) (hR : ∀ p, R p → Written m0 p) :
    Base m0 d :=
  ⟨hrsp.trans h.rsp, hrbx.trans h.rbx, hrbp.trans h.rbp, hr13.trans h.r13, hdf.trans h.df,
    h.mem.trans hk, (h.same.trans hs).mono fun p hp ↦ hp.elim id (hR p)⟩

omit [Kraken.Labels] in
theorem frameRange_written {lo hi : Nat} (hlo : 160 ≤ lo) (hhi : hi ≤ frameBytes) {p : BitVec 64}
    (hp : FrameRange (rspOf m0) lo hi p) : Written m0 p := by
  simp only [FrameRange] at hp
  exact .inr ⟨by omega, by omega⟩

/-- An input's byte is not written. -/
theorem input_not_written (hp : Pre m0) {j : Nat} (hj : j < 200 * (reg m0 .rbx).toNat) :
    ¬ Written m0 (sliceInputs m0 + BitVec.ofNat 64 j) := by
  have h1 := hp.inSt; have h2 := hp.inFrame; have h3 := hp.inputsNoWrap; have h4 := hp.stateNoWrap
  have h5 := hp.frameNoWrap
  simp only [Apart, NoWrap] at h1 h2 h3 h4 h5
  have ht : (sliceInputs m0 + BitVec.ofNat 64 j).toNat = (sliceInputs m0).toNat + j :=
    toNat_add_ofNat' (by omega)
  rintro (hs | hf)
  · have := inRange_toNat h4 hs
    simp only [stateBytes] at h1 this
    omega
  · simp only [FrameRange, frameBytes] at hf h2
    omega

/-- A state's byte is not in the frame. -/
theorem state_not_frame (hp : Pre m0) {j : Nat} (hj : j < stateBytes) :
    ¬ FrameRange (rspOf m0) 0 frameBytes (reg m0 .r13 + BitVec.ofNat 64 j) := by
  have h1 := hp.stFrame; have h4 := hp.stateNoWrap
  simp only [Apart, NoWrap, frameBytes, stateBytes, FrameRange] at *
  rw [toNat_add_ofNat' (by omega)]
  omega

/-- **The rows are the start's** while only the loops' bytes change. -/
theorem rowW_base (hp : Pre m0) {d : MachineData} (hB : Base m0 d) {D o : Nat} (ho : o ≤ 192)
    (z : Nat) :
    rowW d.dmem (sliceInputs m0) (reg m0 .rbx).toNat D o z =
      rowW m0.dmem (sliceInputs m0) (reg m0 .rbx).toNat D o z := by
  unfold rowW
  split
  · exact word_same hB.same fun i hi ↦ by
      rw [add_ofNat_add]; exact input_not_written hp (by omega)
  · rfl

/-- **The constants** where only the loops' bytes change. -/
theorem consts_base (hp : Pre m0) {d : MachineData} (hB : Base m0 d) :
    ConstsIn Slice.runT d.dmem (rspOf m0) where
  tables t ht := by
    obtain ⟨hb, hnw, hal⟩ := hp.tables t ht
    refine ⟨fun i hi ↦ ?_, hnw, hal⟩
    have hin : InTables runTables (tableAddr t + BitVec.ofNat 64 i) :=
      ⟨t, ht, by
        simp only [InRange]; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega⟩
    obtain ⟨hs, hf⟩ := hp.tablesOff _ hin
    rw [hB.same _ ?_, hb i hi]
    rintro (h | h)
    · exact hs h
    · have := hp.frameNoWrap
      simp only [NoWrap, FrameRange] at this h
      exact hf (inRange_of_toNat (by omega) (by omega))
  apart t ht := by
    have hlen : 0 < t.2.1.length := by
      simp only [Slice.runT, runTables, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
    have := apart_of_bytes (a := rspOf m0) (b := tableAddr t) (n := frameBytes) (by decide) hlen
      fun i hi ↦ (hp.tablesOff _ ⟨t, ht, by
        simp only [InRange]; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega⟩).2
    show Apart (rspOf m0) frameBytes _ _
    simp only [Apart] at this ⊢
    exact this.symm

/-- A state word's byte is outside the frame's bytes. -/
theorem slot_not_frame (hp : Pre m0) {l w z i : Nat} (hl : l < 25) (hw : w < 8) (hz : z < 64)
    (hi : i < 8) {lo hi' : Nat} (hhi : hi' ≤ frameBytes) :
    ¬ FrameRange (rspOf m0) lo hi' (slot m0 l w z + BitVec.ofNat 64 i) := by
  have := state_not_frame hp (j := 8 * (8 * (64 * l + z) + w) + i) (by simp only [stateBytes]; omega)
  rw [slot, add_ofNat_add]
  simp only [FrameRange] at this ⊢
  omega

/-- `Done` kept by a step that writes only in the frame. -/
theorem Done.frame (hp : Pre m0) {t : Nat} (ht : t ≤ 200) {m d : MachineData} (h : Done m0 t m)
    (hs : SameOutside m.dmem d.dmem (FrameRange (rspOf m0) 160 frameBytes)) : Done m0 t d :=
  fun l w z hlt hw hz ↦ by
    rw [word_same hs fun i hi ↦ slot_not_frame hp (by omega) hw hz hi (Nat.le_refl _)]
    exact h l w z hlt hw hz

/-- **The transposed rows are the model's word.** -/
theorem sliceWord_bits (hp : Pre m0) {l w z : Nat} (hl : l < 25) {x : BitVec 64}
    (h : ∀ c < 64, x.getLsbD c =
      (rowW m0.dmem (sliceInputs m0) (reg m0 .rbx).toNat (64 * w) (8 * l) c).getLsbD z) :
    x = sliceWord m0 l w z := by
  refine BitVec.eq_of_getLsbD_eq fun c hc ↦ ?_
  rw [h c hc, rowW_eq hp.inputs hl, sliceWord,
    ProverAsm.Model.KeccakGkr.Witness.bit_transpose64 _ _ hc]
  rfl

end

section
variable [Host] {m0 : MachineData}

/-- **A word's gather and transpose**: from the word loop's head (`126`) to the scatter (`484`),
the frame's 64 words from `256` the lane and word's `sliceWord`; the registers of the head kept but
R9 incremented. -/
public theorem word_mid {k : Nat} (hp : Placed runCode k) (hpre : Pre m0) {l w : Nat} (hl : l < 25)
    (hw : w < 8) {m : MachineData} (h : WordInv m0 l w m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 484) ∧ Base m0 st.data ∧
      reg st.data .rcx = reg m .rcx ∧ reg st.data .rax = reg m .rax ∧
      reg st.data .r14 = reg m .r14 ∧ reg st.data .rdx = reg m .rdx ∧
      reg st.data .rsi = reg m .rsi ∧ reg st.data .r8 = reg m .r8 ∧
      reg st.data .r9 = BitVec.ofNat 64 (w + 1) ∧ Done m0 (8 * l + w) st.data ∧
      ∀ z < 64, word st.data.dmem (rspOf m0 + BitVec.ofNat 64 (256 + 8 * z)) = sliceWord m0 l w z)
      ⟨m, Host.addrOf (k + 126)⟩ := by
  refine (word_spec hp m).bind fun st1 h1 ↦ ?_
  obtain ⟨d1, pc1⟩ := st1
  obtain ⟨hpc1, hrdi1, hr10_1, hr11_1, hk1, hdf1, hkm1, hs1⟩ := h1
  simp only at hpc1 hrdi1 hr10_1 hr11_1 hk1 hdf1 hkm1 hs1
  subst hpc1
  have k1 : ∀ r ∈ wordKept, reg d1 r = reg m r := hk1
  have hB1 : Base m0 d1 := h.toBase.step (k1 .rsp (by simp [wordKept])) (k1 .rbx (by simp [wordKept]))
    (k1 .rbp (by simp [wordKept])) (k1 .r13 (by simp [wordKept])) hdf1 hkm1 hs1 fun _ h ↦ h.elim
  have hF := hpre.frameNoWrap
  have hg : GatherOk d1 (sliceInputs m0) (reg m0 .rbx).toNat (64 * w) (8 * l) :=
    { r11 := hr11_1
      rdi := by rw [hrdi1, h.rsi]
      rbx := by rw [hB1.rbx]
      r10 := by rw [hr10_1, h.r8]; congr 2; omega
      D_lt := by omega
      o_le := by omega
      frame := by rw [hB1.rsp]; exact hpre.frame.of_kept hB1.mem
      frameNoWrap := by rw [hB1.rsp]; exact hF
      inputs := hpre.inputs.of_kept hB1.mem
      inputsNoWrap := hpre.inputsNoWrap
      apart := by rw [hB1.rsp]; exact hpre.inFrame }
  refine (gather_spec hp hg).bind fun st2 h2 ↦ ?_
  obtain ⟨d2, pc2⟩ := st2
  obtain ⟨hpc2, hrows, hrsp2, hrbx2, hk2, hdf2, hkm2, hs2⟩ := h2
  simp only at hpc2 hrows hrsp2 hrbx2 hk2 hdf2 hkm2 hs2
  subst hpc2
  rw [hB1.rsp] at hrows hs2
  have k2 : ∀ r ∈ gKept, reg d2 r = reg d1 r := hk2
  have hB2 : Base m0 d2 := hB1.step hrsp2 hrbx2 (k2 .rbp (by simp [gKept]))
    (k2 .r13 (by simp [gKept])) hdf2 hkm2 hs2
    fun _ ↦ frameRange_written (lo := 256) (hi := 768) (by decide) (by decide)
  have hstage : StageOk Slice.runT d2 :=
    { align := by rw [hB2.rsp]; exact hpre.align
      frame := by rw [hB2.rsp]; exact hpre.frame.of_kept hB2.mem
      noWrap := by rw [hB2.rsp]; exact hF
      consts := by rw [hB2.rsp]; exact consts_base hpre hB2
      regs := fun _ h ↦ by cases h
      vregs := fun _ h ↦ by cases h }
  refine (transpose_spec hp hstage).mono fun st3 h3 ↦ ?_
  obtain ⟨hpc3, hrsp3, hbits, hk3, hr9_3, hdf3, hkm3, hs3, -⟩ := h3
  rw [hB2.rsp] at hbits hs3
  have k3 : ∀ r ∈ keptRegs, reg st3.data r = reg d2 r := hk3
  have hB3 : Base m0 st3.data := hB2.step hrsp3 (k3 .rbx (by simp [keptRegs]))
    (k3 .rbp (by simp [keptRegs])) (k3 .r13 (by simp [keptRegs])) hdf3 hkm3 hs3
    fun _ ↦ frameRange_written (lo := 160) (hi := 1280) (by decide) (by decide)
  have hreg : ∀ r ∈ keptRegs, r ∈ gKept → r ∈ wordKept → reg st3.data r = reg m r :=
    fun r h3 h2 h1 ↦ (k3 r h3).trans ((k2 r h2).trans (k1 r h1))
  have hsm : SameOutside m.dmem st3.data.dmem (FrameRange (rspOf m0) 160 frameBytes) :=
    ((hs1.trans hs2).trans hs3).mono fun p hp ↦ by
      simp only [FrameRange, frameBytes] at hp ⊢
      rcases hp with (hp | hp) | hp
      · exact hp.elim
      · omega
      · omega
  refine ⟨hpc3, hB3, hreg _ (by simp [keptRegs]) (by simp [gKept]) (by simp [wordKept]),
    hreg _ (by simp [keptRegs]) (by simp [gKept]) (by simp [wordKept]),
    hreg _ (by simp [keptRegs]) (by simp [gKept]) (by simp [wordKept]),
    hreg _ (by simp [keptRegs]) (by simp [gKept]) (by simp [wordKept]),
    hreg _ (by simp [keptRegs]) (by simp [gKept]) (by simp [wordKept]),
    hreg _ (by simp [keptRegs]) (by simp [gKept]) (by simp [wordKept]), ?_,
    h.done.frame hpre (by omega) hsm, fun z hz ↦ ?_⟩
  · have e2 := k2 .r9 (by simp [gKept])
    have e1 := k1 .r9 (by simp [wordKept])
    have e0 := h.r9
    simp only [NativeRustcX64.reg] at e2 e1 e0 ⊢
    rw [hr9_3, e2, e1, e0, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat_add_lit]
  · refine sliceWord_bits hpre hl fun c hc ↦ ?_
    rw [hbits z hz c hc, hrows c hc, rowW_base hpre hB1 (by omega)]

end

end ProverAsm.Witness.X64.Tramp.Slice
