module

public import NativeRustcX64.WotsLeaf.Calls
public import NativeRustcX64.WotsLeaf.LeafExec
public import NativeRustcX64.Hasher.Bytes
public import NativeRustc.Keccak.Hasher
public import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf

/-!
# `wots_leaf`'s return and the leaf's helpers (x86-64)

`Run.Done bs`: returned to the caller, RSP 8 above the entry's, the output's bytes `bs`, no byte
changed outside the output and the stack area, the callee-saved registers and mapped bytes kept.
`Run.FrameO`: the frame's invariant with the output among the changed bytes. **`epilogue`**: from
a state of `FrameO` at `b40` holding `bs` at the output, `Done bs`; the leaf's exit and the
encoding's `None` exit share it.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc LeanVM.Protocol.KeccakHash

public section

/-- A word's bytes loaded: the word. -/
theorem ofInt_ofBytes_wordBytes' (v : UInt64) :
    BitVec.ofInt 64 (Int.ofBytes (wordBytes v)) = v.toBitVec := by
  have hw := Hasher.wordBytes_ofBitVec v.toBitVec
  have hb := Sym.ofBytes_byteOf v.toBitVec 0 8
  simp only [Nat.zero_add] at hb
  rw [show UInt64.ofBitVec v.toBitVec = v from rfl] at hw
  rw [hw, hb, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have := v.toBitVec.isLt
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

/-- `n` bytes from byte `k` of bytes in memory. -/
theorem bytesAt_slice' {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (k n : Nat) (hk : k + n ≤ bs.length) :
    BytesAt d (a + BitVec.ofNat 64 k) ((bs.drop k).take n) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  rw [Sym.addr_add, h (k + i) (by omega)]
  simp [List.getElem_take, List.getElem_drop]

namespace Run

variable (r : Run) [Labels]

/-- The frame's invariant with the output among the changed bytes. -/
@[expose] def FrameO (m : MachineData) : Prop :=
  rspOf m = r.base ∧ BytesAt m.dmem (r.off 2360) (savedBytes r.m0) ∧
    SameOutside r.m0.dmem m.dmem (fun p ↦ InRange r.outPtr 61 p ∨ r.StackArea p) ∧
    Kept r.m0.dmem m.dmem

/-- **Done**: returned to the caller, RSP 8 above the entry's, the output holds `bs`, no byte
changed outside the output and the stack area, the entry's callee-saved registers and mapped
bytes kept. -/
@[expose] def Done (bs : List UInt8) (st : MachineState) : Prop :=
  st.pc = retOf r.m0 ∧ rspOf st.data = rspOf r.m0 + 8#64 ∧ BytesAt st.data.dmem r.outPtr bs ∧
    SameOutside r.m0.dmem st.data.dmem (fun p ↦ InRange r.outPtr 61 p ∨ r.StackArea p) ∧
    Saved r.m0 st.data

omit [Labels] in
theorem Frame.toO {r : Run} {m : MachineData} (h : r.Frame m) : r.FrameO m :=
  ⟨h.1, h.2.1, SameOutside.mono h.2.2.1 fun _ hp ↦ Or.inr hp, h.2.2.2⟩

omit [Labels] in
/-- A pushed register in the frame: the word at `2360 + 8 j`. -/
theorem loadSavedO {m : MachineData} (hF : r.FrameO m) {env : Sym.Env} (hm : env.mem0 = m.dmem)
    (hb : env.base 0 = r.base) (j o : Nat) (ho : o = 2360 + 8 * j) (hj : j < 6) (x : UInt64)
    (hx : ((savedBytes r.m0).drop (8 * j)).take 8 = wordBytes x) :
    env.load 0 o 8 = x.toBitVec := by
  have h := bytesAt_slice' hF.2.1 (8 * j) 8 (by rw [length_savedBytes]; omega)
  rw [hx, off, Sym.addr_add] at h
  rw [Sym.Env.load_of_bytesAt (length_wordBytes x) (by rw [ho, hm, hb]; exact h),
    ofInt_ofBytes_wordBytes']

/-- RSP at the entry: the frame's end. -/
theorem baseAddFrameO (hpre : r.Pre) :
    r.base + BitVec.ofInt 64 2408 = rspOf r.m0 := by
  have hb := r.base_toNat hpre
  apply BitVec.eq_of_toNat_eq
  rw [show BitVec.ofInt 64 2408 = BitVec.ofNat 64 2408 from rfl,
    Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- The output: mapped, no wrap, apart from the stack. -/
theorem pre_out (hpre : r.Pre) : Mapped r.m0.dmem r.outPtr 61 ∧ NoWrap r.outPtr 61 ∧
    Apart r.outPtr 61 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) := by
  obtain ⟨_, _, h3, h4, _, _, _, _, _, _, _, _, h13, -⟩ := hpre
  exact ⟨h3, h4, h13⟩

/-- `PK.seed`: mapped, no wrap, apart from the stack. -/
theorem pre_seed (hpre : r.Pre) : Mapped r.m0.dmem r.seedPtr 20 ∧ NoWrap r.seedPtr 20 ∧
    Apart r.seedPtr 20 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) := by
  obtain ⟨_, _, _, _, h5, h6, _, _, _, _, _, _, _, h14, -⟩ := hpre
  exact ⟨h5, h6, h14⟩

/-- The return address's bytes are the entry's: they are outside the stack area and the output. -/
theorem retSlotO (hpre : r.Pre) {m : MachineData} (hF : r.FrameO m) :
    ∀ i < 8, m.dmem.get? (rspOf r.m0 + BitVec.ofNat 64 i) =
      r.m0.dmem.get? (rspOf r.m0 + BitVec.ofNat 64 i) := by
  intro i hi
  have hb := r.base_toNat hpre
  apply hF.2.2.1
  rintro (h | h)
  · obtain ⟨-, hnw, hA⟩ := r.pre_out hpre
    have hw := r.below_toNat hpre
    rw [Sym.inRange_iff hnw, Sym.toNat_add_ofNat _ _ (by omega)] at h
    simp only [Apart, wotsLeafStack_eq] at hA hw
    omega
  · rw [r.stackArea_iff hpre, Sym.toNat_add_ofNat _ _ (by omega)] at h
    omega

/-- The frame and its return address are mapped, in a state keeping the entry's mapped bytes. -/
theorem frame0_ok (hpre : r.Pre) {d : DataMem} (hk : Kept r.m0.dmem d) :
    Mapped d r.base frameRegion ∧ NoWrap r.base frameRegion := by
  have hb := r.base_toNat hpre
  refine ⟨fun i hi ↦ r.area_mapped hpre hk ?_ ?_, ?_⟩
  · rw [Sym.toNat_add_ofNat _ _ (by rw [Run.frameRegion_eq] at hi; omega)]
    omega
  · rw [Sym.toNat_add_ofNat _ _ (by rw [Run.frameRegion_eq] at hi; omega)]
    rw [Run.frameRegion_eq] at hi
    omega
  · unfold NoWrap
    rw [Run.frameRegion_eq]
    omega

end Run

variable [Host]

/-- **The epilogue**: from a state of the frame at `b40` holding `bs` at the output, the machine
returns to the caller, RSP 8 above the entry's, with the output's bytes, no byte changed outside
the output and the stack area, the entry's callee-saved registers and mapped bytes. -/
theorem epilogueO (r : Run) (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre)
    (m : MachineData) (hF : r.FrameO m) {bs : List UInt8} (hbs : BytesAt m.dmem r.outPtr bs) :
    Eventually (step1 Host.exe) (r.Done bs)
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b40Offset)⟩ := by
  have hk := Sphincs.WotsLeaf.b40_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hF0 := r.frame0_ok hpre hF.2.2.2
  have hwf : (Sym.Env.ofMachine m [(r.base, frameRegion)] (fun _ ↦ 0) 0).WF :=
    Sym.Env.wf_of ⟨hF0, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Sym.Match (Sym.Env.ofMachine m [(r.base, frameRegion)] (fun _ ↦ 0) 0) epiS m :=
    Sym.match_ofMachine ⟨rfl, trivial⟩
      ⟨by show rspOf m = r.base + BitVec.ofInt 64 0; simp only [BitVec.ofInt_ofNat,
        BitVec.add_zero]; exact hF.1, trivial⟩ trivial trivial trivial
  have hread := hm.read hwf (r := 0) (o := 2408) (n := 8) rfl (by native_decide) (by native_decide)
  refine Sym.exec_then hk run_b40 hwf (fun _ h ↦ nomatch h) hm fun st hm' hpc ↦ .done _ ?_
  have ls := fun j o ho hj x hx ↦ r.loadSavedO hF (env := Sym.Env.ofMachine m [(r.base, frameRegion)]
    (fun _ ↦ 0) 0) rfl rfl j o ho hj x hx
  have hreg : ∀ x : Reg64, calleeSaved x = true → st.data.regs.get64 x = r.m0.regs.get64 x := by
    intro x hx
    cases x <;> simp only [calleeSaved, Bool.false_eq_true] at hx
    · exact (hm'.regs .rbx _ rfl).trans (ls 0 2360 rfl (by native_decide) _ rfl)
    · exact (hm'.regs .rbp _ rfl).trans (ls 5 2400 rfl (by native_decide) _ rfl)
    · exact (hm'.regs .r12 _ rfl).trans (ls 1 2368 rfl (by native_decide) _ rfl)
    · exact (hm'.regs .r13 _ rfl).trans (ls 2 2376 rfl (by native_decide) _ rfl)
    · exact (hm'.regs .r14 _ rfl).trans (ls 3 2384 rfl (by native_decide) _ rfl)
    · exact (hm'.regs .r15 _ rfl).trans (ls 4 2392 rfl (by native_decide) _ rfl)
  have hdm : st.data.dmem = m.dmem := hm'.dmem_eq hwf rfl
  refine ⟨?_, ?_, ?_, ?_, hreg, fun p h ↦ hm'.kept hwf p (hF.2.2.2 p h)⟩
  · simp only [Sym.PcOk] at hpc
    rw [hpc]
    rw [show (Sym.Env.ofMachine m [(r.base, frameRegion)] (fun _ ↦ 0) 0).base 0 + BitVec.ofNat 64 2408
      = rspOf r.m0 from r.baseAddFrameO hpre, Sym.loadInt_congr (r.retSlotO hpre hF)] at hread
    exact (retOf_of_loadInt hread).symm
  · rw [rspOf, hm'.regs .rsp _ rfl]
    show r.base + BitVec.ofInt 64 2416 = rspOf r.m0 + 8#64
    rw [← r.baseAddFrameO hpre, BitVec.add_assoc]
    rfl
  · rw [hdm]; exact hbs
  · rw [hdm]
    exact hF.2.2.1

end

end NativeRustcX64.WotsLeafProof
