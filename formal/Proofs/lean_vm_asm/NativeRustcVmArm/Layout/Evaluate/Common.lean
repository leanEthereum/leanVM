module

public import NativeRustcVmArm.Layout.Evaluate.Exec
public import NativeRustcVmArm.Layout.FormBufAddTerm.Lemmas
public import NativeRustcVmArm.Transcript.Glue
public import NativeRustcVm.Arrays.Folds

/-! Model and loop invariants shared by the ARM outer and inner `evaluate` proofs. -/

namespace NativeRustcVmArm.Layout.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Evaluate
open NativeVm.Model NativeRustcVm.Layout
open NativeRustcVm (WordAt EWAt ewOf ewsOf addr_add_add addr_add_zero)
open NativeRustcVmArm.Arrays (frame_ok frame_aligned stack_noWrap)
open NativeRustcVmArm.Layout.Forms

public section

/-! ## The model -/

/-- A term's product on a row: its coefficient times the row's entries at its columns. -/
abbrev gT (row : Array EW) (acc : EW) (c : Nat) : EW := acc * row.getD c 0

/-- The product after the first `j` columns. -/
def part (row : Array EW) (t : TermW) (j : Nat) : EW := (t.cols.toList.take j).foldl (gT row) t.coeff

/-- A term's product. -/
def prodT (row : Array EW) (t : TermW) : EW := t.cols.foldl (gT row) t.coeff

/-- The sum of the first `i` terms' products. -/
def sumAcc (f : FormW) (row : Array EW) (i : Nat) : EW :=
  ((f.toList.take i).map (prodT row)).foldl (· + ·) 0

theorem part_zero (row : Array EW) (t : TermW) : part row t 0 = t.coeff := by simp [part]

theorem part_succ (row : Array EW) (t : TermW) {j : Nat} (hj : j < t.cols.size) :
    part row t (j + 1) = part row t j * row.getD t.cols[j] 0 := by
  unfold part
  rw [List.take_succ_eq_append_getElem (by simpa using hj), List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, gT, Array.getElem_toList]

theorem part_size (row : Array EW) (t : TermW) : part row t t.cols.size = prodT row t := by
  unfold part prodT
  rw [← Array.foldl_toList, ← Array.length_toList, List.take_length]

theorem sumAcc_zero (f : FormW) (row : Array EW) : sumAcc f row 0 = 0 := by simp [sumAcc]

theorem sumAcc_succ (f : FormW) (row : Array EW) {i : Nat} (hi : i < f.size) :
    sumAcc f row (i + 1) = sumAcc f row i + prodT row f[i] := by
  unfold sumAcc
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append, List.foldl_append]
  simp

theorem evaluate_eq (f : FormW) (row : Array EW) : f.evaluate row = sumAcc f row f.size := by
  unfold FormW.evaluate sumAcc
  show (f.map (prodT row)).foldl (· + ·) 0 = _
  rw [show f.size = f.toList.length from (Array.length_toList).symm, List.take_length,
    ← Array.foldl_toList, Array.toList_map]

theorem getD_of_lt {row : Array EW} {c : Nat} (h : c < row.size) : row.getD c 0 = row[c] := by
  simp [Array.getD, h]

theorem getD_of_ge {row : Array EW} {c : Nat} (h : ¬c < row.size) : row.getD c 0 = 0 := by
  simp [Array.getD, h]

abbrev tt (m0 : MachineData) := m0.regs.X1.toBitVec
abbrev rp (m0 : MachineData) := m0.regs.X3.toBitVec
abbrev out (m0 : MachineData) := m0.regs.X0.toBitVec
abbrev rw0 (m0 : MachineData) := slice m0 m0.regs.X3 m0.regs.X4
abbrev SS := evaluateStack
abbrev fb (m0 : MachineData) := fbase m0 192
abbrev loc (m0 : MachineData) (o : Nat) := fb m0 + BitVec.ofNat 64 o
abbrev Fr (m0 st : MachineData) := Frame m0 192 SS slots (fun _ ↦ False) st

/-- The prologue's output pointer lives below all locals the loops write. -/
structure Ctx (m0 st : MachineData) : Prop where
  fr : Fr m0 st
  outPtr : WordAt st.dmem (loc m0 8) m0.regs.X0

abbrev colAddr (m0 : MachineData) (i j : Nat) := tt m0 + BitVec.ofNat 64 (32 * i + (2 + 2 * j))
abbrev acc (m : MachineData) : EW := ⟨m.regs.X26, m.regs.X25, m.regs.X24⟩

structure Regs (f : FormW) (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  ctx : Ctx m0 st
  lt : i < f.size
  x20 : st.regs.X20 = m0.regs.X4
  x21 : st.regs.X21 = m0.regs.X3
  x22 : st.regs.X22.toBitVec = BitVec.ofNat 64 f.size
  x23 : st.regs.X23.toBitVec = tt m0
  x27 : st.regs.X27.toBitVec = BitVec.ofNat 64 i
  x29 : st.regs.X29 = 24
  sum : acc st = sumAcc f (rw0 m0) i

structure Mid (f : FormW) (m0 : MachineData) (i j : Nat) (st : MachineData) : Prop
    extends Regs f m0 i st where
  acc : EWAt st.dmem (loc m0 16) (part (rw0 m0) (f[i]'lt) j)

structure Inner (f : FormW) (m0 : MachineData) (i j : Nat) (st : MachineData) : Prop
    extends Mid f m0 i j st where
  more : j < (f[i]'lt).cols.size
  left : st.regs.X19.toBitVec = BitVec.ofNat 64 ((f[i]'lt).cols.size - j)
  next : st.regs.X28.toBitVec = colAddr m0 i j

abbrev AtAdd [Host] (k : Nat) (f : FormW) (m0 : MachineData) (i : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + b2Offset) ∧ ∃ hr : Regs f m0 i st.data,
    EWAt st.data.dmem (loc m0 16) (prodT (rw0 m0) (f[i]'hr.lt))

abbrev AtInner [Host] (k : Nat) (f : FormW) (m0 : MachineData) (i j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + b7Offset) ∧ Inner f m0 i j st.data

abbrev Post (f : FormW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ EvaluatePost f m0 st.data

structure Facts (f : FormW) (m0 : MachineData) : Prop where
  stack : StackOk m0 SS
  size : m0.regs.X2.toNat = f.size
  terms : TermsAt m0.dmem (tt m0) f
  tr : Readable m0 (tt m0) (32 * f.size)
  toff : OffStack m0 (tt m0) (32 * f.size) SS
  row : SliceOk m0 m0.regs.X3 m0.regs.X4 SS
  outR : Readable m0 (out m0) 24
  outOff : OffStack m0 (out m0) 24 SS

theorem Facts.of_pre {f : FormW} {m0 : MachineData} (h : EvaluatePre f m0) : Facts f m0 := by
  obtain ⟨hS, hsz, hT, hr, ho, hw, hr', ho'⟩ := h
  have e : termBytes * m0.regs.X2.toNat = 32 * f.size := by rw [hsz]; rfl
  rw [e] at hr ho
  exact ⟨hS, hsz, hT, hr, ho, hw, hr', ho'⟩

theorem size_lt {f : FormW} {m0 : MachineData} (h : Facts f m0) : f.size < 2 ^ 64 :=
  h.size ▸ m0.regs.X2.toNat_lt

theorem size_rw0 (m0 : MachineData) : (rw0 m0).size = m0.regs.X4.toNat := by simp [slice]

theorem frame_le : 192 ≤ SS := by native_decide

theorem le_mul : 192 + ewMulStack ≤ SS := le_rfl

theorem Fr.same_read {m0 st : MachineData} (h : Fr m0 st) (hs : StackOk m0 SS) {a n}
    (hr : Readable m0 a n) (ha : OffStack m0 a n SS) : Same m0.dmem st.dmem a n :=
  Same.of_sameOutside h.same fun _ hi hh ↦
    hh.elim id (Arrays.not_inRange_of_apart ha hr.2 (stack_noWrap hs) hi)

theorem Facts.term {f : FormW} {m0 st : MachineData} (h : Facts f m0) (hc : Ctx m0 st)
    {i : Nat} (hi : i < f.size) : TermWAt st.dmem (tt m0 + BitVec.ofNat 64 (32 * i)) f[i] :=
  TermWAt.of_same (h.terms i hi) ((hc.fr.same_read h.stack h.tr h.toff).sub
    (o := 32 * i) (k := termBytes) (by unfold termBytes; omega))

theorem Facts.termInfo {f : FormW} {m0 st : MachineData} (h : Facts f m0) (hc : Ctx m0 st)
    {i o n : Nat} (hi : i < f.size) (ho : o + n ≤ 32) (hn : 0 < n) :
    Readable st (tt m0 + BitVec.ofNat 64 (32 * i + o)) n ∧
    OffStack m0 (tt m0 + BitVec.ofNat 64 (32 * i + o)) n SS := by
  have hsub : 32 * i + o + n ≤ 32 * f.size := by omega
  have ha := apart_sub h.toff h.tr.2 (stack_noWrap h.stack) hsub
    (o' := 0) (j' := SS) (Nat.zero_add _).le hn (by native_decide)
  rw [addr_add_zero] at ha
  exact ⟨readable_sub h.tr hc.fr.kept hsub, ha⟩

theorem Facts.colAt {f : FormW} {m0 st : MachineData} (h : Facts f m0) (hc : Ctx m0 st)
    {i j : Nat} (hi : i < f.size) (hj : j < f[i].cols.size) :
    NativeRustcVm.BytesAt st.dmem (colAddr m0 i j) (NativeRustcVm.shortBytes f[i].cols[j]) := by
  simpa only [colAddr, NativeRustcVm.Transcript.off, addr_add_add] using (h.term hc hi).cols j hj

theorem Facts.rowAt {f : FormW} {m0 st : MachineData} (h : Facts f m0) (hc : Ctx m0 st)
    {c : Nat} (hi : c < m0.regs.X4.toNat) :
    EWAt st.dmem (rp m0 + BitVec.ofNat 64 (24 * c)) ((rw0 m0).getD c 0) := by
  have hk : c < (rw0 m0).size := by rw [size_rw0]; exact hi
  rw [getD_of_lt hk]
  have he : (rw0 m0)[c] = ewOf m0.dmem (rp m0 + BitVec.ofNat 64 (24 * c)) := by
    simp [rw0, slice, ewsOf]
  rw [he]
  have hm : NativeRustcVm.Mapped m0.dmem (rp m0) (24 * m0.regs.X4.toNat) := h.row.1.1
  exact EWAt.of_same (NativeRustcVm.ewAt_of_mapped (hm.sub (o := 24*c) (m := 24) (by omega)))
    ((hc.fr.same_read h.stack h.row.1 h.row.2).sub (k := 24) (by omega)) le_rfl

theorem Facts.rowInfo {f : FormW} {m0 st : MachineData} (h : Facts f m0) (hc : Ctx m0 st)
    {c : Nat} (hi : c < m0.regs.X4.toNat) :
    Readable st (rp m0 + BitVec.ofNat 64 (24 * c)) 24 ∧
      OffStack m0 (rp m0 + BitVec.ofNat 64 (24 * c)) 24 SS := by
  have hsub : 24 * c + 24 ≤ 24 * m0.regs.X4.toNat := by omega
  have ha := apart_sub h.row.2 h.row.1.2 (stack_noWrap h.stack) hsub
    (o' := 0) (j' := SS) (Nat.zero_add _).le (by native_decide) (by native_decide)
  rw [addr_add_zero] at ha
  exact ⟨readable_sub h.row.1 hc.fr.kept hsub, ha⟩

/-- A frame-only or frame-and-input symbolic environment. -/
theorem suffix_wf [Labels] {m0 st : MachineData} (hs : StackOk m0 SS) (hc : Ctx m0 st)
    {a : BitVec 64} {n : Nat} (hr : Readable st a n) (ha : OffStack m0 a n SS) :
    (Env.ofMachine st [(fb m0, 192), (a, n)]).WF := by
  exact Env.wf_of ⟨⟨fun i hi ↦ hc.fr.kept _ ((frame_ok hs frame_le).1 i hi), (frame_ok hs frame_le).2.1⟩,
    hr, trivial⟩ (List.pairwise_pair.mpr (Layout.apart_frame hs frame_le ha))

theorem ptr0 [Labels] (env : Env) (r : Nat) : (Sym.ptr r 0).eval env = env.base r := by
  simp [Sym.eval]

theorem frame_match [Labels] {m0 st : MachineData} (hs : StackOk m0 SS) (hc : Ctx m0 st) :
    (Env.ofMachine st [(fb m0, 192)]).WF ∧ Match (Env.ofMachine st [(fb m0, 192)]) frameS st := by
  have hf := frame_ok hs frame_le
  exact ⟨Arrays.wf_one (fun i hi ↦ hc.fr.kept _ (hf.1 i hi)) hf.2.1,
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs frame_le rfl, trivial⟩
      (by rw [hc.fr.sp, ptr0]; rfl) trivial trivial trivial trivial⟩

/-- A block changes only loop locals, not the output-pointer word or saved registers. -/
theorem Ctx.step [Labels] {m0 st st' : MachineData} {rs : List (BitVec 64 × Nat)} {S T : SState}
    (hs : StackOk m0 SS) (hc : Ctx m0 st) (hm : Match (Env.ofMachine st rs) S st)
    (hm' : Match (Env.ofMachine st rs) T st') (hwf : (Env.ofMachine st rs).WF)
    (hr : rs[0]? = some (fb m0, 192)) (hok : localOK S T) : Ctx m0 st' := by
  have hn := (frame_ok hs frame_le).2.1
  have hs' := same_of_region hm' hwf (r := 0) hr (fun w h ↦ ⟨(hok.2.1 w h).1, by have := (hok.2.1 w h).2; omega⟩)
  have he {o j : Nat} (hl : (o + j < 16 ∨ 96 ≤ o + j)) (hh : o + j < 192) :
      st'.dmem.get? (loc m0 o + BitVec.ofNat 64 j) = st.dmem.get? (loc m0 o + BitVec.ofNat 64 j) := by
    refine hm'.get?_mem0 hwf (fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_)
    obtain ⟨h0, hn'⟩ := hok.2.1 w hw
    have hl' := hok.2.2 w hw
    rw [h0] at hb
    change rs[0]? = some _ at hb
    rw [hr] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb
    have haddr : (loc m0 o + BitVec.ofNat 64 j).toNat = (fb m0).toNat + (o + j) := by
      have hn' : (fb m0).toNat + 192 ≤ 2 ^ 64 := hn
      rw [addr_add_add, Arrays.toNat_add_ofNat' (by omega)]
    rw [haddr] at h1 h2
    omega
  refine ⟨Frame.of_block hc.fr hs frame_le hm hm' hwf hok.1 hs' ?_, ?_⟩
  · intro p hp j hj
    have hp' := first_slot p hp
    exact he (o := p.1) (.inr (by omega)) (by omega)
  · exact WordAt.of_same hc.outPtr (fun j hj ↦ he (.inl (by omega)) (by omega)) le_rfl

/-- The product lives at byte 16, immediately after the saved output pointer. -/
theorem Ctx.callMul {m0 st st' : MachineData} (hs : StackOk m0 SS) (hc : Ctx m0 st)
    (hm : Changes st st' ewMulStack (loc m0 16) 24) (hsv : Saved st st') : Ctx m0 st' := by
  refine ⟨hc.fr.call_local hs le_mul (by native_decide) (by native_decide) hm hsv,
    WordAt.of_same hc.outPtr (Same.of_sameOutside hm fun j hj hh ↦ ?_) le_rfl⟩
  rw [addr_add_add] at hh
  rcases hh with hh | hh
  · exact NativeRustcVm.not_inRange_sub (frame_ok hs frame_le).2.1 (o := 16) (m := 24) (i := 8+j)
      (by native_decide) (by omega) (by omega) hh
  · exact callee_below hs hc.fr.sp le_mul (by omega) hh

theorem Regs.mono {f : FormW} {m0 st st' : MachineData} {i : Nat} (h : Regs f m0 i st)
    (hc : Ctx m0 st') (he : ∀ r ∈ outer, st'.regs.getXReg r = st.regs.getXReg r) : Regs f m0 i st' := by
  refine ⟨hc, h.lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (he .X20 (by simp [outer])).trans h.x20
  · exact (he .X21 (by simp [outer])).trans h.x21
  · exact (congrArg UInt64.toBitVec (he .X22 (by simp [outer]))).trans h.x22
  · exact (congrArg UInt64.toBitVec (he .X23 (by simp [outer]))).trans h.x23
  · exact (congrArg UInt64.toBitVec (he .X27 (by simp [outer]))).trans h.x27
  · exact (he .X29 (by simp [outer])).trans h.x29
  · change (⟨st'.regs.getXReg .X26, st'.regs.getXReg .X25, st'.regs.getXReg .X24⟩ : EW) = _
    rw [he .X26 (by simp [outer]), he .X25 (by simp [outer]), he .X24 (by simp [outer])]
    exact h.sum

theorem readEW [Labels] {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {r o n : Nat} {b : BitVec 64} {x : EW} (hr : rs[r]? = some (b, n))
    (hx : EWAt st.dmem (b + BitVec.ofNat 64 o) x) :
    (Sym.load r o 8).eval (Env.ofMachine st rs) = x.c0.toBitVec ∧
    (Sym.load r (o + 8) 8).eval (Env.ofMachine st rs) = x.c1.toBitVec ∧
    (Sym.load r (o + 16) 8).eval (Env.ofMachine st rs) = x.c2.toBitVec := by
  obtain ⟨w0, w1, w2⟩ := NativeRustcVm.ewAt_iff.mp hx
  rw [addr_add_add] at w1 w2
  exact ⟨Transcript.load_ofMachine hr w0, Transcript.load_ofMachine hr w1, Transcript.load_ofMachine hr w2⟩

theorem storeEW [Labels] {env : Env} {T : SState} {st : MachineData} (hm : Match env T st)
    {r o n : Nat} {b : BitVec 64} {x : EW} {a c e : Sym} (hr : env.regions[r]? = some (b,n))
    (hn : o + 24 ≤ n) (hw₀ : WordWritten T r o a) (hw₁ : WordWritten T r (o+8) c)
    (hw₂ : WordWritten T r (o+16) e)
    (ha : a.eval env = x.c0.toBitVec) (hc : c.eval env = x.c1.toBitVec) (he : e.eval env = x.c2.toBitVec) :
    EWAt st.dmem (b + BitVec.ofNat 64 o) x := by
  rw [NativeRustcVm.ewAt_iff, addr_add_add, addr_add_add]
  exact ⟨by simpa only [ha, UInt64.ofBitVec_toBitVec] using Match.wordAt_write hm hr (by omega) hw₀,
    by simpa only [hc, UInt64.ofBitVec_toBitVec] using Match.wordAt_write hm hr (by omega) hw₁,
    by simpa only [he, UInt64.ofBitVec_toBitVec] using Match.wordAt_write hm hr (by omega) hw₂⟩

end

end NativeRustcVmArm.Layout.Evaluate
