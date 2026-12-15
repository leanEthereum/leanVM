module

public import NativeRustcArm.XmssVerify.Digest.Exec

/-!
# A piece of `b4` in the frame and one input

A piece of the digest's block runs with region 0 the frame and the rest `rs` (`penv`). From a
state of the frame (`Frame`), its writes in the frame below the saved registers (`frameWrites`)
and its callee-saved registers but X19 kept (`keepsBut`), it reaches a state of the frame with
them kept (`SavedBut`, `Run.piece`). The block sets X19, which is callee-saved, to the digest's
address. In that state: bytes it did not write (`kept`), bytes it stored from loads
(`copies`, `copy`), bytes of a register a load set in the piece before (`carry`). The call that
ends the block: `Run.callStep`.
-/

namespace NativeRustcArm.XmssVerifyProof.Digest

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym

public section

theorem infix_take {α : Type} {l m : List α} {k n : Nat} (h : l.IsInfixAt m k) :
    (l.take n).IsInfixAt m k := by
  obtain ⟨t, ht⟩ := h
  refine ⟨l.drop n ++ t, ?_⟩
  rw [← List.append_assoc, List.take_append_drop, ht]

theorem infix_drop {α : Type} {l m : List α} {k n : Nat} (h : l.IsInfixAt m k)
    (hn : n ≤ l.length) : (l.drop n).IsInfixAt m (k + n) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [← List.drop_drop, ← ht, List.drop_append_of_le_length hn]

/-- The environment of a piece: region 0 the frame, then `rs`. -/
@[expose] def penv (r : Run) (m : MachineData) (rs : List (BitVec 64 × Nat)) : Env :=
  Env.ofMachine m ((r.base, frameSize) :: rs)

/-- Byte `i` of region `r` holds the byte at `o' + i` of region `r'` that a load read. -/
@[expose] def copies (ws : List Write) (r o r' o' n : Nat) : Bool :=
  (List.range n).all fun i ↦
    match findWrite r (o + i) ws with
    | some (.load r'' off k, u) =>
      r'' == r' && off + u == o' + i && decide (u < k) && decide (k ≤ 8)
    | _ => false

/-- **Bytes stored from loads**: where the newest write of each byte of `o .. o + n` in region
`r` is a load of the bytes `o' .. o' + n` of region `r'` (`copies`), they hold what those held. -/
theorem copy [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o r' o' n : Nat} {B : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (B, sz))
    (hle : o + n ≤ sz) (hc : copies S.mem r o r' o' n = true) {bs : List UInt8}
    (hl : bs.length = n) (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) bs := by
  intro i hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr (hl ▸ hi))
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  split at hc
  · rename_i r'' off k u hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, hoff⟩, hu⟩, hk⟩ := hc
    rw [hf]
    simp only [Sym.eval, Option.some.injEq]
    rw [byteOf_load hu hk, hoff, ← addr_add, h i hi]
    rfl
  · cases hc

/-- **A register a load set**: its low `n` bytes are those the load read. -/
theorem carry [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {x : XReg}
    {r o n : Nat} (h : S.reg x = some (.load r o n)) {bs : List UInt8}
    (hb : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) bs) (hl : bs.length = n) (hn : n ≤ 8) :
    (List.range n).map (byteOf (m.regs.getXReg x).toBitVec) = bs := by
  rw [hm.regs x _ h]
  subst hl
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range]
  show byteOf (env.load r o bs.length) t = _
  rw [byteOf_load h2 hn, ← addr_add, hb t h2]
  rfl

/-- Two slices side by side. -/
theorem slice_append (l : List UInt8) {a b c d e : Nat} (hd : a + b = d) (he : b + c = e) :
    slice l a b ++ slice l d c = slice l a e := by
  subst hd he
  simp only [slice, List.take_add, List.drop_drop]

/-- The slice from `0` of all of a list. -/
theorem slice_all {l : List UInt8} {n : Nat} (h : l.length = n) : slice l 0 n = l := by
  simp [slice, ← h]

/-- A slice of a list's first part. -/
theorem slice_append_left {l l' : List UInt8} {a k : Nat} (h : a + k ≤ l.length) :
    slice (l ++ l') a k = slice l a k := by
  simp only [slice, List.drop_append_of_le_length (show a ≤ l.length by omega)]
  rw [List.take_append_of_le_length (by simp; omega)]

section
variable {r : Run} [Labels]

omit [Labels] in
theorem penv_base0 (m : MachineData) (rs : List (BitVec 64 × Nat)) :
    (penv r m rs).base 0 = r.base := rfl

omit [Labels] in
theorem penv_regions0 (m : MachineData) (rs : List (BitVec 64 × Nat)) :
    (penv r m rs).regions[0]? = some (r.base, frameSize) := rfl

theorem eval_ptr0' (m : MachineData) (rs : List (BitVec 64 × Nat)) (o : Nat) :
    (Sym.ptr 0 o).eval (penv r m rs) = r.off o := by
  simp only [Sym.eval, Run.off, BitVec.ofInt_natCast]
  rfl

theorem eval_ptr1 (m : MachineData) (a : BitVec 64) (n o : Nat) :
    (Sym.ptr 1 o).eval (penv r m [(a, n)]) = a + BitVec.ofNat 64 o := by
  simp only [Sym.eval, BitVec.ofInt_natCast]
  rfl

/-- A register holding the frame's byte `o`, as the piece's pointer. -/
theorem regIs_ptr0 {m : MachineData} {rs : List (BitVec 64 × Nat)} {y : XReg} {o : Nat}
    (h : Run.RegIs m y (r.off o)) :
    (m.regs.getXReg y).toBitVec = (Sym.ptr 0 (o : Int)).eval (penv r m rs) :=
  h.trans (eval_ptr0' m rs o).symm

/-- A frame byte written by a piece, as a frame offset. -/
theorem write_val {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (penv r m rs) S m') {o n : Nat} (ho : o + n ≤ frameSize) {v : Sym}
    (hw : covers S.mem 0 o n v = true) :
    BytesAt m'.dmem (r.off o) ((List.range n).map (byteOf (v.eval (penv r m rs)))) :=
  bytesAt_write_val hm (penv_regions0 m rs) ho hw

/-- **Frame bytes copied** by a piece from region `r'`. -/
theorem copy0 {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (penv r m rs) S m') {o r' o' n : Nat} (ho : o + n ≤ frameSize)
    (hc : copies S.mem 0 o r' o' n = true) {bs : List UInt8} (hl : bs.length = n)
    (h : BytesAt m.dmem ((penv r m rs).base r' + BitVec.ofNat 64 o') bs) :
    BytesAt m'.dmem (r.off o) bs :=
  copy hm (penv_regions0 m rs) ho hc hl h

omit [Labels] in
theorem frameSize_eq : frameSize = 6608 := rfl

/-- **The frame's bytes a piece does not write** are kept. -/
theorem kept (hpre : r.Pre) {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (penv r m rs) S m') (hwf : (penv r m rs).WF) (hfw : Run.frameWrites S = true)
    {o n : Nat} {bs : List UInt8} (hl : bs.length = n) (ho : o + n ≤ frameSize)
    (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn S o n = true) :
    BytesAt m'.dmem (r.off o) bs := by
  subst hl
  have := frameSize_eq
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  have hoff := r.off_toNat hpre (a := o) (by omega)
  refine bytesAt_of_sameOutside h (hm.sameOutside hwf) fun i hi ⟨w, hwm, b, sz, hr, h1, h2⟩ ↦ ?_
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hn
  simp only [Run.frameWrites, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hfw
  have hw := hn w hwm
  have hw0 := (hfw w hwm).1
  rw [hw0] at hr hw
  cases hr
  rw [Sym.toNat_add_ofNat _ _ (by omega), hoff] at h1 h2
  change r.base.toNat + w.off ≤ _ at h1
  change _ < r.base.toNat + w.off + w.n at h2
  omega

/-- **The inputs in the frame** through a piece that does not write them. -/
theorem Inputs.of_piece (hpre : r.Pre) {m m' : MachineData} {rs : List (BitVec 64 × Nat)}
    {S : SState} (hm : Match (penv r m rs) S m') (hwf : (penv r m rs).WF)
    (hfw : Run.frameWrites S = true) (hn : Run.noWriteIn S 472 2304 = true) (h : r.Inputs m) :
    r.Inputs m' := by
  have := frameSize_eq
  refine ⟨kept hpre hm hwf hfw (length_pkB r) (by omega) h.1
      (noWriteIn_mono hn (by omega) (by omega)),
    kept hpre hm hwf hfw (length_sigMem' r) (by omega) h.2
      (noWriteIn_mono hn (by omega) (by omega))⟩

/-- **The frame and the `n` bytes at `a`**, mapped and apart from the stack area, make a
well-formed environment. -/
theorem wf_piece (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {a : BitVec 64} {n : Nat}
    {bs : List UInt8} (hb : BytesAt m.dmem a bs) (hl : bs.length = n) (hw : NoWrap a n)
    (hA : Apart a n (stackBelow r.m0 xmssStack) xmssStack) : (penv r m [(a, n)]).WF := by
  have h0 := r.frame_mapped hpre hF (a := 0) (n := frameSize) le_rfl
  have hA0 := r.apart_off_ext hpre (a := 0) (n := frameSize) le_rfl hA
  rw [Run.off_zero] at h0 hA0
  refine Env.wf_of ⟨h0, ⟨fun i hi ↦ ?_, hw⟩, trivial⟩ (List.pairwise_pair.mpr hA0)
  have hi : i < n := hi
  show (m.dmem.get? (a + BitVec.ofNat 64 i)).isSome
  rw [hb i (by omega)]
  rfl

/-- **A piece's state** for a state of the frame: the region-1 pointers `k`, the labels at its
base, X27 `2856`. -/
theorem match_piece (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {a : BitVec 64} {n : Nat}
    {k : List (XReg × Sym)} {labels : List (Label × Nat)}
    (hk : AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (penv r m [(a, n)])) k)
    (hlabels : AllOf (fun p ↦ (penv r m [(a, n)]).base p.2 = (Labels.label p.1).toBitVec) labels)
    (h27 : Run.RegIs m .X27 (r.off 2856)) :
    Match (penv r m [(a, n)]) (pieceS n k labels) m := by
  refine Sym.match_ofMachine
    ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, fun h ↦ absurd h Bool.false_ne_true, trivial⟩
    ?_ (allOf_append hk ⟨regIs_ptr0 (o := 2856) h27, regIs_ptr0 (o := 6512) hF.2.1, trivial⟩) hlabels trivial trivial
  show m.regs.SP.toBitVec = r.base + BitVec.ofInt 64 0
  simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
  exact hF.1

/-- `S` keeps `S₀`'s SP and its known callee-saved registers but `x`. -/
@[expose] def keepsBut (x : XReg) (S₀ S : SState) : Bool :=
  allXRegs.all (fun y ↦ !calleeSaved y || y == x || ((S₀.reg y).isSome && S.reg y == S₀.reg y)) &&
    S.sp == S₀.sp

/-- What a piece keeps: the callee-saved registers but `x`, SP and the mapped bytes. -/
def SavedBut (x : XReg) (m m' : MachineData) : Prop :=
  (∀ y, calleeSaved y = true → y ≠ x → m'.regs.getXReg y = m.regs.getXReg y) ∧
    m'.regs.SP = m.regs.SP ∧ Kept m.dmem m'.dmem

omit [Labels] in
theorem Saved.butX {x : XReg} {m m' : MachineData} (h : Saved m m') : SavedBut x m m' :=
  ⟨fun y hy _ ↦ h.1 y hy, h.2.1, h.2.2⟩

omit [Labels] in
theorem SavedBut.trans {x : XReg} {m₁ m₂ m₃ : MachineData} (h₁ : SavedBut x m₁ m₂)
    (h₂ : SavedBut x m₂ m₃) : SavedBut x m₁ m₃ :=
  ⟨fun y hy hne ↦ (h₂.1 y hy hne).trans (h₁.1 y hy hne), h₂.2.1.trans h₁.2.1,
    fun p hp ↦ h₂.2.2 p (h₁.2.2 p hp)⟩

omit [Labels] in
/-- A callee-saved register but `x` after a piece. -/
theorem RegIs.of_savedBut {x : XReg} {m m' : MachineData} (hS : SavedBut x m m') {y : XReg}
    (hy : calleeSaved y = true) (hne : y ≠ x) {v : BitVec 64} (h : Run.RegIs m y v) :
    Run.RegIs m' y v := by
  unfold Run.RegIs at *
  rw [hS.1 y hy hne]
  exact h

/-- **The frame's invariant after a piece** whose writes are in the frame below the saved
registers, and its callee-saved registers but X19 kept. -/
theorem Frame.of_piece (hpre : r.Pre) {m m' : MachineData} {rs : List (BitVec 64 × Nat)}
    {S S' : SState} (hwf : (penv r m rs).WF) (hm : Match (penv r m rs) S m)
    (hm' : Match (penv r m rs) S' m') (hfw : Run.frameWrites S' = true)
    (hkeeps : keepsBut .X19 S S' = true) (hF : r.Frame m) : r.Frame m' ∧ SavedBut .X19 m m' := by
  have hS : SavedBut .X19 m m' := by
    simp only [keepsBut, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hkeeps
    refine ⟨fun y hy hne ↦ ?_, Match.sp_eq hm hm' hkeeps.2, hm'.kept hwf⟩
    have := hkeeps.1 y (mem_allXRegs y)
    have hb : (y == XReg.X19) = false := by revert hne; cases y <;> decide
    simp only [hy, hb, Bool.not_true, Bool.false_or, Bool.or_false, beq_iff_eq,
      Bool.and_eq_true, Option.isSome_iff_exists] at this
    obtain ⟨⟨v, hv⟩, hS⟩ := this
    exact Match.reg_eq hm hm' hv (hS.trans hv)
  refine ⟨hF.of_block (by rw [hS.2.1]; exact hF.1) (by rw [hS.1 .X29 rfl (by decide)]; exact hF.2.1)
    (hm'.sameOutside hwf) ?_ hS.2.2, hS⟩
  rintro p ⟨w, hwm, b, sz, hr, h1, h2⟩
  simp only [Run.frameWrites, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hfw
  obtain ⟨hw0, hwn⟩ := hfw w hwm
  rw [hw0] at hr
  cases hr
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  exact r.inRange_off hpre (a := 0) (n := 6512) (by decide) (by
    rw [Run.off_zero, Sym.inRange_iff (by omega)]
    omega)

/-- A register a piece sets to the frame's byte `o`. -/
theorem regIs_ptr' {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (penv r m rs) S m') {y : XReg} (o : Nat) (h : S.reg y = some (.ptr 0 (o : Int))) :
    Run.RegIs m' y (r.off o) :=
  (hm.regs y _ h).trans (eval_ptr0' m rs o)

/-- A register a piece keeps. -/
theorem regIs_keep {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (penv r m rs) S m') {y : XReg} (h : S.reg y = some (.reg y)) {v : BitVec 64}
    (hv : Run.RegIs m y v) : Run.RegIs m' y v :=
  (hm.regs y _ h).trans hv

end

variable [NativeRustcArm.Host]

/-- **A piece of a block that falls through**, run from a state of the frame: the next directive
in a state of the frame with the callee-saved registers kept. -/
theorem Run.piece (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    {ds : List Directive} {j : Nat} (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hne : ds ≠ [])
    {rs : List (BitVec 64 × Nat)} {S S' : SState} (hx : exec ds S = some (S', .fall))
    (hfw : Run.frameWrites S' = true) (hkeeps : keepsBut .X19 S S' = true) {m : MachineData}
    (hwf : (penv r m rs).WF) (hm : Match (penv r m rs) S m) (hF : r.Frame m)
    {R : MachineState → Prop}
    (cont : ∀ m', Match (penv r m rs) S' m' → r.Frame m' → SavedBut .X19 m m' →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m', r.pc (j + ds.length)⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ :=
  blk r hp hb hne hx hwf hm fun st hm' hpc ↦ pc_at hpc <|
    have h := Frame.of_piece hpre hwf hm hm' hfw hkeeps hF
    cont st.data hm' h.1 h.2

/-- **A block ending in a call**: the block run by the executor from `m` at directive `j`, the
callee's contract from where it calls, then the machine at the block's end `j'`. -/
theorem Run.callStep (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) {ds : List Directive}
    {j j' : Nat} (hb : ds.IsInfixAt Xmss.XmssVerify.code j) (hj : j + ds.length = j')
    {env : Env} (hwf : env.WF) {S S' : SState} {l : Label} (hx : exec ds S = some (S', .call l))
    {m : MachineData} (hm : Match env S m) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) P Q)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match env S' m₁ → P m₁ ∧
      ∀ m₂, Q m₁ m₂ → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hk := hb.trans hp.1 (by rintro rfl; cases hx)
  refine exec_then hk hx hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨hP, hc⟩ := h st.data hm'
  refine call_then hpc hspec hP fun st' hpc' hq ↦ ?_
  obtain ⟨m₂, pc⟩ := st'
  simp only at hpc'
  subst hpc'
  rw [Nat.add_assoc, hj]
  exact hc m₂ hq

end

end NativeRustcArm.XmssVerifyProof.Digest
