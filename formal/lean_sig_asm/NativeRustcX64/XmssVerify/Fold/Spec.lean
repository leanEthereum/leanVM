module

public import NativeRustcX64.XmssVerify.Fold.Hash

/-!
# The fold (x86-64): `b62` to `b69`, then the epilogue

A level (`level`: `head`, `hash`, then the loop's test `b68`, `tail`) takes `Run.AtFold z cur` at
`b62` to `Run.AtFold (z + 1) (Run.foldStep cur z)` at `b62`, or after the last level to the node
in RCX and RDX at `b69` (`AtCmp`). By induction on the levels left (`loop`), from the leaf the
fold reaches `Run.foldUpTo leaf 32`, the root (`Fold.root_eq`); `b69` compares it with the key's
root at `80` and returns the comparison through the epilogue `b52` (`cmp`). **`fold_spec`**.
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify LeanVM.Protocol.KeccakHash
  Native.Keccak

@[expose] public section

/-- **At the comparison `b69`**: the frame, the inputs, the node `node` in RCX and RDX. -/
def AtCmp (r : Run) (node : List UInt8) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧
    wordsBytes [UInt64.ofBitVec (reg m .rcx), UInt64.ofBitVec (reg m .rdx)] = node

end

public section

/-! ## Words -/

theorem wordBytes_inj {a b : UInt64} (h : wordBytes a = wordBytes b) : a = b := by
  rw [← littleEndianLane_wordBytes a, h, littleEndianLane_wordBytes]

/-- Two words' bytes are two others' exactly when the words are. -/
theorem words2_beq (x0 x1 y0 y1 : BitVec 64) :
    (wordsBytes [UInt64.ofBitVec x0, UInt64.ofBitVec x1] ==
      wordBytes (UInt64.ofBitVec y0) ++ wordBytes (UInt64.ofBitVec y1)) =
      decide (x0 = y0 ∧ x1 = y1) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  simp only [wordsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [length_wordBytes])
    exact ⟨congrArg UInt64.toBitVec (wordBytes_inj h1), congrArg UInt64.toBitVec (wordBytes_inj h2)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `b69`'s test: the two words' differences are both zero. -/
theorem eval_cmp (x0 x1 y0 y1 : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (BinOp.apply .xor .W64 x1 y1)
      (BinOp.apply .xor .W64 x0 y0)) (BitVec.ofNat 64 0) = decide (x0 = y0 ∧ x1 = y1) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  simp [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, and_comm]

/-- `b69`'s result: `sete` into a cleared RAX. -/
theorem eval_ret (c : Bool) :
    BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
      (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = if c then 1 else 0 := by
  cases c <;> decide

section
variable [Labels] {r : Run} {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {z : Nat}

theorem eval_r13 (h : Run.RegIs m .r13 (r.off (3836 + 16 * z))) :
    (Sym.bin .add .W64 (.lit 16) (.reg .r13)).eval (r.env m vars ret) =
      r.off (3836 + 16 * (z + 1)) := by
  have h' : m.regs.get64 .r13 = r.off (3836 + 16 * z) := h
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h', Run.off]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

/-- `b68`'s test: another level unless `z + 1 = 32`. -/
theorem eval_loop (hz : z < 32) (h : Run.RegIs m .rbx (BitVec.ofNat 64 (z + 1))) :
    (SBool.not (.cmp .eq .W64 (.reg .rbx) (.lit 32))).eval (r.env m vars ret) =
      !decide (z + 1 = 32) := by
  have h' : m.regs.get64 .rbx = BitVec.ofNat 64 (z + 1) := h
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs, h']
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp
  omega

/-- The two words at `o` of the frame's bytes `bs`. -/
theorem words_load {o : Nat} {bs : List UInt8} (h : BytesAt m.dmem (r.off o) bs)
    (hl : 16 ≤ bs.length) :
    wordsBytes [UInt64.ofBitVec ((r.env m vars ret).load 0 o 8),
      UInt64.ofBitVec ((r.env m vars ret).load 0 (o + 8) 8)] = bs.take 16 := by
  have h2 := BytesAt.slice h 8 8
  rw [Run.off_add] at h2
  simp only [wordsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Hasher.wordBytes_ofBitVec]
  rw [bytes_load8 (take_of_bytesAt h 8) (by simp; omega), bytes_load8 h2 (by simp; omega),
    show 16 = 8 + 8 from rfl, List.take_add]

end

/-! ## The loop's test and the comparison -/

variable [Host] {r : Run}

/-- **`b68`**: the new node into RCX and RDX, R13 the path's next node, RAX and RBX `z + 1`;
back to `b62` for the next level, or on to `b69` after the last. -/
theorem tail (hp : Placed code r.k) (hpre : r.Pre) {z : Nat} {cur : List UInt8} {m : MachineData}
    (h : AtTest r z cur m) :
    Eventually (step1 Host.exe) (fun st ↦
      (z + 1 < 32 ∧ st.pc = r.pc b62Offset ∧ r.AtFold (z + 1) (r.foldStep cur z) st.data) ∨
        (z + 1 = 32 ∧ st.pc = r.pc b69Offset ∧ AtCmp r (r.foldStep cur z) st.data))
      ⟨m, r.pc b68Offset⟩ := by
  obtain ⟨hz, hF, hI, g, hout⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm0 : Match (r.env m (fun _ ↦ 0) 0) tailS m :=
    r.match_frame hpre hF trivial trivial trivial trivial
  refine blk r hp b68_in_code (List.cons_ne_nil _ _) run_b68 hwf (fun _ h ↦ nomatch h) hm0
    fun st hm hpc ↦ ?_
  have hF' := Run.Frame.of_match r hpre hF hm hwf rfl (by decide)
  have keep : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 4776 → BytesAt m.dmem (r.off o) bs →
      BytesAt st.data.dmem (r.off o) bs := fun ho hb ↦
    r.bytesAt_kept hpre hm hwf ho hb (by simp [Run.noWriteIn])
  have hI' : r.Inputs st.data :=
    ⟨keep (by rw [r.hpk]; decide) hI.1, keep (by rw [length_sigMem]; decide) hI.2⟩
  have hlH : (Keccak.hashBytes (r.nodeIn cur z)).length = 32 := by
    simp [Keccak.hashBytes, digestBytes, length_wordBytes]
  have hnode : wordsBytes [UInt64.ofBitVec (reg st.data .rcx), UInt64.ofBitVec (reg st.data .rdx)] =
      r.foldStep cur z := by
    rw [show reg st.data .rcx = _ from hm.regs .rcx _ rfl,
      show reg st.data .rdx = _ from hm.regs .rdx _ rfl, foldStep_eq]
    exact words_load hout (by rw [hlH]; decide)
  have g1 : Run.RegIs st.data .rbx (BitVec.ofNat 64 (z + 1)) := regIs_reg hm rfl g.1
  have hpc' := pc_cond hpc
  rw [eval_loop hz g.1] at hpc'
  by_cases hz1 : z + 1 = 32
  · simp only [hz1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (Or.inr ⟨hz1, hpc'.trans (by rw [b68_next]), hF', hI', hnode⟩)
  · simp only [hz1, decide_false, Bool.not_false, ↓reduceIte] at hpc'
    refine .done _ (Or.inl ⟨by omega, hpc'.trans (labelAt r hp b62_in_code rfl), by omega, hF', hI',
      hnode, (hm.regs .rax _ rfl).trans g.1, g1, regIs_reg hm rfl g.2.2.1,
      (hm.regs .r13 _ rfl).trans (eval_r13 g.2.1), regIs_reg hm rfl g.2.2.2.1,
      regIs_reg hm rfl g.2.2.2.2.1, regIs_reg hm rfl g.2.2.2.2.2⟩)

/-- **`b69` and the epilogue**: RCX and RDX compared with the key's root at `80`, returned. -/
theorem cmp (hp : Placed code r.k) (hpre : r.Pre) {node : List UInt8} {m : MachineData}
    (h : AtCmp r node m) :
    Eventually (step1 Host.exe) (r.Done (node == r.pk.merkleRoot)) ⟨m, r.pc b69Offset⟩ := by
  obtain ⟨hF, hI, hnode⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm0 : Match (r.env m (fun _ ↦ 0) 0) tailS m :=
    r.match_frame hpre hF trivial trivial trivial trivial
  refine blk r hp b69_in_code (List.cons_ne_nil _ _) run_b69 hwf (fun _ h ↦ nomatch h) hm0
    fun st hm hpc ↦ ?_
  have hF' := Run.Frame.of_match r hpre hF hm hwf rfl (by decide)
  have hroot : r.pk.merkleRoot =
      wordBytes (UInt64.ofBitVec ((r.env m (fun _ ↦ 0) 0).load 0 80 8)) ++
        wordBytes (UInt64.ofBitVec ((r.env m (fun _ ↦ 0) 0).load 0 88 8)) := by
    have := words_load (vars := fun _ ↦ 0) (ret := 0) hI.1 (by rw [r.hpk]; decide)
    simp only [wordsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
    rw [this]
    rfl
  have hv : (node == r.pk.merkleRoot) = decide (reg m .rcx = (r.env m (fun _ ↦ 0) 0).load 0 80 8 ∧
      reg m .rdx = (r.env m (fun _ ↦ 0) 0).load 0 88 8) := by
    rw [← hnode, hroot, words2_beq]
  have hrax : reg st.data .rax = if node == r.pk.merkleRoot then 1 else 0 := by
    rw [show reg st.data .rax = _ from hm.regs .rax _ rfl, hv]
    simp only [Sym.eval, SBool.eval, eval_cmp, eval_ret]
    rfl
  exact pc_at (hpc.trans (labelAt r hp b52_in_code rfl)) (done_of_epilogue r hp hpre st.data hF' hrax)

/-! ## The fold -/

/-- **A level**: from `b62` at level `z`, on to the next level at `b62` or, after the last, to
`b69`. -/
theorem level (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {z : Nat} {cur : List UInt8}
    {m : MachineData} (h : r.AtFold z cur m) :
    Eventually (step1 Host.exe) (fun st ↦
      (z + 1 < 32 ∧ st.pc = r.pc b62Offset ∧ r.AtFold (z + 1) (r.foldStep cur z) st.data) ∨
        (z + 1 = 32 ∧ st.pc = r.pc b69Offset ∧ AtCmp r (r.foldStep cur z) st.data))
      ⟨m, r.pc b62Offset⟩ :=
  Eventually.bind (head hp hc hpre h) fun _ h₁ ↦ pc_at h₁.1 <|
    Eventually.bind (hash hp hc hpre h₁.2) fun _ h₂ ↦ pc_at h₂.1 (tail hp hpre h₂.2)

/-- **The levels left**: from `b62` at level `z` with the fold after `z` levels, to `b69` with
the fold after all 32. -/
theorem loop (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) (leaf : List UInt8) :
    ∀ n z, z + n = 32 → ∀ m, r.AtFold z (r.foldUpTo leaf z) m →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b69Offset ∧
        AtCmp r (r.foldUpTo leaf 32) st.data) ⟨m, r.pc b62Offset⟩
  | 0, _, hn, _, h => absurd h.1 (by omega)
  | n + 1, z, hn, m, h =>
    Eventually.bind (level hp hc hpre h) fun st h' ↦ by
      rw [← foldUpTo_succ] at h'
      rcases h' with ⟨-, hpc, h'⟩ | ⟨hz1, hpc, h'⟩
      · exact pc_at hpc (loop hp hc hpre leaf n (z + 1) (by omega) st.data h')
      · rw [hz1] at h'
        exact .done _ ⟨hpc, h'⟩

end

end NativeRustcX64.XmssVerifyProof.Fold

namespace NativeRustcX64.XmssVerifyProof

open Fold in
/-- **Region 6, the fold**: from `b62` at level `0` with the leaf, the machine returns the
comparison of the root with the key's. -/
public theorem fold_spec [Host] : FoldSpec := by
  intro leaf r hp hc hpre m h
  beta_reduce
  rw [root_eq]
  exact Eventually.bind (loop hp hc hpre leaf 32 0 rfl m h) fun _ h' ↦ pc_at h'.1 (cmp hp hpre h'.2)

end NativeRustcX64.XmssVerifyProof
