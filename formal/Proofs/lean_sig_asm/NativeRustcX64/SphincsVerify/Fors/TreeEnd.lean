module

public import NativeRustcX64.SphincsVerify.Fors.TreeLvlD
public import NativeRustcX64.SphincsVerify.Fors.TreeWin

/-!
# A tree's end and the tree's statement (x86-64)

The levels' induction (`levels`: `AtNode r c z` at `b40` to `AtTail r c` at `b69`), the root's
store at `8344 + 20 c` (`tree_end`: `b69`, in the frame with the root's window) and the loop's
test, and **`tree_spec`**.
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
  Native.Keccak
open NativeRustcX64.Sphincs.SphincsVerify

public section

variable [Host] {r : Run}

/-- **The levels**: from `AtNode r c z`, the tail at `b69`. -/
theorem levels (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} :
    ∀ n z, z + n = 10 → ∀ m, AtNode r c z m →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b69Offset ∧ AtTail r c st.data)
        ⟨m, r.pc b40Offset⟩ := by
  intro n
  induction n with
  | zero => intro z hn m h; exact absurd h.hz (by omega)
  | succ n ih =>
    intro z hn m h
    exact node_head hp hc hpre h fun m₁ h₁ ↦ node_fill hp hc hpre h₁ fun m₂ h₂ ↦
      node_hash hp hc hpre h₂ fun m₃ h₃ ↦ node_end hp hpre h₃
        (fun m' h' ↦ ih (z + 1) (by omega) m' h') (fun _ m' h' ↦ .done _ ⟨rfl, h'⟩)

omit [Host] in
theorem b69_infix :
    (b69.take 5).IsInfixAt Sphincs.SphincsVerify.code b69Offset ∧
      ((b69.drop 5).take 5).IsInfixAt Sphincs.SphincsVerify.code (b69Offset + (b69.take 5).length) ∧
      (b69.drop 10).IsInfixAt Sphincs.SphincsVerify.code
        (b69Offset + (b69.take 5).length + ((b69.drop 5).take 5).length) := by
  have h := b69_in_code
  have e : b69 = b69.take 5 ++ ((b69.drop 5).take 5 ++ b69.drop 10) := by
    have : b69.drop 10 = (b69.drop 5).drop 5 := by rw [List.drop_drop]
    rw [this, List.take_append_drop, List.take_append_drop]
  rw [e] at h
  obtain ⟨h1, h2⟩ := h.append
  obtain ⟨h2, h3⟩ := h2.append
  exact ⟨h1, h2, h3⟩

omit [Host] in
theorem eval_rootSym (r : Run) (c : Nat) (x : BitVec 64) (hx : x = BitVec.ofNat 64 c) :
    BinOp.apply .add .W64 (r.base + BitVec.ofInt 64 0) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 4))) (BitVec.ofNat 64 4)) =
      r.off (8344 + 20 * c) + BitVec.ofInt 64 (-8344) := by
  subst hx
  simp only [BinOp.apply, low_W64, ext_W64, Run.off]
  rw [show BitVec.ofInt 64 (-8344) = -(BitVec.ofNat 64 8344) by native_decide,
    show BitVec.ofInt 64 0 = 0#64 by native_decide,
    show BitVec.ofNat 64 (8344 + 20 * c) = BitVec.ofNat 64 8344 + BitVec.ofNat 64 20 * BitVec.ofNat 64 c by
      rw [BitVec.ofNat_add, BitVec.ofNat_mul]]
  generalize BitVec.ofNat 64 c = y
  show r.base + (0#64) + (y + y * (4#64)) * (4#64) = r.base + ((8344#64) + (20#64) * y) + -(8344#64)
  bv_omega

omit [Host] in
/-- A block whose literal writes are in `9952 .. 9964` (and below the frame's slots) keeps the
other bytes. -/
theorem noWriteIn_of_ok {S : SState}
    (hS : S.mem.all (fun w ↦ (w.r == 0 && decide (9952 ≤ w.off) && decide (w.off + w.n ≤ 9964)) ||
      (w.r == 1 && decide (w.off + w.n ≤ 16))) = true)
    {o n : Nat} (h : o + n ≤ 9952 ∨ 9964 ≤ o) : Run.noWriteIn S o n = true := by
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hS ⊢
  intro w hw
  rcases hS w hw with ⟨⟨h0, h1⟩, h2⟩ | h
  · exact Or.inl ⟨h0, by omega⟩
  · exact Or.inr h

omit [Host] in
/-- A block whose literal writes are in the window (region 2) and below the frame's slots keeps
every byte of the frame's first region. -/
theorem noWriteW_of_window {S : SState}
    (hS : S.mem.all (fun w ↦ (w.r == 1 && decide (w.off + w.n ≤ 16)) ||
      (w.r == 2 && decide (w.off + w.n ≤ 20))) = true) (o n : Nat) : noWriteW S o n = true := by
  simp only [noWriteW, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hS ⊢
  intro w hw
  rcases hS w hw with h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- **The root's store and the loop's test**: from `AtTail r c` at `b69`, the next tree's head at
`b34`, or after the last tree `AtRoots` at `b70`. -/
theorem tree_end (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre) {c : Nat}
    {m : MachineData} (h : AtTail r c m) {R : MachineState → Prop}
    (cont : c + 1 < 17 → ∀ m', r.AtTree (c + 1) m' → Eventually (step1 Host.exe) R ⟨m', r.pc b34Offset⟩)
    (cont' : c + 1 = 17 → ∀ m', r.AtRoots m' → Eventually (step1 Host.exe) R ⟨m', r.pc b70Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b69Offset⟩ := by
  obtain ⟨hF, hK, hR, hr10, hroot⟩ := h
  have hB := hK.1
  have hc16 := hB.hc
  have hrl := r.length_forsRoots c
  have hl18 := r.length_forsRoot c
  have hlw := NativeRustc.length_wordBytes
  -- the root's words into registers
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b69_infix.1 (by native_decide) run_b69a hwf (fun _ h ↦ nomatch h)
    (match_frameS hpre hF (k := []) trivial trivial) fun st₁ hm₁ hpc₁ ↦ ?_
  refine pc_at hpc₁ ?_
  have hF₁ : r.Frame st₁.data := Run.Frame.of_match r hpre hF hm₁ hwf rfl
    (frameWrites_of (by native_decide))
  have hk₁ : KeptBy r _ m st₁.data := keptBy_of_match hpre hm₁ hwf
  have hrcx : (List.range 8).map (byteOf (st₁.data.regs.get64 .rcx)) = (r.forsRoot c).take 8 := by
    rw [hm₁.regs .rcx _ rfl]
    simpa using bytes_frameLoad (env := r.env m (fun _ ↦ 0) 0) (o0 := 13688) hroot
      (d := 0) (n := 8) (by omega) (by omega)
  have hrdx : (List.range 8).map (byteOf (st₁.data.regs.get64 .rdx)) = ((r.forsRoot c).drop 8).take 8 := by
    rw [hm₁.regs .rdx _ rfl]
    exact bytes_frameLoad (env := r.env m (fun _ ↦ 0) 0) (o0 := 13688) hroot
      (d := 8) (n := 8) (by omega) (by omega)
  have hrax : (List.range 4).map (byteOf (st₁.data.regs.get64 .rax)) = (r.forsRoot c).drop 16 := by
    rw [hm₁.regs .rax _ rfl]
    have := bytes_frameLoad (env := r.env m (fun _ ↦ 0) 0) (o0 := 13688) hroot
      (d := 16) (n := 4) (by omega) (by omega)
    rwa [List.take_of_length_le (by simp [hl18])] at this
  have kA : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 16936 →
      (o + bs.length ≤ 9952 ∨ 9964 ≤ o) → BytesAt m.dmem (r.off o) bs →
      BytesAt st₁.data.dmem (r.off o) bs :=
    fun ho hn h ↦ hk₁ ho (noWriteIn_of_ok (by native_decide) hn) h
  have hR₁ : HR r c st₁.data :=
    ⟨regIs_reg hm₁ rfl hR.r15, regIs_reg hm₁ rfl hR.r12, regIs_reg hm₁ rfl hR.rbx, regIs_reg hm₁ rfl hR.r13,
      word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
        (regIs_reg hm₁ rfl (v := reg m .r14) rfl) hR.r14, regIs_reg hm₁ rfl hR.rbp⟩
  have hr10₁ : wordBytes (UInt64.ofBitVec (reg st₁.data .r10)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] :=
    word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
      (regIs_reg hm₁ rfl (v := reg m .r10) rfl) hr10
  have hr13₁ : st₁.data.regs.get64 .r13 = BitVec.ofNat 64 c := hR₁.r13
  -- the root's store
  have hwf₁ := wfW r hpre hF₁.2.2.2 (n0 := 8344) (o2 := 8344 + 20 * c) (by omega) (by omega)
    (fun _ ↦ 0) 0
  have hm : Match (envW r 8344 (8344 + 20 * c) st₁.data (fun _ ↦ 0) 0) sRoot st₁.data :=
    matchW r hF₁ (known := []) (bounds := [(cntS, 17)]) (aliases := [(rootSym, 2, -8344)])
      trivial ⟨by
        show (st₁.data.regs.get64 .r13).toNat < 17
        rw [hr13₁, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [Width.bits]; omega)]
        exact hc16, trivial⟩
      ⟨by
        show BinOp.apply .add .W64 (r.base + BitVec.ofInt 64 0) (BinOp.apply .mul .W64
          (BinOp.apply .add .W64 (st₁.data.regs.get64 .r13)
            (BinOp.apply .mul .W64 (st₁.data.regs.get64 .r13)
            (BitVec.ofNat 64 4))) (BitVec.ofNat 64 4)) = r.off (8344 + 20 * c) + BitVec.ofInt 64 (-8344)
        exact eval_rootSym r c _ hr13₁, trivial⟩
  refine blk r hp b69_infix.2.1 (by native_decide) run_b69b hwf₁ (fun _ h ↦ nomatch h) hm fun st₂ hm₂ hpc₂ ↦ ?_
  refine pc_at hpc₂ ?_
  have hF₂ : r.Frame st₂.data := frame_of_matchW r hpre hF₁ (by omega) (by omega) hm₂ hwf₁ rfl
    (by native_decide)
  have kB : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 16936 →
      (o + bs.length ≤ 8344 + 20 * c ∨ 8344 + 20 * c + 20 ≤ o) →
      BytesAt st₁.data.dmem (r.off o) bs → BytesAt st₂.data.dmem (r.off o) bs :=
    fun ho hd h ↦ bytesAt_keptW r hpre (by omega) hm₂ hwf₁ ho hd h
      (noWriteW_of_window (by native_decide) _ _)
  have hroot₂ : BytesAt st₂.data.dmem (r.off (8344 + 20 * c)) (r.forsRoot c) := by
    have := copy20w hm₂ (j := 2) (b := r.off (8344 + 20 * c)) (sz := 20) (o := 0) rfl (by native_decide)
      (v1 := .reg .rcx) (v2 := .reg .rdx) (v3 := .un .trunc .W32 (.reg .rax))
      (by native_decide) (by native_decide) (by native_decide) (X := r.forsRoot c) hl18 hrcx hrdx ?_
    · simpa using this
    · show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (st₁.data.regs.get64 .rax))) = _
      rw [bytes4_trunc]
      exact hrax
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (c + 1) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add]
  have hr13₂ : Run.RegIs st₂.data .r13 (BitVec.ofNat 64 (c + 1)) := by
    unfold Run.RegIs reg
    rw [hm₂.regs .r13 _ rfl]
    show BinOp.apply .add .W64 (st₁.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
    rw [hr13₁, e1]
  have hR₂ : HR r (c + 1) st₂.data :=
    ⟨regIs_reg hm₂ rfl hR₁.r15, regIs_reg hm₂ rfl hR₁.r12, regIs_reg hm₂ rfl hR₁.rbx, hr13₂,
      word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
        (regIs_reg hm₂ rfl (v := reg st₁.data .r14) rfl) hR₁.r14, regIs_reg hm₂ rfl hR₁.rbp⟩
  have hr10₂ : wordBytes (UInt64.ofBitVec (reg st₂.data .r10)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] :=
    word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
      (regIs_reg hm₂ rfl (v := reg st₁.data .r10) rfl) hr10₁
  -- the loop's test
  have hwf₂ := r.frame_wf hpre hF₂.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b69_infix.2.2 (by native_decide) run_b69c hwf₂ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₂ (k := []) trivial trivial) fun st₃ hm₃ hpc₃ ↦ ?_
  have hF₃ : r.Frame st₃.data := Run.Frame.of_match r hpre hF₂ hm₃ hwf₂ rfl (by native_decide)
  have hk₃ : KeptBy r _ st₂.data st₃.data := keptBy_of_match hpre hm₃ hwf₂
  have kp : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 16936 →
      (o + bs.length ≤ 8344 + 20 * c ∨ 8344 + 20 * c + 20 ≤ o) → (o + bs.length ≤ 9952 ∨ 9964 ≤ o) →
      BytesAt m.dmem (r.off o) bs → BytesAt st₃.data.dmem (r.off o) bs :=
    fun ho hd hn h ↦ hk₃ ho (by simp [Run.noWriteIn]) (kB ho hd (kA ho hn h))
  have e2 : (BitVec.ofNat 64 (c + 1) == BitVec.ofNat 64 17) = decide (c + 1 = 17) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · intro h; rw [h]
  have key : st₃.pc = if c + 1 = 17 then r.pc b70Offset else Labels.label ".LSphincsVerify_5" := by
    rw [pc_cond hpc₃]
    show (if (!(CmpOp.apply .eq .W64 (st₂.data.regs.get64 .r13) (BitVec.ofNat 64 17))) = true then
      Labels.label ".LSphincsVerify_5" else r.pc (b69Offset + (b69.take 5).length +
        ((b69.drop 5).take 5).length + (b69.drop 10).length)) = _
    rw [show st₂.data.regs.get64 .r13 = BitVec.ofNat 64 (c + 1) from hr13₂]
    show (if (!(BitVec.ofNat 64 (c + 1) == BitVec.ofNat 64 17)) = true then _ else _) = _
    rw [e2]
    by_cases h : c + 1 = 17
    · simp only [h, decide_true, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
      rfl
    · simp [h]
  have gR : HRx r (c + 1) (r.off 40) st₃.data :=
    ⟨regIs_reg hm₃ rfl hR₂.r15, regIs_reg hm₃ rfl hR₂.r12, regIs_ptr hm₃ (y := .rbx) rfl,
      regIs_reg hm₃ rfl hR₂.r13,
      word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
        (regIs_reg hm₃ rfl (v := reg st₂.data .r14) rfl) hR₂.r14, regIs_reg hm₃ rfl hR₂.rbp⟩
  have hr10₃ : wordBytes (UInt64.ofBitVec (reg st₃.data .r10)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] :=
    word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
      (regIs_reg hm₃ rfl (v := reg st₂.data .r10) rfl) hr10₂
  have hl4 := length_be32' (r.key 0).leaf
  have hl8 := length_be64' (r.key 0).tree
  have hpk : r.pkB.length = 40 := r.hpk
  have hsl := r.length_sig
  have hll := length_leavesBytes r
  have hli := hlw r.idx
  have hinp : r.Inputs st₃.data := ⟨kp (by omega) (by omega) (by omega) hB.inputs.1,
    kp (by omega) (by omega) (by omega) hB.inputs.2⟩
  have hsp : r.Spills st₃.data := Spills.of_kept' hB.spills
    (fun hl ho h ↦ kp hl (by omega) (by omega) h)
  have hroots₃ : BytesAt st₃.data.dmem (r.off 8344) (r.forsRoots (c + 1)) := by
    rw [Run.forsRoots_succ]
    exact BytesAt.cat (kp (by rw [hrl]; omega) (by rw [hrl]; omega) (by rw [hrl]; omega) hB.roots)
      (hk₃ (by rw [hl18]; omega) (by simp [Run.noWriteIn]) hroot₂) (by rw [hrl])
  by_cases h : c + 1 = 17
  · simp only [h, ↓reduceIte] at key
    refine pc_at key (cont' h _ ⟨hF₃, hinp, gR.r14, hr10₃, ?_, hsp⟩)
    rw [← h]; exact hroots₃
  · simp only [h, ↓reduceIte] at key
    rw [labelAt r hp b34_in_code rfl] at key
    refine pc_at key (cont (by omega) _ ⟨by omega, hF₃, hinp, gR.r13, gR.r12, gR.rbx,
      gR.r15, gR.rbp, gR.r14, hr10₃,
      kp (by omega) (by omega) (by omega) hB.w128,
      kp (by omega) (by omega) (by omega) hB.w92,
      kp (by omega) (by omega) (by omega) hB.leaves, hsp, hroots₃⟩)

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree

namespace NativeRustcX64.SphincsVerifyProof

/-- **One FORS tree**: from `b34` of tree `c` (`AtTree`), the next tree's `b34`, or after the last
tree `AtRoots` at `b70`. -/
public theorem tree_spec [Host] : TreeSpec := fun _ hp hc hpre _ _ h ↦
  Fors.Tree.tree_head hp hc hpre h fun m₁ h₁ ↦
    Eventually.bind (Fors.Tree.levels hp hc hpre 10 0 rfl m₁ h₁) fun _ ⟨hpc, hT⟩ ↦
      Fors.Tree.pc_at hpc (Fors.Tree.tree_end hp hpre hT
        (fun h' _ h'' ↦ .done _ (Or.inl ⟨h', rfl, h''⟩))
        (fun h' _ h'' ↦ .done _ (Or.inr ⟨h', rfl, h''⟩)))

/--
info: 'NativeRustcX64.SphincsVerifyProof.tree_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tree_spec

end NativeRustcX64.SphincsVerifyProof
