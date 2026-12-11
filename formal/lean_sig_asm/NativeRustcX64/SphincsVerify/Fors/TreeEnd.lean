module

public import NativeRustcX64.SphincsVerify.Fors.TreeLvlD
public import NativeRustcX64.SphincsVerify.Fors.TreeWin

/-!
# A tree's end and the tree's statement (x86-64)

The levels' induction (`levels`: `AtNode r c z` at `b38` to `AtTail r c` at `b67`), the root's
store at `6464 + 18 c` (`tree_end`: `b67`, in the frame with the root's window) and the loop's
test, and **`tree_spec`**.
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
  Native.Keccak
open NativeRustcX64.Sphincs.SphincsVerify

public section

variable [Host] {r : Run}

/-- **The levels**: from `AtNode r c z`, the tail at `b67`. -/
theorem levels (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} :
    ∀ n z, z + n = 10 → ∀ m, AtNode r c z m →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b67Offset ∧ AtTail r c st.data)
        ⟨m, r.pc b38Offset⟩ := by
  intro n
  induction n with
  | zero => intro z hn m h; exact absurd h.hz (by omega)
  | succ n ih =>
    intro z hn m h
    exact node_head hp hc hpre h fun m₁ h₁ ↦ node_fill hp hc hpre h₁ fun m₂ h₂ ↦
      node_hash hp hc hpre h₂ fun m₃ h₃ ↦ node_end hp hpre h₃
        (fun m' h' ↦ ih (z + 1) (by omega) m' h') (fun _ m' h' ↦ .done _ ⟨rfl, h'⟩)

omit [Host] in
theorem b67_infix :
    (b67.take 11).IsInfixAt Sphincs.SphincsVerify.code b67Offset ∧
      (b67.drop 11).IsInfixAt Sphincs.SphincsVerify.code (b67Offset + (b67.take 11).length) := by
  have := b67_in_code
  rw [← List.take_append_drop 11 b67] at this
  exact this.append

omit [Host] in
theorem eval_rootSym (r : Run) (c : Nat) (x : BitVec 64) (hx : x = BitVec.ofNat 64 c) :
    BinOp.apply .add .W64 (r.base + BitVec.ofInt 64 0) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8))) (BitVec.ofNat 64 2)) =
      r.off (6464 + 18 * c) + BitVec.ofInt 64 (-6464) := by
  subst hx
  simp only [BinOp.apply, low_W64, ext_W64, Run.off]
  rw [show BitVec.ofInt 64 (-6464) = -(BitVec.ofNat 64 6464) by decide,
    show BitVec.ofInt 64 0 = 0#64 by decide,
    show BitVec.ofNat 64 (6464 + 18 * c) = BitVec.ofNat 64 6464 + BitVec.ofNat 64 18 * BitVec.ofNat 64 c by
      rw [BitVec.ofNat_add, BitVec.ofNat_mul]]
  generalize BitVec.ofNat 64 c = y
  show r.base + (0#64) + (y + y * (8#64)) * (2#64) = r.base + ((6464#64) + (18#64) * y) + -(6464#64)
  bv_omega

omit [Host] in
theorem noWriteW_of_ok {S : SState}
    (hS : S.mem.all (fun w ↦ (w.r == 0 && decide (2008 ≤ w.off) && decide (w.off + w.n ≤ 2018)) ||
      (w.r == 1 && decide (w.off + w.n ≤ 16)) || (w.r == 2 && decide (w.off + w.n ≤ 18))) = true)
    {o n : Nat} (h : o + n ≤ 2008 ∨ 2018 ≤ o) : noWriteW S o n = true := by
  simp only [noWriteW, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hS ⊢
  intro w hw
  rcases hS w hw with (⟨⟨h0, h1⟩, h2⟩ | h) | h
  · exact Or.inl (Or.inl ⟨h0, by omega⟩)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- **The root's store and the loop's test**: from `AtTail r c` at `b67`, the next tree's head at
`b32`, or after the last tree `AtRoots` at `b68`. -/
theorem tree_end (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre) {c : Nat}
    {m : MachineData} (h : AtTail r c m) {R : MachineState → Prop}
    (cont : c + 1 < 16 → ∀ m', r.AtTree (c + 1) m' → Eventually (step1 Host.exe) R ⟨m', r.pc b32Offset⟩)
    (cont' : c + 1 = 16 → ∀ m', r.AtRoots m' → Eventually (step1 Host.exe) R ⟨m', r.pc b68Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b67Offset⟩ := by
  obtain ⟨hF, hK, hR, hroot⟩ := h
  have hB := hK.1
  have hc16 := hB.hc
  have hrl := r.length_forsRoots c
  have hl18 := r.length_forsRoot c
  have hlw := NativeRustc.length_wordBytes
  have hwf := wfW r hpre hF.2.2.2 (n0 := 6464) (o2 := 6464 + 18 * c) (by omega) (by omega)
    (fun _ ↦ 0) 0
  have hl784 : (envW r 6464 (6464 + 18 * c) m (fun _ ↦ 0) 0).load 0 784 8 = BitVec.ofNat 64 c :=
    env_load_word rfl hK.2.c784
  have hm : Match (envW r 6464 (6464 + 18 * c) m (fun _ ↦ 0) 0) sRoot m :=
    matchW r hF (known := []) (bounds := [(cntS, 16)]) (aliases := [(rootSym, 2, -6464)])
      trivial ⟨by
        show ((envW r 6464 (6464 + 18 * c) m (fun _ ↦ 0) 0).load 0 784 8).toNat < 16
        rw [hl784, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hc16, trivial⟩
      ⟨by
        show BinOp.apply .add .W64 (r.base + BitVec.ofInt 64 0) (BinOp.apply .mul .W64
          (BinOp.apply .add .W64 ((envW r 6464 (6464 + 18 * c) m (fun _ ↦ 0) 0).load 0 784 8)
            (BinOp.apply .mul .W64 ((envW r 6464 (6464 + 18 * c) m (fun _ ↦ 0) 0).load 0 784 8)
            (BitVec.ofNat 64 8))) (BitVec.ofNat 64 2)) = r.off (6464 + 18 * c) + BitVec.ofInt 64 (-6464)
        exact eval_rootSym r c _ hl784, trivial⟩
  refine blk r hp b67_infix.1 (by decide) run_b67a hwf (fun _ h ↦ nomatch h) hm fun st₁ hm₁ hpc₁ ↦ ?_
  refine pc_at hpc₁ ?_
  have hF₁ : r.Frame st₁.data := frame_of_matchW r hpre hF (by omega) (by omega) hm₁ hwf rfl
    (by decide +kernel)
  have keptW : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 14392 →
      (o + bs.length ≤ 6464 + 18 * c ∨ 6464 + 18 * c + 18 ≤ o) → (o + bs.length ≤ 2008 ∨ 2018 ≤ o) →
      BytesAt m.dmem (r.off o) bs → BytesAt st₁.data.dmem (r.off o) bs :=
    fun ho hd hn h ↦ bytesAt_keptW r hpre (by omega) hm₁ hwf ho hd h (noWriteW_of_ok (by decide +kernel) hn)
  -- the root stored
  have hroot₁ : BytesAt st₁.data.dmem (r.off (6464 + 18 * c)) (r.forsRoot c) := by
    have h16 := BytesAt.slice hroot 16 2
    rw [Run.off_add, List.take_of_length_le (by simp [hl18])] at h16
    have := copy18w hm₁ (j := 2) (b := r.off (6464 + 18 * c)) (sz := 18) (o := 0) rfl (by decide)
      (v1 := .load 0 5168 8) (v2 := .load 0 5176 8) (v3 := st2 (.load 0 5184 2))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (X := r.forsRoot c) hl18 ?_ ?_ ?_
    · simpa using this
    · exact bytes_frameLoad (env := envW r 6464 (6464 + 18 * c) m (fun _ ↦ 0) 0) (o0 := 5168) hroot
        (d := 0) (n := 8) (by omega) (by omega)
    · exact bytes_frameLoad (env := envW r 6464 (6464 + 18 * c) m (fun _ ↦ 0) 0) (o0 := 5168) hroot
        (d := 8) (n := 8) (by omega) (by omega)
    · show (List.range 2).map (byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32
        ((envW r 6464 (6464 + 18 * c) m (fun _ ↦ 0) 0).load 0 5184 2)))) = _
      rw [← bytes_load (env := envW r 6464 (6464 + 18 * c) m (fun _ ↦ 0) 0) (k := 0) (o := 5184) (n := 2)
        h16 (by simp [hl18]) (by decide)]
      apply List.map_congr_left
      intro t ht
      exact bytes_tz .W16 (by decide) _ (by simpa using List.mem_range.mp ht)
  have hroots₁ : BytesAt st₁.data.dmem (r.off 6464) (r.forsRoots (c + 1)) := by
    rw [Run.forsRoots_succ]
    exact BytesAt.cat (keptW (by rw [hrl]; omega) (Or.inl (by rw [hrl])) (Or.inr (by omega))
      hB.roots) hroot₁ (by rw [hrl])
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (c + 1) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add]
  have hrdi : Run.RegIs st₁.data .rdi (BitVec.ofNat 64 (c + 1)) := by
    unfold Run.RegIs reg
    rw [hm₁.regs .rdi _ rfl]
    show BinOp.apply .add .W64 ((envW r 6464 (6464 + 18 * c) m (fun _ ↦ 0) 0).load 0 784 8) (BitVec.ofNat 64 1) = _
    rw [hl784, e1]
  have hR₁ : HR r st₁.data :=
    ⟨regIs_reg hm₁ rfl hR.r12, regIs_reg hm₁ rfl hR.r13, regIs_reg hm₁ rfl hR.r14, regIs_reg hm₁ rfl hR.r15,
      word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
        (regIs_reg hm₁ rfl (v := reg m .rbx) rfl) hR.rbx,
      word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
        (regIs_reg hm₁ rfl (v := reg m .rbp) rfl) hR.rbp⟩
  -- the loop's test
  have hwf₁ := r.frame_wf hpre hF₁.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b67_infix.2 (by decide) run_b67b hwf₁ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₁ (k := []) trivial trivial) fun st₂ hm₂ hpc₂ ↦ ?_
  have hF₂ : r.Frame st₂.data := Run.Frame.of_match r hpre hF₁ hm₂ hwf₁ rfl (by decide +kernel)
  have hk₂ : KeptBy r _ st₁.data st₂.data := keptBy_of_match hpre hm₂ hwf₁
  have kp : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 14392 →
      (o + bs.length ≤ 6464 + 18 * c ∨ 6464 + 18 * c + 18 ≤ o) → (o + bs.length ≤ 2008 ∨ 2018 ≤ o) →
      BytesAt m.dmem (r.off o) bs → BytesAt st₂.data.dmem (r.off o) bs :=
    fun ho hd hn h ↦ hk₂ ho (by simp [Run.noWriteIn]) (keptW ho hd hn h)
  have e2 : (BitVec.ofNat 64 (c + 1) == BitVec.ofNat 64 16) = decide (c + 1 = 16) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · intro h; rw [h]
  have key : st₂.pc = if c + 1 = 16 then r.pc b68Offset else Labels.label ".LSphincsVerify_5" := by
    rw [pc_cond hpc₂]
    show (if (!(CmpOp.apply .eq .W64 (st₁.data.regs.get64 .rdi) (BitVec.ofNat 64 16))) = true then
      Labels.label ".LSphincsVerify_5" else r.pc (b67Offset + (b67.take 11).length + (b67.drop 11).length)) = _
    rw [show st₁.data.regs.get64 .rdi = BitVec.ofNat 64 (c + 1) from hrdi]
    show (if (!(BitVec.ofNat 64 (c + 1) == BitVec.ofNat 64 16)) = true then _ else _) = _
    rw [e2]
    by_cases h : c + 1 = 16
    · simp only [h, decide_true, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
      rfl
    · simp [h]
  have gR : HR r st₂.data :=
    ⟨regIs_reg hm₂ rfl hR₁.r12, regIs_reg hm₂ rfl hR₁.r13, regIs_reg hm₂ rfl hR₁.r14, regIs_reg hm₂ rfl hR₁.r15,
      word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
        (regIs_reg hm₂ rfl (v := reg st₁.data .rbx) rfl) hR₁.rbx,
      word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
        (regIs_reg hm₂ rfl (v := reg st₁.data .rbp) rfl) hR₁.rbp⟩
  have hl4 := length_be32' (r.key 0).leaf
  have hl8 := length_be64' (r.key 0).tree
  have hpk : r.pkB.length = 36 := r.hpk
  have hsl := r.length_sig
  have hll := length_leavesBytes r
  have hli := hlw r.idx
  have hinp : r.Inputs st₂.data := ⟨kp (by omega) (Or.inl (by omega)) (Or.inl (by omega)) hB.inputs.1,
    kp (by omega) (Or.inr (by omega)) (Or.inr (by omega)) hB.inputs.2⟩
  have hsp : r.Spills st₂.data := Spills.of_kept' hB.spills
    (fun hl ho h ↦ kp hl (Or.inl (by omega)) (Or.inl (by omega)) h)
  have hroots₂ : BytesAt st₂.data.dmem (r.off 6464) (r.forsRoots (c + 1)) :=
    hk₂ (by rw [r.length_forsRoots]; omega) (by simp [Run.noWriteIn]) hroots₁
  by_cases h : c + 1 = 16
  · simp only [h, ↓reduceIte] at key
    refine pc_at key (cont' h _ ⟨hF₂, hinp, gR.rbx, gR.rbp, ?_, hsp⟩)
    rw [← h]; exact hroots₂
  · simp only [h, ↓reduceIte] at key
    rw [labelAt r hp b32_in_code rfl] at key
    refine pc_at key (cont (by omega) _ ⟨by omega, hF₂, hinp, regIs_reg hm₂ rfl hrdi, gR.r13, gR.r15, gR.r14,
      gR.r12, gR.rbx, gR.rbp,
      kp (by omega) (Or.inl (by omega)) (Or.inl (by omega)) hB.w816,
      kp (by omega) (Or.inl (by omega)) (Or.inl (by omega)) hB.w780,
      kp (by omega) (Or.inr (by omega)) (Or.inr (by omega)) hB.idx,
      kp (by omega) (Or.inr (by omega)) (Or.inr (by omega)) hB.leaves, hsp, hroots₂⟩)

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree

namespace NativeRustcX64.SphincsVerifyProof

/-- **One FORS tree**: from `b32` of tree `c` (`AtTree`), the next tree's `b32`, or after the last
tree `AtRoots` at `b68`. -/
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
