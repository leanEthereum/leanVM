module

public import NativeRustcX64.SphincsVerify.Fors.TreeLvlD
public import NativeRustcX64.SphincsVerify.Fors.TreeWin

/-!
# A tree's end and the tree's statement (x86-64)

The levels' induction (`levels`: `AtNode r c z` at `b50` to `AtTail r c` at `b80`), the root's
store at `11408 + 18 c` (`tree_end`: `b80`, in the frame with the root's window) and the loop's
test, and **`tree_spec`**.
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
  Native.Keccak
open NativeRustcX64.Sphincs.SphincsVerify

public section

variable [Host] {r : Run}

/-- **The levels**: from `AtNode r c z`, the tail at `b80`. -/
theorem levels (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} :
    ∀ n z, z + n = 10 → ∀ m, AtNode r c z m →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b80Offset ∧ AtTail r c st.data)
        ⟨m, r.pc b50Offset⟩ := by
  intro n
  induction n with
  | zero => intro z hn m h; exact absurd h.hz (by omega)
  | succ n ih =>
    intro z hn m h
    exact node_head hp hc hpre h fun m₁ h₁ ↦ node_fill hp hc hpre h₁ fun m₂ h₂ ↦
      node_hash hp hc hpre h₂ fun m₃ h₃ ↦ node_end hp hpre h₃
        (fun m' h' ↦ ih (z + 1) (by omega) m' h') (fun _ m' h' ↦ .done _ ⟨rfl, h'⟩)

omit [Host] in
theorem b80_infix :
    (b80.take 10).IsInfixAt Sphincs.SphincsVerify.code b80Offset ∧
      (b80.drop 10).IsInfixAt Sphincs.SphincsVerify.code (b80Offset + (b80.take 10).length) := by
  have := b80_in_code
  rw [← List.take_append_drop 10 b80] at this
  exact this.append

omit [Host] in
theorem eval_rootSym (r : Run) (c : Nat) (x : BitVec 64) (hx : x = BitVec.ofNat 64 c) :
    BinOp.apply .add .W64 (r.base + BitVec.ofInt 64 0) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8))) (BitVec.ofNat 64 2)) =
      r.off (11408 + 18 * c) + BitVec.ofInt 64 (-11408) := by
  subst hx
  simp only [BinOp.apply, low_W64, ext_W64, Run.off]
  rw [show BitVec.ofInt 64 (-11408) = -(BitVec.ofNat 64 11408) by decide,
    show BitVec.ofInt 64 0 = 0#64 by decide,
    show BitVec.ofNat 64 (11408 + 18 * c) = BitVec.ofNat 64 11408 + BitVec.ofNat 64 18 * BitVec.ofNat 64 c by
      rw [BitVec.ofNat_add, BitVec.ofNat_mul]]
  generalize BitVec.ofNat 64 c = y
  show r.base + (0#64) + (y + y * (8#64)) * (2#64) = r.base + ((11408#64) + (18#64) * y) + -(11408#64)
  bv_omega

omit [Host] in
theorem noWriteW_of_ok {S : SState}
    (hS : S.mem.all (fun w ↦ (w.r == 0 && decide (3280 ≤ w.off) && decide (w.off + w.n ≤ 3290)) ||
      (w.r == 1 && decide (w.off + w.n ≤ 16)) || (w.r == 2 && decide (w.off + w.n ≤ 18))) = true)
    {o n : Nat} (h : o + n ≤ 3280 ∨ 3290 ≤ o) : noWriteW S o n = true := by
  simp only [noWriteW, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hS ⊢
  intro w hw
  rcases hS w hw with (⟨⟨h0, h1⟩, h2⟩ | h) | h
  · exact Or.inl (Or.inl ⟨h0, by omega⟩)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- **The root's store and the loop's test**: from `AtTail r c` at `b80`, the next tree's head at
`b44`, or after the last tree `AtRoots` at `b81`. -/
theorem tree_end (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre) {c : Nat}
    {m : MachineData} (h : AtTail r c m) {R : MachineState → Prop}
    (cont : c + 1 < 28 → ∀ m', r.AtTree (c + 1) m' → Eventually (step1 Host.exe) R ⟨m', r.pc b44Offset⟩)
    (cont' : c + 1 = 28 → ∀ m', r.AtRoots m' → Eventually (step1 Host.exe) R ⟨m', r.pc b81Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b80Offset⟩ := by
  obtain ⟨hF, hK, h13, h12, hbp, h15, h14, hroot⟩ := h
  have hB := hK.1.1
  have hc28 := hB.hc
  have hrl := length_forsRoots r (c := c) (by omega)
  have hl18 := length_forsRoot r hc28
  have hlw := NativeRustc.length_wordBytes
  have h13' : m.regs.get64 .r13 = BitVec.ofNat 64 c := h13
  have hwf := wfW r hpre hF.2.2.2 (n0 := 11408) (o2 := 11408 + 18 * c) (by omega) (by omega)
    (fun _ ↦ 0) 0
  have hm : Match (envW r 11408 (11408 + 18 * c) m (fun _ ↦ 0) 0) sRoot m :=
    matchW r hF (known := []) (bounds := [(.reg .r13, 28)]) (aliases := [(rootSym, 2, -11408)])
      trivial ⟨by
        show (m.regs.get64 .r13).toNat < 28
        rw [h13', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [Width.bits]; omega)]
        exact hc28, trivial⟩
      ⟨by
        show BinOp.apply .add .W64 (r.base + BitVec.ofInt 64 0) (BinOp.apply .mul .W64
          (BinOp.apply .add .W64 (m.regs.get64 .r13) (BinOp.apply .mul .W64 (m.regs.get64 .r13)
            (BitVec.ofNat 64 8))) (BitVec.ofNat 64 2)) = r.off (11408 + 18 * c) + BitVec.ofInt 64 (-11408)
        exact eval_rootSym r c _ h13', trivial⟩
  refine blk r hp b80_infix.1 (by decide) run_b80a hwf (fun _ h ↦ nomatch h) hm fun st₁ hm₁ hpc₁ ↦ ?_
  refine pc_at hpc₁ ?_
  have hF₁ : r.Frame st₁.data := frame_of_matchW r hpre hF (by omega) (by omega) hm₁ hwf rfl
    (by decide +kernel)
  have keptW : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 25784 →
      (o + bs.length ≤ 11408 + 18 * c ∨ 11408 + 18 * c + 18 ≤ o) → (o + bs.length ≤ 3280 ∨ 3290 ≤ o) →
      BytesAt m.dmem (r.off o) bs → BytesAt st₁.data.dmem (r.off o) bs :=
    fun ho hd hn h ↦ bytesAt_keptW r hpre (by omega) hm₁ hwf ho hd h (noWriteW_of_ok (by decide +kernel) hn)
  -- the root stored
  have hroot₁ : BytesAt st₁.data.dmem (r.off (11408 + 18 * c)) (r.forsRoot c) := by
    have h16 := BytesAt.slice hroot 16 2
    rw [Run.off_add, List.take_of_length_le (by simp [hl18])] at h16
    have := copy18w hm₁ (j := 2) (b := r.off (11408 + 18 * c)) (sz := 18) (o := 0) rfl (by decide)
      (v1 := .load 0 8816 8) (v2 := .load 0 8824 8) (v3 := st2 (.load 0 8832 2))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (X := r.forsRoot c) hl18 ?_ ?_ ?_
    · simpa using this
    · exact bytes_frameLoad (env := envW r 11408 (11408 + 18 * c) m (fun _ ↦ 0) 0) (o0 := 8816) hroot
        (d := 0) (n := 8) (by omega) (by omega)
    · exact bytes_frameLoad (env := envW r 11408 (11408 + 18 * c) m (fun _ ↦ 0) 0) (o0 := 8816) hroot
        (d := 8) (n := 8) (by omega) (by omega)
    · show (List.range 2).map (byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32
        ((envW r 11408 (11408 + 18 * c) m (fun _ ↦ 0) 0).load 0 8832 2)))) = _
      rw [← bytes_load (env := envW r 11408 (11408 + 18 * c) m (fun _ ↦ 0) 0) (k := 0) (o := 8832) (n := 2)
        h16 (by simp [hl18]) (by decide)]
      apply List.map_congr_left
      intro t ht
      exact bytes_tz .W16 (by decide) _ (by simpa using List.mem_range.mp ht)
  have hroots₁ : BytesAt st₁.data.dmem (r.off 11408) (r.forsRoots (c + 1)) := by
    rw [forsRoots_succ]
    exact BytesAt.cat (keptW (by rw [hrl]; omega) (Or.inl (by rw [hrl])) (Or.inr (by omega))
      hB.roots) hroot₁ (by rw [hrl])
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (c + 1) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add]
  have hr13 : Run.RegIs st₁.data .r13 (BitVec.ofNat 64 (c + 1)) := by
    unfold Run.RegIs reg
    rw [hm₁.regs .r13 _ rfl]
    show BinOp.apply .add .W64 (m.regs.get64 .r13) (BitVec.ofNat 64 1) = _
    rw [h13', e1]
  have hr12 : wordBytes (UInt64.ofBitVec (reg st₁.data .r12)) = be64 (r.key 0).tree :=
    word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
      (regIs_reg hm₁ rfl (v := reg m .r12) rfl) h12
  have hrbp : wordBytes (UInt64.ofBitVec (reg st₁.data .rbp)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] :=
    word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
      (regIs_reg hm₁ rfl (v := reg m .rbp) rfl) hbp
  have hr15 := regIs_reg hm₁ rfl h15
  have hr14 := regIs_reg hm₁ rfl h14
  -- the loop's test
  have hwf₁ := r.frame_wf hpre hF₁.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b80_infix.2 (by decide) run_b80b hwf₁ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₁ (k := []) trivial trivial) fun st₂ hm₂ hpc₂ ↦ ?_
  have hF₂ : r.Frame st₂.data := Run.Frame.of_match r hpre hF₁ hm₂ hwf₁ rfl (by decide +kernel)
  have hk₂ : KeptBy r _ st₁.data st₂.data := keptBy_of_match hpre hm₂ hwf₁
  have kp : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 25784 →
      (o + bs.length ≤ 11408 + 18 * c ∨ 11408 + 18 * c + 18 ≤ o) → (o + bs.length ≤ 3280 ∨ 3290 ≤ o) →
      BytesAt m.dmem (r.off o) bs → BytesAt st₂.data.dmem (r.off o) bs :=
    fun ho hd hn h ↦ hk₂ ho (by simp [Run.noWriteIn]) (keptW ho hd hn h)
  have e2 : (BitVec.ofNat 64 (c + 1) == BitVec.ofNat 64 28) = decide (c + 1 = 28) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · intro h; rw [h]
  have key : st₂.pc = if c + 1 = 28 then r.pc b81Offset else Labels.label ".LSphincsVerify_11" := by
    rw [pc_cond hpc₂]
    show (if (!(CmpOp.apply .eq .W64 (st₁.data.regs.get64 .r13) (BitVec.ofNat 64 28))) = true then
      Labels.label ".LSphincsVerify_11" else r.pc (b80Offset + (b80.take 10).length + (b80.drop 10).length)) = _
    rw [show st₁.data.regs.get64 .r13 = BitVec.ofNat 64 (c + 1) from hr13]
    show (if (!(BitVec.ofNat 64 (c + 1) == BitVec.ofNat 64 28)) = true then _ else _) = _
    rw [e2]
    by_cases h : c + 1 = 28
    · simp only [h, decide_true, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
      rfl
    · simp [h]
  have g13 := regIs_reg hm₂ rfl hr13
  have g12 := word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
    (regIs_reg hm₂ rfl (v := reg st₁.data .r12) rfl) hr12
  have gbp := word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
    (regIs_reg hm₂ rfl (v := reg st₁.data .rbp) rfl) hrbp
  have g14 := regIs_reg hm₂ rfl hr14
  have g15 := regIs_reg hm₂ rfl hr15
  have hl4 := length_be32' (r.key 0).leaf
  have hl8 := length_be64' (r.key 0).tree
  have hpk : r.pkB.length = 36 := r.hpk
  have hsl := length_sigImage r
  have hll := length_leavesBytes r
  have hli := hlw r.idx
  have hinp : r.Inputs st₂.data := ⟨kp (by omega) (Or.inl (by omega)) (Or.inl (by omega)) hB.inputs.1,
    kp (by omega) (Or.inr (by omega)) (Or.inr (by omega)) hB.inputs.2⟩
  have hsp : r.Spills st₂.data := Spills.of_kept' hB.spills
    (fun hl ho h ↦ kp hl (Or.inl (by omega)) (Or.inl (by omega)) h)
  have hroots₂ : BytesAt st₂.data.dmem (r.off 11408) (r.forsRoots (c + 1)) :=
    hk₂ (by rw [length_forsRoots r (by omega)]; omega) (by simp [Run.noWriteIn]) hroots₁
  by_cases h : c + 1 = 28
  · simp only [h, ↓reduceIte] at key
    refine pc_at key (cont' h _ ⟨hF₂, hinp, g12, gbp, ?_, hsp⟩)
    rw [← h]; exact hroots₂
  · simp only [h, ↓reduceIte] at key
    rw [labelAt r hp b44_in_code rfl] at key
    refine pc_at key (cont (by omega) _ ⟨by omega, hF₂, hinp, g13, regIs_ptr hm₂ rfl, regIs_label hm₂ rfl,
      g14, g15, g12, gbp, kp (by omega) (Or.inl (by omega)) (Or.inl (by omega)) hB.w168,
      kp (by omega) (Or.inl (by omega)) (Or.inl (by omega)) hB.w132,
      kp (by omega) (Or.inl (by omega)) (Or.inr (by omega)) hB.idx,
      kp (by omega) (Or.inl (by omega)) (Or.inr (by omega)) hB.leaves, hsp, hroots₂⟩)

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree

namespace NativeRustcX64.SphincsVerifyProof

/-- **One FORS tree**: from `b44` of tree `c` (`AtTree`), the next tree's `b44`, or after the last
tree `AtRoots` at `b81`. -/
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
