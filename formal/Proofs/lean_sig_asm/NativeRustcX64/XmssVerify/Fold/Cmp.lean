module

public import NativeRustcX64.XmssVerify.Fold.Hash

/-!
# The comparison with the key's root (x86-64)

`b59` to `b78` compare the node's bytes one by one with the key's root at `160`, each on to `b80`
(`Done false`) on a difference. Before block `60 + i` the first `i` bytes are equal and the others
in their places (`CmpAt i`, the places `cmpLocs` after `b59`, `nodeLocs` before); a block moves the
places it keeps (`movesFrom`) and compares byte `i` (`cmpStep`). After the 20 bytes, `b79` returns
`1` (`cmpLast`).
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **Before the comparison of byte `i`**: the frame, the inputs, the node's first `i` bytes the
root's, its others at the places `locs`. -/
def CmpAt (r : Run) (node : List UInt8) (locs : List Loc) (i : Nat) (m : MachineData) : Prop :=
  node.length = 20 ∧ r.Frame m ∧ r.Inputs m ∧ node.take i = r.pk.merkleRoot.take i ∧
    Holds r m locs node i

end

public section

/-- `cmpb`'s equality: the low bytes'. -/
theorem cmp_eq_W8 (x y : BitVec 64) : CmpOp.apply .eq .W8 x y = (byteOf x 0 == byteOf y 0) := by
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← UInt8.toNat_inj]
  simp [Sym.low, Width.bits, byteOf, UInt8.toNat_ofNat']

/-- One more byte equal. -/
theorem take_succ_eq {a b : List UInt8} {i : Nat} (ha : i < a.length) (hb : i < b.length)
    (h : a.take i = b.take i) (hi : a.getD i 0 = b.getD i 0) : a.take (i + 1) = b.take (i + 1) := by
  rw [List.take_add_one, List.take_add_one, h, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb, Option.getD_some] at hi
  rw [hi]

/-- A byte apart. -/
theorem ne_of_getD {a b : List UInt8} {i : Nat} (hi : a.getD i 0 ≠ b.getD i 0) : a ≠ b :=
  fun h ↦ hi (by rw [h])

variable [Host] {r : Run}

/-- **The comparison of byte `i`**: the block at `j` compares the byte at its place with the
root's (`160 + i`), on to `b80` if they differ, else on to `j'` with one more byte equal. -/
theorem cmpStep (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt code j) (hj : j + ds.length = j') {i : Nat} {locs : List Loc}
    {S' : SState}
    (hx : exec ds plainS = some (S', .cond (.not (.cmp .eq .W8 (srcSym (locs.getD i (.inl 0)))
      (.load 0 (160 + i) 1))) ".LXmssVerify_25"))
    (hi : i < 20) (hmv : movesFrom S' locs cmpLocs (i + 1) = true)
    (hw : Run.frameWrites S' && Run.noWriteIn S' 160 40 && Run.noWriteIn S' 4336 2264 = true)
    {node : List UInt8} {m : MachineData} (h : CmpAt r node locs i m)
    (k : ∀ m', CmpAt r node cmpLocs (i + 1) m' →
      Eventually (step1 Host.exe) (r.Done (node == r.pk.merkleRoot)) ⟨m', r.pc j'⟩)
    (hrsp : S'.reg .rsp = some (.ptr 0 0) := by rfl) :
    Eventually (step1 Host.exe) (r.Done (node == r.pk.merkleRoot)) ⟨m, r.pc j⟩ := by
  subst hj
  obtain ⟨hl, hF, hI, htake, hH⟩ := h
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨hw0, hw1⟩, hw2⟩ := hw
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm0 : Match (r.env m (fun _ ↦ 0) 0) plainS m :=
    r.match_frame hpre hF trivial trivial trivial trivial
  refine blk r hp hb (by rintro rfl; cases hx) hx hwf (fun _ h ↦ nomatch h) hm0
    fun st hm hpc ↦ ?_
  have hF' := Run.Frame.of_match r hpre hF hm hwf hrsp hw0
  have hI' : r.Inputs st.data :=
    ⟨r.bytesAt_kept hpre hm hwf (by rw [length_keyMem]; native_decide) hI.1
      (by rw [length_keyMem]; exact hw1),
      r.bytesAt_kept hpre hm hwf (by rw [length_sigMem]; native_decide) hI.2
        (by rw [length_sigMem]; exact hw2)⟩
  have hx0 := byteOf_srcSym (vars := fun _ ↦ 0) (ret := 0) (hH i le_rfl hi)
  have hy0 : byteOf ((Sym.load 0 (160 + i) 1).eval (r.env m (fun _ ↦ 0) 0)) 0 =
      r.pk.merkleRoot.getD i 0 := by
    show byteOf ((r.env m (fun _ ↦ 0) 0).load 0 (160 + i) 1) 0 = _
    rw [byteOf_load (by native_decide) (by native_decide)]
    have hr := root_at hI
    have := hr i (by rw [length_root]; exact hi)
    rw [Run.off_add] at this
    simp only [Env.base_ofMachine_eq]
    show (m.dmem.get? (r.base + BitVec.ofNat 64 (160 + i + 0))).getD 0 = _
    rw [Nat.add_zero, ← Run.off.eq_def, this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < r.pk.merkleRoot.length by rw [length_root]; exact hi)]
  have hcv : (SBool.cmp .eq .W8 (srcSym (locs.getD i (.inl 0))) (.load 0 (160 + i) 1)).not.eval
      (r.env m (fun _ ↦ 0) 0) = !(node.getD i 0 == r.pk.merkleRoot.getD i 0) := by
    show (!CmpOp.apply .eq .W8 _ _) = _
    rw [cmp_eq_W8, hx0, hy0]
  have hpc' := pc_cond hpc
  rw [hcv] at hpc'
  by_cases heq : node.getD i 0 = r.pk.merkleRoot.getD i 0
  · simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact pc_at hpc' (k st.data ⟨hl, hF', hI',
      take_succ_eq (by omega) (by rw [length_root]; omega) htake heq,
      movesFrom_sound hpre hm hwf hmv (hH.mono (Nat.le_succ i))⟩)
  · have hne : (node.getD i 0 == r.pk.merkleRoot.getD i 0) = false := by simpa using heq
    simp only [hne, Bool.not_false, ↓reduceIte] at hpc'
    have hv : (node == r.pk.merkleRoot) = false := by simpa using ne_of_getD heq
    rw [hv]
    exact pc_at (hpc'.trans (labelAt r hp b80_in_code rfl)) (fail_return r hp hpre st.data hF')

/-- **`b79`**: all 20 bytes equal, RAX `1`, returned. -/
theorem cmpLast (hp : Placed code r.k) (hpre : r.Pre) {node : List UInt8} {m : MachineData}
    (h : CmpAt r node cmpLocs 20 m) :
    Eventually (step1 Host.exe) (r.Done (node == r.pk.merkleRoot)) ⟨m, r.pc b79Offset⟩ := by
  obtain ⟨hl, hF, -, htake, -⟩ := h
  have hv : (node == r.pk.merkleRoot) = true := by
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by rw [length_root])] at htake
    simp [htake]
  rw [hv]
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm0 : Match (r.env m (fun _ ↦ 0) 0) plainS m :=
    r.match_frame hpre hF trivial trivial trivial trivial
  refine blk r hp b79_in_code (List.cons_ne_nil _ _) run_b79 hwf (fun _ h ↦ nomatch h) hm0
    fun st hm hpc ↦ ?_
  have hF' := Run.Frame.of_match r hpre hF hm hwf rfl (by native_decide)
  exact pc_at (hpc.trans (labelAt r hp b81_in_code rfl))
    (done_of_epilogue r hp hpre st.data hF' (regIs_lit hm rfl))

/-- **The comparison**: from `b59` with the node in its places, the machine returns whether it is
the key's root. -/
theorem cmp (hp : Placed code r.k) (hpre : r.Pre) {node : List UInt8} {m : MachineData}
    (h : AtCmp r node m) :
    Eventually (step1 Host.exe) (r.Done (node == r.pk.merkleRoot)) ⟨m, r.pc b59Offset⟩ := by
  obtain ⟨hl, hF, hI, hH⟩ := h
  exact cmpStep hp hpre b59_in_code b59_next (i := 0) (locs := nodeLocs) run_b59 (by native_decide) (by native_decide) (by native_decide)
    ⟨hl, hF, hI, rfl, hH⟩ fun _ h ↦
    cmpStep hp hpre b60_in_code b60_next (i := 1) (locs := cmpLocs) run_b60 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b61_in_code b61_next (i := 2) (locs := cmpLocs) run_b61 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b62_in_code b62_next (i := 3) (locs := cmpLocs) run_b62 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b63_in_code b63_next (i := 4) (locs := cmpLocs) run_b63 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b64_in_code b64_next (i := 5) (locs := cmpLocs) run_b64 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b65_in_code b65_next (i := 6) (locs := cmpLocs) run_b65 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b66_in_code b66_next (i := 7) (locs := cmpLocs) run_b66 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b67_in_code b67_next (i := 8) (locs := cmpLocs) run_b67 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b68_in_code b68_next (i := 9) (locs := cmpLocs) run_b68 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b69_in_code b69_next (i := 10) (locs := cmpLocs) run_b69 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b70_in_code b70_next (i := 11) (locs := cmpLocs) run_b70 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b71_in_code b71_next (i := 12) (locs := cmpLocs) run_b71 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b72_in_code b72_next (i := 13) (locs := cmpLocs) run_b72 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b73_in_code b73_next (i := 14) (locs := cmpLocs) run_b73 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b74_in_code b74_next (i := 15) (locs := cmpLocs) run_b74 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b75_in_code b75_next (i := 16) (locs := cmpLocs) run_b75 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b76_in_code b76_next (i := 17) (locs := cmpLocs) run_b76 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b77_in_code b77_next (i := 18) (locs := cmpLocs) run_b77 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpStep hp hpre b78_in_code b78_next (i := 19) (locs := cmpLocs) run_b78 (by native_decide) (by native_decide) (by native_decide) h fun _ h ↦
    cmpLast hp hpre h

end

end NativeRustcX64.XmssVerifyProof.Fold
