module

public import Bridge.NativeRustcX64.Code.Common.Memset.Names

public import NativeRustcX64.XmssVerify.Fold.Exec
public import NativeRustcX64.XmssVerify.Fold.Bytes
public import NativeRustcX64.XmssVerify.Fold.Model

/-!
# The fold's start and a level's head (x86-64)

`b51` checks the digit sum again (`160`, a word at `640`) and `b52` puts the leaf's bytes in their
places (`nodeLocs`), the leaf index's word (from its 4 bytes at `276`) at `152`, R12 level `0`, R13
the path's first node (`start`, to `AtLevel 0 leaf`). At the loop head `b53` at level `z`
(`AtLevel z cur`): the children (`Run.children`) go to `1136`, the node's address (`Run.nodeAdrs`)
to `72`, R12 becomes `z + 1`, then `memset` zeroes the hasher at `2736` (`head`, to `AtHead`). The
fold keeps the inputs and the leaf index's word at `152` (`Kept`), through a block or a call that
does not write them (`kept_block`, `kept_call`); the level's registers (`Regs`) stay through a call
(`Regs.of_saved`). -/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **What the fold keeps**: the inputs and the leaf index's word at `152`. -/
def Kept (r : Run) (m : MachineData) : Prop :=
  r.Inputs m ∧ r.WordAt m 152 (r.eWord)

/-- **At the loop head `b53`** at level `z` with the current node `cur` in its places: R12 the
level, R13 the path's node `z`. -/
def AtLevel (r : Run) (z : Nat) (cur : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ cur.length = 20 ∧ r.Frame m ∧ Kept r m ∧
    Run.RegIs m .r12 (BitVec.ofNat 64 z) ∧ Run.RegIs m .r13 (r.off (4336 + 20 * z)) ∧
    Holds r m nodeLocs cur 0

/-- **The level's registers** after `b53` at level `z`: RBX the hasher, R12 `z + 1`, R13 the
path's node `z`. -/
def Regs (r : Run) (z : Nat) (m : MachineData) : Prop :=
  Run.RegIs m .rbx (r.off 2736) ∧ Run.RegIs m .r12 (BitVec.ofNat 64 (z + 1)) ∧
    Run.RegIs m .r13 (r.off (4336 + 20 * z))

/-- **After the level's `memset`**: the hasher at `2736` zero, the node's address at `72`, the
children of `cur` at `1136`. -/
def AtHead (r : Run) (z : Nat) (cur : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ cur.length = 20 ∧ r.Frame m ∧ Kept r m ∧ Regs r z m ∧
    BytesAt m.dmem (r.off 2736) (List.replicate 344 0) ∧
    BytesAt m.dmem (r.off 72) (r.nodeAdrs z) ∧ BytesAt m.dmem (r.off 1136) (r.children cur z)

end

public section

theorem Regs.of_saved {r : Run} {z : Nat} {m m' : MachineData} (hS : Saved m m') (h : Regs r z m) :
    Regs r z m' :=
  ⟨RegIs.of_saved hS rfl h.1, RegIs.of_saved hS rfl h.2.1, RegIs.of_saved hS rfl h.2.2⟩

section
variable [Labels] {r : Run}

/-- **The inputs** after a block that writes none of their bytes. -/
theorem inputs_block (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hI : r.Inputs m)
    (hn : (Run.noWriteIn S 160 40 && Run.noWriteIn S 4336 2264) = true) : r.Inputs m' := by
  simp only [Bool.and_eq_true] at hn
  obtain ⟨h1, h2⟩ := hn
  exact ⟨r.bytesAt_kept hpre hm hwf (by rw [length_keyMem]; native_decide) hI.1
      (by rw [length_keyMem]; exact h1),
    r.bytesAt_kept hpre hm hwf (by rw [length_sigMem]; native_decide) hI.2
      (by rw [length_sigMem]; exact h2)⟩

/-- **What the fold keeps** after a block that writes none of its bytes. -/
theorem kept_block (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hK : Kept r m)
    (hn : (Run.noWriteIn S 160 40 && Run.noWriteIn S 4336 2264 && Run.noWriteIn S 152 8) = true) :
    Kept r m' := by
  simp only [Bool.and_eq_true] at hn
  obtain ⟨hn, h3⟩ := hn
  exact ⟨inputs_block hpre hm hwf hK.1 (by simp [hn]),
    r.bytesAt_kept hpre hm hwf (by simp [length_wordBytes]) hK.2
      (by rw [length_wordBytes]; exact h3)⟩

/-- **What the fold keeps** after a call changing the frame's bytes `a .. a + n` below the leaf
index's word or between the key and the signature. -/
theorem kept_call (hpre : r.Pre) {m m' : MachineData} (hc : r.AtCall m) (hK : Kept r m)
    {a n N : Nat} (ha : a + n ≤ 152 ∨ 200 ≤ a ∧ a + n ≤ 4336) (hN : N ≤ finalizeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : Kept r m' :=
  ⟨⟨r.bytesAt_of_call hpre hc (by omega) hN hout (by rw [length_keyMem]; native_decide)
      (by rw [length_keyMem]; omega) hK.1.1,
    r.bytesAt_of_call hpre hc (by omega) hN hout (by rw [length_sigMem]; native_decide)
      (by rw [length_sigMem]; omega) hK.1.2⟩,
    r.bytesAt_of_call hpre hc (by omega) hN hout (by simp [length_wordBytes])
      (by simp [length_wordBytes]; omega) hK.2⟩

omit [Labels] in
/-- The path's node `z` in the frame. -/
theorem sibling_at {m : MachineData} (hI : r.Inputs m) {z : Nat} (hz : z < 32) :
    BytesAt m.dmem (r.off (4336 + 20 * z)) (r.sibling z) := by
  have := BytesAt.slice hI.2 (20 * z) 20
  rwa [Run.off_add, sigMem_sibling r hz] at this

theorem eval_r13Sym {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {z : Nat}
    (h : Run.RegIs m .r12 (BitVec.ofNat 64 z)) :
    r13Sym.eval (r.env m vars ret) = r.off (4336 + 20 * z) := by
  have h' : m.regs.get64 .r12 = BitVec.ofNat 64 z := h
  simp only [r13Sym, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h', Run.off]
  show r.base + BitVec.ofInt 64 4336 + _ = _
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul]
  omega

omit [Labels] in
/-- The node's address as `b53` stores it, piece by piece. -/
theorem nodeAdrs_eq (z : Nat) :
    r.nodeAdrs z = [0] ++ (List.replicate 8 0 ++ ([2] ++ (be32 0 ++
      (be32 (z + 1).toUInt32 ++ be32 (r.e.toNat >>> (z + 1)).toUInt32)))) := by
  simp [Run.nodeAdrs, adrs, List.replicate_succ]

end

/-! ## The start and the loop head -/

variable [Host] {r : Run}

/-- **`b51` and `b52`**: the digit sum checked again, the leaf in its places, the leaf index's
word at `152`, level `0`. -/
theorem start (hp : Placed code r.k) (hpre : r.Pre) {leaf : List UInt8} {m : MachineData}
    (h : r.AtFold leaf m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b53Offset ∧ AtLevel r 0 leaf st.data)
      ⟨m, r.pc b51Offset⟩ := by
  obtain ⟨hl, hF, hI, hC, hleaf⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm0 : Match (r.env m (fun _ ↦ 0) 0) plainS m :=
    r.match_frame hpre hF trivial trivial trivial trivial
  refine blk r hp b51_in_code (List.cons_ne_nil _ _) run_b51 hwf (fun _ h ↦ nomatch h) hm0
    fun st hm hpc ↦ ?_
  have h160 : (Sym.load 0 640 8).eval (r.env m (fun _ ↦ 0) 0) = BitVec.ofNat 64 160 :=
    load_word hC.1
  have hcf : (SBool.cmp .eq .W64 (.load 0 640 8) (.lit 160)).not.eval
      (r.env m (fun _ ↦ 0) 0) = false := by
    show (!CmpOp.apply .eq .W64 ((Sym.load 0 640 8).eval _) (BitVec.ofNat 64 160)) = false
    rw [h160]
    rfl
  have hpc' := pc_cond hpc
  rw [hcf] at hpc'
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc'
  have hF1 := Run.Frame.of_match r hpre hF hm hwf rfl (by native_decide)
  have hI1 := inputs_block hpre hm hwf hI (by native_decide)
  have hl1 := r.bytesAt_kept hpre hm hwf (by rw [hl]; native_decide) hleaf (by rw [hl]; native_decide)
  have he1 := r.bytesAt_kept hpre hm hwf (by rw [length_u32Bytes]; native_decide) hC.2
    (by rw [length_u32Bytes]; native_decide)
  refine pc_at (hpc'.trans (by rw [b51_next])) ?_
  have hwf1 := r.frame_wf hpre hF1.2.2.2 (fun _ ↦ 0) 0
  have hm1 : Match (r.env st.data (fun _ ↦ 0) 0) plainS st.data :=
    r.match_frame hpre hF1 trivial trivial trivial trivial
  refine blk r hp b52_in_code (List.cons_ne_nil _ _) run_b52 hwf1 (fun _ h ↦ nomatch h) hm1
    fun st' hm' hpc' ↦ ?_
  have hw : r.WordAt st'.data 152 r.eWord := by
    refine frame_write_word hm' (o := 152) (by native_decide) (v := .load 0 276 4) (by native_decide) ?_
    show Env.load _ 0 276 4 = _
    rw [Env.load_of_bytesAt (length_u32Bytes _) he1, ofBytes_natCast, BitVec.ofInt_natCast,
      natOfBytes_eq_leNat, u32Bytes, leNat_bytes, Nat.mod_eq_of_lt (by have := r.e.toNat_lt; omega)]
    rfl
  exact .done _ ⟨hpc'.trans (by rw [b52_next]), by native_decide, hl,
    Run.Frame.of_match r hpre hF1 hm' hwf1 rfl (by native_decide),
    ⟨inputs_block hpre hm' hwf1 hI1 (by native_decide), hw⟩,
    regIs_lit hm' rfl, regIs_ptr hm' rfl,
    movesFrom_sound hpre hm' hwf1 (srcs := memLocs 200) (by native_decide) (holds_memLocs hl hl1)⟩

/-- **`b53` and `memset`**: from the loop head at level `z` to `b54`. -/
theorem head (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {z : Nat} {cur : List UInt8}
    {m : MachineData} (h : AtLevel r z cur m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b54Offset ∧ AtHead r z cur st.data)
      ⟨m, r.pc b53Offset⟩ := by
  obtain ⟨hz, hcl, hF, hK, hr12, hr13, hH⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b53Offset + b53.length)).toBitVec
  have hr12' : m.regs.get64 .r12 = BitVec.ofNat 64 z := hr12
  have hm0 : Match (r.env m (fun _ ↦ 0) (r.pc (b53Offset + b53.length)).toBitVec) levelS m :=
    r.match_frame hpre hF ⟨hr13.trans (eval_r13Sym hr12).symm, trivial⟩ trivial
      ⟨by show (m.regs.get64 .r12).toNat < 32; rw [hr12']; simp; omega, trivial⟩ trivial
  refine blk r hp b53_in_code (List.cons_ne_nil _ _) run_b53 hwf (fun _ _ ↦ rfl) hm0
    fun st hm hpc ↦ ?_
  have hc1 := Run.AtCall.of_match r hpre hF hm hwf rfl (by native_decide)
  have r0 : Run.RegIs st.data .rdi (r.off 2736) := regIs_ptr hm rfl
  have r1 : Run.RegIs st.data .rsi (BitVec.ofNat 64 0) := regIs_lit hm rfl
  have r2 : (reg st.data .rdx).toNat = 344 := toNat_of_lit hm rfl (by native_decide)
  have g : Regs r z st.data := by
    refine ⟨regIs_ptr hm rfl, (hm.regs .r12 _ rfl).trans ?_,
      (hm.regs .r13 r13Sym rfl).trans (eval_r13Sym hr12)⟩
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hr12']
    rw [BitVec.ofNat_add]
  have hK1 := kept_block hpre hm hwf hK (by native_decide)
  -- the children
  have hsl := length_sibling r hz
  have hsib := sibling_at hK.1 hz
  have hbit := eval_bitC (vars := fun _ ↦ 0) (ret := (r.pc (b53Offset + b53.length)).toBitVec)
    hz hr12 hK.2
  have hA := child_bytes hz hr12 hbit hcl hH hsl hsib hm true (o := 1136) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide)
  have hB := child_bytes hz hr12 hbit hcl hH hsl hsib hm false (o := 1156) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)
  have hch : BytesAt st.data.dmem (r.off 1136) (r.children cur z) := by
    unfold Run.children
    by_cases hb : r.e.toNat >>> z &&& 1 = 0
    · simp only [hb, decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_beq,
        Bool.false_eq_true] at hA hB ⊢
      exact BytesAt.cat hA hB (by rw [hcl])
    · simp only [hb, decide_false, ↓reduceIte, Bool.false_beq] at hA hB ⊢
      exact BytesAt.cat hA hB (by rw [hsl])
  -- the node's address
  have a0 := frame_write_val hm (o := 72) (n := 1) (v := .lit 0) (by native_decide) (by native_decide)
  have a1 := frame_write_val hm (o := 73) (n := 8) (v := .lit 0) (by native_decide) (by native_decide)
  have a2 := frame_write_val hm (o := 81) (n := 1) (v := .lit 2) (by native_decide) (by native_decide)
  have a3 := frame_write_val hm (o := 82) (n := 4) (v := .lit 0) (by native_decide) (by native_decide)
  have a4 := frame_write_val hm (o := 86) (n := 4) (v := levelWord) (by native_decide) (by native_decide)
  have a5 := frame_write_val hm (o := 90) (n := 4) (v := indexWord) (by native_decide) (by native_decide)
  rw [show (List.range 1).map (byteOf ((Sym.lit 0).eval (r.env m (fun _ ↦ 0)
    (r.pc (b53Offset + b53.length)).toBitVec))) = [0] by
    simp [Sym.eval, byteOf, List.range_succ]] at a0
  rw [show (List.range 8).map (byteOf ((Sym.lit 0).eval (r.env m (fun _ ↦ 0)
    (r.pc (b53Offset + b53.length)).toBitVec))) = List.replicate 8 0 by
    simp [Sym.eval, byteOf, List.range_succ, List.replicate_succ]] at a1
  rw [show (List.range 1).map (byteOf ((Sym.lit 2).eval (r.env m (fun _ ↦ 0)
    (r.pc (b53Offset + b53.length)).toBitVec))) = [2] by
    simp [Sym.eval, byteOf, List.range_succ]] at a2
  rw [show (List.range 4).map (byteOf ((Sym.lit 0).eval (r.env m (fun _ ↦ 0)
    (r.pc (b53Offset + b53.length)).toBitVec))) = be32 0 by
    simp [Sym.eval, byteOf, List.range_succ, be32, u32Bytes, leBytes]] at a3
  rw [levelWord_bytes hz hr12] at a4
  rw [indexWord_bytes hz hr12 hK.2] at a5
  have hadr : BytesAt st.data.dmem (r.off 72) (r.nodeAdrs z) := by
    rw [nodeAdrs_eq]
    exact BytesAt.cat a0 (BytesAt.cat a1 (BytesAt.cat a2 (BytesAt.cat a3 (BytesAt.cat a4 a5
      (by simp [be32, length_u32Bytes])) (by simp [be32, length_u32Bytes])) rfl) rfl) rfl
  -- `memset`
  refine call_then hpc hc.memset (r.memset_pre hpre hc1 r0 r2 (by native_decide))
    fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hz0, hout, hS⟩ := r.memset_out r0 r2 hpost
  rw [show UInt8.ofNat (reg st.data .rsi).toNat = 0 by
    rw [show reg st.data .rsi = 0#64 from r1]; rfl] at hz0
  have kc : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 2736 →
      BytesAt st.data.dmem (r.off o) bs → BytesAt st'.data.dmem (r.off o) bs := fun ho hb ↦
    r.bytesAt_of_call hpre hc1 (by native_decide) (Nat.zero_le _) hout (by omega) (by omega) hb
  have hlC := length_children r hz hcl
  exact .done _ ⟨hpc'.trans (by rw [b53_next]), hz, hcl,
    r.frame_of_call hpre hc1 hS hsp' (by native_decide) (Nat.zero_le _) hout,
    kept_call hpre hc1 hK1 (by native_decide) (Nat.zero_le _) hout,
    Regs.of_saved hS g, hz0, kc (by have := length_nodeAdrs r z; omega) hadr,
    kc (by omega) hch⟩

end

end NativeRustcX64.XmssVerifyProof.Fold
