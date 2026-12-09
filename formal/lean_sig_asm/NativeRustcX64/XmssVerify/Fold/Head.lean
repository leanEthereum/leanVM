module

public import NativeRustcX64.Code.Common.Memset.Names

public import NativeRustcX64.XmssVerify.Fold.Exec
public import NativeRustcX64.XmssVerify.Fold.Bytes
public import NativeRustcX64.XmssVerify.Fold.Model

/-!
# The fold's start and a level's head (x86-64)

`b54` checks the digit sum again (`147`, kept at `168`) and `b55` puts the leaf's bytes in their
places (`nodeLocs`), R12 level `0`, RBP the path's first node (`start`, to `AtLevel 0 leaf`). At
the loop head `b56` at level `z` (`AtLevel z cur`): the children (`Run.children`) go to `224`, the
node's address (`Run.nodeAdrs`) to `2032`, R12 becomes `z + 1`, then `memset` zeroes the hasher at
`2104` (`head`, to `AtHead`). The level's registers (`Regs`) stay through a call
(`Regs.of_saved`); the inputs and the carried facts stay through a block or a call that does not
write them (`kept_block`, `kept_call`).
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **At the loop head `b56`** at level `z` with the current node `cur` in its places: R12 the
level, RBP the path's node `z`. -/
def AtLevel (r : Run) (z : Nat) (cur : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ cur.length = 18 ∧ r.Frame m ∧ r.Inputs m ∧ r.Carry m ∧
    Run.RegIs m .r12 (BitVec.ofNat 64 z) ∧ Run.RegIs m .rbp (r.off (3400 + 18 * z)) ∧
    Holds r m nodeLocs cur 0

/-- **The level's registers** after `b56` at level `z`: RBX the hasher, R12 `z + 1`, RBP the
path's node `z`. -/
def Regs (r : Run) (z : Nat) (m : MachineData) : Prop :=
  Run.RegIs m .rbx (r.off 2104) ∧ Run.RegIs m .r12 (BitVec.ofNat 64 (z + 1)) ∧
    Run.RegIs m .rbp (r.off (3400 + 18 * z))

/-- **After the level's `memset`**: the hasher at `2104` zero, the node's address at `2032`, the
children of `cur` at `224`. -/
def AtHead (r : Run) (z : Nat) (cur : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ cur.length = 18 ∧ r.Frame m ∧ r.Inputs m ∧ r.Carry m ∧ Regs r z m ∧
    BytesAt m.dmem (r.off 2104) (List.replicate 344 0) ∧
    BytesAt m.dmem (r.off 2032) (r.nodeAdrs z) ∧ BytesAt m.dmem (r.off 224) (r.children cur z)

end

public section

theorem Regs.of_saved {r : Run} {z : Nat} {m m' : MachineData} (hS : Saved m m') (h : Regs r z m) :
    Regs r z m' :=
  ⟨RegIs.of_saved hS rfl h.1, RegIs.of_saved hS rfl h.2.1, RegIs.of_saved hS rfl h.2.2⟩

section
variable [Labels] {r : Run}

/-- **The inputs and the carried facts** after a block that writes none of their bytes. -/
theorem kept_block (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hI : r.Inputs m) (hC : r.Carry m)
    (h15 : Run.RegIs m' .r15 (r.off 90))
    (hn : (Run.noWriteIn S 72 36 && Run.noWriteIn S 3400 1894 && Run.noWriteIn S 168 4 &&
      Run.noWriteIn S 208 8) = true) : r.Inputs m' ∧ r.Carry m' := by
  simp only [Bool.and_eq_true] at hn
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
  refine ⟨⟨r.bytesAt_kept hpre hm hwf (by rw [r.hpk]; decide) hI.1 (by rw [r.hpk]; exact h1),
    r.bytesAt_kept hpre hm hwf (by rw [length_sigMem]; decide) hI.2
      (by rw [length_sigMem]; exact h2)⟩, h15,
    r.bytesAt_kept hpre hm hwf (by simp [length_u32Bytes]) hC.2.1
      (by rw [length_u32Bytes]; exact h3),
    r.bytesAt_kept hpre hm hwf (by simp [length_wordBytes]) hC.2.2
      (by rw [length_wordBytes]; exact h4)⟩

/-- **The inputs and the carried facts** after a call changing the frame's bytes `a .. a + n`
between them. -/
theorem kept_call (hpre : r.Pre) {m m' : MachineData} (hc : r.AtCall m) (hI : r.Inputs m)
    (hC : r.Carry m) (hS : Saved m m') {a n N : Nat} (ha : 216 ≤ a) (han : a + n ≤ 3400)
    (hN : N ≤ finalizeStack) (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) :
    r.Inputs m' ∧ r.Carry m' :=
  ⟨⟨r.bytesAt_of_call hpre hc (by omega) hN hout (by rw [r.hpk]; decide)
      (by rw [r.hpk]; omega) hI.1,
    r.bytesAt_of_call hpre hc (by omega) hN hout (by rw [length_sigMem]; decide)
      (by rw [length_sigMem]; omega) hI.2⟩,
    RegIs.of_saved hS rfl hC.1,
    r.bytesAt_of_call hpre hc (by omega) hN hout (by simp [length_u32Bytes])
      (by simp [length_u32Bytes]; omega) hC.2.1,
    r.bytesAt_of_call hpre hc (by omega) hN hout (by simp [length_wordBytes])
      (by simp [length_wordBytes]; omega) hC.2.2⟩

omit [Labels] in
/-- The path's node `z` in the frame. -/
theorem sibling_at {m : MachineData} (hI : r.Inputs m) {z : Nat} (hz : z < 32) :
    BytesAt m.dmem (r.off (3400 + 18 * z)) (r.sibling z) := by
  have := BytesAt.slice hI.2 (18 * z) 18
  rwa [Run.off_add, sigMem_sibling r hz] at this

theorem eval_rbpSym {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {z : Nat}
    (h : Run.RegIs m .r12 (BitVec.ofNat 64 z)) :
    rbpSym.eval (r.env m vars ret) = r.off (3400 + 18 * z) := by
  have h' : m.regs.get64 .r12 = BitVec.ofNat 64 z := h
  simp only [rbpSym, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h', Run.off]
  show r.base + BitVec.ofInt 64 3400 + _ = _
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul]
  omega

omit [Labels] in
/-- The node's address as `b56` stores it, piece by piece. -/
theorem nodeAdrs_eq (z : Nat) :
    r.nodeAdrs z = [0] ++ (List.replicate 8 0 ++ ([2] ++ (be32 0 ++
      (be32 (z + 1).toUInt32 ++ be32 (r.e.toNat >>> (z + 1)).toUInt32)))) := by
  simp [Run.nodeAdrs, adrs, List.replicate_succ]

end

/-! ## The start and the loop head -/

variable [Host] {r : Run}

/-- **`b54` and `b55`**: the digit sum checked again, the leaf in its places, level `0`. -/
theorem start (hp : Placed code r.k) (hpre : r.Pre) {leaf : List UInt8} {m : MachineData}
    (h : r.AtFold leaf m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b56Offset ∧ AtLevel r 0 leaf st.data)
      ⟨m, r.pc b54Offset⟩ := by
  obtain ⟨hl, hF, hI, hC, hleaf⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm0 : Match (r.env m (fun _ ↦ 0) 0) plainS m :=
    r.match_frame hpre hF trivial trivial trivial trivial
  refine blk r hp b54_in_code (List.cons_ne_nil _ _) run_b54 hwf (fun _ h ↦ nomatch h) hm0
    fun st hm hpc ↦ ?_
  have h147 : (Sym.load 0 168 4).eval (r.env m (fun _ ↦ 0) 0) = BitVec.ofNat 64 147 := by
    show Env.load _ 0 168 4 = _
    rw [Env.load_of_bytesAt (length_u32Bytes _) hC.2.1]
    rfl
  have hcf : (SBool.cmp .eq .W32 (.load 0 168 4) (.lit 147)).not.eval
      (r.env m (fun _ ↦ 0) 0) = false := by
    show (!CmpOp.apply .eq .W32 ((Sym.load 0 168 4).eval _) (BitVec.ofNat 64 147)) = false
    rw [h147]
    rfl
  have hpc' := pc_cond hpc
  rw [hcf] at hpc'
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc'
  have hF1 := Run.Frame.of_match r hpre hF hm hwf rfl (by decide)
  have hIC := kept_block hpre hm hwf hI hC (regIs_reg hm rfl hC.1) (by decide)
  have hl1 := r.bytesAt_kept hpre hm hwf (by rw [hl]; decide) hleaf (by rw [hl]; decide)
  refine pc_at (hpc'.trans (by rw [b54_next])) ?_
  have hwf1 := r.frame_wf hpre hF1.2.2.2 (fun _ ↦ 0) 0
  have hm1 : Match (r.env st.data (fun _ ↦ 0) 0) plainS st.data :=
    r.match_frame hpre hF1 trivial trivial trivial trivial
  refine blk r hp b55_in_code (List.cons_ne_nil _ _) run_b55 hwf1 (fun _ h ↦ nomatch h) hm1
    fun st' hm' hpc' ↦ ?_
  have hIC' := kept_block hpre hm' hwf1 hIC.1 hIC.2 (regIs_reg hm' rfl hIC.2.1) (by decide)
  exact .done _ ⟨hpc'.trans (by rw [b55_next]), by decide, hl,
    Run.Frame.of_match r hpre hF1 hm' hwf1 rfl (by decide), hIC'.1, hIC'.2,
    regIs_lit hm' rfl, regIs_ptr hm' rfl,
    movesFrom_sound hpre hm' hwf1 (srcs := memLocs 136) (by decide) (holds_memLocs hl hl1)⟩

/-- **`b56` and `memset`**: from the loop head at level `z` to `b57`. -/
theorem head (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {z : Nat} {cur : List UInt8}
    {m : MachineData} (h : AtLevel r z cur m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b57Offset ∧ AtHead r z cur st.data)
      ⟨m, r.pc b56Offset⟩ := by
  obtain ⟨hz, hcl, hF, hI, hC, hr12, hrbp, hH⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b56Offset + b56.length)).toBitVec
  have hr12' : m.regs.get64 .r12 = BitVec.ofNat 64 z := hr12
  have hm0 : Match (r.env m (fun _ ↦ 0) (r.pc (b56Offset + b56.length)).toBitVec) levelS m :=
    r.match_frame hpre hF ⟨hrbp.trans (eval_rbpSym hr12).symm, known_ptr hC.1, trivial⟩ trivial
      ⟨by show (m.regs.get64 .r12).toNat < 32; rw [hr12']; simp; omega, trivial⟩ trivial
  refine blk r hp b56_in_code (List.cons_ne_nil _ _) run_b56 hwf (fun _ _ ↦ rfl) hm0
    fun st hm hpc ↦ ?_
  have hc1 := Run.AtCall.of_match r hpre hF hm hwf rfl (by decide)
  have r0 : Run.RegIs st.data .rdi (r.off 2104) := regIs_ptr hm rfl
  have r1 : Run.RegIs st.data .rsi (BitVec.ofNat 64 0) := regIs_lit hm rfl
  have r2 : (reg st.data .rdx).toNat = 344 := toNat_of_lit hm rfl (by decide)
  have g : Regs r z st.data := by
    refine ⟨regIs_ptr hm rfl, (hm.regs .r12 _ rfl).trans ?_,
      (hm.regs .rbp rbpSym rfl).trans (eval_rbpSym hr12)⟩
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hr12']
    rw [BitVec.ofNat_add]
  have hIC := kept_block hpre hm hwf hI hC (regIs_ptr hm rfl) (by decide)
  -- the children
  have hsl := length_sibling r hz
  have hsib := sibling_at hI hz
  have hbit := eval_bitC (vars := fun _ ↦ 0) (ret := (r.pc (b56Offset + b56.length)).toBitVec)
    hz hr12 hC
  have hA := child_bytes hz hr12 hbit hcl hH hsl hsib hm true (o := 224) (by decide) (by decide)
    (by decide) (by decide)
  have hB := child_bytes hz hr12 hbit hcl hH hsl hsib hm false (o := 242) (by decide)
    (by decide) (by decide) (by decide)
  have hch : BytesAt st.data.dmem (r.off 224) (r.children cur z) := by
    unfold Run.children
    by_cases hb : r.e.toNat >>> z &&& 1 = 0
    · simp only [hb, decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_beq,
        Bool.false_eq_true] at hA hB ⊢
      exact BytesAt.cat hA hB (by rw [hcl])
    · simp only [hb, decide_false, ↓reduceIte, Bool.false_beq] at hA hB ⊢
      exact BytesAt.cat hA hB (by rw [hsl])
  -- the node's address
  have a0 := frame_write_val hm (o := 2032) (n := 1) (v := .lit 0) (by decide) (by decide)
  have a1 := frame_write_val hm (o := 2033) (n := 8) (v := .lit 0) (by decide) (by decide)
  have a2 := frame_write_val hm (o := 2041) (n := 1) (v := .lit 2) (by decide) (by decide)
  have a3 := frame_write_val hm (o := 2042) (n := 4) (v := .lit 0) (by decide) (by decide)
  have a4 := frame_write_val hm (o := 2046) (n := 4) (v := levelWord) (by decide) (by decide)
  have a5 := frame_write_val hm (o := 2050) (n := 4) (v := indexWord) (by decide) (by decide)
  rw [show (List.range 1).map (byteOf ((Sym.lit 0).eval (r.env m (fun _ ↦ 0)
    (r.pc (b56Offset + b56.length)).toBitVec))) = [0] by
    simp [Sym.eval, byteOf, List.range_succ]] at a0
  rw [show (List.range 8).map (byteOf ((Sym.lit 0).eval (r.env m (fun _ ↦ 0)
    (r.pc (b56Offset + b56.length)).toBitVec))) = List.replicate 8 0 by
    simp [Sym.eval, byteOf, List.range_succ, List.replicate_succ]] at a1
  rw [show (List.range 1).map (byteOf ((Sym.lit 2).eval (r.env m (fun _ ↦ 0)
    (r.pc (b56Offset + b56.length)).toBitVec))) = [2] by
    simp [Sym.eval, byteOf, List.range_succ]] at a2
  rw [show (List.range 4).map (byteOf ((Sym.lit 0).eval (r.env m (fun _ ↦ 0)
    (r.pc (b56Offset + b56.length)).toBitVec))) = be32 0 by
    simp [Sym.eval, byteOf, List.range_succ, be32, u32Bytes, leBytes]] at a3
  rw [levelWord_bytes hz hr12] at a4
  rw [indexWord_bytes hz hr12 hC] at a5
  have hadr : BytesAt st.data.dmem (r.off 2032) (r.nodeAdrs z) := by
    rw [nodeAdrs_eq]
    exact BytesAt.cat a0 (BytesAt.cat a1 (BytesAt.cat a2 (BytesAt.cat a3 (BytesAt.cat a4 a5
      (by simp [be32, length_u32Bytes])) (by simp [be32, length_u32Bytes])) rfl) rfl) rfl
  -- `memset`
  refine call_then hpc hc.2.1 (r.memset_pre hpre hc1 r0 r2 (by decide)) fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hz0, hout, hS⟩ := r.memset_out r0 r2 hpost
  rw [show UInt8.ofNat (reg st.data .rsi).toNat = 0 by
    rw [show reg st.data .rsi = 0#64 from r1]; rfl] at hz0
  have kc : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 2104 →
      BytesAt st.data.dmem (r.off o) bs → BytesAt st'.data.dmem (r.off o) bs := fun ho hb ↦
    r.bytesAt_of_call hpre hc1 (by decide) (Nat.zero_le _) hout (by omega) (by omega) hb
  have hlC := length_children r hz hcl
  have hIC' := kept_call hpre hc1 hIC.1 hIC.2 hS (by decide) (by decide) (Nat.zero_le _) hout
  exact .done _ ⟨hpc'.trans (by rw [b56_next]), hz, hcl,
    r.frame_of_call hpre hc1 hS hsp' (by decide) (Nat.zero_le _) hout, hIC'.1, hIC'.2,
    Regs.of_saved hS g, hz0, kc (by have := length_nodeAdrs r z; omega) hadr,
    kc (by omega) hch⟩

end

end NativeRustcX64.XmssVerifyProof.Fold
