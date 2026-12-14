module

public import NativeRustcArm.SphincsVerify.Fors.Leaf
public import NativeRustcArm.SphincsVerify.Fors.Ld
public import NativeRustcArm.InlineTh.Final
public import NativeRustcArm.InlineTh.Model

/-!
# A node's level (`b39` to `b63`) and the root's store (`b64`)

A level's head `b39` copies the value after `z` steps to `12864`, selects the two children by bit
`z` of the leaf index (`Run.selA`, `Run.selB`), writes them at `13664` and the node's address at
`11264`, and clears hasher A (`memset`). `b40` to `b63` inline the hash of the seed, the address
and the children (82 bytes, one padded block) and store the node's value at `12064`. `b64` stores
the root at `16868 + 20 c` and goes to the next tree.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym

@[expose] public section

namespace Run

/-- The frame addresses of the first and second child at height `z` of tree `c`. -/
def selA (r : Run) (c z : Nat) : Nat × Nat :=
  if r.leafOf c >>> z &&& 1 = 0 then (12864, 740 + 220 * c + 20 * z)
  else (740 + 220 * c + 20 * z, 12864)

/-- The bytes of the first and second child. -/
def selB (r : Run) (c z : Nat) : List UInt8 × List UInt8 :=
  if r.leafOf c >>> z &&& 1 = 0 then (r.forsUpTo c z, r.pathNode c z)
  else (r.pathNode c z, r.forsUpTo c z)

theorem childrenOf_eq (r : Run) (c z : Nat) : r.childrenOf c z = (r.selB c z).1 ++ (r.selB c z).2 := by
  unfold childrenOf selB
  split <;> rfl

end Run

end

end NativeRustcArm.SphincsVerifyProof


namespace NativeRustcArm.SphincsVerifyProof.Fors

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm
  LeanVM.Protocol.KeccakHash Native.Keccak
open NativeRustcArm.Sphincs.SphincsVerify

public section

variable {r : Run} [Host]


omit [Host] in
/-- A 20-byte value in the frame, in its pieces of 8, 8 and 4. -/
theorem bytesAt_20 {d : DataMem} {o : Nat} {l : List UInt8} (hl : l.length = 20)
    (h1 : BytesAt d (r.off o) (l.take 8)) (h2 : BytesAt d (r.off (o + 8)) ((l.drop 8).take 8))
    (h3 : BytesAt d (r.off (o + 16)) ((l.drop 16).take 4)) : BytesAt d (r.off o) l := by
  have e : l = l.take 8 ++ ((l.drop 8).take 8 ++ (l.drop 16).take 4) := by
    calc l = l.take 8 ++ l.drop 8 := (List.take_append_drop 8 l).symm
      _ = l.take 8 ++ ((l.drop 8).take 8 ++ (l.drop 8).drop 8) := by rw [List.take_append_drop 8 (l.drop 8)]
      _ = _ := by
        rw [List.drop_drop, List.take_of_length_le (by simp [hl] : (l.drop (8 + 8)).length ≤ 4)]
  rw [e]
  exact bytesAt_cat (n := 8) (by simp [hl]) h1
    (bytesAt_cat (n := 8) (by simp [hl]) h2 h3)

omit [Host] in
/-- The pieces of a 20-byte value in the frame. -/
theorem bytesAt_20' {d : DataMem} {o : Nat} {l : List UInt8} (h : BytesAt d (r.off o) l) :
    BytesAt d (r.off o) (l.take 8) ∧ BytesAt d (r.off (o + 8)) ((l.drop 8).take 8) ∧
      BytesAt d (r.off (o + 16)) ((l.drop 16).take 4) :=
  ⟨by simpa using bytesAt_slice' h 0 8, bytesAt_slice' h 8 8, bytesAt_slice' h 16 4⟩

/-- What a node's head keeps while it builds the children and the address. -/
structure LvlCore (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 17
  hz : z < 10
  fix : Fix r m
  x22 : Run.RegIs m .X22 (r.off 7520)
  x23 : Run.RegIs m .X23 ((r.leaf0 <<< 24).toBitVec)
  x26 : Run.RegIs m .X26 (BitVec.ofNat 64 c)
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 z)
  w56 : r.WordAt m 56 (r.addr (740 + 220 * c))
  w64 : r.WordAt m 64 (r.leafOf c).toUInt64
  x0 : Run.RegIs m .X0 (r.off 7520)
  x1 : Run.RegIs m .X1 (BitVec.ofNat 64 0)
  x12 : Run.RegIs m .X12 (BitVec.ofNat 64 3)
  x13 : Run.RegIs m .X13 (BitVec.ofNat 64 (r.leafOf c))

/-- **After the head's first piece** (`b39a`): the selected children's addresses in X9 and X8 and
their bytes. -/
structure A1St (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x9 : Run.RegIs m .X9 (r.off (r.selA c z).1)
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b1 : BytesAt m.dmem (r.off (r.selA c z).1) (r.selB c z).1
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2

/-- **The head's first piece** (`b39a`). -/
theorem lvl_a1 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : LvlSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b39Offset + 21) ∧ A1St r c z st.data) ⟨m, r.pc b39Offset⟩ := by
  have hc17 := h.hc
  have hz := h.hz
  refine Run.frameFallG r hp hpre b39a_in_code rfl (by decide) (k := []) (bs := []) (ws := [])
    run_b39a (by decide) h.keep (knownOK_nil m) trivial (r.litOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have hleaf := r.leafOf_lt hc17
  have hP := r.pathNode_mem hK₁.2.1 hc17 hz
  have hcond : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .lslv .W64 (.lit 1) (.reg .X27))
      (.load 0 64 8)) (.lit 0) : SBool).eval (r.env m) = decide (r.leafOf c >>> z &&& 1 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .lslv .W64
      (BitVec.ofNat 64 1) (m.regs.getXReg .X27).toBitVec) ((r.env m).load 0 64 8))
      (BitVec.ofNat 64 0) = _
    rw [h.x27, r.load_word h.w64]
    exact bit_test hz hleaf
  have hrow : BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 z) (BitVec.ofNat 64 20))
      (r.off (740 + 220 * c)) = r.off (740 + 220 * c + 20 * z) := by
    have := bv_row' r.base z (740 + 220 * c) 20
    simpa [Run.off, Nat.mul_comm, Nat.add_assoc] using this
  have hsel8 : ∀ (cnd : SBool) (u v : Sym), cnd.eval (r.env m) = decide (r.leafOf c >>> z &&& 1 = 0) →
      (Sym.ite cnd u v).eval (r.env m) = if r.leafOf c >>> z &&& 1 = 0 then u.eval (r.env m) else
        v.eval (r.env m) := by
    intro cnd u v hcnd
    simp only [Sym.eval, hcnd, decide_eq_true_eq]
  have hw56 : (r.env m).load 0 56 8 = (r.off (740 + 220 * c)) := r.load_word h.w56
  have hval : (Sym.bin .add .W64 (.bin .mul .W64 (.reg .X27) (.lit 20)) (.load 0 56 8)).eval
      (r.env m) = r.off (740 + 220 * c + 20 * z) := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (m.regs.getXReg .X27).toBitVec
      (BitVec.ofNat 64 20)) ((r.env m).load 0 56 8) = _
    rw [h.x27, hw56]
    exact hrow
  have hcur : BytesAt m₁.dmem (r.off 12864) (r.forsUpTo c z) := by
    obtain ⟨c1, c2, c3⟩ := bytesAt_20' h.cur
    have hl := r.length_forsUpTo c z
    refine bytesAt_20 hl ?_ ?_ ?_
    · exact r.write_load hm₁ (o := 12864) (a := 12064) (n := 8) le_rfl (by omega) (by decide) c1
        (by simp [hl])
    · exact r.write_load hm₁ (o := 12864 + 8) (a := 12064 + 8) (n := 8) le_rfl (by omega)
        (by decide) c2 (by simp [hl])
    · exact r.write_load hm₁ (o := 12864 + 16) (a := 12064 + 16) (n := 4) (by omega) (by omega)
        (by decide) c3 (by simp [hl])
  have hx9 : Run.RegIs m₁ .X9 (r.off (r.selA c z).1) := by
    unfold Run.RegIs
    rw [hm₁.regs .X9 _ rfl, hsel8 _ _ _ hcond]
    unfold Run.selA
    split
    · exact eval_ptr0 m _ _
    · exact hval
  have hx8 : Run.RegIs m₁ .X8 (r.off (r.selA c z).2) := by
    unfold Run.RegIs
    rw [hm₁.regs .X8 _ rfl, hsel8 _ _ _ hcond]
    unfold Run.selA
    split
    · exact hval
    · exact eval_ptr0 m _ _
  have hx13 : Run.RegIs m₁ .X13 (BitVec.ofNat 64 (r.leafOf c)) := by
    unfold Run.RegIs
    rw [hm₁.regs .X13 _ rfl]
    show (r.env m).load 0 64 8 = _
    rw [r.load_word h.w64]
    rfl
  refine .done _ ⟨rfl, ⟨hK₁, h.ex.of_out hOut, hc17, hz,
    h.fix.of_block hm₁ (by unfold KeepsF; decide), regIs_keep hm₁ rfl h.x22,
    regIs_keep hm₁ rfl h.x23, regIs_keep hm₁ rfl h.x26, regIs_keep hm₁ rfl h.x27,
    hkb 56 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.w56,
    hkb 64 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.w64,
    regIs_ptr hm₁ rfl, regIs_lit hm₁ rfl, regIs_lit hm₁ rfl, hx13⟩, hx9, hx8, ?_, ?_⟩
  · unfold Run.selB Run.selA
    split
    · exact hcur
    · exact hP
  · unfold Run.selB Run.selA
    split
    · exact hP
    · exact hcur


/-- The `n` low bytes of register `x` are `bs`. -/
def RegB (m : MachineData) (x : XReg) (n : Nat) (bs : List UInt8) : Prop :=
  (List.range n).map (byteOf (m.regs.getXReg x).toBitVec) = bs

/-- **A block that loads through an address and writes nothing.** -/
theorem Run.ldFall (r : Run) (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive}
    {j j' : Nat} (hb : ds.IsInfixAt code j) (hj : j + ds.length = j') (hne : ds ≠ [])
    {x : XReg} {a : Nat} {S' : SState} (hx : exec ds (ldE x) = some (S', .fall))
    (hmem : S'.mem = []) (hsp : S'.sp = .sp) (h29 : S'.reg .X29 = some (.reg .X29))
    {m : MachineData} (hK : Keep r m) (ha : a + 20 ≤ 17344) (hxr : Run.RegIs m x (r.off a))
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (Env.ofMachine m [(r.off a, 20)]) S' m₁ → Keep r m₁ → m₁.dmem = m.dmem →
      Eventually (step1 Host.exe) R ⟨m₁, r.pc j'⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc j⟩ := by
  refine Run.fallStep r hp hb hj hne (Run.ld_wf r hpre hK.1 ha) hx (Run.ld_match r hxr) fun m₁ hm₁ ↦ ?_
  have hd := dmem_eq_of_match hm₁ hmem rfl
  exact h m₁ hm₁ (Keep.of_dmem hK hd (sp_of hm₁ hsp) (reg_of hm₁ h29)) hd

/-- **A load in the ld environment** as the register's bytes. -/
theorem regB_ld {m m₁ : MachineData} {a o n : Nat} {S' : SState} {x : XReg}
    (hm : Match (Env.ofMachine m [(r.off a, 20)]) S' m₁) (hs : S'.reg x = some (.load 0 o n))
    {bs : List UInt8} (h : BytesAt m.dmem (r.off (a + o)) bs) (hl : bs.length = n) (hn : n ≤ 8) :
    RegB m₁ x n bs := by
  unfold RegB
  rw [hm.regs x _ hs]
  exact ld_load h hl hn

/-- The registers a piece of the head keeps. -/
def KeepsC (S : SState) : Prop :=
  KeepsF S ∧ S.reg .X23 = some (.reg .X23) ∧ S.reg .X26 = some (.reg .X26) ∧
    S.reg .X27 = some (.reg .X27) ∧ S.reg .X0 = some (.reg .X0) ∧ S.reg .X1 = some (.reg .X1) ∧
    S.reg .X12 = some (.reg .X12) ∧ S.reg .X13 = some (.reg .X13)

theorem LvlCore.of_piece {c z : Nat} {m m₁ : MachineData} {rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {S : SState} (h : LvlCore r c z m)
    (hm : Match (Env.ofMachine m rs vars) S m₁) (hk : KeepsC S) (hK : Keep r m₁) (hex : Ex r c m₁)
    (hw56 : r.WordAt m₁ 56 (r.addr (740 + 220 * c))) (hw64 : r.WordAt m₁ 64 (r.leafOf c).toUInt64)
    (h22 : Run.RegIs m₁ .X22 (r.off 7520)) : LvlCore r c z m₁ :=
  ⟨hK, hex, h.hc, h.hz,
    ⟨regIs_keep hm hk.1.1 h.fix.x20, regIs_keep hm hk.1.2.1 h.fix.x24,
      regIs_keep hm hk.1.2.2 h.fix.x28⟩, h22,
    regIs_keep hm hk.2.1 h.x23, regIs_keep hm hk.2.2.1 h.x26, regIs_keep hm hk.2.2.2.1 h.x27,
    hw56, hw64, regIs_keep hm hk.2.2.2.2.1 h.x0, regIs_keep hm hk.2.2.2.2.2.1 h.x1,
    regIs_keep hm hk.2.2.2.2.2.2.1 h.x12, regIs_keep hm hk.2.2.2.2.2.2.2 h.x13⟩

omit [Host] in
theorem bytesAt_of_dmem {m m₁ : MachineData} (hd : m₁.dmem = m.dmem) {a : BitVec 64}
    {bs : List UInt8} (h : BytesAt m.dmem a bs) : BytesAt m₁.dmem a bs := by
  rw [hd]; exact h

omit [Host] in
theorem wordAt_of_dmem {m m₁ : MachineData} (hd : m₁.dmem = m.dmem) {o : Nat} {v : UInt64}
    (h : r.WordAt m o v) : r.WordAt m₁ o v := bytesAt_of_dmem hd h

omit [Host] in
theorem Out.of_dmem {m m₁ : MachineData} (hd : m₁.dmem = m.dmem) : Out r m m₁ :=
  fun _ _ _ _ h ↦ by rw [hd]; exact h

omit [Host] in
/-- The addresses and bytes of the children are the frame's copy of the value or the opening's
path node. -/
theorem sel_cases (r : Run) (c z : Nat) :
    ((r.selA c z).1 = 12864 ∧ (r.selB c z).1 = r.forsUpTo c z ∨
      (r.selA c z).1 = 740 + 220 * c + 20 * z ∧ (r.selB c z).1 = r.pathNode c z) ∧
    ((r.selA c z).2 = 12864 ∧ (r.selB c z).2 = r.forsUpTo c z ∨
      (r.selA c z).2 = 740 + 220 * c + 20 * z ∧ (r.selB c z).2 = r.pathNode c z) := by
  unfold Run.selA Run.selB
  split <;> simp

omit [Host] in
/-- A child's bytes survive a block that does not write the value's copy. -/
theorem sel_keep {c z : Nat} {S : SState} {m m₁ : MachineData} (hc : c < 17) (hz : z < 10)
    (hK₁ : Keep r m₁) (hS : Run.noWriteIn S 12864 20 = true) (hkb : KB r S m m₁) {a : Nat}
    {bs : List UInt8} (hab : (a = 12864 ∧ bs = r.forsUpTo c z) ∨
      (a = 740 + 220 * c + 20 * z ∧ bs = r.pathNode c z))
    (h : BytesAt m.dmem (r.off a) bs) : BytesAt m₁.dmem (r.off a) bs := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hkb 12864 _ (by rw [r.length_forsUpTo]; omega) (by rw [r.length_forsUpTo]; exact hS) h
  · exact r.pathNode_mem hK₁.2.1 hc hz

/-- **After the first child's load** (`b39b`). -/
structure BSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  rb10 : RegB m .X10 8 ((r.selB c z).1.take 8)
  rb11 : RegB m .X11 8 (((r.selB c z).1.drop 8).take 8)
  rb9 : RegB m .X9 4 (((r.selB c z).1.drop 16).take 4)

omit [Host] in
theorem len_sel1 (r : Run) {c z : Nat} (hc : c < 17) (hz : z < 10) : (r.selB c z).1.length = 20 := by
  rcases (sel_cases r c z).1 with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact r.length_forsUpTo c z
  · exact r.length_pathNode hc hz

omit [Host] in
theorem len_sel2 (r : Run) {c z : Nat} (hc : c < 17) (hz : z < 10) : (r.selB c z).2.length = 20 := by
  rcases (sel_cases r c z).2 with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact r.length_forsUpTo c z
  · exact r.length_pathNode hc hz

omit [Host] in
theorem sel_le (r : Run) {c z : Nat} (hc : c < 17) (hz : z < 10) :
    (r.selA c z).1 + 20 ≤ 17344 ∧ (r.selA c z).2 + 20 ≤ 17344 := by
  unfold Run.selA
  split <;> simp <;> omega

/-- **The first child's load** (`b39b`). -/
theorem lvl_b (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : A1St r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b39Offset + 23) ∧ BSt r c z st.data) ⟨m, r.pc (b39Offset + 21)⟩ := by
  have hc17 := h.core.hc
  have hz := h.core.hz
  refine Run.ldFall r hp hpre b39b_in_code rfl (by decide) (x := .X9) (a := (r.selA c z).1)
    run_b39b rfl rfl rfl h.core.keep (sel_le r hc17 hz).1 h.x9 ?_
  intro m₁ hm₁ hK₁ hd
  have hb1 := bytesAt_20' h.b1
  have hl := len_sel1 r hc17 hz
  have hOut : Out r m m₁ := Out.of_dmem hd
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC KeepsF; decide) hK₁
    (h.core.ex.of_out hOut) (wordAt_of_dmem hd h.core.w56) (wordAt_of_dmem hd h.core.w64)
    (regIs_keep hm₁ rfl h.core.x22), regIs_keep hm₁ rfl h.x8, bytesAt_of_dmem hd h.b2, ?_, ?_, ?_⟩
  · exact regB_ld hm₁ (o := 0) (n := 8) rfl hb1.1 (by simp [hl]) le_rfl
  · exact regB_ld hm₁ (o := 8) (n := 8) rfl hb1.2.1 (by simp [hl]) le_rfl
  · exact regB_ld hm₁ (o := 16) (n := 4) rfl hb1.2.2 (by simp [hl]) (by omega)

theorem regB_keep {m m₁ : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (Env.ofMachine m rs vars) S m₁) {x : XReg} {n : Nat} {bs : List UInt8}
    (hs : S.reg x = some (.reg x)) (h : RegB m x n bs) : RegB m₁ x n bs := by
  unfold RegB at *
  rw [reg_of hm hs]
  exact h

/-- **After the first child's outer pieces** (`b39c`): the node address's first byte, `c` saved in
X19, `memset`'s length in X2. -/
structure CSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x2 : Run.RegIs m .X2 (BitVec.ofNat 64 344)
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 c)
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 11264) [0]
  rb11 : RegB m .X11 8 (((r.selB c z).1.drop 8).take 8)
  p1 : BytesAt m.dmem (r.off 13664) ((r.selB c z).1.take 8)
  p3 : BytesAt m.dmem (r.off 13680) (((r.selB c z).1.drop 16).take 4)

/-- **The first child's first and last pieces written** (`b39c`). -/
theorem lvl_c (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : BSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b39Offset + 28) ∧ CSt r c z st.data) ⟨m, r.pc (b39Offset + 23)⟩ := by
  have hc17 := h.core.hc
  have hz := h.core.hz
  have hk : KnownOK r m [(.X22, .ptr 0 7520)] := knownOK_ptr h.core.x22 (knownOK_nil m)
  refine Run.frameFallG r hp hpre b39c_in_code rfl (by decide) (k := [(.X22, .ptr 0 7520)])
    (bs := []) (ws := []) run_b39c (by decide) h.core.keep hk trivial (r.litOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have hsel := sel_cases r c z
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC KeepsF; decide) hK₁
    (h.core.ex.of_out hOut)
    (hkb 56 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.core.w56)
    (hkb 64 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.core.w64)
    (regIs_ptr hm₁ rfl), regIs_lit hm₁ rfl, ?_, regIs_keep hm₁ rfl h.x8, ?_, ?_,
    regB_keep hm₁ rfl h.rb11, ?_, ?_⟩
  · unfold Run.RegIs
    rw [hm₁.regs .X19 _ rfl]
    exact h.core.x26
  · exact sel_keep hc17 hz hK₁ (by decide) hkb hsel.2 h.b2
  · exact r.write_bytes hm₁ (o := 11264) (n := 1) (v := .lit 0) (by omega) (by decide)
      (by show (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [0]; decide)
  · exact write_reg hm₁ (o := 13664) (n := 8) (x := .X10) (by omega) (by decide) h.rb10
  · exact write_reg hm₁ (o := 13680) (n := 4) (x := .X9) (by omega) (by decide) h.rb9

theorem regIs_ld_ptr {m m₁ : MachineData} {a : Nat} {S : SState} {x : XReg}
    (hm : Match (Env.ofMachine m [(r.off a, 20)]) S m₁) (hs : S.reg x = some (.ptr 0 0)) :
    Run.RegIs m₁ x (r.off a) := by
  unfold Run.RegIs
  rw [hm.regs x _ hs]
  simp [Sym.eval, Env.base, Env.ofMachine]

/-- **After the second child's first loads** (`b39d`). -/
structure DSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x2 : Run.RegIs m .X2 (BitVec.ofNat 64 344)
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 c)
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 11264) [0]
  rb11 : RegB m .X11 8 (((r.selB c z).1.drop 8).take 8)
  p1 : BytesAt m.dmem (r.off 13664) ((r.selB c z).1.take 8)
  p3 : BytesAt m.dmem (r.off 13680) (((r.selB c z).1.drop 16).take 4)
  rd10 : RegB m .X10 8 ((r.selB c z).2.take 8)
  rd9 : RegB m .X9 8 (((r.selB c z).2.drop 8).take 8)

/-- **The second child's first loads** (`b39d`). -/
theorem lvl_d (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : CSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b39Offset + 29) ∧ DSt r c z st.data) ⟨m, r.pc (b39Offset + 28)⟩ := by
  have hc17 := h.core.hc
  have hz := h.core.hz
  refine Run.ldFall r hp hpre b39d_in_code rfl (by decide) (x := .X8) (a := (r.selA c z).2)
    run_b39d rfl rfl rfl h.core.keep (sel_le r hc17 hz).2 h.x8 ?_
  intro m₁ hm₁ hK₁ hd
  have hb2 := bytesAt_20' h.b2
  have hl := len_sel2 r hc17 hz
  have hOut : Out r m m₁ := Out.of_dmem hd
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC KeepsF; decide) hK₁
    (h.core.ex.of_out hOut) (wordAt_of_dmem hd h.core.w56) (wordAt_of_dmem hd h.core.w64)
    (regIs_keep hm₁ rfl h.core.x22), regIs_keep hm₁ rfl h.x2, regIs_keep hm₁ rfl h.x19,
    regIs_ld_ptr hm₁ rfl, bytesAt_of_dmem hd h.b2, bytesAt_of_dmem hd h.b0,
    regB_keep hm₁ rfl h.rb11, bytesAt_of_dmem hd h.p1, bytesAt_of_dmem hd h.p3, ?_, ?_⟩
  · exact regB_ld hm₁ (o := 0) (n := 8) rfl hb2.1 (by simp [hl]) le_rfl
  · exact regB_ld hm₁ (o := 8) (n := 8) rfl hb2.2.1 (by simp [hl]) le_rfl

/-- **After the first child's middle write** (`b39e`): the whole first child at `13664`. -/
structure ESt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x2 : Run.RegIs m .X2 (BitVec.ofNat 64 344)
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 c)
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 11264) [0]
  p : BytesAt m.dmem (r.off 13664) (r.selB c z).1
  rd10 : RegB m .X10 8 ((r.selB c z).2.take 8)
  rd9 : RegB m .X9 8 (((r.selB c z).2.drop 8).take 8)

/-- **The first child's middle written** (`b39e`). -/
theorem lvl_e (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : DSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b39Offset + 30) ∧ ESt r c z st.data) ⟨m, r.pc (b39Offset + 29)⟩ := by
  have hc17 := h.core.hc
  have hz := h.core.hz
  have hl := len_sel1 r hc17 hz
  have hl8 : ((r.selB c z).1.take 8).length = 8 := by simp [hl]
  have hl4 : (((r.selB c z).1.drop 16).take 4).length = 4 := by simp [hl]
  refine Run.frameFallG r hp hpre b39e_in_code rfl (by decide) (k := []) (bs := []) (ws := [])
    run_b39e (by decide) h.core.keep (knownOK_nil m) trivial (r.litOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC KeepsF; decide) hK₁
    (h.core.ex.of_out hOut)
    (hkb 56 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.core.w56)
    (hkb 64 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.core.w64)
    (regIs_keep hm₁ rfl h.core.x22), regIs_keep hm₁ rfl h.x2, regIs_keep hm₁ rfl h.x19,
    regIs_keep hm₁ rfl h.x8, sel_keep hc17 hz hK₁ (by decide) hkb (sel_cases r c z).2 h.b2,
    hkb 11264 _ (by simp) (by decide) h.b0, ?_, regB_keep hm₁ rfl h.rd10,
    regB_keep hm₁ rfl h.rd9⟩
  refine bytesAt_20 hl ?_ ?_ ?_
  · exact hkb 13664 _ (by rw [hl8]; omega) (by rw [hl8]; decide) h.p1
  · exact write_reg hm₁ (o := 13664 + 8) (n := 8) (x := .X11) (by omega) (by decide) h.rb11
  · exact hkb (13664 + 16) _ (by rw [hl4]; omega) (by rw [hl4]; decide) h.p3

/-- **After the second child's last load** (`b39f`). -/
structure FSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x2 : Run.RegIs m .X2 (BitVec.ofNat 64 344)
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 c)
  b0 : BytesAt m.dmem (r.off 11264) [0]
  p : BytesAt m.dmem (r.off 13664) (r.selB c z).1
  rd10 : RegB m .X10 8 ((r.selB c z).2.take 8)
  rd9 : RegB m .X9 8 (((r.selB c z).2.drop 8).take 8)
  rd8 : RegB m .X8 4 (((r.selB c z).2.drop 16).take 4)

/-- **The second child's last load** (`b39f`). -/
theorem lvl_f (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : ESt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b39Offset + 31) ∧ FSt r c z st.data) ⟨m, r.pc (b39Offset + 30)⟩ := by
  have hc17 := h.core.hc
  have hz := h.core.hz
  refine Run.ldFall r hp hpre b39f_in_code rfl (by decide) (x := .X8) (a := (r.selA c z).2)
    run_b39f rfl rfl rfl h.core.keep (sel_le r hc17 hz).2 h.x8 ?_
  intro m₁ hm₁ hK₁ hd
  have hb2 := bytesAt_20' h.b2
  have hl := len_sel2 r hc17 hz
  have hOut : Out r m m₁ := Out.of_dmem hd
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC KeepsF; decide) hK₁
    (h.core.ex.of_out hOut) (wordAt_of_dmem hd h.core.w56) (wordAt_of_dmem hd h.core.w64)
    (regIs_keep hm₁ rfl h.core.x22), regIs_keep hm₁ rfl h.x2, regIs_keep hm₁ rfl h.x19,
    bytesAt_of_dmem hd h.b0, bytesAt_of_dmem hd h.p,
    regB_keep hm₁ rfl h.rd10, regB_keep hm₁ rfl h.rd9, ?_⟩
  exact regB_ld hm₁ (o := 16) (n := 4) rfl hb2.2.2 (by simp [hl]) (by omega)

/-- **`memset(a, 0, n)`** after a block, the arguments in registers the block keeps. -/
theorem Run.memsetCallR (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {bs : List (Sym × Nat)} {ws : List Write} {S' : SState}
    (hx : exec ds (fS k bs ws) = some (S', .call NativeRustcArm.Common.Memset.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    (hbs : r.BoundOK m bs) (hws : r.LitOK m ws) {a n : Nat}
    (h0 : ∀ m₁, Match (r.env m) S' m₁ → Run.RegIs m₁ .X0 (r.off a))
    (h1 : ∀ m₁, Match (r.env m) S' m₁ → Run.RegIs m₁ .X1 (BitVec.ofNat 64 0))
    (h2 : ∀ m₁, Match (r.env m) S' m₁ → Run.RegIs m₁ .X2 (BitVec.ofNat 64 n))
    (ha : Scratch a n) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r m₁ → KB r S' m m₁ →
      After r m₁ a n j' (fun m₂ ↦ BytesAt m₂.dmem (r.off a) (List.replicate n 0)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCallG r hp hpre hb hj hx hok hK hk hbs hws hc.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := h0 m₁ hm₁
  have r2 : m₁.regs.X2.toNat = n := by
    have := h2 m₁ hm₁
    unfold Run.RegIs at this
    rw [← getXReg_X2, UInt64.toNat, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have r1 : m₁.regs.X1.toUInt8 = 0 := by
    have := h1 m₁ hm₁
    unfold Run.RegIs at this
    rw [← getXReg_X1, UInt64.toUInt8, UInt64.toNat, this]
    rfl
  refine ⟨r.memset_pre hpre hK₁.1 r0 r2 (by omega), fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.memset_out r0 r2 hQ
  rw [r1] at hB
  exact h m₁ hm₁ hK₁ hkb m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ (by decide) hout) hS
    (kc_of_call hpre hK₁.1 (by omega) (by decide) hout) hB

/-- **A node's children and address built, hasher A cleared** (`b40`): `c` in X19, the key pair's
word in X26. -/
structure PairSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 17
  hz : z < 10
  fix : Fix r m
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 c)
  x26 : Run.RegIs m .X26 ((r.leaf0 <<< 24).toBitVec)
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 z)
  w56 : r.WordAt m 56 (r.addr (740 + 220 * c))
  w64 : r.WordAt m 64 (r.leafOf c).toUInt64
  adrs : BytesAt m.dmem (r.off 11264) (r.nodeAdrsOf c z)
  pair : BytesAt m.dmem (r.off 13664) (r.childrenOf c z)
  zero : BytesAt m.dmem (r.off 7520) (List.replicate 344 0)

/-- **The node's address and second child written, hasher A cleared** (`b39g`, `memset`). -/
theorem lvl_g (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : FSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b40Offset ∧ PairSt r c z st.data) ⟨m, r.pc (b39Offset + 31)⟩ := by
  have hc17 := h.core.hc
  have hz := h.core.hz
  have hleaf := r.leafOf_lt hc17
  have hl1 := len_sel1 r hc17 hz
  have hl2 := len_sel2 r hc17 hz
  have hk : KnownOK r m [(.X12, .lit 3)] := knownOK_lit h.core.x12 (knownOK_nil m)
  refine Run.memsetCallR r hp hpre hc b39g_in_code rfl (k := [(.X12, .lit 3)]) (bs := [])
    (ws := []) run_b39g (by decide) h.core.keep hk trivial (r.litOK_nil m) (a := 7520) (n := 344)
    (fun m₁ hm₁ ↦ regIs_keep hm₁ rfl h.core.x0) (fun m₁ hm₁ ↦ regIs_keep hm₁ rfl h.core.x1)
    (fun m₁ hm₁ ↦ regIs_keep hm₁ rfl h.x2) (by unfold Scratch; decide) ?_
  intro m₁ hm₁ hK₁ hkb m₂ hK₂ hS hkc hz0
  have hOut : Out r m m₂ :=
    (Out.of_kb hkb (by decide)).trans (Out.of_kc hkc (Or.inr (Or.inl ⟨by decide, by decide⟩)))
  have hidx : BytesAt m₁.dmem (r.off 11282)
      (be32 ((c <<< (10 - (z + 1))) + (r.leafOf c >>> (z + 1))).toUInt32) := by
    have hv : (List.range 4).map (byteOf ((Sym.un .rev .W32 (Sym.bin .orr .W32
        (Sym.bin .lslv .W32 (.reg .X26) (.bin .sub .W32 (.lit 9) (.un .trunc .W32 (.reg .X27))))
        (.un .trunc .W32 (.un (.ubfm 1 63) .W64 (.bin .lsrv .W64 (.reg .X13) (.reg .X27)))))).eval
        (r.env m))) = be32 ((c <<< (10 - (z + 1))) + (r.leafOf c >>> (z + 1))).toUInt32 := by
      show (List.range 4).map (byteOf (UnOp.apply .rev .W32 (BinOp.apply .orr .W32
        (BinOp.apply .lslv .W32 (m.regs.getXReg .X26).toBitVec (BinOp.apply .sub .W32
          (BitVec.ofNat 64 9) (UnOp.apply .trunc .W32 (m.regs.getXReg .X27).toBitVec)))
        (UnOp.apply .trunc .W32 (UnOp.apply (.ubfm 1 63) .W64 (BinOp.apply .lsrv .W64
          (m.regs.getXReg .X13).toBitVec (m.regs.getXReg .X27).toBitVec)))))) = _
      rw [h.core.x26, h.core.x27, h.core.x13]
      exact bytes_index hc17 hz hleaf
    exact r.write_bytes hm₁ (o := 11282) (n := 4) (v := _) (by omega)
      (by intro i hi; interval_cases i <;> rfl) hv
  have hheight : BytesAt m₁.dmem (r.off 11278) (be32 (z + 1).toUInt32) := by
    have hv : (List.range 4).map (byteOf ((Sym.un .rev .W32 (Sym.bin .add .W32 (.reg .X27)
        (.lit 1))).eval (r.env m))) = be32 (z + 1).toUInt32 := by
      show (List.range 4).map (byteOf (UnOp.apply .rev .W32 (BinOp.apply .add .W32
        (m.regs.getXReg .X27).toBitVec (BitVec.ofNat 64 1)))) = _
      rw [h.core.x27]
      exact bytes_height z
    exact r.write_bytes hm₁ (o := 11278) (n := 4) (v := _) (by omega)
      (by intro i hi; interval_cases i <;> rfl) hv
  have htree : BytesAt m₁.dmem (r.off 11265) (be64 r.tree0) :=
    r.write_load hm₁ (o := 11265) (a := 72) (n := 8) le_rfl (by omega) (by decide)
      h.core.ex.words.2.2 rfl
  have hthree : BytesAt m₁.dmem (r.off 11273) [3] :=
    r.write_bytes hm₁ (o := 11273) (n := 1) (v := .lit 3) (by omega) (by decide)
      (by show (List.range 1).map (byteOf (BitVec.ofNat 64 3)) = [3]; decide)
  have hkp : BytesAt m₁.dmem (r.off 11274) (be32 r.leaf0.toUInt32) := by
    refine write_reg hm₁ (o := 11274) (n := 4) (x := .X23) (by omega) (by decide) ?_
    rw [h.core.x23]
    exact bytes_kp _ r.leaf0_lt_byte
  have hadrs : BytesAt m₁.dmem (r.off 11264) (r.nodeAdrsOf c z) := by
    rw [Run.nodeAdrsOf, r.forsNodeAdrs_eq']
    exact bytesAt_cat (n := 1) rfl (hkb 11264 _ (by simp) (by decide) h.b0)
      (bytesAt_cat (n := 8) (length_be64' _) htree (bytesAt_cat (n := 1) rfl hthree
        (bytesAt_cat (n := 4) rfl hkp (bytesAt_cat (n := 4) rfl hheight hidx))))
  have hp2 : BytesAt m₁.dmem (r.off 13684) (r.selB c z).2 := by
    refine bytesAt_20 hl2 ?_ ?_ ?_
    · exact write_reg hm₁ (o := 13684) (n := 8) (x := .X10) (by omega) (by decide) h.rd10
    · exact write_reg hm₁ (o := 13684 + 8) (n := 8) (x := .X9) (by omega) (by decide) h.rd9
    · exact write_reg hm₁ (o := 13684 + 16) (n := 4) (x := .X8) (by omega) (by decide) h.rd8
  have hpair : BytesAt m₁.dmem (r.off 13664) (r.childrenOf c z) := by
    rw [r.childrenOf_eq]
    exact bytesAt_cat (n := 20) hl1 (hkb 13664 _ (by omega) (by rw [hl1]; decide) h.p) hp2
  have hla : (r.nodeAdrsOf c z).length = 22 := r.length_forsNodeAdrs _ _ _
  have hlp : (r.childrenOf c z).length = 40 := by
    rw [r.childrenOf_eq, List.length_append, hl1, hl2]
  have hx26 : Run.RegIs m₁ .X26 ((r.leaf0 <<< 24).toBitVec) := by
    unfold Run.RegIs
    rw [hm₁.regs .X26 _ rfl]
    show UnOp.apply .trunc .W32 (m.regs.getXReg .X23).toBitVec = _
    rw [h.core.x23]
    exact trunc_kp _ r.leaf0_lt_byte
  refine .done _ ⟨rfl, hK₂, h.core.ex.of_out hOut, hc17, hz,
    (h.core.fix.of_block hm₁ (by unfold KeepsF; decide)).of_saved hS,
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.x19),
    regIs_of_saved hS (by decide) hx26,
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.core.x27),
    hkc 56 _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; decide))
      (hkb 56 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.core.w56),
    hkc 64 _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; decide))
      (hkb 64 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.core.w64),
    hkc 11264 _ (by rw [hla]; omega) (Or.inr (by omega)) hadrs,
    hkc 13664 _ (by rw [hlp]; omega) (Or.inr (by omega)) hpair, hz0⟩

/-- What the inlined hash keeps: the registers and the bytes the node's head built. -/
structure HC (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 17
  hz : z < 10
  fix : Fix r m
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 c)
  x26 : Run.RegIs m .X26 ((r.leaf0 <<< 24).toBitVec)
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 z)
  w56 : r.WordAt m 56 (r.addr (740 + 220 * c))
  w64 : r.WordAt m 64 (r.leafOf c).toUInt64
  adrs : BytesAt m.dmem (r.off 11264) (r.nodeAdrsOf c z)
  pair : BytesAt m.dmem (r.off 13664) (r.childrenOf c z)
  zero : BytesAt m.dmem (r.off 7520) (List.replicate 200 0)

/-- **The inlined hasher's input in progress**: hasher A's state still zero, the buffer holding
`pre`, its length in the frame and in X23. -/
structure HSt (r : Run) (c z : Nat) (pre : List UInt8) (L : Nat) (m : MachineData) : Prop where
  core : HC r c z m
  buf : BytesAt m.dmem (r.off 7720) pre
  len : BytesAt m.dmem (r.off 7856) (wordBytes L.toUInt64)
  x23 : Run.RegIs m .X23 (BitVec.ofNat 64 L)

omit [Host] in
theorem length_nodeAdrsOf (r : Run) (c z : Nat) : (r.nodeAdrsOf c z).length = 22 :=
  r.length_forsNodeAdrs _ _ _

omit [Host] in
theorem length_childrenOf (r : Run) {c z : Nat} (hc : c < 17) (hz : z < 10) :
    (r.childrenOf c z).length = 40 := by
  rw [r.childrenOf_eq, List.length_append, len_sel1 r hc hz, len_sel2 r hc hz]

/-- The checks a block of the inlined hash must pass to keep `HC`: the registers are atoms, the
writes are in the window and apart from the tree's words, the address, the children and the
state. -/
def hcOK (S : SState) : Bool :=
  winOK S && Run.noWriteIn S 56 8 && Run.noWriteIn S 64 8 && Run.noWriteIn S 11264 22 &&
    Run.noWriteIn S 13664 40 && Run.noWriteIn S 7520 200 &&
    decide (S.reg .X19 = some (.reg .X19)) && decide (S.reg .X24 = some (.reg .X24)) &&
    decide (S.reg .X26 = some (.reg .X26)) && decide (S.reg .X27 = some (.reg .X27))

theorem HC.of_frame {c z : Nat} {S : SState} {m m₁ : MachineData} (h : HC r c z m)
    (hm : Match (r.env m) S m₁) (hK₁ : Keep r m₁) (hkb : KB r S m m₁) (hS : hcOK S = true)
    (r20 : Run.RegIs m₁ .X20 (r.off 7720)) (r28 : Run.RegIs m₁ .X28 (BitVec.ofNat 64 136)) :
    HC r c z m₁ := by
  simp only [hcOK, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, n56⟩, n64⟩, nA⟩, nP⟩, nZ⟩, r19⟩, r24⟩, r26⟩, r27⟩ := hS
  have hla := length_nodeAdrsOf r c z
  have hlp := length_childrenOf r h.hc h.hz
  exact ⟨hK₁, h.ex.of_out (Out.of_kb hkb hw), h.hc, h.hz,
    ⟨r20, regIs_keep hm r24 h.fix.x24, r28⟩,
    regIs_keep hm r19 h.x19, regIs_keep hm r26 h.x26, regIs_keep hm r27 h.x27,
    hkb 56 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; exact n56) h.w56,
    hkb 64 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; exact n64) h.w64,
    hkb 11264 _ (by rw [hla]; omega) (by rw [hla]; exact nA) h.adrs,
    hkb 13664 _ (by rw [hlp]; omega) (by rw [hlp]; exact nP) h.pair,
    hkb 7520 _ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; exact nZ)
      h.zero⟩

/-- A call into the buffer or its length keeps `HC`. -/
theorem HC.of_call {c z a n : Nat} {S : SState} {m m₁ m₂ : MachineData} (h : HC r c z m)
    (hm : Match (r.env m) S m₁) (hK₁ : Keep r m₁) (hkb : KB r S m m₁) (hS : hcOK S = true)
    (r20 : Run.RegIs m₁ .X20 (r.off 7720)) (r28 : Run.RegIs m₁ .X28 (BitVec.ofNat 64 136))
    (hK₂ : Keep r m₂) (hSv : Saved m₁ m₂) (hkc : KC r m₁ m₂ a n) (ha : 7720 ≤ a ∧ a + n ≤ 7864) :
    HC r c z m₂ := by
  have h₁ := h.of_frame hm hK₁ hkb hS r20 r28
  have hla := length_nodeAdrsOf r c z
  have hlp := length_childrenOf r h.hc h.hz
  have hOut : Out r m₁ m₂ := Out.of_kc hkc (Or.inr (Or.inl ⟨by omega, by omega⟩))
  exact ⟨hK₂, h₁.ex.of_out hOut, h.hc, h.hz, h₁.fix.of_saved hSv,
    regIs_of_saved hSv (by decide) h₁.x19, regIs_of_saved hSv (by decide) h₁.x26,
    regIs_of_saved hSv (by decide) h₁.x27,
    hkc 56 _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; omega)) h₁.w56,
    hkc 64 _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; omega)) h₁.w64,
    hkc 11264 _ (by rw [hla]; omega) (Or.inr (by omega)) h₁.adrs,
    hkc 13664 _ (by rw [hlp]; omega) (Or.inr (by omega)) h₁.pair,
    hkc 7520 _ (by rw [List.length_replicate]; omega) (Or.inl (by rw [List.length_replicate]; omega))
      h₁.zero⟩

/-- **The seed copied into the buffer** (`b40`). -/
theorem hash_b40 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : PairSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b43Offset ∧ HSt r c z r.seed 20 st.data) ⟨m, r.pc b40Offset⟩ := by
  have hc17 := h.hc
  have hz := h.hz
  have hk : KnownOK r m [(.X20, .ptr 0 7720)] := knownOK_ptr h.fix.x20 (knownOK_nil m)
  have h0 : BytesAt m.dmem (r.off 7856) (wordBytes (0 : Nat).toUInt64) := by
    have := bytesAt_slice' h.zero 336 8
    have e : ((List.replicate 344 (0 : UInt8)).drop 336).take 8 = wordBytes (0 : Nat).toUInt64 := by
      decide
    rw [e] at this
    exact this
  have hl20 : r.seed.length = 20 := r.length_seed
  have hla : (r.nodeAdrsOf c z).length = 22 := length_nodeAdrsOf r c z
  have hlp : (r.childrenOf c z).length = 40 := length_childrenOf r hc17 hz
  refine Run.frameBrG r hp hpre b40_in_code (by decide) (k := [(.X20, .ptr 0 7720)]) (bs := [])
    (ws := [litE 7856 0]) run_b40 (by decide) h.keep hk trivial
    (r.litOK_cons (o := 7856) (v := 0) h0 (r.litOK_nil m))
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b43_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have hsd := bytesAt_20' (seed_mem h.keep.2.1 : BytesAt m.dmem (r.off 80) r.seed)
  have hz200 : BytesAt m.dmem (r.off 7520) (List.replicate 200 0) :=
    bytesAt_prefix (q := List.replicate 144 0) (by rw [← List.replicate_add]; exact h.zero)
  refine .done _ ⟨rfl, ⟨⟨hK₁, h.ex.of_out hOut, hc17, hz,
    ⟨regIs_ptr hm₁ rfl, regIs_keep hm₁ rfl h.fix.x24, regIs_keep hm₁ rfl h.fix.x28⟩,
    regIs_keep hm₁ rfl h.x19, regIs_keep hm₁ rfl h.x26, regIs_keep hm₁ rfl h.x27,
    hkb 56 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.w56,
    hkb 64 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.w64,
    hkb 11264 _ (by rw [hla]; omega) (by rw [hla]; decide) h.adrs,
    hkb 13664 _ (by rw [hlp]; omega) (by rw [hlp]; decide) h.pair,
    hkb 7520 _ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide) hz200⟩,
    ?_, ?_, ?_⟩⟩
  · refine bytesAt_20 hl20 ?_ ?_ ?_
    · exact r.write_load hm₁ (o := 7720) (a := 80) (n := 8) le_rfl (by omega) (by decide) hsd.1
        (by simp [hl20])
    · exact r.write_load hm₁ (o := 7720 + 8) (a := 80 + 8) (n := 8) le_rfl (by omega) (by decide)
        hsd.2.1 (by simp [hl20])
    · exact r.write_load hm₁ (o := 7720 + 16) (a := 80 + 16) (n := 4) (by omega) (by omega)
        (by decide) hsd.2.2 (by simp [hl20])
  · exact r.write_bytes hm₁ (o := 7856) (n := 8) (v := .lit 20) (by omega) (by decide)
      (bytes_word (BitVec.ofNat 64 20))
  · exact regIs_lit hm₁ rfl

theorem pc_next (r : Run) (j n j' : Nat) (h : j + n = j') :
    NativeRustcArm.Host.addrOf (r.k + j + n) = r.pc j' := by
  rw [Run.pc, ← h, Nat.add_assoc]

/-- **The loop's registers set** (`b43`). -/
theorem hash_b43 (hp : Placed code r.k) (hpre : r.Pre) {c z L N : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre L m) (hn : pre.length = N) (hN : N ≤ 82) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b45Offset ∧ HSt r c z pre L st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X21 (r.off 11264))
      ⟨m, r.pc b43Offset⟩ := by
  refine Run.frameBrG r hp hpre b43_in_code (by decide) (k := []) (bs := []) (ws := []) run_b43
    (by decide) h.core.keep (knownOK_nil m) trivial (r.litOK_nil m)
    (fun env st hpc ↦ pcOk_jump (r.label_of_block hp b45_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide)
    (regIs_keep hm₁ rfl h.core.fix.x20) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_keep hm₁ rfl h.x23⟩, regIs_lit hm₁ rfl, regIs_ptr hm₁ rfl⟩
  · exact hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 7856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The first chunk's bounds** (`b45`). -/
theorem hash_b45 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 20 m) (hn : pre.length = 20)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 22)) (h21 : Run.RegIs m .X21 (r.off 11264)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b46Offset ∧ HSt r c z pre 20 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X21 (r.off 11264) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X1 (BitVec.ofNat 64 42))
      ⟨m, r.pc b45Offset⟩ := by
  have hk : KnownOK r m [(.X28, .lit 136), (.X23, .lit 20), (.X25, .lit 22), (.X21, .ptr 0 11264)] :=
    knownOK_lit h.core.fix.x28 (knownOK_lit h.x23 (knownOK_lit h25 (knownOK_ptr h21 (knownOK_nil m))))
  refine Run.frameBrG r hp hpre b45_in_code (j' := b46Offset) (by decide) (k := [(.X28, .lit 136),
    (.X23, .lit 20), (.X25, .lit 22), (.X21, .ptr 0 11264)]) (bs := []) (ws := []) run_b45
    (by decide) h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide)
    (regIs_keep hm₁ rfl h.core.fix.x20) (regIs_lit hm₁ rfl), ?_,
    ?_, regIs_lit hm₁ rfl⟩, regIs_lit hm₁ rfl, regIs_ptr hm₁ rfl, regIs_lit hm₁ rfl,
    regIs_lit hm₁ rfl⟩
  · exact hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 7856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The first chunk's second bound** (`b46`). -/
theorem hash_b46 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 20 m) (hn : pre.length = 20)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 22)) (h21 : Run.RegIs m .X21 (r.off 11264))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 22)) (h1 : Run.RegIs m .X1 (BitVec.ofNat 64 42)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b47Offset ∧ HSt r c z pre 20 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X21 (r.off 11264) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 22))
      ⟨m, r.pc b46Offset⟩ := by
  have hk : KnownOK r m [(.X1, .lit 42), (.X23, .lit 20)] :=
    knownOK_lit h1 (knownOK_lit h.x23 (knownOK_nil m))
  refine Run.frameBrG r hp hpre b46_in_code (j' := b47Offset) (by decide)
    (k := [(.X1, .lit 42), (.X23, .lit 20)]) (bs := []) (ws := []) run_b46 (by decide)
    h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide)
    (regIs_keep hm₁ rfl h.core.fix.x20) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_keep hm₁ rfl h25,
    regIs_keep hm₁ rfl h21, regIs_keep hm₁ rfl h22⟩
  · exact hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 7856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The address copied into the buffer** (`b47`, `memcpy`). -/
theorem hash_b47 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {pre : List UInt8} {m : MachineData} (h : HSt r c z pre 20 m) (hn : pre.length = 20)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 22)) (h21 : Run.RegIs m .X21 (r.off 11264))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 22)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b48Offset ∧ HSt r c z (pre ++ r.nodeAdrsOf c z) 20 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X21 (r.off 11264) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 22))
      ⟨m, r.pc b47Offset⟩ := by
  have hk : KnownOK r m [(.X20, .ptr 0 7720), (.X23, .lit 20), (.X21, .ptr 0 11264),
      (.X22, .lit 22)] :=
    knownOK_ptr h.core.fix.x20 (knownOK_lit h.x23 (knownOK_ptr h21 (knownOK_lit h22 (knownOK_nil m))))
  have hla := length_nodeAdrsOf r c z
  refine Run.memcpyCallG r hp hpre hc b47_in_code rfl (k := [(.X20, .ptr 0 7720), (.X23, .lit 20),
    (.X21, .ptr 0 11264), (.X22, .lit 22)]) (bs := []) (ws := []) run_b47 (by decide) h.core.keep hk
    trivial (r.litOK_nil m) (a := 7740) (b := 11264) (n := 22) rfl rfl rfl
    (by unfold Scratch; decide) (by omega) (Or.inl (by omega)) hla ?_
  intro m₁ hm₁ hK₁ hkb
  refine ⟨hkb 11264 _ (by rw [hla]; omega) (by rw [hla]; decide) h.core.adrs, ?_⟩
  intro m₂ hK₂ hS hkc hB
  refine .done _ ⟨rfl, ⟨h.core.of_call hm₁ hK₁ hkb (by decide) (regIs_ptr hm₁ rfl)
    (regIs_keep hm₁ rfl h.core.fix.x28) hK₂ hS hkc ⟨by omega, by omega⟩,
    ?_, ?_,
    regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl)⟩,
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h25),
    regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl), regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl)⟩
  · refine bytesAt_cat (n := 20) (by rw [hn]) ?_ hB
    exact hkc 7720 _ (by omega) (Or.inl (by omega))
      (hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf)
  · exact hkc 7856 _ (by rw [length_wordBytes]; omega) (Or.inr (by omega))
      (hkb 7856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len)

/-- **The first chunk accounted for** (`b48`). -/
theorem hash_b48 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 20 m) (hn : pre.length = 42)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 22)) (h21 : Run.RegIs m .X21 (r.off 11264))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 22)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b44Offset ∧ HSt r c z pre 42 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X21 (r.off 11264) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 22))
      ⟨m, r.pc b48Offset⟩ := by
  have hk : KnownOK r m [(.X22, .lit 22)] := knownOK_lit h22 (knownOK_nil m)
  have h20 : BytesAt m.dmem (r.off 7856) (wordBytes (20 : Nat).toUInt64) := h.len
  refine Run.frameBrG r hp hpre b48_in_code (by decide) (k := [(.X22, .lit 22)]) (bs := [])
    (ws := [litE 7856 20]) run_b48 (by decide) h.core.keep hk trivial
    (r.litOK_cons (o := 7856) (v := 20) h20 (r.litOK_nil m))
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b44_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide)
    (regIs_keep hm₁ rfl h.core.fix.x20) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_keep hm₁ rfl h25,
    regIs_keep hm₁ rfl h21, regIs_lit hm₁ rfl⟩
  · exact hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact r.write_bytes hm₁ (o := 7856) (n := 8) (v := .lit 42) (by omega) (by decide)
      (bytes_word (BitVec.ofNat 64 42))

/-- **The first chunk done** (`b44`): the address is all of the first input. -/
theorem hash_b44 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 42 m) (hn : pre.length = 42)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 22)) (h21 : Run.RegIs m .X21 (r.off 11264))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 22)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b51Offset ∧ HSt r c z pre 42 st.data) ⟨m, r.pc b44Offset⟩ := by
  have hk : KnownOK r m [(.X25, .lit 22), (.X22, .lit 22), (.X21, .ptr 0 11264)] :=
    knownOK_lit h25 (knownOK_lit h22 (knownOK_ptr h21 (knownOK_nil m)))
  refine Run.frameBrG r hp hpre b44_in_code (by decide)
    (k := [(.X25, .lit 22), (.X22, .lit 22), (.X21, .ptr 0 11264)]) (bs := []) (ws := [])
    run_b44 (by decide) h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b51_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, h.core.of_frame hm₁ hK₁ hkb (by decide)
    (regIs_keep hm₁ rfl h.core.fix.x20) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_keep hm₁ rfl h.x23⟩
  · exact hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 7856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The second input's registers set** (`b51`). -/
theorem hash_b51 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 42 m) (hn : pre.length = 42) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b53Offset ∧ HSt r c z pre 42 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 40) ∧ Run.RegIs st.data .X21 (r.off 13664))
      ⟨m, r.pc b51Offset⟩ := by
  refine Run.frameBrG r hp hpre b51_in_code (by decide) (k := []) (bs := []) (ws := []) run_b51
    (by decide) h.core.keep (knownOK_nil m) trivial (r.litOK_nil m)
    (fun env st hpc ↦ pcOk_jump (r.label_of_block hp b53_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide)
    (regIs_keep hm₁ rfl h.core.fix.x20) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_keep hm₁ rfl h.x23⟩, regIs_lit hm₁ rfl,
    regIs_ptr hm₁ rfl⟩
  · exact hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 7856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The second chunk's bounds** (`b53`). -/
theorem hash_b53 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 42 m) (hn : pre.length = 42)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 40)) (h21 : Run.RegIs m .X21 (r.off 13664)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b54Offset ∧ HSt r c z pre 42 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 40) ∧ Run.RegIs st.data .X21 (r.off 13664) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 40) ∧ Run.RegIs st.data .X1 (BitVec.ofNat 64 82))
      ⟨m, r.pc b53Offset⟩ := by
  have hk : KnownOK r m [(.X28, .lit 136), (.X23, .lit 42), (.X25, .lit 40), (.X21, .ptr 0 13664)] :=
    knownOK_lit h.core.fix.x28 (knownOK_lit h.x23 (knownOK_lit h25 (knownOK_ptr h21 (knownOK_nil m))))
  refine Run.frameBrG r hp hpre b53_in_code (j' := b54Offset) (by decide) (k := [(.X28, .lit 136),
    (.X23, .lit 42), (.X25, .lit 40), (.X21, .ptr 0 13664)]) (bs := []) (ws := []) run_b53
    (by decide) h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide)
    (regIs_keep hm₁ rfl h.core.fix.x20) (regIs_lit hm₁ rfl),
    ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_lit hm₁ rfl, regIs_ptr hm₁ rfl,
    regIs_lit hm₁ rfl, regIs_lit hm₁ rfl⟩
  · exact hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 7856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The second chunk's second bound** (`b54`). -/
theorem hash_b54 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 42 m) (hn : pre.length = 42)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 40)) (h21 : Run.RegIs m .X21 (r.off 13664))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 40)) (h1 : Run.RegIs m .X1 (BitVec.ofNat 64 82)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b55Offset ∧ HSt r c z pre 42 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 40) ∧ Run.RegIs st.data .X21 (r.off 13664) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 40))
      ⟨m, r.pc b54Offset⟩ := by
  have hk : KnownOK r m [(.X1, .lit 82), (.X23, .lit 42)] :=
    knownOK_lit h1 (knownOK_lit h.x23 (knownOK_nil m))
  refine Run.frameBrG r hp hpre b54_in_code (j' := b55Offset) (by decide)
    (k := [(.X1, .lit 82), (.X23, .lit 42)]) (bs := []) (ws := []) run_b54 (by decide)
    h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide)
    (regIs_keep hm₁ rfl h.core.fix.x20) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_keep hm₁ rfl h25,
    regIs_keep hm₁ rfl h21, regIs_keep hm₁ rfl h22⟩
  · exact hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 7856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The children copied into the buffer** (`b55`, `memcpy`). -/
theorem hash_b55 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {pre : List UInt8} {m : MachineData} (h : HSt r c z pre 42 m) (hn : pre.length = 42)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 40)) (h21 : Run.RegIs m .X21 (r.off 13664))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 40)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b56Offset ∧ HSt r c z (pre ++ r.childrenOf c z) 42 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 40) ∧ Run.RegIs st.data .X21 (r.off 13664) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 40))
      ⟨m, r.pc b55Offset⟩ := by
  have hk : KnownOK r m [(.X20, .ptr 0 7720), (.X23, .lit 42), (.X21, .ptr 0 13664),
      (.X22, .lit 40)] :=
    knownOK_ptr h.core.fix.x20 (knownOK_lit h.x23 (knownOK_ptr h21 (knownOK_lit h22 (knownOK_nil m))))
  have hlp := length_childrenOf r h.core.hc h.core.hz
  refine Run.memcpyCallG r hp hpre hc b55_in_code rfl (k := [(.X20, .ptr 0 7720), (.X23, .lit 42),
    (.X21, .ptr 0 13664), (.X22, .lit 40)]) (bs := []) (ws := []) run_b55 (by decide) h.core.keep hk
    trivial (r.litOK_nil m) (a := 7762) (b := 13664) (n := 40) rfl rfl rfl
    (by unfold Scratch; decide) (by omega) (Or.inl (by omega)) hlp ?_
  intro m₁ hm₁ hK₁ hkb
  refine ⟨hkb 13664 _ (by rw [hlp]; omega) (by rw [hlp]; decide) h.core.pair, ?_⟩
  intro m₂ hK₂ hS hkc hB
  refine .done _ ⟨rfl, ⟨h.core.of_call hm₁ hK₁ hkb (by decide) (regIs_ptr hm₁ rfl)
    (regIs_keep hm₁ rfl h.core.fix.x28) hK₂ hS hkc ⟨by omega, by omega⟩,
    ?_, ?_,
    regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl)⟩,
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h25),
    regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl), regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl)⟩
  · refine bytesAt_cat (n := 42) (by rw [hn]) ?_ hB
    exact hkc 7720 _ (by omega) (Or.inl (by omega))
      (hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf)
  · exact hkc 7856 _ (by rw [length_wordBytes]; omega) (Or.inr (by omega))
      (hkb 7856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len)

/-- **The second chunk accounted for** (`b56`). -/
theorem hash_b56 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 42 m) (hn : pre.length = 82)
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 40)) (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 40))
    (h21 : Run.RegIs m .X21 (r.off 13664)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b52Offset ∧ HSt r c z pre 82 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 40) ∧ Run.RegIs st.data .X21 (r.off 13664) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 40))
      ⟨m, r.pc b56Offset⟩ := by
  have hk : KnownOK r m [(.X22, .lit 40)] := knownOK_lit h22 (knownOK_nil m)
  have h42 : BytesAt m.dmem (r.off 7856) (wordBytes (42 : Nat).toUInt64) := h.len
  refine Run.frameBrG r hp hpre b56_in_code (by decide) (k := [(.X22, .lit 40)]) (bs := [])
    (ws := [litE 7856 42]) run_b56 (by decide) h.core.keep hk trivial
    (r.litOK_cons (o := 7856) (v := 42) h42 (r.litOK_nil m))
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b52_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide)
    (regIs_keep hm₁ rfl h.core.fix.x20) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_keep hm₁ rfl h25,
    regIs_keep hm₁ rfl h21, regIs_lit hm₁ rfl⟩
  · exact hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact r.write_bytes hm₁ (o := 7856) (n := 8) (v := .lit 82) (by omega) (by decide)
      (bytes_word (BitVec.ofNat 64 82))

/-- **The second chunk done** (`b52`). -/
theorem hash_b52 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 82 m) (hn : pre.length = 82)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 40)) (h21 : Run.RegIs m .X21 (r.off 13664))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 40)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b59Offset ∧ HSt r c z pre 82 st.data) ⟨m, r.pc b52Offset⟩ := by
  have hk : KnownOK r m [(.X25, .lit 40), (.X22, .lit 40), (.X21, .ptr 0 13664)] :=
    knownOK_lit h25 (knownOK_lit h22 (knownOK_ptr h21 (knownOK_nil m)))
  refine Run.frameBrG r hp hpre b52_in_code (by decide)
    (k := [(.X25, .lit 40), (.X22, .lit 40), (.X21, .ptr 0 13664)]) (bs := []) (ws := [])
    run_b52 (by decide) h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b59_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, h.core.of_frame hm₁ hK₁ hkb (by decide)
    (regIs_keep hm₁ rfl h.core.fix.x20) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_keep hm₁ rfl h.x23⟩
  · exact hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 7856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- What the last blocks of the hash keep. -/
structure HE (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 17
  hz : z < 10
  fix : Fix r m
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 c)
  x26 : Run.RegIs m .X26 ((r.leaf0 <<< 24).toBitVec)
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 z)
  w56 : r.WordAt m 56 (r.addr (740 + 220 * c))
  w64 : r.WordAt m 64 (r.leafOf c).toUInt64

def heOK (S : SState) : Bool :=
  winOK S && Run.noWriteIn S 56 8 && Run.noWriteIn S 64 8 &&
    decide (S.reg .X19 = some (.reg .X19)) && decide (S.reg .X24 = some (.reg .X24)) &&
    decide (S.reg .X26 = some (.reg .X26)) && decide (S.reg .X27 = some (.reg .X27))

omit [Host] in
theorem HC.toHE {c z : Nat} {m : MachineData} (h : HC r c z m) : HE r c z m :=
  ⟨h.keep, h.ex, h.hc, h.hz, h.fix, h.x19, h.x26, h.x27, h.w56, h.w64⟩

theorem HE.of_frame {c z : Nat} {S : SState} {m m₁ : MachineData} (h : HE r c z m)
    (hm : Match (r.env m) S m₁) (hK₁ : Keep r m₁) (hkb : KB r S m m₁) (hS : heOK S = true)
    (r20 : Run.RegIs m₁ .X20 (r.off 7720)) (r28 : Run.RegIs m₁ .X28 (BitVec.ofNat 64 136)) :
    HE r c z m₁ := by
  simp only [heOK, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨hw, n56⟩, n64⟩, r19⟩, r24⟩, r26⟩, r27⟩ := hS
  exact ⟨hK₁, h.ex.of_out (Out.of_kb hkb hw), h.hc, h.hz,
    ⟨r20, regIs_keep hm r24 h.fix.x24, r28⟩,
    regIs_keep hm r19 h.x19, regIs_keep hm r26 h.x26, regIs_keep hm r27 h.x27,
    hkb 56 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; exact n56) h.w56,
    hkb 64 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; exact n64) h.w64⟩

theorem HE.of_call {c z a n : Nat} {S : SState} {m m₁ m₂ : MachineData} (h : HE r c z m)
    (hm : Match (r.env m) S m₁) (hK₁ : Keep r m₁) (hkb : KB r S m m₁) (hS : heOK S = true)
    (r20 : Run.RegIs m₁ .X20 (r.off 7720)) (r28 : Run.RegIs m₁ .X28 (BitVec.ofNat 64 136))
    (hK₂ : Keep r m₂) (hSv : Saved m₁ m₂) (hkc : KC r m₁ m₂ a n)
    (ha : (7520 ≤ a ∧ a + n ≤ 14600) ∨ (16064 ≤ a ∧ a + n ≤ 16264)) : HE r c z m₂ := by
  have h₁ := h.of_frame hm hK₁ hkb hS r20 r28
  exact ⟨hK₂, h₁.ex.of_out (Out.of_kc hkc (Or.inr ha)), h.hc, h.hz, h₁.fix.of_saved hSv,
    regIs_of_saved hSv (by decide) h₁.x19, regIs_of_saved hSv (by decide) h₁.x26,
    regIs_of_saved hSv (by decide) h₁.x27,
    hkc 56 _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; omega)) h₁.w56,
    hkc 64 _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; omega)) h₁.w64⟩

/-- **After the state's copy** (`b59`): the input `T` in the buffer, hasher A's zero state copied
to `16064`. -/
structure HF (r : Run) (c z : Nat) (T : List UInt8) (m : MachineData) : Prop where
  e : HE r c z m
  x23 : Run.RegIs m .X23 (BitVec.ofNat 64 82)
  buf : BytesAt m.dmem (r.off 7720) T
  st : BytesAt m.dmem (r.off 16064) (List.replicate 200 0)

/-- **The hasher's state copied** (`b59`, `memcpy`). -/
theorem hash_b59 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {T : List UInt8} {m : MachineData} (h : HSt r c z T 82 m) (hT : T.length = 82) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b60Offset ∧ HF r c z T st.data) ⟨m, r.pc b59Offset⟩ := by
  refine Run.memcpyCallG r hp hpre hc b59_in_code rfl (k := []) (bs := []) (ws := []) run_b59
    (by decide) h.core.keep (knownOK_nil m) trivial (r.litOK_nil m) (a := 16064) (b := 7520)
    (n := 200) rfl rfl rfl (by unfold Scratch; decide) (by omega) (Or.inr (by omega))
    (bs' := List.replicate 200 0) (List.length_replicate ..) ?_
  intro m₁ hm₁ hK₁ hkb
  refine ⟨hkb 7520 _ (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; decide) h.core.zero, ?_⟩
  intro m₂ hK₂ hS hkc hB
  refine .done _ ⟨rfl, ⟨h.core.toHE.of_call hm₁ hK₁ hkb (by decide)
      (regIs_keep hm₁ rfl h.core.fix.x20) (regIs_keep hm₁ rfl h.core.fix.x28) hK₂ hS hkc
      (Or.inr ⟨by omega, by omega⟩),
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.x23), ?_, hB⟩⟩
  exact hkc 7720 _ (by omega) (Or.inl (by omega))
    (hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf)

/-- **The buffer's size checked** (`b60`). -/
theorem hash_b60 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {T : List UInt8}
    {m : MachineData} (h : HF r c z T m) (hT : T.length = 82) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b61Offset ∧ HF r c z T st.data) ⟨m, r.pc b60Offset⟩ := by
  have hk : KnownOK r m [(.X23, .lit 82)] := knownOK_lit h.x23 (knownOK_nil m)
  refine Run.frameBrG r hp hpre b60_in_code (j' := b61Offset) (by decide) (k := [(.X23, .lit 82)])
    (bs := []) (ws := []) run_b60 (by decide) h.e.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, h.e.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.e.fix.x20)
    (regIs_keep hm₁ rfl h.e.fix.x28), regIs_lit hm₁ rfl, ?_, ?_⟩
  · exact hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 16064 _ (by rw [List.length_replicate]; omega)
      (by rw [List.length_replicate]; decide) h.st

/-- **The padded block's buffer** at `14464`. -/
structure HK (r : Run) (c z : Nat) (T : List UInt8) (m : MachineData) : Prop where
  e : HE r c z m
  x23 : Run.RegIs m .X23 (BitVec.ofNat 64 82)
  st : BytesAt m.dmem (r.off 16064) (List.replicate 200 0)
  k : BytesAt m.dmem (r.off 14464) (T ++ List.replicate 54 0)

/-- **The buffer copied to the padded block's buffer** (`b61`, `memcpy`). -/
theorem hash_b61 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {T : List UInt8} {m : MachineData} (h : HF r c z T m) (hT : T.length = 82) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b62Offset ∧ HK r c z T st.data) ⟨m, r.pc b61Offset⟩ := by
  have hk : KnownOK r m [(.X20, .ptr 0 7720), (.X23, .lit 82)] :=
    knownOK_ptr h.e.fix.x20 (knownOK_lit h.x23 (knownOK_nil m))
  refine Run.memcpyCallG r hp hpre hc b61_in_code rfl (k := [(.X20, .ptr 0 7720), (.X23, .lit 82)])
    (bs := []) (ws := []) run_b61 (by decide) h.e.keep hk trivial (r.litOK_nil m) (a := 14464)
    (b := 7720) (n := 82) rfl rfl rfl (by unfold Scratch; decide) (by omega) (Or.inr (by omega))
    hT ?_
  intro m₁ hm₁ hK₁ hkb
  refine ⟨hkb 7720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf, ?_⟩
  intro m₂ hK₂ hS hkc hB
  refine .done _ ⟨rfl, h.e.of_call hm₁ hK₁ hkb (by decide) (regIs_ptr hm₁ rfl)
      (regIs_keep hm₁ rfl h.e.fix.x28) hK₂ hS hkc (Or.inl ⟨by omega, by omega⟩),
    regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl), ?_, ?_⟩
  · exact hkc 16064 _ (by rw [List.length_replicate]; omega) (Or.inr (by omega))
      (hkb 16064 _ (by rw [List.length_replicate]; omega)
        (by rw [List.length_replicate]; decide) h.st)
  · refine bytesAt_cat (n := 82) hT hB ?_
    exact hkc (14464 + 82) _ (by rw [List.length_replicate]; omega) (Or.inr (by omega))
      (write_zeros hm₁ (o := 14464 + 82) (n := 54) (by omega) (by decide))

/-- **After the hash** (`b62`): the state at `16064`. -/
structure HG (r : Run) (c z : Nat) (T : List UInt8) (m : MachineData) : Prop where
  e : HE r c z m
  x21 : Run.RegIs m .X21 (r.off 14464)
  out : BytesAt m.dmem (r.off 16064) (Keccak.keccakF (xorBlock (List.replicate 200 0) (finalBlock T)))

/-- **The padded block absorbed and permuted** (`b62`, `keccak_f`). -/
theorem hash_b62 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {T : List UInt8} {m : MachineData} (h : HK r c z T m) (hT : T.length = 82) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b63Offset ∧ HG r c z T st.data) ⟨m, r.pc b62Offset⟩ := by
  have hk : KnownOK r m [(.X23, .lit 82)] := knownOK_lit h.x23 (knownOK_nil m)
  refine Run.keccakFCallG r hp hpre hc b62_in_code rfl (k := [(.X23, .lit 82)]) (bs := [])
    (ws := []) run_b62 (by decide) h.e.keep hk trivial (r.litOK_nil m) (a := 16064) rfl
    (by unfold Scratch; decide) ?_
  intro m₁ hm₁ hK₁ hkb
  have hwf := r.frame_wf hpre h.e.keep.1 (fun _ ↦ 0)
  have hblk : BytesAt (r.env m).mem0 (r.base + BitVec.ofNat 64 14464)
      (T ++ List.replicate (136 - 82) 0) := h.k
  have hxor := NativeRustcArm.InlineTh.xorFinal hm₁ hwf (r := 0) (b := r.base) (sz := 17344) rfl
    (oA := 16064) (oK := 14464) (L := 82) (by omega) (by decide +kernel) hT (by omega) hblk
  have hz : bytesOf (r.env m).mem0 (r.base + BitVec.ofNat 64 16064) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt h.st
    rwa [List.length_replicate] at this
  rw [hz] at hxor
  intro m₂ hK₂ hS hkc hB
  have hl : (xorBlock (List.replicate 200 0) (finalBlock T)).length = 200 := by
    rw [xorBlock, length_stateBytes]
  have hb' := bytesOf_of_bytesAt hxor
  rw [hl] at hb'
  refine .done _ ⟨rfl, h.e.of_call hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.e.fix.x20)
      (regIs_keep hm₁ rfl h.e.fix.x28) hK₂ hS hkc (Or.inr ⟨by omega, by omega⟩),
    regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl), ?_⟩
  have hb'' : bytesOf m₁.dmem (r.off 16064) 200 = xorBlock (List.replicate 200 0) (finalBlock T) := hb'
  rw [hb''] at hB
  exact hB

/-- **The node loop's end state**: after ten steps, the root at `12064`. -/
structure LvlEnd (r : Run) (c : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 17
  fix : Fix r m
  x21 : Run.RegIs m .X21 (r.off 14464)
  x22 : Run.RegIs m .X22 (r.off 7520)
  x23 : Run.RegIs m .X23 ((r.leaf0 <<< 24).toBitVec)
  x26 : Run.RegIs m .X26 (BitVec.ofNat 64 c)
  cur : BytesAt m.dmem (r.off 12064) (r.forsUpTo c 10)

omit [Host] in
/-- **A node's hash is the first 20 bytes of the permuted state.** -/
theorem forsUpTo_state (r : Run) {c z : Nat} (hc : c < 17) (hz : z < 10) :
    r.forsUpTo c (z + 1) = (Keccak.keccakF (xorBlock (List.replicate 200 0) (finalBlock
      (r.seed ++ r.nodeAdrsOf c z ++ r.childrenOf c z)))).take 20 := by
  rw [Run.forsUpTo_succ, Run.forsStep_eq]
  have hlen : (r.seed ++ r.nodeAdrsOf c z ++ r.childrenOf c z).length < 136 := by
    rw [List.length_append, List.length_append, r.length_seed, length_nodeAdrsOf,
      length_childrenOf r hc hz]
    omega
  unfold th
  rw [NativeRustcArm.InlineTh.hashBytes_short hlen, List.take_take]
  rfl

omit [Host] in
theorem length_keccakF' (st : List UInt8) : (Keccak.keccakF st).length = 200 := by
  rw [Keccak.keccakF, length_stateBytes]

omit [Host] in
/-- The first `k` bytes of a load of `n` known bytes. -/
theorem bytes_load_take {m : MachineData} {vars : Nat → BitVec 64} {o n k : Nat} {bs : List UInt8}
    (h : BytesAt m.dmem (r.off o) bs) (hl : bs.length = n) (hn : n ≤ 8) (hk : k ≤ n) :
    (List.range k).map (byteOf ((r.env m vars).load 0 o n)) = bs.take k := by
  apply List.ext_getElem (by simp; omega)
  intro t h1 h2
  have ht : t < k := by simpa using h1
  rw [List.getElem_map, List.getElem_range, byteOf_load (by omega : t < n) hn]
  show (m.dmem.get? (r.base + BitVec.ofNat 64 (o + t))).getD 0 = _
  rw [show r.base + BitVec.ofNat 64 (o + t) = r.off o + BitVec.ofNat 64 t by
    rw [Run.off_add]; rfl, h t (by omega)]
  simp

/-- **The node's value stored** (`b63`) and the loop's next turn. -/
theorem hash_b63 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : HG r c z (r.seed ++ r.nodeAdrsOf c z ++ r.childrenOf c z) m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (z + 1 < 10 ∧ st.pc = r.pc b39Offset ∧ LvlSt r c (z + 1) st.data) ∨
        (z + 1 = 10 ∧ st.pc = r.pc b64Offset ∧ LvlEnd r c st.data)) ⟨m, r.pc b63Offset⟩ := by
  have hc17 := h.e.hc
  have hz := h.e.hz
  generalize hT : r.seed ++ r.nodeAdrsOf c z ++ r.childrenOf c z = T at h
  have hS200 := length_keccakF' (xorBlock (List.replicate 200 0) (finalBlock T))
  generalize hS : Keccak.keccakF (xorBlock (List.replicate 200 0) (finalBlock T)) = S at h hS200
  have hfin : r.forsUpTo c (z + 1) = S.take 20 := by
    rw [← hS, ← hT]; exact forsUpTo_state r hc17 hz
  have hl6 : Labels.label ".LSphincsVerify_6" = r.pc b39Offset :=
    r.label_of_block hp b39_in_code (l := ".LSphincsVerify_6") rfl
  have hc10 : ∀ z : Nat, z < 10 → (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64
      (BitVec.ofNat 64 z) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 10))) = decide (z + 1 ≠ 10) := by
    decide +kernel
  have hcond : SBool.eval (r.env m) (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .X27) (.lit 1))
      (.lit 10)).not = decide (z + 1 ≠ 10) := by
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (m.regs.getXReg .X27).toBitVec
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 10))) = _
    rw [h.e.x27]
    exact hc10 z hz
  refine Run.condStep r hp hpre b63_in_code (j' := b64Offset) (by decide) (by decide)
    (k := []) run_b63 (by decide) h.e.keep (knownOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have h8 := bytesAt_slice' h.out 0 8
  have h16 := bytesAt_slice' h.out 8 8
  have h27 := bytesAt_slice' h.out 16 8
  rw [hS] at h8 h16 h27
  have hcur : BytesAt m₁.dmem (r.off 12064) (r.forsUpTo c (z + 1)) := by
    rw [hfin]
    refine bytesAt_20 (by simp [hS200]) ?_ ?_ ?_
    · rw [List.take_take]
      exact r.write_load hm₁ (o := 12064) (a := 16064) (n := 8) le_rfl (by omega) (by decide)
        (by simpa using h8) (by simp [hS200])
    · rw [show ((S.take 20).drop 8).take 8 = (S.drop 8).take 8 by
        simp [List.drop_take, List.take_take]]
      exact r.write_load hm₁ (o := 12064 + 8) (a := 16064 + 8) (n := 8) le_rfl (by omega)
        (by decide) h16 (by simp [hS200])
    · rw [show ((S.take 20).drop 16).take 4 = ((S.drop 16).take 8).take 4 by
        simp [List.drop_take, List.take_take]]
      exact r.write_bytes hm₁ (o := 12064 + 16) (n := 4) (v := .load 0 16080 8) (by omega)
        (by decide) (bytes_load_take (vars := fun _ ↦ 0) h27 (by simp [hS200]) le_rfl (by omega))
  have hx27 : Run.RegIs m₁ .X27 (BitVec.ofNat 64 (z + 1)) := by
    unfold Run.RegIs
    rw [hm₁.regs .X27 _ rfl]
    show BinOp.apply .add .W64 (m.regs.getXReg .X27).toBitVec (BitVec.ofNat 64 1) = _
    rw [h.e.x27]
    simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]
    exact (BitVec.ofNat_add _ _).symm
  have hx26 : Run.RegIs m₁ .X26 (BitVec.ofNat 64 c) := by
    unfold Run.RegIs
    rw [hm₁.regs .X26 _ rfl]
    exact h.e.x19
  have hx23 : Run.RegIs m₁ .X23 ((r.leaf0 <<< 24).toBitVec) := by
    unfold Run.RegIs
    rw [hm₁.regs .X23 _ rfl]
    show UnOp.apply .trunc .W32 (m.regs.getXReg .X26).toBitVec = _
    rw [h.e.x26]
    exact trunc_kp _ r.leaf0_lt_byte
  have hw56 := hkb 56 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide)
    h.e.w56
  have hw64 := hkb 64 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide)
    h.e.w64
  have hex := h.e.ex.of_out hOut
  have hfix := h.e.fix.of_block hm₁ (by unfold KeepsF; decide)
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [hcond] at hc
    have hne : z + 1 ≠ 10 := by simpa using hc
    refine .done _ (Or.inl ⟨by omega, hl6, hK₁, hex, hc17, by omega, hfix, regIs_ptr hm₁ rfl,
      hx23, hx26, hx27, hw56, hw64, hcur⟩)
  · rw [hcond] at hc
    have heq : z + 1 = 10 := by simpa using hc
    rw [heq] at hcur
    exact .done _ (Or.inr ⟨heq, rfl, hK₁, hex, hc17, hfix, regIs_keep hm₁ rfl h.x21,
      regIs_ptr hm₁ rfl, hx23, hx26, hcur⟩)

/-- **One node of a tree** (`b39` to `b63`): from the value after `z` steps to the value after
`z + 1`, at the next node's head or at the loop's end. -/
theorem lvl_step (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : LvlSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (z + 1 < 10 ∧ st.pc = r.pc b39Offset ∧ LvlSt r c (z + 1) st.data) ∨
        (z + 1 = 10 ∧ st.pc = r.pc b64Offset ∧ LvlEnd r c st.data)) ⟨m, r.pc b39Offset⟩ := by
  have hc17 := h.hc
  have hz := h.hz
  have l1 : (r.seed ++ r.nodeAdrsOf c z).length = 42 := by
    rw [List.length_append, r.length_seed, length_nodeAdrsOf]
  have l2 : (r.seed ++ r.nodeAdrsOf c z ++ r.childrenOf c z).length = 82 := by
    rw [List.length_append, l1, length_childrenOf r hc17 hz]
  refine r.stage (lvl_a1 hp hpre h) ?_
  intro m1 h1
  refine r.stage (lvl_b hp hpre h1) ?_
  intro m2 h2
  refine r.stage (lvl_c hp hpre h2) ?_
  intro m3 h3
  refine r.stage (lvl_d hp hpre h3) ?_
  intro m4 h4
  refine r.stage (lvl_e hp hpre h4) ?_
  intro m5 h5
  refine r.stage (lvl_f hp hpre h5) ?_
  intro m6 h6
  refine r.stage (lvl_g hp hc hpre h6) ?_
  intro m7 h7
  refine r.stage (hash_b40 hp hpre h7) ?_
  intro m8 h8
  refine Eventually.bind (hash_b43 hp hpre h8 r.length_seed (by omega)) ?_
  rintro ⟨m9, pcm9⟩ ⟨hpc, h9, x25, x21⟩
  dsimp only at hpc h9 x25 x21
  subst hpc
  refine Eventually.bind (hash_b45 hp hpre h9 r.length_seed x25 x21) ?_
  rintro ⟨m10, pcm10⟩ ⟨hpc, h10, x25, x21, x22, x1⟩
  dsimp only at hpc h10 x25 x21 x22 x1
  subst hpc
  refine Eventually.bind (hash_b46 hp hpre h10 r.length_seed x25 x21 x22 x1) ?_
  rintro ⟨m11, pcm11⟩ ⟨hpc, h11, x25, x21, x22⟩
  dsimp only at hpc h11 x25 x21 x22
  subst hpc
  refine Eventually.bind (hash_b47 hp hpre hc h11 r.length_seed x25 x21 x22) ?_
  rintro ⟨m12, pcm12⟩ ⟨hpc, h12, x25, x21, x22⟩
  dsimp only at hpc h12 x25 x21 x22
  subst hpc
  refine Eventually.bind (hash_b48 hp hpre h12 l1 x25 x21 x22) ?_
  rintro ⟨m13, pcm13⟩ ⟨hpc, h13, x25, x21, x22⟩
  dsimp only at hpc h13 x25 x21 x22
  subst hpc
  refine r.stage (hash_b44 hp hpre h13 l1 x25 x21 x22) ?_
  intro m14 h14
  refine Eventually.bind (hash_b51 hp hpre h14 l1) ?_
  rintro ⟨m15, pcm15⟩ ⟨hpc, h15, x25, x21⟩
  dsimp only at hpc h15 x25 x21
  subst hpc
  refine Eventually.bind (hash_b53 hp hpre h15 l1 x25 x21) ?_
  rintro ⟨m16, pcm16⟩ ⟨hpc, h16, x25, x21, x22, x1⟩
  dsimp only at hpc h16 x25 x21 x22 x1
  subst hpc
  refine Eventually.bind (hash_b54 hp hpre h16 l1 x25 x21 x22 x1) ?_
  rintro ⟨m17, pcm17⟩ ⟨hpc, h17, x25, x21, x22⟩
  dsimp only at hpc h17 x25 x21 x22
  subst hpc
  refine Eventually.bind (hash_b55 hp hpre hc h17 l1 x25 x21 x22) ?_
  rintro ⟨m18, pcm18⟩ ⟨hpc, h18, x25, x21, x22⟩
  dsimp only at hpc h18 x25 x21 x22
  subst hpc
  refine Eventually.bind (hash_b56 hp hpre h18 l2 x22 x25 x21) ?_
  rintro ⟨m19, pcm19⟩ ⟨hpc, h19, x25, x21, x22⟩
  dsimp only at hpc h19 x25 x21 x22
  subst hpc
  refine r.stage (hash_b52 hp hpre h19 l2 x25 x21 x22) ?_
  intro m20 h20
  refine r.stage (hash_b59 hp hpre hc h20 l2) ?_
  intro m21 h21
  refine r.stage (hash_b60 hp hpre h21 l2) ?_
  intro m22 h22
  refine r.stage (hash_b61 hp hpre hc h22 l2) ?_
  intro m23 h23
  refine r.stage (hash_b62 hp hpre hc h23 l2) ?_
  intro m24 h24
  exact hash_b63 hp hpre h24

/-- **A tree's nodes** (`b39` to `b63`): from the leaf at height `z` to the root. -/
theorem lvl_loop (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} :
    ∀ (n z : Nat) (m : MachineData), z + n = 10 → LvlSt r c z m →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = r.pc b64Offset ∧ LvlEnd r c st.data) ⟨m, r.pc b39Offset⟩ := by
  intro n
  induction n with
  | zero => intro z m hn h; have := h.hz; omega
  | succ n ih =>
    intro z m hn h
    refine Eventually.bind (lvl_step hp hc hpre h) ?_
    rintro ⟨m', pc⟩ (⟨hlt, hpc, h'⟩ | ⟨heq, hpc, he⟩)
    · dsimp only at hpc h'
      subst hpc
      exact ih (z + 1) m' (by omega) h'
    · dsimp only at hpc he
      subst hpc
      exact .done _ ⟨rfl, he⟩

/-! ## The root's store (`b64`) -/

/-- The state the root's store starts from, tree `c`. -/
def t64 (c : Nat) : SState := fS [(.X26, .lit c)]

/-- Region 0's bytes `o .. o + n` are each the newest write of `v`. -/
def chkW (S : SState) (o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun i ↦ decide (findWrite 0 (o + i) S.mem = some (v, i))

/-- **The checks of the root's store** at tree `c`, run on the literal state. -/
def chk64 (c : Nat) : Bool :=
  match exec b64 (t64 c) with
  | some (S, .cond (.lit b) l) =>
    keepOK S && (b == decide (c + 1 ≠ 17)) && decide (l = ".LSphincsVerify_5") &&
      chkW S (16868 + 20 * c) 8 (.load 0 12064 8) &&
      chkW S (16868 + 20 * c + 8) 8 (.load 0 12072 8) &&
      chkW S (16868 + 20 * c + 16) 4 (.load 0 12080 4) &&
      Run.noWriteIn S 40 8 && Run.noWriteIn S 48 8 && Run.noWriteIn S 72 8 &&
      Run.noWriteIn S 15272 136 && Run.noWriteIn S 16868 (20 * c) &&
      decide (S.reg .X9 = some (.lit 220)) && decide (S.reg .X10 = some (.lit 3)) &&
      decide (S.reg .X11 = some (.load 0 72 8)) && decide (S.reg .X25 = some (.load 0 40 8)) &&
      decide (S.reg .X26 = some (.lit (c + 1))) && decide (S.reg .X20 = some (.reg .X20)) &&
      decide (S.reg .X21 = some (.reg .X21)) && decide (S.reg .X22 = some (.reg .X22)) &&
      decide (S.reg .X23 = some (.reg .X23)) && decide (S.reg .X24 = some (.reg .X24)) &&
      decide (S.reg .X28 = some (.reg .X28))
  | _ => false

omit [Host] in
theorem chk64_all : ∀ c, c < 17 → chk64 c = true := by decide +kernel

/-- **The root stored and the next tree's head** (`b64`). -/
theorem root_store (hp : Placed code r.k) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LvlEnd r c m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (c + 1 < 17 ∧ st.pc = r.pc b33Offset ∧ Head r (c + 1) st.data) ∨
        (c + 1 = 17 ∧ st.pc = r.pc b65Offset ∧ r.AtForsEnd st.data)) ⟨m, r.pc b64Offset⟩ := by
  have hc17 := h.hc
  have hchk := chk64_all c hc17
  unfold chk64 at hchk
  split at hchk
  swap
  · simp at hchk
  rename_i S b l hx
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hb⟩, hl⟩, w1⟩, w2⟩, w3⟩, n40⟩, n48⟩, n72⟩, nL⟩, nR⟩,
    r9⟩, r10⟩, r11⟩, r25⟩, r26⟩, r20⟩, r21⟩, r22⟩, r23⟩, r24⟩, r28⟩ := hchk
  have hk0 : KnownOK r m [(.X26, .lit c)] := knownOK_lit h.x26 (knownOK_nil m)
  have hw : ∀ (o n : Nat) (v : Sym), chkW S o n v = true →
      ∀ i < n, findWrite 0 (o + i) S.mem = some (v, i) := by
    intro o n v hv i hi
    have := List.all_eq_true.mp hv i (List.mem_range.mpr hi)
    simpa using this
  have facts : ∀ m₁, Match (r.env m) S m₁ → Keep r m₁ → KB r S m m₁ →
      Ex r (c + 1) m₁ ∧ r.ForsRegs (c + 1) m₁ ∧
        wordBytes (m₁.regs.getXReg .X11) = be64 r.tree0 := by
    intro m₁ hm₁ hK₁ hkb
    have hlr := r.length_roots (c := c) (by omega)
    have hroot : BytesAt m₁.dmem (r.off (16868 + 20 * c)) (r.forsRoot c) := by
      rw [r.forsRoot_eq hc17]
      obtain ⟨c1, c2, c3⟩ := bytesAt_20' h.cur
      refine bytesAt_20 (r.length_forsUpTo c 10) ?_ ?_ ?_
      · exact r.write_load hm₁ (o := 16868 + 20 * c) (a := 12064) (n := 8) le_rfl (by omega)
          (hw _ _ _ w1) c1 (by simp [r.length_forsUpTo])
      · exact r.write_load hm₁ (o := 16868 + 20 * c + 8) (a := 12064 + 8) (n := 8) le_rfl
          (by omega) (hw _ _ _ w2) c2 (by simp [r.length_forsUpTo])
      · exact r.write_load hm₁ (o := 16868 + 20 * c + 16) (a := 12064 + 16) (n := 4) (by omega)
          (by omega) (hw _ _ _ w3) c3 (by simp [r.length_forsUpTo])
    have hl := r.leaves_length
    have hleaves : (wordsBytes (r.leaves.map Nat.toUInt64)).length = 136 := by
      rw [Proof.length_wordsBytes, List.length_map, hl]
    have hx11 : m₁.regs.getXReg .X11 = UInt64.ofBitVec ((r.env m).load 0 72 8) := by
      have := hm₁.regs .X11 _ r11
      rw [← UInt64.toBitVec_inj, UInt64.toBitVec_ofBitVec]
      exact this
    have hx11' : wordBytes (m₁.regs.getXReg .X11) = be64 r.tree0 := by
      rw [hx11, ← bytes_word]
      exact r.bytes_load h.ex.words.2.2 (by simp [length_be64']) le_rfl
    have hex : Ex r (c + 1) m₁ := by
      refine ⟨by omega, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · exact hkb 40 _ (by rw [length_wordBytes]; omega)
          (by rw [length_wordBytes]; exact n40) h.ex.words.1
      · exact hkb 48 _ (by rw [length_wordBytes]; omega)
          (by rw [length_wordBytes]; exact n48) h.ex.words.2.1
      · exact hkb 72 _ (by rw [length_be64']; omega) (by rw [length_be64']; exact n72)
          h.ex.words.2.2
      · exact hkb 15272 _ (by rw [hleaves]; omega) (by rw [hleaves]; exact nL) h.ex.leaves
      · rw [List.range_succ, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
          List.flatten_cons, List.flatten_nil, List.append_nil]
        exact bytesAt_cat (n := 20 * c) hlr (hkb 16868 _ (by rw [hlr]; omega)
          (by rw [hlr]; exact nR) h.ex.roots) hroot
    have hx25 : Run.RegIs m₁ .X25 (r.off 15272) := by
      unfold Run.RegIs
      rw [hm₁.regs .X25 _ r25]
      exact r.load_word h.ex.words.1
    refine ⟨hex, ⟨regIs_lit hm₁ r9, regIs_lit hm₁ r10, hx11', regIs_keep hm₁ r21 h.x21,
      regIs_keep hm₁ r23 h.x23, regIs_keep hm₁ r24 h.fix.x24, hx25, regIs_lit hm₁ r26,
      regIs_keep hm₁ r28 h.fix.x28, regIs_keep hm₁ r20 h.fix.x20, regIs_keep hm₁ r22 h.x22⟩, hx11'⟩
  by_cases hlast : c + 1 = 17
  · have hb' : b = false := by simp [hb, hlast]
    subst hb'
    refine Run.frameBrG r hp hpre b64_in_code (j' := b65Offset) (by decide)
      (k := [(.X26, .lit c)]) (bs := []) (ws := []) hx hk h.keep hk0 trivial
      (r.litOK_nil m) (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
    intro m₁ hm₁ hK₁ hkb
    obtain ⟨hex, hfr, h11⟩ := facts m₁ hm₁ hK₁ hkb
    refine .done _ (Or.inr ⟨hlast, rfl, hK₁.1, hK₁.2.1, hK₁.2.2, ?_, h11, hfr.2.2.2.2.2.2.2.2.2.2,
      hfr.2.2.2.2.1, hfr.2.2.2.2.2.1⟩)
    have := hex.roots
    rwa [hlast] at this
  · have hb' : b = true := by simp [hb, hlast]
    subst hb'
    have hl5 : Labels.label l = r.pc b33Offset := by
      rw [hl]; exact r.label_of_block hp b33_in_code (l := ".LSphincsVerify_5") rfl
    refine Run.frameBrG r hp hpre b64_in_code (j' := b33Offset) (by decide)
      (k := [(.X26, .lit c)]) (bs := []) (ws := []) hx hk h.keep hk0 trivial
      (r.litOK_nil m) (fun env st hpc ↦ pcOk_true hl5 hpc) ?_
    intro m₁ hm₁ hK₁ hkb
    obtain ⟨hex, hfr, -⟩ := facts m₁ hm₁ hK₁ hkb
    exact .done _ (Or.inl ⟨by omega, rfl, hK₁, hex, by omega, hfr⟩)

end

end NativeRustcArm.SphincsVerifyProof.Fors
