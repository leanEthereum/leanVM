module

public import NativeRustcArm.SphincsVerify.Fors.Leaf
public import NativeRustcArm.SphincsVerify.Fors.Ld
public import NativeRustcArm.InlineTh.Final
public import NativeRustcArm.InlineTh.Model

/-!
# A node's head (`b38`): the children and the address

A level's head copies the value after `z` steps to `11576`, selects the two children by bit `z` of
the leaf index (`Run.selA`, `Run.selB`), writes them at `10928` and the node's address at `9632`,
and clears hasher A (`memset`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym

@[expose] public section

namespace Run

/-- The frame addresses of the first and second child at height `z` of tree `c`. -/
def selA (r : Run) (c z : Nat) : Nat × Nat :=
  if r.leafOf c >>> z &&& 1 = 0 then (11576, 288 + 198 * c + 18 * z)
  else (288 + 198 * c + 18 * z, 11576)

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
/-- An 18-byte value in the frame, in its pieces of 8, 8 and 2. -/
theorem bytesAt_18 {d : DataMem} {o : Nat} {l : List UInt8} (hl : l.length = 18)
    (h1 : BytesAt d (r.off o) (l.take 8)) (h2 : BytesAt d (r.off (o + 8)) ((l.drop 8).take 8))
    (h3 : BytesAt d (r.off (o + 16)) ((l.drop 16).take 2)) : BytesAt d (r.off o) l := by
  have e : l = l.take 8 ++ ((l.drop 8).take 8 ++ (l.drop 16).take 2) := by
    calc l = l.take 8 ++ l.drop 8 := (List.take_append_drop 8 l).symm
      _ = l.take 8 ++ ((l.drop 8).take 8 ++ (l.drop 8).drop 8) := by rw [List.take_append_drop 8 (l.drop 8)]
      _ = _ := by
        rw [List.drop_drop, List.take_of_length_le (by simp [hl] : (l.drop (8 + 8)).length ≤ 2)]
  rw [e]
  exact bytesAt_cat (n := 8) (by simp [hl]) h1
    (bytesAt_cat (n := 8) (by simp [hl]) h2 h3)

omit [Host] in
/-- The pieces of an 18-byte value in the frame. -/
theorem bytesAt_18' {d : DataMem} {o : Nat} {l : List UInt8} (h : BytesAt d (r.off o) l) :
    BytesAt d (r.off o) (l.take 8) ∧ BytesAt d (r.off (o + 8)) ((l.drop 8).take 8) ∧
      BytesAt d (r.off (o + 16)) ((l.drop 16).take 2) :=
  ⟨by simpa using bytesAt_slice' h 0 8, bytesAt_slice' h 8 8, bytesAt_slice' h 16 2⟩

/-- What a node's head keeps while it builds the children and the address. -/
structure LvlCore (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 16
  hz : z < 10
  fix : Fix r c m
  x20 : Run.RegIs m .X20 (BitVec.ofNat 64 c)
  x21 : Run.RegIs m .X21 (r.off 9632)
  x25 : Run.RegIs m .X25 (r.off 6464)
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 z)
  w224 : r.WordAt m 224 (r.addr (288 + 198 * c))
  x0 : Run.RegIs m .X0 (r.off 6464)
  x1 : Run.RegIs m .X1 (BitVec.ofNat 64 0)
  x2 : Run.RegIs m .X2 (BitVec.ofNat 64 344)

/-- **After the head's first piece** (`b38a`): the selected children's addresses in X9 and X8 and
their bytes, the node address's first byte. -/
structure A1St (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x9 : Run.RegIs m .X9 (r.off (r.selA c z).1)
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b1 : BytesAt m.dmem (r.off (r.selA c z).1) (r.selB c z).1
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 9632) [0]

/-- **The head's first piece** (`b38a`). -/
theorem lvl_a1 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : LvlSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b38Offset + 22) ∧ A1St r c z st.data) ⟨m, r.pc b38Offset⟩ := by
  have hc16 := h.hc
  have hz := h.hz
  have hk : KnownOK r m [(.X21, .ptr 0 9632), (.X25, .ptr 0 6464)] :=
    knownOK_ptr h.x21 (knownOK_ptr h.x25 (knownOK_nil m))
  refine Run.frameFallG r hp hpre b38a_in_code rfl (by decide)
    (k := [(.X21, .ptr 0 9632), (.X25, .ptr 0 6464)]) (bs := []) (ws := []) run_b38a (by decide)
    h.keep hk trivial (r.litOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have hleaf := r.leafOf_lt hc16
  have hP := r.pathNode_mem hK₁.2.1 hc16 hz
  have hcond : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .lslv .W64 (.lit 1) (.reg .X27))
      (.reg .X26)) (.lit 0) : SBool).eval (r.env m) = decide (r.leafOf c >>> z &&& 1 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .lslv .W64
      (BitVec.ofNat 64 1) (m.regs.getXReg .X27).toBitVec) (m.regs.getXReg .X26).toBitVec)
      (BitVec.ofNat 64 0) = _
    rw [h.x27, h.fix.x26]
    exact bit_test hz hleaf
  have hrow : BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 z) (BitVec.ofNat 64 18))
      (r.off (288 + 198 * c)) = r.off (288 + 198 * c + 18 * z) := by
    have := bv_row' r.base z (288 + 198 * c) 18
    simpa [Run.off, Nat.mul_comm, Nat.add_assoc] using this
  have hsel8 : ∀ (cnd : SBool) (u v : Sym), cnd.eval (r.env m) = decide (r.leafOf c >>> z &&& 1 = 0) →
      (Sym.ite cnd u v).eval (r.env m) = if r.leafOf c >>> z &&& 1 = 0 then u.eval (r.env m) else
        v.eval (r.env m) := by
    intro cnd u v hcnd
    simp only [Sym.eval, hcnd, decide_eq_true_eq]
  have hw224 : (r.env m).load 0 224 8 = (r.off (288 + 198 * c)) := r.load_word h.w224
  have hval : (Sym.bin .add .W64 (.bin .mul .W64 (.reg .X27) (.lit 18)) (.load 0 224 8)).eval
      (r.env m) = r.off (288 + 198 * c + 18 * z) := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (m.regs.getXReg .X27).toBitVec
      (BitVec.ofNat 64 18)) ((r.env m).load 0 224 8) = _
    rw [h.x27, hw224]
    exact hrow
  have hcur : BytesAt m₁.dmem (r.off 11576) (r.forsUpTo c z) := by
    obtain ⟨c1, c2, c3⟩ := bytesAt_18' h.cur
    have hl := r.length_forsUpTo c z
    refine bytesAt_18 hl ?_ ?_ ?_
    · exact r.write_load hm₁ (o := 11576) (a := 10280) (n := 8) le_rfl (by omega) (by decide) c1
        (by simp [hl])
    · exact r.write_load hm₁ (o := 11576 + 8) (a := 10280 + 8) (n := 8) le_rfl (by omega)
        (by decide) c2 (by simp [hl])
    · exact r.write_load hm₁ (o := 11576 + 16) (a := 10280 + 16) (n := 2) (by omega) (by omega)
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
  refine .done _ ⟨rfl, ⟨hK₁, h.ex.of_out hOut, hc16, hz,
    h.fix.of_block hm₁ (by unfold KeepsF; decide), regIs_keep hm₁ rfl h.x20, regIs_ptr hm₁ rfl,
    regIs_ptr hm₁ rfl, regIs_keep hm₁ rfl h.x27,
    hkb 224 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.w224,
    regIs_ptr hm₁ rfl, regIs_lit hm₁ rfl, regIs_lit hm₁ rfl⟩, hx9, hx8, ?_, ?_, ?_⟩
  · unfold Run.selB Run.selA
    split
    · exact hcur
    · exact hP
  · unfold Run.selB Run.selA
    split
    · exact hP
    · exact hcur
  · exact r.write_bytes hm₁ (o := 9632) (n := 1) (v := .lit 0) (by omega) (by decide)
      (by show (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [0]; decide)


/-- The `n` low bytes of register `x` are `bs`. -/
def RegB (m : MachineData) (x : XReg) (n : Nat) (bs : List UInt8) : Prop :=
  (List.range n).map (byteOf (m.regs.getXReg x).toBitVec) = bs

/-- **A block that loads through an address and writes nothing.** -/
theorem Run.ldFall (r : Run) (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive}
    {j j' : Nat} (hb : ds.IsInfixAt code j) (hj : j + ds.length = j') (hne : ds ≠ [])
    {x : XReg} {a : Nat} {S' : SState} (hx : exec ds (ldE x) = some (S', .fall))
    (hmem : S'.mem = []) (hsp : S'.sp = .sp) (h29 : S'.reg .X29 = some (.reg .X29))
    {m : MachineData} (hK : Keep r m) (ha : a + 18 ≤ 14592) (hxr : Run.RegIs m x (r.off a))
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (Env.ofMachine m [(r.off a, 18)]) S' m₁ → Keep r m₁ → m₁.dmem = m.dmem →
      Eventually (step1 Host.exe) R ⟨m₁, r.pc j'⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc j⟩ := by
  refine Run.fallStep r hp hb hj hne (Run.ld_wf r hpre hK.1 ha) hx (Run.ld_match r hxr) fun m₁ hm₁ ↦ ?_
  have hd := dmem_eq_of_match hm₁ hmem rfl
  exact h m₁ hm₁ (Keep.of_dmem hK hd (sp_of hm₁ hsp) (reg_of hm₁ h29)) hd

/-- **A load in the ld environment** as the register's bytes. -/
theorem regB_ld {m m₁ : MachineData} {a o n : Nat} {S' : SState} {x : XReg}
    (hm : Match (Env.ofMachine m [(r.off a, 18)]) S' m₁) (hs : S'.reg x = some (.load 0 o n))
    {bs : List UInt8} (h : BytesAt m.dmem (r.off (a + o)) bs) (hl : bs.length = n) (hn : n ≤ 8) :
    RegB m₁ x n bs := by
  unfold RegB
  rw [hm.regs x _ hs]
  exact ld_load h hl hn

/-- The registers a piece of the head keeps. -/
def KeepsC (S : SState) : Prop :=
  KeepsF S ∧ S.reg .X27 = some (.reg .X27) ∧ S.reg .X20 = some (.reg .X20) ∧
    S.reg .X0 = some (.reg .X0) ∧ S.reg .X1 = some (.reg .X1) ∧ S.reg .X2 = some (.reg .X2)

theorem LvlCore.of_piece {c z : Nat} {m m₁ : MachineData} {rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {S : SState} (h : LvlCore r c z m)
    (hm : Match (Env.ofMachine m rs vars) S m₁) (hk : KeepsC S) (hK : Keep r m₁) (hex : Ex r c m₁)
    (hw : r.WordAt m₁ 224 (r.addr (288 + 198 * c))) (h21 : Run.RegIs m₁ .X21 (r.off 9632))
    (h25 : Run.RegIs m₁ .X25 (r.off 6464)) : LvlCore r c z m₁ :=
  ⟨hK, hex, h.hc, h.hz,
    ⟨regIs_keep hm hk.1.1 h.fix.x19, regIs_keep hm hk.1.2.1 h.fix.x23,
      regIs_keep hm hk.1.2.2.1 h.fix.x26, regIs_keep hm hk.1.2.2.2 h.fix.x28⟩,
    regIs_keep hm hk.2.2.1 h.x20, h21, h25, regIs_keep hm hk.2.1 h.x27, hw,
    regIs_keep hm hk.2.2.2.1 h.x0, regIs_keep hm hk.2.2.2.2.1 h.x1,
    regIs_keep hm hk.2.2.2.2.2 h.x2⟩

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
    ((r.selA c z).1 = 11576 ∧ (r.selB c z).1 = r.forsUpTo c z ∨
      (r.selA c z).1 = 288 + 198 * c + 18 * z ∧ (r.selB c z).1 = r.pathNode c z) ∧
    ((r.selA c z).2 = 11576 ∧ (r.selB c z).2 = r.forsUpTo c z ∨
      (r.selA c z).2 = 288 + 198 * c + 18 * z ∧ (r.selB c z).2 = r.pathNode c z) := by
  unfold Run.selA Run.selB
  split <;> simp

omit [Host] in
/-- A child's bytes survive a block that does not write the value's copy. -/
theorem sel_keep {c z : Nat} {S : SState} {m m₁ : MachineData} (hc : c < 16) (hz : z < 10)
    (hK₁ : Keep r m₁) (hS : Run.noWriteIn S 11576 18 = true) (hkb : KB r S m m₁) {a : Nat}
    {bs : List UInt8} (hab : (a = 11576 ∧ bs = r.forsUpTo c z) ∨
      (a = 288 + 198 * c + 18 * z ∧ bs = r.pathNode c z))
    (h : BytesAt m.dmem (r.off a) bs) : BytesAt m₁.dmem (r.off a) bs := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hkb 11576 _ (by rw [r.length_forsUpTo]; omega) (by rw [r.length_forsUpTo]; exact hS) h
  · exact r.pathNode_mem hK₁.2.1 hc hz

/-- **After the first child's load** (`b38b`). -/
structure BSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 9632) [0]
  rb10 : RegB m .X10 8 ((r.selB c z).1.take 8)
  rb11 : RegB m .X11 8 (((r.selB c z).1.drop 8).take 8)
  rb9 : RegB m .X9 2 (((r.selB c z).1.drop 16).take 2)

omit [Host] in
theorem len_sel1 (r : Run) {c z : Nat} (hc : c < 16) (hz : z < 10) : (r.selB c z).1.length = 18 := by
  rcases (sel_cases r c z).1 with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact r.length_forsUpTo c z
  · exact r.length_pathNode hc hz

omit [Host] in
theorem len_sel2 (r : Run) {c z : Nat} (hc : c < 16) (hz : z < 10) : (r.selB c z).2.length = 18 := by
  rcases (sel_cases r c z).2 with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact r.length_forsUpTo c z
  · exact r.length_pathNode hc hz

omit [Host] in
theorem sel_le (r : Run) {c z : Nat} (hc : c < 16) (hz : z < 10) :
    (r.selA c z).1 + 18 ≤ 14592 ∧ (r.selA c z).2 + 18 ≤ 14592 := by
  unfold Run.selA
  split <;> simp <;> omega

/-- **The first child's load** (`b38b`). -/
theorem lvl_b (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : A1St r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b38Offset + 24) ∧ BSt r c z st.data) ⟨m, r.pc (b38Offset + 22)⟩ := by
  have hc16 := h.core.hc
  have hz := h.core.hz
  refine Run.ldFall r hp hpre b38b_in_code rfl (by decide) (x := .X9) (a := (r.selA c z).1)
    run_b38b rfl rfl rfl h.core.keep (sel_le r hc16 hz).1 h.x9 ?_
  intro m₁ hm₁ hK₁ hd
  have hb1 := bytesAt_18' h.b1
  have hl := len_sel1 r hc16 hz
  have hOut : Out r m m₁ := Out.of_dmem hd
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC KeepsF; decide) hK₁
    (h.core.ex.of_out hOut) (wordAt_of_dmem hd h.core.w224) (regIs_keep hm₁ rfl h.core.x21)
    (regIs_keep hm₁ rfl h.core.x25), regIs_keep hm₁ rfl h.x8, bytesAt_of_dmem hd h.b2,
    bytesAt_of_dmem hd h.b0, ?_, ?_, ?_⟩
  · exact regB_ld hm₁ (o := 0) (n := 8) rfl hb1.1 (by simp [hl]) le_rfl
  · exact regB_ld hm₁ (o := 8) (n := 8) rfl hb1.2.1 (by simp [hl]) le_rfl
  · exact regB_ld hm₁ (o := 16) (n := 2) rfl hb1.2.2 (by simp [hl]) (by omega)

theorem regB_keep {m m₁ : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (Env.ofMachine m rs vars) S m₁) {x : XReg} {n : Nat} {bs : List UInt8}
    (hs : S.reg x = some (.reg x)) (h : RegB m x n bs) : RegB m₁ x n bs := by
  unfold RegB at *
  rw [reg_of hm hs]
  exact h

/-- **After the first child's write** (`b38c`). -/
structure CSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 c)
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 9632) [0]
  rb11 : RegB m .X11 8 (((r.selB c z).1.drop 8).take 8)
  p1 : BytesAt m.dmem (r.off 10928) ((r.selB c z).1.take 8)
  p3 : BytesAt m.dmem (r.off 10944) (((r.selB c z).1.drop 16).take 2)

/-- **The first child's first and last pieces written** (`b38c`). -/
theorem lvl_c (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : BSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b38Offset + 27) ∧ CSt r c z st.data) ⟨m, r.pc (b38Offset + 24)⟩ := by
  have hc16 := h.core.hc
  have hz := h.core.hz
  have hk : KnownOK r m [(.X21, .ptr 0 9632)] := knownOK_ptr h.core.x21 (knownOK_nil m)
  refine Run.frameFallG r hp hpre b38c_in_code rfl (by decide) (k := [(.X21, .ptr 0 9632)])
    (bs := []) (ws := []) run_b38c (by decide) h.core.keep hk trivial (r.litOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have hsel := sel_cases r c z
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC KeepsF; decide) hK₁
    (h.core.ex.of_out hOut)
    (hkb 224 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.core.w224)
    (regIs_ptr hm₁ rfl) (regIs_keep hm₁ rfl h.core.x25), ?_, regIs_keep hm₁ rfl h.x8, ?_, ?_,
    regB_keep hm₁ rfl h.rb11, ?_, ?_⟩
  · unfold Run.RegIs
    rw [hm₁.regs .X24 _ rfl]
    exact h.core.x20
  · exact sel_keep hc16 hz hK₁ (by decide) hkb hsel.2 h.b2
  · exact hkb 9632 _ (by simp) (by decide) h.b0
  · exact write_reg hm₁ (o := 10928) (n := 8) (x := .X10) (by omega) (by decide) h.rb10
  · exact write_reg hm₁ (o := 10944) (n := 2) (x := .X9) (by omega) (by decide) h.rb9

theorem regIs_ld_ptr {m m₁ : MachineData} {a : Nat} {S : SState} {x : XReg}
    (hm : Match (Env.ofMachine m [(r.off a, 18)]) S m₁) (hs : S.reg x = some (.ptr 0 0)) :
    Run.RegIs m₁ x (r.off a) := by
  unfold Run.RegIs
  rw [hm.regs x _ hs]
  simp [Sym.eval, Env.base, Env.ofMachine]

/-- **After the second child's load** (`b38d`). -/
structure DSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 c)
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 9632) [0]
  rb11 : RegB m .X11 8 (((r.selB c z).1.drop 8).take 8)
  p1 : BytesAt m.dmem (r.off 10928) ((r.selB c z).1.take 8)
  p3 : BytesAt m.dmem (r.off 10944) (((r.selB c z).1.drop 16).take 2)
  rd10 : RegB m .X10 8 ((r.selB c z).2.take 8)
  rd9 : RegB m .X9 8 (((r.selB c z).2.drop 8).take 8)

/-- **The second child's load** (`b38d`). -/
theorem lvl_d (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : CSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b38Offset + 28) ∧ DSt r c z st.data) ⟨m, r.pc (b38Offset + 27)⟩ := by
  have hc16 := h.core.hc
  have hz := h.core.hz
  refine Run.ldFall r hp hpre b38d_in_code rfl (by decide) (x := .X8) (a := (r.selA c z).2)
    run_b38d rfl rfl rfl h.core.keep (sel_le r hc16 hz).2 h.x8 ?_
  intro m₁ hm₁ hK₁ hd
  have hb2 := bytesAt_18' h.b2
  have hl := len_sel2 r hc16 hz
  have hOut : Out r m m₁ := Out.of_dmem hd
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC KeepsF; decide) hK₁
    (h.core.ex.of_out hOut) (wordAt_of_dmem hd h.core.w224) (regIs_keep hm₁ rfl h.core.x21)
    (regIs_keep hm₁ rfl h.core.x25), regIs_keep hm₁ rfl h.x24,
    regIs_ld_ptr hm₁ rfl, bytesAt_of_dmem hd h.b2, bytesAt_of_dmem hd h.b0,
    regB_keep hm₁ rfl h.rb11, bytesAt_of_dmem hd h.p1, bytesAt_of_dmem hd h.p3, ?_, ?_⟩
  · exact regB_ld hm₁ (o := 0) (n := 8) rfl hb2.1 (by simp [hl]) le_rfl
  · exact regB_ld hm₁ (o := 8) (n := 8) rfl hb2.2.1 (by simp [hl]) le_rfl

/-- **After the first child's write** (`b38e`): the whole first child at `10928`. -/
structure ESt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 c)
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 9632) [0]
  p : BytesAt m.dmem (r.off 10928) (r.selB c z).1
  rd10 : RegB m .X10 8 ((r.selB c z).2.take 8)
  rd9 : RegB m .X9 8 (((r.selB c z).2.drop 8).take 8)

/-- **The first child's middle written** (`b38e`). -/
theorem lvl_e (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : DSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b38Offset + 29) ∧ ESt r c z st.data) ⟨m, r.pc (b38Offset + 28)⟩ := by
  have hc16 := h.core.hc
  have hz := h.core.hz
  have hl := len_sel1 r hc16 hz
  have hl8 : ((r.selB c z).1.take 8).length = 8 := by simp [hl]
  have hl2 : (((r.selB c z).1.drop 16).take 2).length = 2 := by simp [hl]
  refine Run.frameFallG r hp hpre b38e_in_code rfl (by decide) (k := []) (bs := []) (ws := [])
    run_b38e (by decide) h.core.keep (knownOK_nil m) trivial (r.litOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC KeepsF; decide) hK₁
    (h.core.ex.of_out hOut)
    (hkb 224 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.core.w224)
    (regIs_keep hm₁ rfl h.core.x21) (regIs_keep hm₁ rfl h.core.x25), regIs_keep hm₁ rfl h.x24,
    regIs_keep hm₁ rfl h.x8, sel_keep hc16 hz hK₁ (by decide) hkb (sel_cases r c z).2 h.b2,
    hkb 9632 _ (by simp) (by decide) h.b0, ?_, regB_keep hm₁ rfl h.rd10,
    regB_keep hm₁ rfl h.rd9⟩
  refine bytesAt_18 hl ?_ ?_ ?_
  · exact hkb 10928 _ (by rw [hl8]; omega) (by rw [hl8]; decide) h.p1
  · exact write_reg hm₁ (o := 10928 + 8) (n := 8) (x := .X11) (by omega) (by decide) h.rb11
  · exact hkb (10928 + 16) _ (by rw [hl2]; omega) (by rw [hl2]; decide) h.p3

/-- **After the second child's last load** (`b38f`). -/
structure FSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 c)
  b0 : BytesAt m.dmem (r.off 9632) [0]
  p : BytesAt m.dmem (r.off 10928) (r.selB c z).1
  rd10 : RegB m .X10 8 ((r.selB c z).2.take 8)
  rd9 : RegB m .X9 8 (((r.selB c z).2.drop 8).take 8)
  rd8 : RegB m .X8 2 (((r.selB c z).2.drop 16).take 2)

/-- **The second child's last load** (`b38f`). -/
theorem lvl_f (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : ESt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b38Offset + 30) ∧ FSt r c z st.data) ⟨m, r.pc (b38Offset + 29)⟩ := by
  have hc16 := h.core.hc
  have hz := h.core.hz
  refine Run.ldFall r hp hpre b38f_in_code rfl (by decide) (x := .X8) (a := (r.selA c z).2)
    run_b38f rfl rfl rfl h.core.keep (sel_le r hc16 hz).2 h.x8 ?_
  intro m₁ hm₁ hK₁ hd
  have hb2 := bytesAt_18' h.b2
  have hl := len_sel2 r hc16 hz
  have hOut : Out r m m₁ := Out.of_dmem hd
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC KeepsF; decide) hK₁
    (h.core.ex.of_out hOut) (wordAt_of_dmem hd h.core.w224) (regIs_keep hm₁ rfl h.core.x21)
    (regIs_keep hm₁ rfl h.core.x25), regIs_keep hm₁ rfl h.x24,
    bytesAt_of_dmem hd h.b0, bytesAt_of_dmem hd h.p,
    regB_keep hm₁ rfl h.rd10, regB_keep hm₁ rfl h.rd9, ?_⟩
  exact regB_ld hm₁ (o := 16) (n := 2) rfl hb2.2.2 (by simp [hl]) (by omega)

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

/-- **A node's children and address built, hasher A cleared** (`b39`). -/
structure PairSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 16
  hz : z < 10
  fix : Fix r c m
  x20 : Run.RegIs m .X20 (BitVec.ofNat 64 c)
  x21 : Run.RegIs m .X21 (r.off 9632)
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 c)
  x25 : Run.RegIs m .X25 (r.off 6464)
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 z)
  w224 : r.WordAt m 224 (r.addr (288 + 198 * c))
  adrs : BytesAt m.dmem (r.off 9632) (r.nodeAdrsOf c z)
  pair : BytesAt m.dmem (r.off 10928) (r.childrenOf c z)
  zero : BytesAt m.dmem (r.off 6464) (List.replicate 344 0)

/-- **The node's address and second child written, hasher A cleared** (`b38g`, `memset`). -/
theorem lvl_g (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : FSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b39Offset ∧ PairSt r c z st.data) ⟨m, r.pc (b38Offset + 30)⟩ := by
  have hc16 := h.core.hc
  have hz := h.core.hz
  have hleaf := r.leafOf_lt hc16
  have hl1 := len_sel1 r hc16 hz
  have hl2 := len_sel2 r hc16 hz
  have hk : KnownOK r m [(.X21, .ptr 0 9632)] := knownOK_ptr h.core.x21 (knownOK_nil m)
  refine Run.memsetCallR r hp hpre hc b38g_in_code rfl (k := [(.X21, .ptr 0 9632)]) (bs := [])
    (ws := []) run_b38g (by decide) h.core.keep hk trivial (r.litOK_nil m) (a := 6464) (n := 344)
    (fun m₁ hm₁ ↦ regIs_keep hm₁ rfl h.core.x0) (fun m₁ hm₁ ↦ regIs_keep hm₁ rfl h.core.x1)
    (fun m₁ hm₁ ↦ regIs_keep hm₁ rfl h.core.x2) (by unfold Scratch; decide) ?_
  intro m₁ hm₁ hK₁ hkb m₂ hK₂ hS hkc hz0
  have hOut : Out r m m₂ :=
    (Out.of_kb hkb (by decide)).trans (Out.of_kc hkc (Or.inr (Or.inl ⟨by decide, by decide⟩)))
  have hidx : BytesAt m₁.dmem (r.off 9650)
      (be32 ((c <<< (10 - (z + 1))) + (r.leafOf c >>> (z + 1))).toUInt32) := by
    have hv : (List.range 4).map (byteOf ((Sym.un .rev .W32 (Sym.bin .orr .W32
        (Sym.bin .lslv .W32 (.reg .X20) (.bin .sub .W32 (.lit 9) (.un .trunc .W32 (.reg .X27))))
        (.un .trunc .W32 (.un (.ubfm 1 63) .W64 (.bin .lsrv .W64 (.reg .X26) (.reg .X27)))))).eval
        (r.env m))) = be32 ((c <<< (10 - (z + 1))) + (r.leafOf c >>> (z + 1))).toUInt32 := by
      show (List.range 4).map (byteOf (UnOp.apply .rev .W32 (BinOp.apply .orr .W32
        (BinOp.apply .lslv .W32 (m.regs.getXReg .X20).toBitVec (BinOp.apply .sub .W32
          (BitVec.ofNat 64 9) (UnOp.apply .trunc .W32 (m.regs.getXReg .X27).toBitVec)))
        (UnOp.apply .trunc .W32 (UnOp.apply (.ubfm 1 63) .W64 (BinOp.apply .lsrv .W64
          (m.regs.getXReg .X26).toBitVec (m.regs.getXReg .X27).toBitVec)))))) = _
      rw [h.core.x20, h.core.x27, h.core.fix.x26]
      exact bytes_index hc16 hz hleaf
    exact r.write_bytes hm₁ (o := 9650) (n := 4) (v := _) (by omega)
      (by intro i hi; interval_cases i <;> rfl) hv
  have hheight : BytesAt m₁.dmem (r.off 9646) (be32 (z + 1).toUInt32) := by
    have hv : (List.range 4).map (byteOf ((Sym.un .rev .W32 (Sym.bin .add .W32 (.reg .X27)
        (.lit 1))).eval (r.env m))) = be32 (z + 1).toUInt32 := by
      show (List.range 4).map (byteOf (UnOp.apply .rev .W32 (BinOp.apply .add .W32
        (m.regs.getXReg .X27).toBitVec (BitVec.ofNat 64 1)))) = _
      rw [h.core.x27]
      exact bytes_height z
    exact r.write_bytes hm₁ (o := 9646) (n := 4) (v := _) (by omega)
      (by intro i hi; interval_cases i <;> rfl) hv
  have htree : BytesAt m₁.dmem (r.off 9633) (be64 r.tree0) :=
    r.write_load hm₁ (o := 9633) (a := 240) (n := 8) le_rfl (by omega) (by decide)
      h.core.ex.words.2.2 rfl
  have hthree : BytesAt m₁.dmem (r.off 9641) [3] :=
    r.write_bytes hm₁ (o := 9641) (n := 1) (v := .lit 3) (by omega) (by decide)
      (by show (List.range 1).map (byteOf (BitVec.ofNat 64 3)) = [3]; decide)
  have hkp : BytesAt m₁.dmem (r.off 9642) (be32 r.leaf0.toUInt32) :=
    r.write_load hm₁ (o := 9642) (a := 232) (n := 4) (by omega) (by omega) (by decide)
      h.core.ex.words.2.1 rfl
  have hadrs : BytesAt m₁.dmem (r.off 9632) (r.nodeAdrsOf c z) := by
    rw [Run.nodeAdrsOf, r.forsNodeAdrs_eq']
    exact bytesAt_cat (n := 1) rfl (hkb 9632 _ (by simp) (by decide) h.b0)
      (bytesAt_cat (n := 8) (length_be64' _) htree (bytesAt_cat (n := 1) rfl hthree
        (bytesAt_cat (n := 4) rfl hkp (bytesAt_cat (n := 4) rfl hheight hidx))))
  have hp2 : BytesAt m₁.dmem (r.off 10946) (r.selB c z).2 := by
    refine bytesAt_18 hl2 ?_ ?_ ?_
    · exact write_reg hm₁ (o := 10946) (n := 8) (x := .X10) (by omega) (by decide) h.rd10
    · exact write_reg hm₁ (o := 10946 + 8) (n := 8) (x := .X9) (by omega) (by decide) h.rd9
    · exact write_reg hm₁ (o := 10946 + 16) (n := 2) (x := .X8) (by omega) (by decide) h.rd8
  have hpair : BytesAt m₁.dmem (r.off 10928) (r.childrenOf c z) := by
    rw [r.childrenOf_eq]
    exact bytesAt_cat (n := 18) hl1 (hkb 10928 _ (by omega) (by rw [hl1]; decide) h.p) hp2
  have hla : (r.nodeAdrsOf c z).length = 22 := r.length_forsNodeAdrs _ _ _
  have hlp : (r.childrenOf c z).length = 36 := by
    rw [r.childrenOf_eq, List.length_append, hl1, hl2]
  have hw224 : r.WordAt m₂ 224 (r.addr (288 + 198 * c)) :=
    hkc 224 _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; decide))
      (hkb 224 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.core.w224)
  refine .done _ ⟨rfl, hK₂, h.core.ex.of_out hOut, hc16, hz,
    (h.core.fix.of_block hm₁ (by unfold KeepsF; decide)).of_saved hS,
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.core.x20),
    regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl),
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.x24),
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.core.x25),
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.core.x27), hw224,
    hkc 9632 _ (by rw [hla]; omega) (Or.inr (by omega)) hadrs,
    hkc 10928 _ (by rw [hlp]; omega) (Or.inr (by omega)) hpair, hz0⟩

/-- What the inlined hash keeps: the registers and the bytes the node's head built. -/
structure HC (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 16
  hz : z < 10
  fix : Fix r c m
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 c)
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 z)
  w224 : r.WordAt m 224 (r.addr (288 + 198 * c))
  adrs : BytesAt m.dmem (r.off 9632) (r.nodeAdrsOf c z)
  pair : BytesAt m.dmem (r.off 10928) (r.childrenOf c z)
  zero : BytesAt m.dmem (r.off 6464) (List.replicate 200 0)

/-- **The inlined hasher's input in progress**: hasher A's state still zero, the buffer holding
`pre`, its length in the frame and in X22. -/
structure HSt (r : Run) (c z : Nat) (pre : List UInt8) (L : Nat) (m : MachineData) : Prop where
  core : HC r c z m
  buf : BytesAt m.dmem (r.off 6664) pre
  len : BytesAt m.dmem (r.off 6800) (wordBytes L.toUInt64)
  x22 : Run.RegIs m .X22 (BitVec.ofNat 64 L)

omit [Host] in
theorem length_nodeAdrsOf (r : Run) (c z : Nat) : (r.nodeAdrsOf c z).length = 22 :=
  r.length_forsNodeAdrs _ _ _

omit [Host] in
theorem length_childrenOf (r : Run) {c z : Nat} (hc : c < 16) (hz : z < 10) :
    (r.childrenOf c z).length = 36 := by
  rw [r.childrenOf_eq, List.length_append, len_sel1 r hc hz, len_sel2 r hc hz]

/-- The checks a block of the inlined hash must pass to keep `HC`: the registers are atoms, the
writes are in the window and apart from the opening's word, the address, the children and the
state. -/
def hcOK (S : SState) : Bool :=
  winOK S && Run.noWriteIn S 224 8 && Run.noWriteIn S 9632 22 && Run.noWriteIn S 10928 36 &&
    Run.noWriteIn S 6464 200 && decide (S.reg .X23 = some (.reg .X23)) &&
    decide (S.reg .X26 = some (.reg .X26)) && decide (S.reg .X24 = some (.reg .X24)) &&
    decide (S.reg .X27 = some (.reg .X27))

theorem HC.of_frame {c z : Nat} {S : SState} {m m₁ : MachineData} (h : HC r c z m)
    (hm : Match (r.env m) S m₁) (hK₁ : Keep r m₁) (hkb : KB r S m m₁) (hS : hcOK S = true)
    (r19 : Run.RegIs m₁ .X19 (r.off 6664)) (r28 : Run.RegIs m₁ .X28 (BitVec.ofNat 64 136)) :
    HC r c z m₁ := by
  simp only [hcOK, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw, n224⟩, nA⟩, nP⟩, nZ⟩, r23⟩, r26⟩, r24⟩, r27⟩ := hS
  have hla := length_nodeAdrsOf r c z
  have hlp := length_childrenOf r h.hc h.hz
  exact ⟨hK₁, h.ex.of_out (Out.of_kb hkb hw), h.hc, h.hz,
    ⟨r19, regIs_keep hm r23 h.fix.x23, regIs_keep hm r26 h.fix.x26, r28⟩,
    regIs_keep hm r24 h.x24, regIs_keep hm r27 h.x27,
    hkb 224 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; exact n224) h.w224,
    hkb 9632 _ (by rw [hla]; omega) (by rw [hla]; exact nA) h.adrs,
    hkb 10928 _ (by rw [hlp]; omega) (by rw [hlp]; exact nP) h.pair,
    hkb 6464 _ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; exact nZ)
      h.zero⟩

/-- A call into the buffer or its length keeps `HC`. -/
theorem HC.of_call {c z a n : Nat} {S : SState} {m m₁ m₂ : MachineData} (h : HC r c z m)
    (hm : Match (r.env m) S m₁) (hK₁ : Keep r m₁) (hkb : KB r S m m₁) (hS : hcOK S = true)
    (r19 : Run.RegIs m₁ .X19 (r.off 6664)) (r28 : Run.RegIs m₁ .X28 (BitVec.ofNat 64 136))
    (hK₂ : Keep r m₂) (hSv : Saved m₁ m₂) (hkc : KC r m₁ m₂ a n) (ha : 6664 ≤ a ∧ a + n ≤ 6808) :
    HC r c z m₂ := by
  have h₁ := h.of_frame hm hK₁ hkb hS r19 r28
  have hla := length_nodeAdrsOf r c z
  have hlp := length_childrenOf r h.hc h.hz
  have hOut : Out r m₁ m₂ := Out.of_kc hkc (Or.inr (Or.inl ⟨by omega, by omega⟩))
  exact ⟨hK₂, h₁.ex.of_out hOut, h.hc, h.hz, h₁.fix.of_saved hSv,
    regIs_of_saved hSv (by decide) h₁.x24, regIs_of_saved hSv (by decide) h₁.x27,
    hkc 224 _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; omega)) h₁.w224,
    hkc 9632 _ (by rw [hla]; omega) (Or.inr (by omega)) h₁.adrs,
    hkc 10928 _ (by rw [hlp]; omega) (Or.inr (by omega)) h₁.pair,
    hkc 6464 _ (by rw [List.length_replicate]; omega) (Or.inl (by rw [List.length_replicate]; omega))
      h₁.zero⟩

/-- **The seed copied into the buffer** (`b39`). -/
theorem hash_b39 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : PairSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b42Offset ∧ HSt r c z r.seed 18 st.data) ⟨m, r.pc b39Offset⟩ := by
  have hc16 := h.hc
  have hz := h.hz
  have hk : KnownOK r m [(.X19, .ptr 0 6664)] := knownOK_ptr h.fix.x19 (knownOK_nil m)
  have h0 : BytesAt m.dmem (r.off 6800) (wordBytes (0 : Nat).toUInt64) := by
    have := bytesAt_slice' h.zero 336 8
    have e : ((List.replicate 344 (0 : UInt8)).drop 336).take 8 = wordBytes (0 : Nat).toUInt64 := by
      decide
    rw [e] at this
    exact this
  have hl18 : r.seed.length = 18 := r.length_seed
  have hla : (r.nodeAdrsOf c z).length = 22 := length_nodeAdrsOf r c z
  have hlp : (r.childrenOf c z).length = 36 := length_childrenOf r hc16 hz
  refine Run.frameBrG r hp hpre b39_in_code (by decide) (k := [(.X19, .ptr 0 6664)]) (bs := [])
    (ws := [litE 6800 0]) run_b39 (by decide) h.keep hk trivial
    (r.litOK_cons (o := 6800) (v := 0) h0 (r.litOK_nil m))
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b42_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have hsd := bytesAt_18' (seed_mem h.keep.2.1 : BytesAt m.dmem (r.off 248) r.seed)
  have hz200 : BytesAt m.dmem (r.off 6464) (List.replicate 200 0) :=
    bytesAt_prefix (q := List.replicate 144 0) (by rw [← List.replicate_add]; exact h.zero)
  refine .done _ ⟨rfl, ⟨⟨hK₁, h.ex.of_out hOut, hc16, hz,
    ⟨regIs_ptr hm₁ rfl, regIs_keep hm₁ rfl h.fix.x23, regIs_keep hm₁ rfl h.fix.x26,
      regIs_keep hm₁ rfl h.fix.x28⟩, regIs_keep hm₁ rfl h.x24, regIs_keep hm₁ rfl h.x27,
    hkb 224 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.w224,
    hkb 9632 _ (by rw [hla]; omega) (by rw [hla]; decide) h.adrs,
    hkb 10928 _ (by rw [hlp]; omega) (by rw [hlp]; decide) h.pair,
    hkb 6464 _ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide) hz200⟩,
    ?_, ?_, ?_⟩⟩
  · refine bytesAt_18 hl18 ?_ ?_ ?_
    · exact r.write_load hm₁ (o := 6664) (a := 248) (n := 8) le_rfl (by omega) (by decide) hsd.1
        (by simp [hl18])
    · exact r.write_load hm₁ (o := 6664 + 8) (a := 248 + 8) (n := 8) le_rfl (by omega) (by decide)
        hsd.2.1 (by simp [hl18])
    · exact r.write_load hm₁ (o := 6664 + 16) (a := 248 + 16) (n := 2) (by omega) (by omega)
        (by decide) hsd.2.2 (by simp [hl18])
  · exact r.write_bytes hm₁ (o := 6800) (n := 8) (v := .lit 18) (by omega) (by decide)
      (bytes_word (BitVec.ofNat 64 18))
  · exact regIs_lit hm₁ rfl

theorem pc_next (r : Run) (j n j' : Nat) (h : j + n = j') :
    NativeRustcArm.Host.addrOf (r.k + j + n) = r.pc j' := by
  rw [Run.pc, ← h, Nat.add_assoc]

/-- **The loop's registers set** (`b42`). -/
theorem hash_b42 (hp : Placed code r.k) (hpre : r.Pre) {c z L N : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre L m) (hn : pre.length = N) (hN : N ≤ 76) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b44Offset ∧ HSt r c z pre L st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X20 (r.off 9632))
      ⟨m, r.pc b42Offset⟩ := by
  refine Run.frameBrG r hp hpre b42_in_code (by decide) (k := []) (bs := []) (ws := []) run_b42
    (by decide) h.core.keep (knownOK_nil m) trivial (r.litOK_nil m)
    (fun env st hpc ↦ pcOk_jump (r.label_of_block hp b44_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.fix.x19) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_keep hm₁ rfl h.x22⟩, regIs_lit hm₁ rfl, regIs_ptr hm₁ rfl⟩
  · exact hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 6800 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The first chunk's bounds** (`b44`). -/
theorem hash_b44 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 18 m) (hn : pre.length = 18)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 22)) (h20 : Run.RegIs m .X20 (r.off 9632)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b45Offset ∧ HSt r c z pre 18 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X20 (r.off 9632) ∧
        Run.RegIs st.data .X21 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X1 (BitVec.ofNat 64 40))
      ⟨m, r.pc b44Offset⟩ := by
  have hk : KnownOK r m [(.X28, .lit 136), (.X22, .lit 18), (.X25, .lit 22), (.X20, .ptr 0 9632)] :=
    knownOK_lit h.core.fix.x28 (knownOK_lit h.x22 (knownOK_lit h25 (knownOK_ptr h20 (knownOK_nil m))))
  refine Run.frameBrG r hp hpre b44_in_code (j' := b45Offset) (by decide) (k := [(.X28, .lit 136), (.X22, .lit 18),
    (.X25, .lit 22), (.X20, .ptr 0 9632)]) (bs := []) (ws := []) run_b44 (by decide) h.core.keep hk
    trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.fix.x19) (regIs_lit hm₁ rfl), ?_,
    ?_, regIs_lit hm₁ rfl⟩, regIs_lit hm₁ rfl, regIs_ptr hm₁ rfl, regIs_lit hm₁ rfl,
    regIs_lit hm₁ rfl⟩
  · exact hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 6800 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The first chunk's second bound** (`b45`). -/
theorem hash_b45 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 18 m) (hn : pre.length = 18)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 22)) (h20 : Run.RegIs m .X20 (r.off 9632))
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 22)) (h1 : Run.RegIs m .X1 (BitVec.ofNat 64 40)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b46Offset ∧ HSt r c z pre 18 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X20 (r.off 9632) ∧
        Run.RegIs st.data .X21 (BitVec.ofNat 64 22))
      ⟨m, r.pc b45Offset⟩ := by
  have hk : KnownOK r m [(.X1, .lit 40), (.X22, .lit 18)] :=
    knownOK_lit h1 (knownOK_lit h.x22 (knownOK_nil m))
  refine Run.frameBrG r hp hpre b45_in_code (j' := b46Offset) (by decide)
    (k := [(.X1, .lit 40), (.X22, .lit 18)]) (bs := []) (ws := []) run_b45 (by decide)
    h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.fix.x19) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_keep hm₁ rfl h25,
    regIs_keep hm₁ rfl h20, regIs_keep hm₁ rfl h21⟩
  · exact hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 6800 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The address copied into the buffer** (`b46`, `memcpy`). -/
theorem hash_b46 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {pre : List UInt8} {m : MachineData} (h : HSt r c z pre 18 m) (hn : pre.length = 18)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 22)) (h20 : Run.RegIs m .X20 (r.off 9632))
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 22)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b47Offset ∧ HSt r c z (pre ++ r.nodeAdrsOf c z) 18 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X20 (r.off 9632) ∧
        Run.RegIs st.data .X21 (BitVec.ofNat 64 22))
      ⟨m, r.pc b46Offset⟩ := by
  have hk : KnownOK r m [(.X19, .ptr 0 6664), (.X22, .lit 18), (.X20, .ptr 0 9632),
      (.X21, .lit 22)] :=
    knownOK_ptr h.core.fix.x19 (knownOK_lit h.x22 (knownOK_ptr h20 (knownOK_lit h21 (knownOK_nil m))))
  have hla := length_nodeAdrsOf r c z
  refine Run.memcpyCallG r hp hpre hc b46_in_code rfl (k := [(.X19, .ptr 0 6664), (.X22, .lit 18),
    (.X20, .ptr 0 9632), (.X21, .lit 22)]) (bs := []) (ws := []) run_b46 (by decide) h.core.keep hk
    trivial (r.litOK_nil m) (a := 6682) (b := 9632) (n := 22) rfl rfl rfl
    (by unfold Scratch; decide) (by omega) (Or.inl (by omega)) hla ?_
  intro m₁ hm₁ hK₁ hkb
  refine ⟨hkb 9632 _ (by rw [hla]; omega) (by rw [hla]; decide) h.core.adrs, ?_⟩
  intro m₂ hK₂ hS hkc hB
  refine .done _ ⟨rfl, ⟨h.core.of_call hm₁ hK₁ hkb (by decide) (regIs_ptr hm₁ rfl) (regIs_keep hm₁ rfl h.core.fix.x28) hK₂ hS hkc ⟨by omega, by omega⟩,
    ?_, ?_,
    regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl)⟩,
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h25),
    regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl), regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl)⟩
  · refine bytesAt_cat (n := 18) (by rw [hn]) ?_ hB
    exact hkc 6664 _ (by omega) (Or.inl (by omega))
      (hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf)
  · exact hkc 6800 _ (by rw [length_wordBytes]; omega) (Or.inr (by omega))
      (hkb 6800 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len)

/-- **The first chunk accounted for** (`b47`). -/
theorem hash_b47 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 18 m) (hn : pre.length = 40)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 22)) (h20 : Run.RegIs m .X20 (r.off 9632))
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 22)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b43Offset ∧ HSt r c z pre 40 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X20 (r.off 9632) ∧
        Run.RegIs st.data .X21 (BitVec.ofNat 64 22))
      ⟨m, r.pc b47Offset⟩ := by
  have hk : KnownOK r m [(.X21, .lit 22)] := knownOK_lit h21 (knownOK_nil m)
  have h18 : BytesAt m.dmem (r.off 6800) (wordBytes (18 : Nat).toUInt64) := h.len
  refine Run.frameBrG r hp hpre b47_in_code (by decide) (k := [(.X21, .lit 22)]) (bs := [])
    (ws := [litE 6800 18]) run_b47 (by decide) h.core.keep hk trivial
    (r.litOK_cons (o := 6800) (v := 18) h18 (r.litOK_nil m))
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b43_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.fix.x19) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_keep hm₁ rfl h25,
    regIs_keep hm₁ rfl h20, regIs_lit hm₁ rfl⟩
  · exact hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact r.write_bytes hm₁ (o := 6800) (n := 8) (v := .lit 40) (by omega) (by decide)
      (bytes_word (BitVec.ofNat 64 40))

/-- **The first chunk done** (`b43`): the address is all of the first input. -/
theorem hash_b43 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 40 m) (hn : pre.length = 40)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 22)) (h20 : Run.RegIs m .X20 (r.off 9632))
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 22)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b50Offset ∧ HSt r c z pre 40 st.data) ⟨m, r.pc b43Offset⟩ := by
  have hk : KnownOK r m [(.X25, .lit 22), (.X21, .lit 22), (.X20, .ptr 0 9632)] :=
    knownOK_lit h25 (knownOK_lit h21 (knownOK_ptr h20 (knownOK_nil m)))
  refine Run.frameBrG r hp hpre b43_in_code (by decide)
    (k := [(.X25, .lit 22), (.X21, .lit 22), (.X20, .ptr 0 9632)]) (bs := []) (ws := [])
    run_b43 (by decide) h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b50_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.fix.x19) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_keep hm₁ rfl h.x22⟩
  · exact hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 6800 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The second input's registers set** (`b50`). -/
theorem hash_b50 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 40 m) (hn : pre.length = 40) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b52Offset ∧ HSt r c z pre 40 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 36) ∧ Run.RegIs st.data .X20 (r.off 10928))
      ⟨m, r.pc b50Offset⟩ := by
  refine Run.frameBrG r hp hpre b50_in_code (by decide) (k := []) (bs := []) (ws := []) run_b50
    (by decide) h.core.keep (knownOK_nil m) trivial (r.litOK_nil m)
    (fun env st hpc ↦ pcOk_jump (r.label_of_block hp b52_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.fix.x19) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_keep hm₁ rfl h.x22⟩, regIs_lit hm₁ rfl,
    regIs_ptr hm₁ rfl⟩
  · exact hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 6800 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The second chunk's bounds** (`b52`). -/
theorem hash_b52 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 40 m) (hn : pre.length = 40)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 36)) (h20 : Run.RegIs m .X20 (r.off 10928)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b53Offset ∧ HSt r c z pre 40 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 36) ∧ Run.RegIs st.data .X20 (r.off 10928) ∧
        Run.RegIs st.data .X21 (BitVec.ofNat 64 36) ∧ Run.RegIs st.data .X1 (BitVec.ofNat 64 76))
      ⟨m, r.pc b52Offset⟩ := by
  have hk : KnownOK r m [(.X28, .lit 136), (.X22, .lit 40), (.X25, .lit 36), (.X20, .ptr 0 10928)] :=
    knownOK_lit h.core.fix.x28 (knownOK_lit h.x22 (knownOK_lit h25 (knownOK_ptr h20 (knownOK_nil m))))
  refine Run.frameBrG r hp hpre b52_in_code (j' := b53Offset) (by decide) (k := [(.X28, .lit 136),
    (.X22, .lit 40), (.X25, .lit 36), (.X20, .ptr 0 10928)]) (bs := []) (ws := []) run_b52
    (by decide) h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.fix.x19) (regIs_lit hm₁ rfl),
    ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_lit hm₁ rfl, regIs_ptr hm₁ rfl,
    regIs_lit hm₁ rfl, regIs_lit hm₁ rfl⟩
  · exact hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 6800 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The second chunk's second bound** (`b53`). -/
theorem hash_b53 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 40 m) (hn : pre.length = 40)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 36)) (h20 : Run.RegIs m .X20 (r.off 10928))
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 36)) (h1 : Run.RegIs m .X1 (BitVec.ofNat 64 76)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b54Offset ∧ HSt r c z pre 40 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 36) ∧ Run.RegIs st.data .X20 (r.off 10928) ∧
        Run.RegIs st.data .X21 (BitVec.ofNat 64 36))
      ⟨m, r.pc b53Offset⟩ := by
  have hk : KnownOK r m [(.X1, .lit 76), (.X22, .lit 40)] :=
    knownOK_lit h1 (knownOK_lit h.x22 (knownOK_nil m))
  refine Run.frameBrG r hp hpre b53_in_code (j' := b54Offset) (by decide)
    (k := [(.X1, .lit 76), (.X22, .lit 40)]) (bs := []) (ws := []) run_b53 (by decide)
    h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.fix.x19) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_keep hm₁ rfl h25,
    regIs_keep hm₁ rfl h20, regIs_keep hm₁ rfl h21⟩
  · exact hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 6800 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The children copied into the buffer** (`b54`, `memcpy`). -/
theorem hash_b54 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {pre : List UInt8} {m : MachineData} (h : HSt r c z pre 40 m) (hn : pre.length = 40)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 36)) (h20 : Run.RegIs m .X20 (r.off 10928))
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 36)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b55Offset ∧ HSt r c z (pre ++ r.childrenOf c z) 40 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 36) ∧ Run.RegIs st.data .X20 (r.off 10928) ∧
        Run.RegIs st.data .X21 (BitVec.ofNat 64 36))
      ⟨m, r.pc b54Offset⟩ := by
  have hk : KnownOK r m [(.X19, .ptr 0 6664), (.X22, .lit 40), (.X20, .ptr 0 10928),
      (.X21, .lit 36)] :=
    knownOK_ptr h.core.fix.x19 (knownOK_lit h.x22 (knownOK_ptr h20 (knownOK_lit h21 (knownOK_nil m))))
  have hlp := length_childrenOf r h.core.hc h.core.hz
  refine Run.memcpyCallG r hp hpre hc b54_in_code rfl (k := [(.X19, .ptr 0 6664), (.X22, .lit 40),
    (.X20, .ptr 0 10928), (.X21, .lit 36)]) (bs := []) (ws := []) run_b54 (by decide) h.core.keep hk
    trivial (r.litOK_nil m) (a := 6704) (b := 10928) (n := 36) rfl rfl rfl
    (by unfold Scratch; decide) (by omega) (Or.inl (by omega)) hlp ?_
  intro m₁ hm₁ hK₁ hkb
  refine ⟨hkb 10928 _ (by rw [hlp]; omega) (by rw [hlp]; decide) h.core.pair, ?_⟩
  intro m₂ hK₂ hS hkc hB
  refine .done _ ⟨rfl, ⟨h.core.of_call hm₁ hK₁ hkb (by decide) (regIs_ptr hm₁ rfl) (regIs_keep hm₁ rfl h.core.fix.x28) hK₂ hS hkc ⟨by omega, by omega⟩,
    ?_, ?_,
    regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl)⟩,
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h25),
    regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl), regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl)⟩
  · refine bytesAt_cat (n := 40) (by rw [hn]) ?_ hB
    exact hkc 6664 _ (by omega) (Or.inl (by omega))
      (hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf)
  · exact hkc 6800 _ (by rw [length_wordBytes]; omega) (Or.inr (by omega))
      (hkb 6800 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len)

/-- **The second chunk accounted for** (`b55`). -/
theorem hash_b55 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 40 m) (hn : pre.length = 76)
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 36)) (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 36))
    (h20 : Run.RegIs m .X20 (r.off 10928)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b51Offset ∧ HSt r c z pre 76 st.data ∧
        Run.RegIs st.data .X25 (BitVec.ofNat 64 36) ∧ Run.RegIs st.data .X20 (r.off 10928) ∧
        Run.RegIs st.data .X21 (BitVec.ofNat 64 36))
      ⟨m, r.pc b55Offset⟩ := by
  have hk : KnownOK r m [(.X21, .lit 36)] := knownOK_lit h21 (knownOK_nil m)
  have h40 : BytesAt m.dmem (r.off 6800) (wordBytes (40 : Nat).toUInt64) := h.len
  refine Run.frameBrG r hp hpre b55_in_code (by decide) (k := [(.X21, .lit 36)]) (bs := [])
    (ws := [litE 6800 40]) run_b55 (by decide) h.core.keep hk trivial
    (r.litOK_cons (o := 6800) (v := 40) h40 (r.litOK_nil m))
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b51_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.fix.x19) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_keep hm₁ rfl h25,
    regIs_keep hm₁ rfl h20, regIs_lit hm₁ rfl⟩
  · exact hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact r.write_bytes hm₁ (o := 6800) (n := 8) (v := .lit 76) (by omega) (by decide)
      (bytes_word (BitVec.ofNat 64 76))

/-- **The second chunk done** (`b51`). -/
theorem hash_b51 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 76 m) (hn : pre.length = 76)
    (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 36)) (h20 : Run.RegIs m .X20 (r.off 10928))
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 36)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b58Offset ∧ HSt r c z pre 76 st.data) ⟨m, r.pc b51Offset⟩ := by
  have hk : KnownOK r m [(.X25, .lit 36), (.X21, .lit 36), (.X20, .ptr 0 10928)] :=
    knownOK_lit h25 (knownOK_lit h21 (knownOK_ptr h20 (knownOK_nil m)))
  refine Run.frameBrG r hp hpre b51_in_code (by decide)
    (k := [(.X25, .lit 36), (.X21, .lit 36), (.X20, .ptr 0 10928)]) (bs := []) (ws := [])
    run_b51 (by decide) h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b58_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.fix.x19) (regIs_keep hm₁ rfl h.core.fix.x28),
    ?_, ?_, regIs_keep hm₁ rfl h.x22⟩
  · exact hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 6800 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- What the last blocks of the hash keep. -/
structure HE (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 16
  hz : z < 10
  fix : Fix r c m
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 c)
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 z)
  w224 : r.WordAt m 224 (r.addr (288 + 198 * c))

def heOK (S : SState) : Bool :=
  winOK S && Run.noWriteIn S 224 8 && decide (S.reg .X23 = some (.reg .X23)) &&
    decide (S.reg .X26 = some (.reg .X26)) && decide (S.reg .X24 = some (.reg .X24)) &&
    decide (S.reg .X27 = some (.reg .X27))

omit [Host] in
theorem HC.toHE {c z : Nat} {m : MachineData} (h : HC r c z m) : HE r c z m :=
  ⟨h.keep, h.ex, h.hc, h.hz, h.fix, h.x24, h.x27, h.w224⟩

theorem HE.of_frame {c z : Nat} {S : SState} {m m₁ : MachineData} (h : HE r c z m)
    (hm : Match (r.env m) S m₁) (hK₁ : Keep r m₁) (hkb : KB r S m m₁) (hS : heOK S = true)
    (r19 : Run.RegIs m₁ .X19 (r.off 6664)) (r28 : Run.RegIs m₁ .X28 (BitVec.ofNat 64 136)) :
    HE r c z m₁ := by
  simp only [heOK, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨hw, n224⟩, r23⟩, r26⟩, r24⟩, r27⟩ := hS
  exact ⟨hK₁, h.ex.of_out (Out.of_kb hkb hw), h.hc, h.hz,
    ⟨r19, regIs_keep hm r23 h.fix.x23, regIs_keep hm r26 h.fix.x26, r28⟩,
    regIs_keep hm r24 h.x24, regIs_keep hm r27 h.x27,
    hkb 224 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; exact n224) h.w224⟩

theorem HE.of_call {c z a n : Nat} {S : SState} {m m₁ m₂ : MachineData} (h : HE r c z m)
    (hm : Match (r.env m) S m₁) (hK₁ : Keep r m₁) (hkb : KB r S m m₁) (hS : heOK S = true)
    (r19 : Run.RegIs m₁ .X19 (r.off 6664)) (r28 : Run.RegIs m₁ .X28 (BitVec.ofNat 64 136))
    (hK₂ : Keep r m₂) (hSv : Saved m₁ m₂) (hkc : KC r m₁ m₂ a n)
    (ha : (6464 ≤ a ∧ a + n ≤ 12224) ∨ (12872 ≤ a ∧ a + n ≤ 13720)) : HE r c z m₂ := by
  have h₁ := h.of_frame hm hK₁ hkb hS r19 r28
  exact ⟨hK₂, h₁.ex.of_out (Out.of_kc hkc (Or.inr ha)), h.hc, h.hz, h₁.fix.of_saved hSv,
    regIs_of_saved hSv (by decide) h₁.x24, regIs_of_saved hSv (by decide) h₁.x27,
    hkc 224 _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; omega)) h₁.w224⟩

/-- **After the state's copy** (`b58`): the input `T` in the buffer, hasher A's zero state copied
to `13520`. -/
structure HF (r : Run) (c z : Nat) (T : List UInt8) (m : MachineData) : Prop where
  e : HE r c z m
  x22 : Run.RegIs m .X22 (BitVec.ofNat 64 76)
  buf : BytesAt m.dmem (r.off 6664) T
  st : BytesAt m.dmem (r.off 13520) (List.replicate 200 0)

/-- **The hasher's state copied** (`b58`, `memcpy`). -/
theorem hash_b58 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {T : List UInt8} {m : MachineData} (h : HSt r c z T 76 m) (hT : T.length = 76) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b59Offset ∧ HF r c z T st.data) ⟨m, r.pc b58Offset⟩ := by
  refine Run.memcpyCallG r hp hpre hc b58_in_code rfl (k := []) (bs := []) (ws := []) run_b58
    (by decide) h.core.keep (knownOK_nil m) trivial (r.litOK_nil m) (a := 13520) (b := 6464)
    (n := 200) rfl rfl rfl (by unfold Scratch; decide) (by omega) (Or.inr (by omega))
    (bs' := List.replicate 200 0) (List.length_replicate ..) ?_
  intro m₁ hm₁ hK₁ hkb
  refine ⟨hkb 6464 _ (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; decide) h.core.zero, ?_⟩
  intro m₂ hK₂ hS hkc hB
  refine .done _ ⟨rfl, ⟨h.core.toHE.of_call hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.fix.x19) (regIs_keep hm₁ rfl h.core.fix.x28) hK₂ hS hkc
      (Or.inr ⟨by omega, by omega⟩),
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.x22), ?_, hB⟩⟩
  exact hkc 6664 _ (by omega) (Or.inl (by omega))
    (hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf)

/-- **The buffer's size checked** (`b59`). -/
theorem hash_b59 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {T : List UInt8}
    {m : MachineData} (h : HF r c z T m) (hT : T.length = 76) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b60Offset ∧ HF r c z T st.data) ⟨m, r.pc b59Offset⟩ := by
  have hk : KnownOK r m [(.X22, .lit 76)] := knownOK_lit h.x22 (knownOK_nil m)
  refine Run.frameBrG r hp hpre b59_in_code (j' := b60Offset) (by decide) (k := [(.X22, .lit 76)])
    (bs := []) (ws := []) run_b59 (by decide) h.e.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, h.e.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.e.fix.x19) (regIs_keep hm₁ rfl h.e.fix.x28), regIs_lit hm₁ rfl, ?_, ?_⟩
  · exact hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 13520 _ (by rw [List.length_replicate]; omega)
      (by rw [List.length_replicate]; decide) h.st

/-- **The padded block's buffer** at `12872`. -/
structure HK (r : Run) (c z : Nat) (T : List UInt8) (m : MachineData) : Prop where
  e : HE r c z m
  x22 : Run.RegIs m .X22 (BitVec.ofNat 64 76)
  st : BytesAt m.dmem (r.off 13520) (List.replicate 200 0)
  k : BytesAt m.dmem (r.off 12872) (T ++ List.replicate 60 0)

/-- **The buffer copied to the padded block's buffer** (`b60`, `memcpy`). -/
theorem hash_b60 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {T : List UInt8} {m : MachineData} (h : HF r c z T m) (hT : T.length = 76) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b61Offset ∧ HK r c z T st.data) ⟨m, r.pc b60Offset⟩ := by
  have hk : KnownOK r m [(.X19, .ptr 0 6664), (.X22, .lit 76)] :=
    knownOK_ptr h.e.fix.x19 (knownOK_lit h.x22 (knownOK_nil m))
  refine Run.memcpyCallG r hp hpre hc b60_in_code rfl (k := [(.X19, .ptr 0 6664), (.X22, .lit 76)])
    (bs := []) (ws := []) run_b60 (by decide) h.e.keep hk trivial (r.litOK_nil m) (a := 12872)
    (b := 6664) (n := 76) rfl rfl rfl (by unfold Scratch; decide) (by omega) (Or.inr (by omega))
    hT ?_
  intro m₁ hm₁ hK₁ hkb
  refine ⟨hkb 6664 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf, ?_⟩
  intro m₂ hK₂ hS hkc hB
  refine .done _ ⟨rfl, h.e.of_call hm₁ hK₁ hkb (by decide) (regIs_ptr hm₁ rfl) (regIs_keep hm₁ rfl h.e.fix.x28) hK₂ hS hkc
      (Or.inr ⟨by omega, by omega⟩),
    regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl), ?_, ?_⟩
  · exact hkc 13520 _ (by rw [List.length_replicate]; omega) (Or.inr (by omega))
      (hkb 13520 _ (by rw [List.length_replicate]; omega)
        (by rw [List.length_replicate]; decide) h.st)
  · refine bytesAt_cat (n := 76) hT hB ?_
    exact hkc (12872 + 76) _ (by rw [List.length_replicate]; omega) (Or.inr (by omega))
      (write_zeros hm₁ (o := 12872 + 76) (n := 60) (by omega) (by decide))

/-- **After the hash** (`b61`): the state at `13520`. -/
structure HG (r : Run) (c z : Nat) (T : List UInt8) (m : MachineData) : Prop where
  e : HE r c z m
  x21 : Run.RegIs m .X21 (r.off 9632)
  out : BytesAt m.dmem (r.off 13520) (Keccak.keccakF (xorBlock (List.replicate 200 0) (finalBlock T)))

/-- **The padded block absorbed and permuted** (`b61`, `keccak_f`). -/
theorem hash_b61 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {T : List UInt8} {m : MachineData} (h : HK r c z T m) (hT : T.length = 76) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b62Offset ∧ HG r c z T st.data) ⟨m, r.pc b61Offset⟩ := by
  have hk : KnownOK r m [(.X22, .lit 76)] := knownOK_lit h.x22 (knownOK_nil m)
  refine Run.keccakFCallG r hp hpre hc b61_in_code rfl (k := [(.X22, .lit 76)]) (bs := [])
    (ws := []) run_b61 (by decide) h.e.keep hk trivial (r.litOK_nil m) (a := 13520) rfl
    (by unfold Scratch; decide) ?_
  intro m₁ hm₁ hK₁ hkb
  have hwf := r.frame_wf hpre h.e.keep.1 (fun _ ↦ 0)
  have hblk : BytesAt (r.env m).mem0 (r.base + BitVec.ofNat 64 12872)
      (T ++ List.replicate (136 - 76) 0) := h.k
  have hxor := NativeRustcArm.InlineTh.xorFinal hm₁ hwf (r := 0) (b := r.base) (sz := 14592) rfl
    (oA := 13520) (oK := 12872) (L := 76) (by omega) (by decide +kernel) hT (by omega) hblk
  have hz : bytesOf (r.env m).mem0 (r.base + BitVec.ofNat 64 13520) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt h.st
    rwa [List.length_replicate] at this
  rw [hz] at hxor
  intro m₂ hK₂ hS hkc hB
  have hl : (xorBlock (List.replicate 200 0) (finalBlock T)).length = 200 := by
    rw [xorBlock, length_stateBytes]
  have hb' := bytesOf_of_bytesAt hxor
  rw [hl] at hb'
  refine .done _ ⟨rfl, h.e.of_call hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.e.fix.x19) (regIs_keep hm₁ rfl h.e.fix.x28) hK₂ hS hkc
      (Or.inr ⟨by omega, by omega⟩),
    regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl), ?_⟩
  have hb'' : bytesOf m₁.dmem (r.off 13520) 200 = xorBlock (List.replicate 200 0) (finalBlock T) := hb'
  rw [hb''] at hB
  exact hB

/-- **The node loop's end state**: after ten steps, the root at `10280`. -/
structure LvlEnd (r : Run) (c : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 16
  fix : Fix r c m
  x20 : Run.RegIs m .X20 (BitVec.ofNat 64 c)
  x21 : Run.RegIs m .X21 (r.off 9632)
  x25 : Run.RegIs m .X25 (r.off 6464)
  cur : BytesAt m.dmem (r.off 10280) (r.forsUpTo c 10)

omit [Host] in
/-- **A node's hash is the first 18 bytes of the permuted state.** -/
theorem forsUpTo_state (r : Run) {c z : Nat} (hc : c < 16) (hz : z < 10) :
    r.forsUpTo c (z + 1) = (Keccak.keccakF (xorBlock (List.replicate 200 0) (finalBlock
      (r.seed ++ r.nodeAdrsOf c z ++ r.childrenOf c z)))).take 18 := by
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

/-- **The node's value stored** (`b62`) and the loop's next turn. -/
theorem hash_b62 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : HG r c z (r.seed ++ r.nodeAdrsOf c z ++ r.childrenOf c z) m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (z + 1 < 10 ∧ st.pc = r.pc b38Offset ∧ LvlSt r c (z + 1) st.data) ∨
        (z + 1 = 10 ∧ st.pc = r.pc b63Offset ∧ LvlEnd r c st.data)) ⟨m, r.pc b62Offset⟩ := by
  have hc16 := h.e.hc
  have hz := h.e.hz
  generalize hT : r.seed ++ r.nodeAdrsOf c z ++ r.childrenOf c z = T at h
  have hS200 := length_keccakF' (xorBlock (List.replicate 200 0) (finalBlock T))
  generalize hS : Keccak.keccakF (xorBlock (List.replicate 200 0) (finalBlock T)) = S at h hS200
  have hfin : r.forsUpTo c (z + 1) = S.take 18 := by
    rw [← hS, ← hT]; exact forsUpTo_state r hc16 hz
  have hl6 : Labels.label ".LSphincsVerify_6" = r.pc b38Offset :=
    r.label_of_block hp b38_in_code (l := ".LSphincsVerify_6") rfl
  have hc10 : ∀ z : Nat, z < 10 → (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64
      (BitVec.ofNat 64 z) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 10))) = decide (z + 1 ≠ 10) := by
    decide +kernel
  have hcond : SBool.eval (r.env m) (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .X27) (.lit 1))
      (.lit 10)).not = decide (z + 1 ≠ 10) := by
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (m.regs.getXReg .X27).toBitVec
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 10))) = _
    rw [h.e.x27]
    exact hc10 z hz
  have hk : KnownOK r m [(.X21, .ptr 0 9632)] := knownOK_ptr h.x21 (knownOK_nil m)
  refine Run.condStep r hp hpre b62_in_code (j' := b63Offset) (by decide) (by decide)
    (k := [(.X21, .ptr 0 9632)]) run_b62 (by decide) h.e.keep hk ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have h8 := bytesAt_slice' h.out 0 8
  have h16 := bytesAt_slice' h.out 8 8
  have h27 := bytesAt_slice' h.out 16 8
  rw [hS] at h8 h16 h27
  have hcur : BytesAt m₁.dmem (r.off 10280) (r.forsUpTo c (z + 1)) := by
    rw [hfin]
    refine bytesAt_18 (by simp [hS200]) ?_ ?_ ?_
    · rw [List.take_take]
      exact r.write_load hm₁ (o := 10280) (a := 13520) (n := 8) le_rfl (by omega) (by decide)
        (by simpa using h8) (by simp [hS200])
    · rw [show ((S.take 18).drop 8).take 8 = (S.drop 8).take 8 by
        simp [List.drop_take, List.take_take]]
      exact r.write_load hm₁ (o := 10280 + 8) (a := 13520 + 8) (n := 8) le_rfl (by omega)
        (by decide) h16 (by simp [hS200])
    · rw [show ((S.take 18).drop 16).take 2 = ((S.drop 16).take 8).take 2 by
        simp [List.drop_take, List.take_take]]
      exact r.write_bytes hm₁ (o := 10280 + 16) (n := 2) (v := .load 0 13536 8) (by omega)
        (by decide) (bytes_load_take (vars := fun _ ↦ 0) h27 (by simp [hS200]) le_rfl (by omega))
  have hx27 : Run.RegIs m₁ .X27 (BitVec.ofNat 64 (z + 1)) := by
    unfold Run.RegIs
    rw [hm₁.regs .X27 _ rfl]
    show BinOp.apply .add .W64 (m.regs.getXReg .X27).toBitVec (BitVec.ofNat 64 1) = _
    rw [h.e.x27]
    simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]
    exact (BitVec.ofNat_add _ _).symm
  have hx20 : Run.RegIs m₁ .X20 (BitVec.ofNat 64 c) := by
    unfold Run.RegIs
    rw [hm₁.regs .X20 _ rfl]
    exact h.e.x24
  have hw224 := hkb 224 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide)
    h.e.w224
  have hex := h.e.ex.of_out hOut
  have hfix := h.e.fix.of_block hm₁ (by unfold KeepsF; decide)
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [hcond] at hc
    have hne : z + 1 ≠ 10 := by simpa using hc
    refine .done _ (Or.inl ⟨by omega, hl6, hK₁, hex, hc16, by omega, hfix, hx20, regIs_ptr hm₁ rfl,
      regIs_ptr hm₁ rfl, hx27, hw224, hcur⟩)
  · rw [hcond] at hc
    have heq : z + 1 = 10 := by simpa using hc
    rw [heq] at hcur
    exact .done _ (Or.inr ⟨heq, rfl, hK₁, hex, hc16, hfix, hx20, regIs_ptr hm₁ rfl,
      regIs_ptr hm₁ rfl, hcur⟩)

/-- **One node of a tree** (`b38` to `b62`): from the value after `z` steps to the value after
`z + 1`, at the next node's head or at the loop's end. -/
theorem lvl_step (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : LvlSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (z + 1 < 10 ∧ st.pc = r.pc b38Offset ∧ LvlSt r c (z + 1) st.data) ∨
        (z + 1 = 10 ∧ st.pc = r.pc b63Offset ∧ LvlEnd r c st.data)) ⟨m, r.pc b38Offset⟩ := by
  have hc16 := h.hc
  have hz := h.hz
  have l1 : (r.seed ++ r.nodeAdrsOf c z).length = 40 := by
    rw [List.length_append, r.length_seed, length_nodeAdrsOf]
  have l2 : (r.seed ++ r.nodeAdrsOf c z ++ r.childrenOf c z).length = 76 := by
    rw [List.length_append, l1, length_childrenOf r hc16 hz]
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
  refine r.stage (hash_b39 hp hpre h7) ?_
  intro m8 h8
  refine Eventually.bind (hash_b42 hp hpre h8 r.length_seed (by omega)) ?_
  rintro ⟨m9, pcm9⟩ ⟨hpc, h9, x25, x20⟩
  dsimp only at hpc h9  x25  x20
  subst hpc
  refine Eventually.bind (hash_b44 hp hpre h9 r.length_seed x25 x20) ?_
  rintro ⟨m10, pcm10⟩ ⟨hpc, h10, x25, x20, x21, x1⟩
  dsimp only at hpc h10  x25  x20  x21  x1
  subst hpc
  refine Eventually.bind (hash_b45 hp hpre h10 r.length_seed x25 x20 x21 x1) ?_
  rintro ⟨m11, pcm11⟩ ⟨hpc, h11, x25, x20, x21⟩
  dsimp only at hpc h11  x25  x20  x21
  subst hpc
  refine Eventually.bind (hash_b46 hp hpre hc h11 r.length_seed x25 x20 x21) ?_
  rintro ⟨m12, pcm12⟩ ⟨hpc, h12, x25, x20, x21⟩
  dsimp only at hpc h12  x25  x20  x21
  subst hpc
  refine Eventually.bind (hash_b47 hp hpre h12 l1 x25 x20 x21) ?_
  rintro ⟨m13, pcm13⟩ ⟨hpc, h21, x25, x20, x21⟩
  dsimp only at hpc h21  x25  x20  x21
  subst hpc
  refine r.stage (hash_b43 hp hpre h21 l1 x25 x20 x21) ?_
  intro m14 h14
  refine Eventually.bind (hash_b50 hp hpre h14 l1) ?_
  rintro ⟨m15, pcm15⟩ ⟨hpc, h15, x25, x20⟩
  dsimp only at hpc h15  x25  x20
  subst hpc
  refine Eventually.bind (hash_b52 hp hpre h15 l1 x25 x20) ?_
  rintro ⟨m16, pcm16⟩ ⟨hpc, h16, x25, x20, x21, x1⟩
  dsimp only at hpc h16  x25  x20  x21  x1
  subst hpc
  refine Eventually.bind (hash_b53 hp hpre h16 l1 x25 x20 x21 x1) ?_
  rintro ⟨m17, pcm17⟩ ⟨hpc, h17, x25, x20, x21⟩
  dsimp only at hpc h17  x25  x20  x21
  subst hpc
  refine Eventually.bind (hash_b54 hp hpre hc h17 l1 x25 x20 x21) ?_
  rintro ⟨m18, pcm18⟩ ⟨hpc, h18, x25, x20, x21⟩
  dsimp only at hpc h18  x25  x20  x21
  subst hpc
  refine Eventually.bind (hash_b55 hp hpre h18 l2 x21 x25 x20) ?_
  rintro ⟨m19, pcm19⟩ ⟨hpc, h26, x25, x20, x21⟩
  dsimp only at hpc h26  x25  x20  x21
  subst hpc
  refine r.stage (hash_b51 hp hpre h26 l2 x25 x20 x21) ?_
  intro m20 h19
  refine r.stage (hash_b58 hp hpre hc h19 l2) ?_
  intro m21 h20
  refine r.stage (hash_b59 hp hpre h20 l2) ?_
  intro m22 h21
  refine r.stage (hash_b60 hp hpre hc h21 l2) ?_
  intro m23 h22
  refine r.stage (hash_b61 hp hpre hc h22 l2) ?_
  intro m24 h27
  exact hash_b62 hp hpre h27

/-- **A tree's nodes** (`b38` to `b63`): from the leaf at height `z` to the root. -/
theorem lvl_loop (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} :
    ∀ (n z : Nat) (m : MachineData), z + n = 10 → LvlSt r c z m →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = r.pc b63Offset ∧ LvlEnd r c st.data) ⟨m, r.pc b38Offset⟩ := by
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

/-! ## The root's store (`b63`) -/

/-- The state the root's store starts from, tree `c`. -/
def t63 (c : Nat) : SState := fS [(.X21, .ptr 0 9632), (.X20, .lit c)]

/-- Region 0's bytes `o .. o + n` are each the newest write of `v`. -/
def chkW (S : SState) (o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun i ↦ decide (findWrite 0 (o + i) S.mem = some (v, i))

/-- **The checks of the root's store** at tree `c`, run on the literal state. -/
def chk63 (c : Nat) : Bool :=
  match exec b63 (t63 c) with
  | some (S, .cond (.lit b) l) =>
    keepOK S && (b == decide (c + 1 ≠ 16)) && decide (l = ".LSphincsVerify_5") &&
      chkW S (14168 + 18 * c) 8 (.load 0 10280 8) &&
      chkW S (14168 + 18 * c + 8) 8 (.load 0 10288 8) &&
      chkW S (14168 + 18 * c + 16) 2 (.load 0 10296 2) &&
      Run.noWriteIn S 216 8 && Run.noWriteIn S 232 4 && Run.noWriteIn S 240 8 &&
      Run.noWriteIn S 12232 128 && Run.noWriteIn S 14168 (18 * c) &&
      decide (S.reg .X8 = some (.lit 198)) && decide (S.reg .X9 = some (.lit 3)) &&
      decide (S.reg .X10 = some (.load 0 232 4)) && decide (S.reg .X11 = some (.ptr 0 288)) &&
      decide (S.reg .X13 = some (.load 0 216 8)) && decide (S.reg .X17 = some (.load 0 240 8)) &&
      decide (S.reg .X20 = some (.lit (c + 1))) && decide (S.reg .X22 = some (.ptr 0 9632)) &&
      decide (S.reg .X19 = some (.reg .X19)) && decide (S.reg .X23 = some (.reg .X23)) &&
      decide (S.reg .X25 = some (.reg .X25)) && decide (S.reg .X26 = some (.reg .X26)) &&
      decide (S.reg .X28 = some (.reg .X28))
  | _ => false

omit [Host] in
theorem chk63_all : ∀ c, c < 16 → chk63 c = true := by decide +kernel

/-- **The root stored and the next tree's head** (`b63`). -/
theorem root_store (hp : Placed code r.k) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LvlEnd r c m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (c + 1 < 16 ∧ st.pc = r.pc b32Offset ∧ Head r (c + 1) st.data) ∨
        (c + 1 = 16 ∧ st.pc = r.pc b64Offset ∧ r.AtForsEnd st.data)) ⟨m, r.pc b63Offset⟩ := by
  have hc16 := h.hc
  have hchk := chk63_all c hc16
  unfold chk63 at hchk
  split at hchk
  swap
  · simp at hchk
  rename_i S b l hx
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hb⟩, hl⟩, w1⟩, w2⟩, w3⟩, n216⟩, n232⟩, n240⟩, nL⟩, nR⟩,
    r8⟩, r9⟩, r10⟩, r11⟩, r13⟩, r17⟩, r20⟩, r22⟩, r19⟩, r23⟩, r25⟩, r26⟩, r28⟩ := hchk
  have hk0 : KnownOK r m [(.X21, .ptr 0 9632), (.X20, .lit c)] :=
    knownOK_ptr h.x21 (knownOK_lit h.x20 (knownOK_nil m))
  have hw : ∀ (o n : Nat) (v : Sym), chkW S o n v = true →
      ∀ i < n, findWrite 0 (o + i) S.mem = some (v, i) := by
    intro o n v hv i hi
    have := List.all_eq_true.mp hv i (List.mem_range.mpr hi)
    simpa using this
  have facts : ∀ m₁, Match (r.env m) S m₁ → Keep r m₁ → KB r S m m₁ →
      Ex r (c + 1) m₁ ∧ r.ForsRegs (c + 1) m₁ ∧ Run.RegIs m₁ .X22 (r.off 9632) ∧
        Run.RegIs m₁ .X10 ((r.leaf0 <<< 24).toBitVec) ∧
        wordBytes (m₁.regs.getXReg .X17) = be64 r.tree0 := by
    intro m₁ hm₁ hK₁ hkb
    have hlr := r.length_roots (c := c) (by omega)
    have hroot : BytesAt m₁.dmem (r.off (14168 + 18 * c)) (r.forsRoot c) := by
      rw [r.forsRoot_eq hc16]
      obtain ⟨c1, c2, c3⟩ := bytesAt_18' h.cur
      refine bytesAt_18 (r.length_forsUpTo c 10) ?_ ?_ ?_
      · exact r.write_load hm₁ (o := 14168 + 18 * c) (a := 10280) (n := 8) le_rfl (by omega)
          (hw _ _ _ w1) c1 (by simp [r.length_forsUpTo])
      · exact r.write_load hm₁ (o := 14168 + 18 * c + 8) (a := 10280 + 8) (n := 8) le_rfl
          (by omega) (hw _ _ _ w2) c2 (by simp [r.length_forsUpTo])
      · exact r.write_load hm₁ (o := 14168 + 18 * c + 16) (a := 10280 + 16) (n := 2) (by omega)
          (by omega) (hw _ _ _ w3) c3 (by simp [r.length_forsUpTo])
    have hl := r.leaves_length
    have hleaves : (wordsBytes (r.leaves.map Nat.toUInt64)).length = 128 := by
      rw [Proof.length_wordsBytes, List.length_map, hl]
    have hx17 : m₁.regs.getXReg .X17 = UInt64.ofBitVec ((r.env m).load 0 240 8) := by
      have := hm₁.regs .X17 _ r17
      rw [← UInt64.toBitVec_inj, UInt64.toBitVec_ofBitVec]
      exact this
    have hx17' : wordBytes (m₁.regs.getXReg .X17) = be64 r.tree0 := by
      rw [hx17, ← bytes_word]
      exact r.bytes_load h.ex.words.2.2 (by simp [length_be64']) le_rfl
    have hex : Ex r (c + 1) m₁ := by
      refine ⟨by omega, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · exact hkb 216 _ (by rw [length_wordBytes]; omega)
          (by rw [length_wordBytes]; exact n216) h.ex.words.1
      · exact hkb 232 _ (by rw [length_be32']; omega) (by rw [length_be32']; exact n232)
          h.ex.words.2.1
      · exact hkb 240 _ (by rw [length_be64']; omega) (by rw [length_be64']; exact n240)
          h.ex.words.2.2
      · exact hkb 12232 _ (by rw [hleaves]; omega) (by rw [hleaves]; exact nL) h.ex.leaves
      · rw [List.range_succ, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
          List.flatten_cons, List.flatten_nil, List.append_nil]
        exact bytesAt_cat (n := 18 * c) hlr (hkb 14168 _ (by rw [hlr]; omega)
          (by rw [hlr]; exact nR) h.ex.roots) hroot
    have hx10 : Run.RegIs m₁ .X10 ((r.leaf0 <<< 24).toBitVec) := by
      unfold Run.RegIs
      rw [hm₁.regs .X10 _ r10]
      exact r.load_kp r.leaf0_lt_byte h.ex.words.2.1
    refine ⟨hex, ⟨regIs_lit hm₁ r8, regIs_lit hm₁ r9, hx10, regIs_ptr hm₁ r11, ?_, hx17',
      regIs_keep hm₁ r19 h.fix.x19, regIs_lit hm₁ r20, regIs_keep hm₁ r23 h.fix.x23,
      regIs_keep hm₁ r25 h.x25, regIs_keep hm₁ r28 h.fix.x28⟩, regIs_ptr hm₁ r22, hx10, hx17'⟩
    unfold Run.RegIs
    rw [hm₁.regs .X13 _ r13]
    exact r.load_word h.ex.words.1
  by_cases hlast : c + 1 = 16
  · have hb' : b = false := by simp [hb, hlast]
    subst hb'
    refine Run.frameBrG r hp hpre b63_in_code (j' := b64Offset) (by decide)
      (k := [(.X21, .ptr 0 9632), (.X20, .lit c)]) (bs := []) (ws := []) hx hk h.keep hk0 trivial
      (r.litOK_nil m) (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
    intro m₁ hm₁ hK₁ hkb
    obtain ⟨hex, hfr, h22, h10, h17⟩ := facts m₁ hm₁ hK₁ hkb
    refine .done _ (Or.inr ⟨hlast, rfl, hK₁.1, hK₁.2.1, hK₁.2.2, ?_, h10, h17, h22,
      regIs_keep hm₁ r23 h.fix.x23, regIs_keep hm₁ r25 h.x25⟩)
    have := hex.roots
    rwa [hlast] at this
  · have hb' : b = true := by simp [hb, hlast]
    subst hb'
    have hl5 : Labels.label l = r.pc b32Offset := by
      rw [hl]; exact r.label_of_block hp b32_in_code (l := ".LSphincsVerify_5") rfl
    refine Run.frameBrG r hp hpre b63_in_code (j' := b32Offset) (by decide)
      (k := [(.X21, .ptr 0 9632), (.X20, .lit c)]) (bs := []) (ws := []) hx hk h.keep hk0 trivial
      (r.litOK_nil m) (fun env st hpc ↦ pcOk_true hl5 hpc) ?_
    intro m₁ hm₁ hK₁ hkb
    obtain ⟨hex, hfr, h22, h10, h17⟩ := facts m₁ hm₁ hK₁ hkb
    exact .done _ (Or.inl ⟨by omega, rfl, hK₁, hex, by omega, hfr⟩)

end

end NativeRustcArm.SphincsVerifyProof.Fors
