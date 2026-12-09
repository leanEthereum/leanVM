module

public import NativeRustcArm.SphincsVerify.Fors.Leaf
public import NativeRustcArm.SphincsVerify.Fors.Ld
public import NativeRustcArm.InlineTh.Final
public import NativeRustcArm.InlineTh.Model

/-!
# A node's head (`b52`): the children and the address

A level's head copies the value after `z` steps to `19952`, selects the two children by bit `z` of
the leaf index (`Run.selA`, `Run.selB`), writes them at `18656` and the node's address at `16064`,
and clears hasher A (`memset`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym

@[expose] public section

namespace Run

/-- The frame addresses of the first and second child at height `z` of tree `c`. -/
def selA (r : Run) (c z : Nat) : Nat × Nat :=
  if r.leafOf c >>> z &&& 1 = 0 then (19952, 92 + 198 * c + 18 * z)
  else (92 + 198 * c + 18 * z, 19952)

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
  hc : c < 28
  hz : z < 10
  x13 : Run.RegIs m .X13 (r.off 16064)
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 z)
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 (r.leafOf c))
  x28 : Run.RegIs m .X28 (BitVec.ofNat 64 c)
  x26 : Run.RegIs m .X26 (r.leaf0 <<< 24).toBitVec
  x20 : Run.RegIs m .X20 (r.off 10720)
  x25 : Run.RegIs m .X25 (BitVec.ofNat 64 136)
  w40 : r.WordAt m 40 (r.addr (92 + 198 * c))
  x0 : Run.RegIs m .X0 (r.off 10520)
  x1 : Run.RegIs m .X1 (BitVec.ofNat 64 0)
  x2 : Run.RegIs m .X2 (BitVec.ofNat 64 344)

/-- **After the head's first piece** (`b52a`): the selected children's addresses in X9 and X8 and
their bytes, the node address's first byte. -/
structure A1St (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x9 : Run.RegIs m .X9 (r.off (r.selA c z).1)
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b1 : BytesAt m.dmem (r.off (r.selA c z).1) (r.selB c z).1
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 16064) [0]

/-- **The head's first piece** (`b52a`). -/
theorem lvl_a1 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : LvlSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b52Offset + 22) ∧ A1St r c z st.data) ⟨m, r.pc b52Offset⟩ := by
  have hc28 := h.hc
  have hz := h.hz
  have hk : KnownOK r m [(.X13, .ptr 0 16064)] := knownOK_ptr h.x13 (knownOK_nil m)
  refine Run.frameFallG r hp hpre b52a_in_code rfl (by decide) (k := [(.X13, .ptr 0 16064)])
    (bs := []) (ws := []) run_b52a (by decide) h.keep hk trivial (r.litOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have hleaf := r.leafOf_lt hc28
  have hP := r.pathNode_mem hK₁.2.1 hc28 hz
  have hcond : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .lslv .W64 (.lit 1) (.reg .X24))
      (.reg .X19)) (.lit 0) : SBool).eval (r.env m) = decide (r.leafOf c >>> z &&& 1 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .lslv .W64
      (BitVec.ofNat 64 1) (m.regs.getXReg .X24).toBitVec) (m.regs.getXReg .X19).toBitVec)
      (BitVec.ofNat 64 0) = _
    rw [h.x24, h.x19]
    exact bit_test hz hleaf
  have hrow : BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 z) (BitVec.ofNat 64 18))
      (r.off (92 + 198 * c)) = r.off (92 + 198 * c + 18 * z) := by
    have := bv_row' r.base z (92 + 198 * c) 18
    simpa [Run.off, Nat.mul_comm, Nat.add_assoc] using this
  have hsel8 : ∀ (cnd : SBool) (u v : Sym), cnd.eval (r.env m) = decide (r.leafOf c >>> z &&& 1 = 0) →
      (Sym.ite cnd u v).eval (r.env m) = if r.leafOf c >>> z &&& 1 = 0 then u.eval (r.env m) else
        v.eval (r.env m) := by
    intro cnd u v hcnd
    simp only [Sym.eval, hcnd, decide_eq_true_eq]
  have hw40 : (r.env m).load 0 40 8 = (r.off (92 + 198 * c)) := load_word h.w40
  have hval : (Sym.bin .add .W64 (.bin .mul .W64 (.reg .X24) (.lit 18)) (.load 0 40 8)).eval
      (r.env m) = r.off (92 + 198 * c + 18 * z) := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (m.regs.getXReg .X24).toBitVec
      (BitVec.ofNat 64 18)) ((r.env m).load 0 40 8) = _
    rw [h.x24, hw40]
    exact hrow
  have hcur : BytesAt m₁.dmem (r.off 19952) (r.forsUpTo c z) := by
    obtain ⟨c1, c2, c3⟩ := bytesAt_18' h.cur
    have hl := r.length_forsUpTo c z
    refine bytesAt_18 hl ?_ ?_ ?_
    · exact write_load hm₁ (o := 19952) (o' := 17360) (n := 8) (by omega) (by omega)
        (by decide) (by simp [hl]) c1
    · exact write_load hm₁ (o := 19952 + 8) (o' := 17360 + 8) (n := 8) (by omega) (by omega)
        (by decide) (by simp [hl]) c2
    · exact write_load hm₁ (o := 19952 + 16) (o' := 17360 + 16) (n := 2) (by omega) (by omega)
        (by decide) (by simp [hl]) c3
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
  refine .done _ ⟨rfl, ⟨hK₁, h.ex.of_out hOut, hc28, hz, regIs_ptr hm₁ rfl, regIs_keep hm₁ rfl h.x24,
    regIs_keep hm₁ rfl h.x19, regIs_keep hm₁ rfl h.x28, regIs_keep hm₁ rfl h.x26,
    regIs_keep hm₁ rfl h.x20, regIs_keep hm₁ rfl h.x25,
    hkb 40 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.w40,
    regIs_ptr hm₁ rfl, regIs_lit hm₁ rfl, regIs_lit hm₁ rfl⟩, hx9, hx8, ?_, ?_, ?_⟩
  · unfold Run.selB Run.selA
    split
    · exact hcur
    · exact hP
  · unfold Run.selB Run.selA
    split
    · exact hP
    · exact hcur
  · exact write_bytes hm₁ (o := 16064) (n := 1) (v := .lit 0) (by omega) (by decide)
      (by show (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [0]; decide)


/-- The `n` low bytes of register `x` are `bs`. -/
def RegB (m : MachineData) (x : XReg) (n : Nat) (bs : List UInt8) : Prop :=
  (List.range n).map (byteOf (m.regs.getXReg x).toBitVec) = bs

/-- **A block that loads through an address and writes nothing.** -/
theorem Run.ldFall (r : Run) (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive}
    {j j' : Nat} (hb : ds.IsInfixAt code j) (hj : j + ds.length = j') (hne : ds ≠ [])
    {x : XReg} {a : Nat} {S' : SState} (hx : exec ds (ldE x) = some (S', .fall))
    (hmem : S'.mem = []) (hsp : S'.sp = .sp) (h29 : S'.reg .X29 = some (.reg .X29))
    {m : MachineData} (hK : Keep r m) (ha : a + 18 ≤ 25776) (hxr : Run.RegIs m x (r.off a))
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
  True ∧ S.reg .X24 = some (.reg .X24) ∧ S.reg .X19 = some (.reg .X19) ∧
    S.reg .X28 = some (.reg .X28) ∧ S.reg .X26 = some (.reg .X26) ∧ S.reg .X20 = some (.reg .X20) ∧
    S.reg .X25 = some (.reg .X25) ∧ S.reg .X0 = some (.reg .X0) ∧ S.reg .X1 = some (.reg .X1) ∧
    S.reg .X2 = some (.reg .X2)

theorem LvlCore.of_piece {c z : Nat} {m m₁ : MachineData} {rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {S : SState} (h : LvlCore r c z m)
    (hm : Match (Env.ofMachine m rs vars) S m₁) (hk : KeepsC S) (hK : Keep r m₁) (hex : Ex r c m₁)
    (hw : r.WordAt m₁ 40 (r.addr (92 + 198 * c))) (h13 : Run.RegIs m₁ .X13 (r.off 16064)) :
    LvlCore r c z m₁ :=
  ⟨hK, hex, h.hc, h.hz, h13, regIs_keep hm hk.2.1 h.x24,
    regIs_keep hm hk.2.2.1 h.x19, regIs_keep hm hk.2.2.2.1 h.x28, regIs_keep hm hk.2.2.2.2.1 h.x26,
    regIs_keep hm hk.2.2.2.2.2.1 h.x20, regIs_keep hm hk.2.2.2.2.2.2.1 h.x25, hw,
    regIs_keep hm hk.2.2.2.2.2.2.2.1 h.x0, regIs_keep hm hk.2.2.2.2.2.2.2.2.1 h.x1,
    regIs_keep hm hk.2.2.2.2.2.2.2.2.2 h.x2⟩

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
    ((r.selA c z).1 = 19952 ∧ (r.selB c z).1 = r.forsUpTo c z ∨
      (r.selA c z).1 = 92 + 198 * c + 18 * z ∧ (r.selB c z).1 = r.pathNode c z) ∧
    ((r.selA c z).2 = 19952 ∧ (r.selB c z).2 = r.forsUpTo c z ∨
      (r.selA c z).2 = 92 + 198 * c + 18 * z ∧ (r.selB c z).2 = r.pathNode c z) := by
  unfold Run.selA Run.selB
  split <;> simp

omit [Host] in
/-- A child's bytes survive a block that does not write the value's copy. -/
theorem sel_keep {c z : Nat} {S : SState} {m m₁ : MachineData} (hc : c < 28) (hz : z < 10)
    (hK₁ : Keep r m₁) (hS : Run.noWriteIn S 19952 18 = true) (hkb : KB r S m m₁) {a : Nat}
    {bs : List UInt8} (hab : (a = 19952 ∧ bs = r.forsUpTo c z) ∨
      (a = 92 + 198 * c + 18 * z ∧ bs = r.pathNode c z))
    (h : BytesAt m.dmem (r.off a) bs) : BytesAt m₁.dmem (r.off a) bs := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hkb 19952 _ (by rw [r.length_forsUpTo]; omega) (by rw [r.length_forsUpTo]; exact hS) h
  · exact r.pathNode_mem hK₁.2.1 hc hz

/-- **After the first child's load** (`b52b`). -/
structure BSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 16064) [0]
  rb10 : RegB m .X10 8 ((r.selB c z).1.take 8)
  rb11 : RegB m .X11 8 (((r.selB c z).1.drop 8).take 8)
  rb9 : RegB m .X9 2 (((r.selB c z).1.drop 16).take 2)

omit [Host] in
theorem len_sel1 (r : Run) {c z : Nat} (hc : c < 28) (hz : z < 10) : (r.selB c z).1.length = 18 := by
  rcases (sel_cases r c z).1 with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact r.length_forsUpTo c z
  · exact r.length_pathNode hc hz

omit [Host] in
theorem len_sel2 (r : Run) {c z : Nat} (hc : c < 28) (hz : z < 10) : (r.selB c z).2.length = 18 := by
  rcases (sel_cases r c z).2 with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact r.length_forsUpTo c z
  · exact r.length_pathNode hc hz

omit [Host] in
theorem sel_le (r : Run) {c z : Nat} (hc : c < 28) (hz : z < 10) :
    (r.selA c z).1 + 18 ≤ 25776 ∧ (r.selA c z).2 + 18 ≤ 25776 := by
  unfold Run.selA
  split <;> simp <;> omega

/-- **The first child's load** (`b52b`). -/
theorem lvl_b (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : A1St r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b52Offset + 24) ∧ BSt r c z st.data) ⟨m, r.pc (b52Offset + 22)⟩ := by
  have hc28 := h.core.hc
  have hz := h.core.hz
  refine Run.ldFall r hp hpre b52b_in_code rfl (by decide) (x := .X9) (a := (r.selA c z).1)
    run_b52b rfl rfl rfl h.core.keep (sel_le r hc28 hz).1 h.x9 ?_
  intro m₁ hm₁ hK₁ hd
  have hb1 := bytesAt_18' h.b1
  have hl := len_sel1 r hc28 hz
  have hOut : Out r m m₁ := Out.of_dmem hd
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC; decide) hK₁ (h.core.ex.of_out hOut)
    (wordAt_of_dmem hd h.core.w40) (regIs_keep hm₁ rfl h.core.x13), regIs_keep hm₁ rfl h.x8, bytesAt_of_dmem hd h.b2,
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

/-- **After the first child's write** (`b52c`). -/
structure CSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 c)
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 16064) [0]
  rb11 : RegB m .X11 8 (((r.selB c z).1.drop 8).take 8)
  p1 : BytesAt m.dmem (r.off 18656) ((r.selB c z).1.take 8)
  p3 : BytesAt m.dmem (r.off 18672) (((r.selB c z).1.drop 16).take 2)
  kp : BytesAt m.dmem (r.off 16074) (be32 r.leaf0.toUInt32)

/-- **The first child's first and last pieces written** (`b52c`). -/
theorem lvl_c (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : BSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b52Offset + 28) ∧ CSt r c z st.data) ⟨m, r.pc (b52Offset + 24)⟩ := by
  have hc28 := h.core.hc
  have hz := h.core.hz
  have hk : KnownOK r m [(.X13, .ptr 0 16064)] := knownOK_ptr h.core.x13 (knownOK_nil m)
  refine Run.frameFallG r hp hpre b52c_in_code rfl (by decide) (k := [(.X13, .ptr 0 16064)])
    (bs := []) (ws := []) run_b52c (by decide) h.core.keep hk trivial (r.litOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have hsel := sel_cases r c z
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC; decide) hK₁ (h.core.ex.of_out hOut)
    (hkb 40 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.core.w40)
    (regIs_ptr hm₁ rfl), ?_, regIs_keep hm₁ rfl h.x8, ?_, ?_, regB_keep hm₁ rfl h.rb11, ?_, ?_, ?_⟩
  · unfold Run.RegIs
    rw [hm₁.regs .X27 _ rfl]
    exact h.core.x28
  · exact sel_keep hc28 hz hK₁ (by decide) hkb hsel.2 h.b2
  · exact hkb 16064 _ (by simp) (by decide) h.b0
  · exact write_reg hm₁ (o := 18656) (n := 8) (x := .X10) (by omega) (by decide) h.rb10
  · exact write_reg hm₁ (o := 18672) (n := 2) (x := .X9) (by omega) (by decide) h.rb9
  · refine write_reg hm₁ (o := 16074) (n := 4) (x := .X26) (by omega) (by decide) ?_
    rw [h.core.x26]
    exact bytes_kp _ r.leaf0_lt

theorem regIs_ld_ptr {m m₁ : MachineData} {a : Nat} {S : SState} {x : XReg}
    (hm : Match (Env.ofMachine m [(r.off a, 18)]) S m₁) (hs : S.reg x = some (.ptr 0 0)) :
    Run.RegIs m₁ x (r.off a) := by
  unfold Run.RegIs
  rw [hm.regs x _ hs]
  simp [Sym.eval, Env.base, Env.ofMachine]

/-- **After the second child's load** (`b52d`). -/
structure DSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 c)
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 16064) [0]
  rb11 : RegB m .X11 8 (((r.selB c z).1.drop 8).take 8)
  p1 : BytesAt m.dmem (r.off 18656) ((r.selB c z).1.take 8)
  p3 : BytesAt m.dmem (r.off 18672) (((r.selB c z).1.drop 16).take 2)
  kp : BytesAt m.dmem (r.off 16074) (be32 r.leaf0.toUInt32)
  rd10 : RegB m .X10 8 ((r.selB c z).2.take 8)
  rd9 : RegB m .X9 8 (((r.selB c z).2.drop 8).take 8)

/-- **The second child's load** (`b52d`). -/
theorem lvl_d (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : CSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b52Offset + 29) ∧ DSt r c z st.data) ⟨m, r.pc (b52Offset + 28)⟩ := by
  have hc28 := h.core.hc
  have hz := h.core.hz
  refine Run.ldFall r hp hpre b52d_in_code rfl (by decide) (x := .X8) (a := (r.selA c z).2)
    run_b52d rfl rfl rfl h.core.keep (sel_le r hc28 hz).2 h.x8 ?_
  intro m₁ hm₁ hK₁ hd
  have hb2 := bytesAt_18' h.b2
  have hl := len_sel2 r hc28 hz
  have hOut : Out r m m₁ := Out.of_dmem hd
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC; decide) hK₁ (h.core.ex.of_out hOut)
    (wordAt_of_dmem hd h.core.w40) (regIs_keep hm₁ rfl h.core.x13), regIs_keep hm₁ rfl h.x27,
    regIs_ld_ptr hm₁ rfl, bytesAt_of_dmem hd h.b2, bytesAt_of_dmem hd h.b0,
    regB_keep hm₁ rfl h.rb11, bytesAt_of_dmem hd h.p1, bytesAt_of_dmem hd h.p3,
    bytesAt_of_dmem hd h.kp, ?_, ?_⟩
  · exact regB_ld hm₁ (o := 0) (n := 8) rfl hb2.1 (by simp [hl]) le_rfl
  · exact regB_ld hm₁ (o := 8) (n := 8) rfl hb2.2.1 (by simp [hl]) le_rfl

/-- **After the first child's write** (`b52e`): the whole first child at `18656`. -/
structure ESt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 c)
  x8 : Run.RegIs m .X8 (r.off (r.selA c z).2)
  b2 : BytesAt m.dmem (r.off (r.selA c z).2) (r.selB c z).2
  b0 : BytesAt m.dmem (r.off 16064) [0]
  p : BytesAt m.dmem (r.off 18656) (r.selB c z).1
  kp : BytesAt m.dmem (r.off 16074) (be32 r.leaf0.toUInt32)
  rd10 : RegB m .X10 8 ((r.selB c z).2.take 8)
  rd9 : RegB m .X9 8 (((r.selB c z).2.drop 8).take 8)

/-- **The first child's middle written** (`b52e`). -/
theorem lvl_e (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : DSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b52Offset + 30) ∧ ESt r c z st.data) ⟨m, r.pc (b52Offset + 29)⟩ := by
  have hc28 := h.core.hc
  have hz := h.core.hz
  have hl := len_sel1 r hc28 hz
  have hk4 : (be32 r.leaf0.toUInt32).length = 4 := rfl
  have hl8 : ((r.selB c z).1.take 8).length = 8 := by simp [hl]
  have hl2 : (((r.selB c z).1.drop 16).take 2).length = 2 := by simp [hl]
  refine Run.frameFallG r hp hpre b52e_in_code rfl (by decide) (k := []) (bs := []) (ws := [])
    run_b52e (by decide) h.core.keep (knownOK_nil m) trivial (r.litOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC; decide) hK₁ (h.core.ex.of_out hOut)
    (hkb 40 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.core.w40)
    (regIs_keep hm₁ rfl h.core.x13), regIs_keep hm₁ rfl h.x27, regIs_keep hm₁ rfl h.x8,
    sel_keep hc28 hz hK₁ (by decide) hkb (sel_cases r c z).2 h.b2,
    hkb 16064 _ (by simp) (by decide) h.b0, ?_,
    hkb 16074 _ (by rw [hk4]; omega) (by rw [hk4]; decide) h.kp, regB_keep hm₁ rfl h.rd10,
    regB_keep hm₁ rfl h.rd9⟩
  refine bytesAt_18 hl ?_ ?_ ?_
  · exact hkb 18656 _ (by rw [hl8]; omega) (by rw [hl8]; decide) h.p1
  · exact write_reg hm₁ (o := 18656 + 8) (n := 8) (x := .X11) (by omega) (by decide) h.rb11
  · exact hkb (18656 + 16) _ (by rw [hl2]; omega) (by rw [hl2]; decide) h.p3

/-- **After the second child's last load** (`b52f`). -/
structure FSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  core : LvlCore r c z m
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 c)
  b0 : BytesAt m.dmem (r.off 16064) [0]
  p : BytesAt m.dmem (r.off 18656) (r.selB c z).1
  kp : BytesAt m.dmem (r.off 16074) (be32 r.leaf0.toUInt32)
  rd10 : RegB m .X10 8 ((r.selB c z).2.take 8)
  rd9 : RegB m .X9 8 (((r.selB c z).2.drop 8).take 8)
  rd8 : RegB m .X8 2 (((r.selB c z).2.drop 16).take 2)

/-- **The second child's last load** (`b52f`). -/
theorem lvl_f (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : ESt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc (b52Offset + 31) ∧ FSt r c z st.data) ⟨m, r.pc (b52Offset + 30)⟩ := by
  have hc28 := h.core.hc
  have hz := h.core.hz
  refine Run.ldFall r hp hpre b52f_in_code rfl (by decide) (x := .X8) (a := (r.selA c z).2)
    run_b52f rfl rfl rfl h.core.keep (sel_le r hc28 hz).2 h.x8 ?_
  intro m₁ hm₁ hK₁ hd
  have hb2 := bytesAt_18' h.b2
  have hl := len_sel2 r hc28 hz
  have hOut : Out r m m₁ := Out.of_dmem hd
  refine .done _ ⟨rfl, h.core.of_piece hm₁ (by unfold KeepsC; decide) hK₁ (h.core.ex.of_out hOut)
    (wordAt_of_dmem hd h.core.w40) (regIs_keep hm₁ rfl h.core.x13), regIs_keep hm₁ rfl h.x27,
    bytesAt_of_dmem hd h.b0, bytesAt_of_dmem hd h.p, bytesAt_of_dmem hd h.kp,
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

/-- **A node's children and address built, hasher A cleared** (`b53`). -/
structure PairSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 28
  hz : z < 10
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 (r.leafOf c))
  x20 : Run.RegIs m .X20 (r.off 10720)
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 z)
  x25 : Run.RegIs m .X25 (BitVec.ofNat 64 136)
  x26 : Run.RegIs m .X26 (r.leaf0 <<< 24).toBitVec
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 c)
  x28 : Run.RegIs m .X28 (r.leaf0 <<< 24).toBitVec
  w40 : r.WordAt m 40 (r.addr (92 + 198 * c))
  adrs : BytesAt m.dmem (r.off 16064) (r.nodeAdrsOf c z)
  pair : BytesAt m.dmem (r.off 18656) (r.childrenOf c z)
  zero : BytesAt m.dmem (r.off 10520) (List.replicate 344 0)

omit [Host] in
/-- The key pair's word is already 32 bits. -/
theorem trunc32_kp (r : Run) : UnOp.apply .trunc .W32 (r.leaf0 <<< 24).toBitVec =
    (r.leaf0 <<< 24).toBitVec := by
  have h := r.leaf0_lt
  simp only [UnOp.apply, Sym.low_W32, Sym.ext_W32]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, UInt64.toBitVec_shiftLeft]
  rw [show UInt64.toBitVec 24 % 64 = 24#64 by decide, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  rw [show (24 : Nat) % 2 ^ 64 = 24 from rfl]
  have h' : r.leaf0.toBitVec.toNat < 256 := h
  omega

/-- **The node's address and second child written, hasher A cleared** (`b52g`, `memset`). -/
theorem lvl_g (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : FSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b53Offset ∧ PairSt r c z st.data) ⟨m, r.pc (b52Offset + 31)⟩ := by
  have hc28 := h.core.hc
  have hz := h.core.hz
  have hleaf := r.leafOf_lt hc28
  have hl1 := len_sel1 r hc28 hz
  have hl2 := len_sel2 r hc28 hz
  have hk : KnownOK r m [(.X13, .ptr 0 16064)] := knownOK_ptr h.core.x13 (knownOK_nil m)
  refine Run.memsetCallR r hp hpre hc b52g_in_code rfl (k := [(.X13, .ptr 0 16064)]) (bs := [])
    (ws := []) run_b52g (by decide) h.core.keep hk trivial (r.litOK_nil m) (a := 10520) (n := 344)
    (fun m₁ hm₁ ↦ regIs_keep hm₁ rfl h.core.x0) (fun m₁ hm₁ ↦ regIs_keep hm₁ rfl h.core.x1)
    (fun m₁ hm₁ ↦ regIs_keep hm₁ rfl h.core.x2) (by unfold Scratch; decide) ?_
  intro m₁ hm₁ hK₁ hkb m₂ hK₂ hS hkc hz0
  have hOut : Out r m m₂ :=
    (Out.of_kb hkb (by decide)).trans (Out.of_kc hkc (Or.inr ⟨by decide, by decide⟩))
  have hidx : BytesAt m₁.dmem (r.off 16082)
      (be32 ((c <<< (10 - (z + 1))) + (r.leafOf c >>> (z + 1))).toUInt32) := by
    have hv : (List.range 4).map (byteOf ((Sym.un .rev .W32 (Sym.bin .orr .W32
        (Sym.bin .lslv .W32 (.reg .X28) (.bin .sub .W32 (.lit 9) (.un .trunc .W32 (.reg .X24))))
        (.un .trunc .W32 (.un (.ubfm 1 63) .W64 (.bin .lsrv .W64 (.reg .X19) (.reg .X24)))))).eval
        (r.env m))) = be32 ((c <<< (10 - (z + 1))) + (r.leafOf c >>> (z + 1))).toUInt32 := by
      show (List.range 4).map (byteOf (UnOp.apply .rev .W32 (BinOp.apply .orr .W32
        (BinOp.apply .lslv .W32 (m.regs.getXReg .X28).toBitVec (BinOp.apply .sub .W32
          (BitVec.ofNat 64 9) (UnOp.apply .trunc .W32 (m.regs.getXReg .X24).toBitVec)))
        (UnOp.apply .trunc .W32 (UnOp.apply (.ubfm 1 63) .W64 (BinOp.apply .lsrv .W64
          (m.regs.getXReg .X19).toBitVec (m.regs.getXReg .X24).toBitVec)))))) = _
      rw [h.core.x28, h.core.x24, h.core.x19]
      exact bytes_index hc28 hz hleaf
    exact write_bytes hm₁ (o := 16082) (n := 4) (v := _) (by omega)
      (by intro i hi; interval_cases i <;> rfl) hv
  have hheight : BytesAt m₁.dmem (r.off 16078) (be32 (z + 1).toUInt32) := by
    have hv : (List.range 4).map (byteOf ((Sym.un .rev .W32 (Sym.bin .add .W32 (.reg .X24)
        (.lit 1))).eval (r.env m))) = be32 (z + 1).toUInt32 := by
      show (List.range 4).map (byteOf (UnOp.apply .rev .W32 (BinOp.apply .add .W32
        (m.regs.getXReg .X24).toBitVec (BitVec.ofNat 64 1)))) = _
      rw [h.core.x24]
      exact bytes_height z
    exact write_bytes hm₁ (o := 16078) (n := 4) (v := _) (by omega)
      (by intro i hi; interval_cases i <;> rfl) hv
  have htree : BytesAt m₁.dmem (r.off 16065) (be64 r.tree0) :=
    write_load hm₁ (o := 16065) (o' := 48) (n := 8) (by omega) le_rfl (by decide) rfl h.core.ex.t48
  have hthree : BytesAt m₁.dmem (r.off 16073) [3] :=
    write_bytes hm₁ (o := 16073) (n := 1) (v := .lit 3) (by omega) (by decide)
      (by show (List.range 1).map (byteOf (BitVec.ofNat 64 3)) = [3]; decide)
  have hk4 : (be32 r.leaf0.toUInt32).length = 4 := rfl
  have hadrs : BytesAt m₁.dmem (r.off 16064) (r.nodeAdrsOf c z) := by
    rw [Run.nodeAdrsOf, r.forsNodeAdrs_eq']
    refine bytesAt_cat (n := 1) rfl (hkb 16064 _ (by simp) (by decide) h.b0)
      (bytesAt_cat (n := 8) (length_be64' _) htree (bytesAt_cat (n := 1) rfl hthree
        (bytesAt_cat (n := 4) rfl ?_ (bytesAt_cat (n := 4) rfl hheight hidx))))
    exact hkb 16074 _ (by rw [hk4]; omega) (by rw [hk4]; decide) h.kp
  have hp2 : BytesAt m₁.dmem (r.off 18674) (r.selB c z).2 := by
    refine bytesAt_18 hl2 ?_ ?_ ?_
    · exact write_reg hm₁ (o := 18674) (n := 8) (x := .X10) (by omega) (by decide) h.rd10
    · exact write_reg hm₁ (o := 18674 + 8) (n := 8) (x := .X9) (by omega) (by decide) h.rd9
    · exact write_reg hm₁ (o := 18674 + 16) (n := 2) (x := .X8) (by omega) (by decide) h.rd8
  have hpair : BytesAt m₁.dmem (r.off 18656) (r.childrenOf c z) := by
    rw [r.childrenOf_eq]
    exact bytesAt_cat (n := 18) hl1 (hkb 18656 _ (by omega) (by rw [hl1]; decide) h.p) hp2
  have hla : (r.nodeAdrsOf c z).length = 22 := r.length_forsNodeAdrs _ _ _
  have hlp : (r.childrenOf c z).length = 36 := by
    rw [r.childrenOf_eq, List.length_append, hl1, hl2]
  have hw40 : r.WordAt m₂ 40 (r.addr (92 + 198 * c)) :=
    hkc 40 _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; decide))
      (hkb 40 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.core.w40)
  refine .done _ ⟨rfl, hK₂, h.core.ex.of_out hOut, hc28, hz,
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.core.x19),
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.core.x20),
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.core.x24),
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.core.x25),
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.core.x26),
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.x27),
    regIs_of_saved hS (by decide) ?_, hw40,
    hkc 16064 _ (by rw [hla]; omega) (Or.inr (by omega)) hadrs,
    hkc 18656 _ (by rw [hlp]; omega) (Or.inr (by omega)) hpair, hz0⟩
  unfold Run.RegIs
  rw [hm₁.regs .X28 _ rfl]
  show UnOp.apply .trunc .W32 (m.regs.getXReg .X26).toBitVec = _
  rw [h.core.x26]
  exact trunc32_kp r

/-- What the inlined hash keeps: the registers and the bytes the node's head built. -/
structure HC (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 28
  hz : z < 10
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 (r.leafOf c))
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 z)
  x25 : Run.RegIs m .X25 (BitVec.ofNat 64 136)
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 c)
  x28 : Run.RegIs m .X28 (r.leaf0 <<< 24).toBitVec
  w40 : r.WordAt m 40 (r.addr (92 + 198 * c))
  adrs : BytesAt m.dmem (r.off 16064) (r.nodeAdrsOf c z)
  pair : BytesAt m.dmem (r.off 18656) (r.childrenOf c z)
  zero : BytesAt m.dmem (r.off 10520) (List.replicate 200 0)

/-- **The inlined hasher's input in progress**: hasher A's state still zero, the buffer holding
`pre`, its length in the frame and in X23. -/
structure HSt (r : Run) (c z : Nat) (pre : List UInt8) (L : Nat) (m : MachineData) : Prop where
  core : HC r c z m
  x20 : Run.RegIs m .X20 (r.off 10720)
  buf : BytesAt m.dmem (r.off 10720) pre
  len : BytesAt m.dmem (r.off 10856) (wordBytes L.toUInt64)
  x23 : Run.RegIs m .X23 (BitVec.ofNat 64 L)

omit [Host] in
theorem length_nodeAdrsOf (r : Run) (c z : Nat) : (r.nodeAdrsOf c z).length = 22 :=
  r.length_forsNodeAdrs _ _ _

omit [Host] in
theorem length_childrenOf (r : Run) {c z : Nat} (hc : c < 28) (hz : z < 10) :
    (r.childrenOf c z).length = 36 := by
  rw [r.childrenOf_eq, List.length_append, len_sel1 r hc hz, len_sel2 r hc hz]

/-- The checks a block of the inlined hash must pass to keep `HC`: the registers are atoms, the
writes are in the window and apart from the opening's word, the address, the children and the
state. -/
def hcOK (S : SState) : Bool :=
  winOK S && Run.noWriteIn S 40 8 && Run.noWriteIn S 16064 22 && Run.noWriteIn S 18656 36 &&
    Run.noWriteIn S 10520 200 && decide (S.reg .X19 = some (.reg .X19)) &&
    decide (S.reg .X24 = some (.reg .X24)) &&
    decide (S.reg .X27 = some (.reg .X27)) && decide (S.reg .X28 = some (.reg .X28))

theorem HC.of_frame {c z : Nat} {S : SState} {m m₁ : MachineData} (h : HC r c z m)
    (hm : Match (r.env m) S m₁) (hK₁ : Keep r m₁) (hkb : KB r S m m₁) (hS : hcOK S = true)
    (r25 : Run.RegIs m₁ .X25 (BitVec.ofNat 64 136)) : HC r c z m₁ := by
  simp only [hcOK, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw, n40⟩, nA⟩, nP⟩, nZ⟩, r19⟩, r24⟩, r27⟩, r28⟩ := hS
  have hla := length_nodeAdrsOf r c z
  have hlp := length_childrenOf r h.hc h.hz
  exact ⟨hK₁, h.ex.of_out (Out.of_kb hkb hw), h.hc, h.hz, regIs_keep hm r19 h.x19,
    regIs_keep hm r24 h.x24, r25, regIs_keep hm r27 h.x27,
    regIs_keep hm r28 h.x28,
    hkb 40 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; exact n40) h.w40,
    hkb 16064 _ (by rw [hla]; omega) (by rw [hla]; exact nA) h.adrs,
    hkb 18656 _ (by rw [hlp]; omega) (by rw [hlp]; exact nP) h.pair,
    hkb 10520 _ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; exact nZ)
      h.zero⟩

/-- A call into the buffer or its length keeps `HC`. -/
theorem HC.of_call {c z a n : Nat} {S : SState} {m m₁ m₂ : MachineData} (h : HC r c z m)
    (hm : Match (r.env m) S m₁) (hK₁ : Keep r m₁) (hkb : KB r S m m₁) (hS : hcOK S = true)
    (hK₂ : Keep r m₂) (hSv : Saved m₁ m₂) (hkc : KC r m₁ m₂ a n) (ha : 10720 ≤ a ∧ a + n ≤ 10864)
    (r25 : Run.RegIs m₁ .X25 (BitVec.ofNat 64 136)) : HC r c z m₂ := by
  have h₁ := h.of_frame hm hK₁ hkb hS r25
  have hla := length_nodeAdrsOf r c z
  have hlp := length_childrenOf r h.hc h.hz
  have hOut : Out r m₁ m₂ := Out.of_kc hkc (Or.inr ⟨by omega, by omega⟩)
  exact ⟨hK₂, h₁.ex.of_out hOut, h.hc, h.hz, regIs_of_saved hSv (by decide) h₁.x19,
    regIs_of_saved hSv (by decide) h₁.x24, regIs_of_saved hSv (by decide) h₁.x25,
    regIs_of_saved hSv (by decide) h₁.x27, regIs_of_saved hSv (by decide) h₁.x28,
    hkc 40 _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; omega)) h₁.w40,
    hkc 16064 _ (by rw [hla]; omega) (Or.inr (by omega)) h₁.adrs,
    hkc 18656 _ (by rw [hlp]; omega) (Or.inr (by omega)) h₁.pair,
    hkc 10520 _ (by rw [List.length_replicate]; omega) (Or.inl (by rw [List.length_replicate]; omega))
      h₁.zero⟩

/-- **The seed copied into the buffer** (`b53`). -/
theorem hash_b53 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : PairSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b56Offset ∧ HSt r c z r.seed 18 st.data) ⟨m, r.pc b53Offset⟩ := by
  have hc28 := h.hc
  have hz := h.hz
  have hk : KnownOK r m [(.X20, .ptr 0 10720)] := knownOK_ptr h.x20 (knownOK_nil m)
  have h0 : BytesAt m.dmem (r.off 10856) (wordBytes (0 : Nat).toUInt64) := by
    have := bytesAt_slice' h.zero 336 8
    have e : ((List.replicate 344 (0 : UInt8)).drop 336).take 8 = wordBytes (0 : Nat).toUInt64 := by
      decide
    rw [e] at this
    exact this
  have hl18 : r.seed.length = 18 := r.length_seed
  have hla := r.length_forsNodeAdrs c (z + 1) (r.leafOf c >>> (z + 1))
  have hla : (r.nodeAdrsOf c z).length = 22 := hla
  have hlp : (r.childrenOf c z).length = 36 := by
    rw [r.childrenOf_eq, List.length_append, len_sel1 r hc28 hz, len_sel2 r hc28 hz]
  refine Run.frameBrG r hp hpre b53_in_code (by decide) (k := [(.X20, .ptr 0 10720)]) (bs := [])
    (ws := [litE 10856 0]) run_b53 (by decide) h.keep hk trivial
    (r.litOK_cons (o := 10856) (v := 0) h0 (r.litOK_nil m))
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b56_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have hsd := bytesAt_18' (seed_mem h.keep.2.1 : BytesAt m.dmem (r.off 56) r.seed)
  have hz200 : BytesAt m.dmem (r.off 10520) (List.replicate 200 0) :=
    bytesAt_prefix (q := List.replicate 144 0) (by rw [← List.replicate_add]; exact h.zero)
  refine .done _ ⟨rfl, ⟨⟨hK₁, h.ex.of_out hOut, hc28, hz, regIs_keep hm₁ rfl h.x19,
    regIs_keep hm₁ rfl h.x24, regIs_keep hm₁ rfl h.x25, regIs_keep hm₁ rfl h.x27,
    regIs_keep hm₁ rfl h.x28,
    hkb 40 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.w40,
    hkb 16064 _ (by rw [hla]; omega) (by rw [hla]; decide) h.adrs,
    hkb 18656 _ (by rw [hlp]; omega) (by rw [hlp]; decide) h.pair,
    hkb 10520 _ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide) hz200⟩,
    regIs_ptr hm₁ rfl, ?_, ?_, ?_⟩⟩
  · refine bytesAt_18 hl18 ?_ ?_ ?_
    · exact write_load hm₁ (o := 10720) (o' := 56) (n := 8) (by omega) le_rfl (by decide)
        (by simp [hl18]) hsd.1
    · exact write_load hm₁ (o := 10720 + 8) (o' := 56 + 8) (n := 8) (by omega) le_rfl (by decide)
        (by simp [hl18]) hsd.2.1
    · exact write_load hm₁ (o := 10720 + 16) (o' := 56 + 16) (n := 2) (by omega) (by omega)
        (by decide) (by simp [hl18]) hsd.2.2
  · exact write_bytes hm₁ (o := 10856) (n := 8) (v := .lit 18) (by omega) (by decide)
      (bytes_word (BitVec.ofNat 64 18))
  · exact regIs_lit hm₁ rfl

theorem pc_next (r : Run) (j n j' : Nat) (h : j + n = j') :
    NativeRustcArm.Host.addrOf (r.k + j + n) = r.pc j' := by
  rw [Run.pc, ← h, Nat.add_assoc]

/-- **The loop's registers set** (`b56`). -/
theorem hash_b56 (hp : Placed code r.k) (hpre : r.Pre) {c z L N : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre L m) (hn : pre.length = N) (hN : N ≤ 76) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b58Offset ∧ HSt r c z pre L st.data ∧
        Run.RegIs st.data .X26 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X21 (r.off 16064))
      ⟨m, r.pc b56Offset⟩ := by
  refine Run.frameBrG r hp hpre b56_in_code (by decide) (k := []) (bs := []) (ws := []) run_b56
    (by decide) h.core.keep (knownOK_nil m) trivial (r.litOK_nil m)
    (fun env st hpc ↦ pcOk_jump (r.label_of_block hp b58_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.x25),
    regIs_keep hm₁ rfl h.x20, ?_, ?_, regIs_keep hm₁ rfl h.x23⟩, regIs_lit hm₁ rfl, regIs_ptr hm₁ rfl⟩
  · exact hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 10856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The first chunk's bounds** (`b58`). -/
theorem hash_b58 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 18 m) (hn : pre.length = 18)
    (h26 : Run.RegIs m .X26 (BitVec.ofNat 64 22)) (h21 : Run.RegIs m .X21 (r.off 16064)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b59Offset ∧ HSt r c z pre 18 st.data ∧
        Run.RegIs st.data .X26 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X21 (r.off 16064) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X1 (BitVec.ofNat 64 40))
      ⟨m, r.pc b58Offset⟩ := by
  have hk : KnownOK r m [(.X25, .lit 136), (.X23, .lit 18), (.X26, .lit 22), (.X21, .ptr 0 16064)] :=
    knownOK_lit h.core.x25 (knownOK_lit h.x23 (knownOK_lit h26 (knownOK_ptr h21 (knownOK_nil m))))
  refine Run.frameBrG r hp hpre b58_in_code (j' := b59Offset) (by decide) (k := [(.X25, .lit 136), (.X23, .lit 18),
    (.X26, .lit 22), (.X21, .ptr 0 16064)]) (bs := []) (ws := []) run_b58 (by decide) h.core.keep hk
    trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_lit hm₁ rfl), regIs_keep hm₁ rfl h.x20, ?_,
    ?_, regIs_lit hm₁ rfl⟩, regIs_lit hm₁ rfl, regIs_ptr hm₁ rfl, regIs_lit hm₁ rfl,
    regIs_lit hm₁ rfl⟩
  · exact hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 10856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The first chunk's second bound** (`b59`). -/
theorem hash_b59 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 18 m) (hn : pre.length = 18)
    (h26 : Run.RegIs m .X26 (BitVec.ofNat 64 22)) (h21 : Run.RegIs m .X21 (r.off 16064))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 22)) (h1 : Run.RegIs m .X1 (BitVec.ofNat 64 40)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b60Offset ∧ HSt r c z pre 18 st.data ∧
        Run.RegIs st.data .X26 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X21 (r.off 16064) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 22))
      ⟨m, r.pc b59Offset⟩ := by
  have hk : KnownOK r m [(.X1, .lit 40), (.X23, .lit 18)] :=
    knownOK_lit h1 (knownOK_lit h.x23 (knownOK_nil m))
  refine Run.frameBrG r hp hpre b59_in_code (j' := b60Offset) (by decide)
    (k := [(.X1, .lit 40), (.X23, .lit 18)]) (bs := []) (ws := []) run_b59 (by decide)
    h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.x25),
    regIs_keep hm₁ rfl h.x20, ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_keep hm₁ rfl h26,
    regIs_keep hm₁ rfl h21, regIs_keep hm₁ rfl h22⟩
  · exact hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 10856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The address copied into the buffer** (`b60`, `memcpy`). -/
theorem hash_b60 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {pre : List UInt8} {m : MachineData} (h : HSt r c z pre 18 m) (hn : pre.length = 18)
    (h26 : Run.RegIs m .X26 (BitVec.ofNat 64 22)) (h21 : Run.RegIs m .X21 (r.off 16064))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 22)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b61Offset ∧ HSt r c z (pre ++ r.nodeAdrsOf c z) 18 st.data ∧
        Run.RegIs st.data .X26 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X21 (r.off 16064) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 22))
      ⟨m, r.pc b60Offset⟩ := by
  have hk : KnownOK r m [(.X20, .ptr 0 10720), (.X23, .lit 18), (.X21, .ptr 0 16064),
      (.X22, .lit 22)] :=
    knownOK_ptr h.x20 (knownOK_lit h.x23 (knownOK_ptr h21 (knownOK_lit h22 (knownOK_nil m))))
  have hla := length_nodeAdrsOf r c z
  refine Run.memcpyCallG r hp hpre hc b60_in_code rfl (k := [(.X20, .ptr 0 10720), (.X23, .lit 18),
    (.X21, .ptr 0 16064), (.X22, .lit 22)]) (bs := []) (ws := []) run_b60 (by decide) h.core.keep hk
    trivial (r.litOK_nil m) (a := 10738) (b := 16064) (n := 22) rfl rfl rfl
    (by unfold Scratch; decide) (by omega) (Or.inl (by omega)) hla ?_
  intro m₁ hm₁ hK₁ hkb
  refine ⟨hkb 16064 _ (by rw [hla]; omega) (by rw [hla]; decide) h.core.adrs, ?_⟩
  intro m₂ hK₂ hS hkc hB
  refine .done _ ⟨rfl, ⟨h.core.of_call hm₁ hK₁ hkb (by decide) hK₂ hS hkc ⟨by omega, by omega⟩
      (regIs_keep hm₁ rfl h.core.x25),
    regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl), ?_, ?_,
    regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl)⟩,
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h26),
    regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl), regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl)⟩
  · refine bytesAt_cat (n := 18) (by rw [hn]) ?_ hB
    exact hkc 10720 _ (by omega) (Or.inl (by omega))
      (hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf)
  · exact hkc 10856 _ (by rw [length_wordBytes]; omega) (Or.inr (by omega))
      (hkb 10856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len)

/-- **The first chunk accounted for** (`b61`). -/
theorem hash_b61 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 18 m) (hn : pre.length = 40)
    (h26 : Run.RegIs m .X26 (BitVec.ofNat 64 22)) (h21 : Run.RegIs m .X21 (r.off 16064))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 22)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b57Offset ∧ HSt r c z pre 40 st.data ∧
        Run.RegIs st.data .X26 (BitVec.ofNat 64 22) ∧ Run.RegIs st.data .X21 (r.off 16064) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 22))
      ⟨m, r.pc b61Offset⟩ := by
  have hk : KnownOK r m [(.X22, .lit 22)] := knownOK_lit h22 (knownOK_nil m)
  have h18 : BytesAt m.dmem (r.off 10856) (wordBytes (18 : Nat).toUInt64) := h.len
  refine Run.frameBrG r hp hpre b61_in_code (by decide) (k := [(.X22, .lit 22)]) (bs := [])
    (ws := [litE 10856 18]) run_b61 (by decide) h.core.keep hk trivial
    (r.litOK_cons (o := 10856) (v := 18) h18 (r.litOK_nil m))
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b57_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.x25),
    regIs_keep hm₁ rfl h.x20, ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_keep hm₁ rfl h26,
    regIs_keep hm₁ rfl h21, regIs_lit hm₁ rfl⟩
  · exact hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact write_bytes hm₁ (o := 10856) (n := 8) (v := .lit 40) (by omega) (by decide)
      (bytes_word (BitVec.ofNat 64 40))

/-- **The first chunk done** (`b57`): the address is all of the first input. -/
theorem hash_b57 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 40 m) (hn : pre.length = 40)
    (h26 : Run.RegIs m .X26 (BitVec.ofNat 64 22)) (h21 : Run.RegIs m .X21 (r.off 16064))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 22)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b64Offset ∧ HSt r c z pre 40 st.data) ⟨m, r.pc b57Offset⟩ := by
  have hk : KnownOK r m [(.X26, .lit 22), (.X22, .lit 22), (.X21, .ptr 0 16064)] :=
    knownOK_lit h26 (knownOK_lit h22 (knownOK_ptr h21 (knownOK_nil m)))
  refine Run.frameBrG r hp hpre b57_in_code (by decide)
    (k := [(.X26, .lit 22), (.X22, .lit 22), (.X21, .ptr 0 16064)]) (bs := []) (ws := [])
    run_b57 (by decide) h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b64_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.x25),
    regIs_keep hm₁ rfl h.x20, ?_, ?_, regIs_keep hm₁ rfl h.x23⟩
  · exact hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 10856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The second input's registers set** (`b64`). -/
theorem hash_b64 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 40 m) (hn : pre.length = 40) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b66Offset ∧ HSt r c z pre 40 st.data ∧
        Run.RegIs st.data .X26 (BitVec.ofNat 64 36) ∧ Run.RegIs st.data .X21 (r.off 18656))
      ⟨m, r.pc b64Offset⟩ := by
  refine Run.frameBrG r hp hpre b64_in_code (by decide) (k := []) (bs := []) (ws := []) run_b64
    (by decide) h.core.keep (knownOK_nil m) trivial (r.litOK_nil m)
    (fun env st hpc ↦ pcOk_jump (r.label_of_block hp b66_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.x25),
    regIs_keep hm₁ rfl h.x20, ?_, ?_, regIs_keep hm₁ rfl h.x23⟩, regIs_lit hm₁ rfl,
    regIs_ptr hm₁ rfl⟩
  · exact hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 10856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The second chunk's bounds** (`b66`). -/
theorem hash_b66 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 40 m) (hn : pre.length = 40)
    (h26 : Run.RegIs m .X26 (BitVec.ofNat 64 36)) (h21 : Run.RegIs m .X21 (r.off 18656)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b67Offset ∧ HSt r c z pre 40 st.data ∧
        Run.RegIs st.data .X26 (BitVec.ofNat 64 36) ∧ Run.RegIs st.data .X21 (r.off 18656) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 36) ∧ Run.RegIs st.data .X1 (BitVec.ofNat 64 76))
      ⟨m, r.pc b66Offset⟩ := by
  have hk : KnownOK r m [(.X25, .lit 136), (.X23, .lit 40), (.X26, .lit 36), (.X21, .ptr 0 18656)] :=
    knownOK_lit h.core.x25 (knownOK_lit h.x23 (knownOK_lit h26 (knownOK_ptr h21 (knownOK_nil m))))
  refine Run.frameBrG r hp hpre b66_in_code (j' := b67Offset) (by decide) (k := [(.X25, .lit 136),
    (.X23, .lit 40), (.X26, .lit 36), (.X21, .ptr 0 18656)]) (bs := []) (ws := []) run_b66
    (by decide) h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_lit hm₁ rfl),
    regIs_keep hm₁ rfl h.x20, ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_lit hm₁ rfl, regIs_ptr hm₁ rfl,
    regIs_lit hm₁ rfl, regIs_lit hm₁ rfl⟩
  · exact hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 10856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The second chunk's second bound** (`b67`). -/
theorem hash_b67 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 40 m) (hn : pre.length = 40)
    (h26 : Run.RegIs m .X26 (BitVec.ofNat 64 36)) (h21 : Run.RegIs m .X21 (r.off 18656))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 36)) (h1 : Run.RegIs m .X1 (BitVec.ofNat 64 76)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b68Offset ∧ HSt r c z pre 40 st.data ∧
        Run.RegIs st.data .X26 (BitVec.ofNat 64 36) ∧ Run.RegIs st.data .X21 (r.off 18656) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 36))
      ⟨m, r.pc b67Offset⟩ := by
  have hk : KnownOK r m [(.X1, .lit 76), (.X23, .lit 40)] :=
    knownOK_lit h1 (knownOK_lit h.x23 (knownOK_nil m))
  refine Run.frameBrG r hp hpre b67_in_code (j' := b68Offset) (by decide)
    (k := [(.X1, .lit 76), (.X23, .lit 40)]) (bs := []) (ws := []) run_b67 (by decide)
    h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.x25),
    regIs_keep hm₁ rfl h.x20, ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_keep hm₁ rfl h26,
    regIs_keep hm₁ rfl h21, regIs_keep hm₁ rfl h22⟩
  · exact hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 10856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- **The children copied into the buffer** (`b68`, `memcpy`). -/
theorem hash_b68 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {pre : List UInt8} {m : MachineData} (h : HSt r c z pre 40 m) (hn : pre.length = 40)
    (h26 : Run.RegIs m .X26 (BitVec.ofNat 64 36)) (h21 : Run.RegIs m .X21 (r.off 18656))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 36)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b69Offset ∧ HSt r c z (pre ++ r.childrenOf c z) 40 st.data ∧
        Run.RegIs st.data .X26 (BitVec.ofNat 64 36) ∧ Run.RegIs st.data .X21 (r.off 18656) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 36))
      ⟨m, r.pc b68Offset⟩ := by
  have hk : KnownOK r m [(.X20, .ptr 0 10720), (.X23, .lit 40), (.X21, .ptr 0 18656),
      (.X22, .lit 36)] :=
    knownOK_ptr h.x20 (knownOK_lit h.x23 (knownOK_ptr h21 (knownOK_lit h22 (knownOK_nil m))))
  have hlp := length_childrenOf r h.core.hc h.core.hz
  refine Run.memcpyCallG r hp hpre hc b68_in_code rfl (k := [(.X20, .ptr 0 10720), (.X23, .lit 40),
    (.X21, .ptr 0 18656), (.X22, .lit 36)]) (bs := []) (ws := []) run_b68 (by decide) h.core.keep hk
    trivial (r.litOK_nil m) (a := 10760) (b := 18656) (n := 36) rfl rfl rfl
    (by unfold Scratch; decide) (by omega) (Or.inl (by omega)) hlp ?_
  intro m₁ hm₁ hK₁ hkb
  refine ⟨hkb 18656 _ (by rw [hlp]; omega) (by rw [hlp]; decide) h.core.pair, ?_⟩
  intro m₂ hK₂ hS hkc hB
  refine .done _ ⟨rfl, ⟨h.core.of_call hm₁ hK₁ hkb (by decide) hK₂ hS hkc ⟨by omega, by omega⟩
      (regIs_keep hm₁ rfl h.core.x25),
    regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl), ?_, ?_,
    regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl)⟩,
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h26),
    regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl), regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl)⟩
  · refine bytesAt_cat (n := 40) (by rw [hn]) ?_ hB
    exact hkc 10720 _ (by omega) (Or.inl (by omega))
      (hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf)
  · exact hkc 10856 _ (by rw [length_wordBytes]; omega) (Or.inr (by omega))
      (hkb 10856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len)

/-- **The second chunk accounted for** (`b69`). -/
theorem hash_b69 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 40 m) (hn : pre.length = 76)
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 36)) (h26 : Run.RegIs m .X26 (BitVec.ofNat 64 36))
    (h21 : Run.RegIs m .X21 (r.off 18656)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b65Offset ∧ HSt r c z pre 76 st.data ∧
        Run.RegIs st.data .X26 (BitVec.ofNat 64 36) ∧ Run.RegIs st.data .X21 (r.off 18656) ∧
        Run.RegIs st.data .X22 (BitVec.ofNat 64 36))
      ⟨m, r.pc b69Offset⟩ := by
  have hk : KnownOK r m [(.X22, .lit 36)] := knownOK_lit h22 (knownOK_nil m)
  have h40 : BytesAt m.dmem (r.off 10856) (wordBytes (40 : Nat).toUInt64) := h.len
  refine Run.frameBrG r hp hpre b69_in_code (by decide) (k := [(.X22, .lit 36)]) (bs := [])
    (ws := [litE 10856 40]) run_b69 (by decide) h.core.keep hk trivial
    (r.litOK_cons (o := 10856) (v := 40) h40 (r.litOK_nil m))
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b65_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, ⟨h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.x25),
    regIs_keep hm₁ rfl h.x20, ?_, ?_, regIs_lit hm₁ rfl⟩, regIs_keep hm₁ rfl h26,
    regIs_keep hm₁ rfl h21, regIs_lit hm₁ rfl⟩
  · exact hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact write_bytes hm₁ (o := 10856) (n := 8) (v := .lit 76) (by omega) (by decide)
      (bytes_word (BitVec.ofNat 64 76))

/-- **The second chunk done** (`b65`). -/
theorem hash_b65 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {pre : List UInt8}
    {m : MachineData} (h : HSt r c z pre 76 m) (hn : pre.length = 76)
    (h26 : Run.RegIs m .X26 (BitVec.ofNat 64 36)) (h21 : Run.RegIs m .X21 (r.off 18656))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 36)) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b72Offset ∧ HSt r c z pre 76 st.data) ⟨m, r.pc b65Offset⟩ := by
  have hk : KnownOK r m [(.X26, .lit 36), (.X22, .lit 36), (.X21, .ptr 0 18656)] :=
    knownOK_lit h26 (knownOK_lit h22 (knownOK_ptr h21 (knownOK_nil m)))
  refine Run.frameBrG r hp hpre b65_in_code (by decide)
    (k := [(.X26, .lit 36), (.X22, .lit 36), (.X21, .ptr 0 18656)]) (bs := []) (ws := [])
    run_b65 (by decide) h.core.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ pcOk_true (r.label_of_block hp b72_in_code rfl) hpc) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, h.core.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.core.x25),
    regIs_keep hm₁ rfl h.x20, ?_, ?_, regIs_keep hm₁ rfl h.x23⟩
  · exact hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 10856 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.len

/-- What the last blocks of the hash keep. -/
structure HE (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 28
  hz : z < 10
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 (r.leafOf c))
  x20 : Run.RegIs m .X20 (r.off 10720)
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 z)
  x25 : Run.RegIs m .X25 (BitVec.ofNat 64 136)
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 c)
  x28 : Run.RegIs m .X28 (r.leaf0 <<< 24).toBitVec
  w40 : r.WordAt m 40 (r.addr (92 + 198 * c))

def heOK (S : SState) : Bool :=
  winOK S && Run.noWriteIn S 40 8 && decide (S.reg .X19 = some (.reg .X19)) &&
    decide (S.reg .X24 = some (.reg .X24)) && decide (S.reg .X27 = some (.reg .X27)) &&
    decide (S.reg .X28 = some (.reg .X28))

omit [Host] in
theorem HC.toHE {c z : Nat} {m : MachineData} (h : HC r c z m) (x20 : Run.RegIs m .X20 (r.off 10720)) :
    HE r c z m :=
  ⟨h.keep, h.ex, h.hc, h.hz, h.x19, x20, h.x24, h.x25, h.x27, h.x28, h.w40⟩

theorem HE.of_frame {c z : Nat} {S : SState} {m m₁ : MachineData} (h : HE r c z m)
    (hm : Match (r.env m) S m₁) (hK₁ : Keep r m₁) (hkb : KB r S m m₁) (hS : heOK S = true)
    (r20 : Run.RegIs m₁ .X20 (r.off 10720)) (r25 : Run.RegIs m₁ .X25 (BitVec.ofNat 64 136)) :
    HE r c z m₁ := by
  simp only [heOK, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨hw, n40⟩, r19⟩, r24⟩, r27⟩, r28⟩ := hS
  exact ⟨hK₁, h.ex.of_out (Out.of_kb hkb hw), h.hc, h.hz, regIs_keep hm r19 h.x19, r20,
    regIs_keep hm r24 h.x24, r25, regIs_keep hm r27 h.x27, regIs_keep hm r28 h.x28,
    hkb 40 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; exact n40) h.w40⟩

theorem HE.of_call {c z a n : Nat} {S : SState} {m m₁ m₂ : MachineData} (h : HE r c z m)
    (hm : Match (r.env m) S m₁) (hK₁ : Keep r m₁) (hkb : KB r S m m₁) (hS : heOK S = true)
    (r20 : Run.RegIs m₁ .X20 (r.off 10720)) (r25 : Run.RegIs m₁ .X25 (BitVec.ofNat 64 136))
    (hK₂ : Keep r m₂) (hSv : Saved m₁ m₂) (hkc : KC r m₁ m₂ a n) (ha : 10520 ≤ a ∧ a + n ≤ 22744) :
    HE r c z m₂ := by
  have h₁ := h.of_frame hm hK₁ hkb hS r20 r25
  exact ⟨hK₂, h₁.ex.of_out (Out.of_kc hkc (Or.inr ha)), h.hc, h.hz,
    regIs_of_saved hSv (by decide) h₁.x19, regIs_of_saved hSv (by decide) r20,
    regIs_of_saved hSv (by decide) h₁.x24, regIs_of_saved hSv (by decide) r25,
    regIs_of_saved hSv (by decide) h₁.x27, regIs_of_saved hSv (by decide) h₁.x28,
    hkc 40 _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; omega)) h₁.w40⟩

/-- **After the state's copy** (`b72`): the input `T` in the buffer, hasher A's zero state copied
to `22544`. -/
structure HF (r : Run) (c z : Nat) (T : List UInt8) (m : MachineData) : Prop where
  e : HE r c z m
  x23 : Run.RegIs m .X23 (BitVec.ofNat 64 76)
  buf : BytesAt m.dmem (r.off 10720) T
  st : BytesAt m.dmem (r.off 22544) (List.replicate 200 0)

/-- **The hasher's state copied** (`b72`, `memcpy`). -/
theorem hash_b72 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {T : List UInt8} {m : MachineData} (h : HSt r c z T 76 m) (hT : T.length = 76) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b73Offset ∧ HF r c z T st.data) ⟨m, r.pc b72Offset⟩ := by
  refine Run.memcpyCallG r hp hpre hc b72_in_code rfl (k := []) (bs := []) (ws := []) run_b72
    (by decide) h.core.keep (knownOK_nil m) trivial (r.litOK_nil m) (a := 22544) (b := 10520)
    (n := 200) rfl rfl rfl (by unfold Scratch; decide) (by omega) (Or.inr (by omega))
    (bs' := List.replicate 200 0) (List.length_replicate ..) ?_
  intro m₁ hm₁ hK₁ hkb
  refine ⟨hkb 10520 _ (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; decide) h.core.zero, ?_⟩
  intro m₂ hK₂ hS hkc hB
  refine .done _ ⟨rfl, ⟨(h.core.toHE h.x20).of_call hm₁ hK₁ hkb (by decide)
      (regIs_keep hm₁ rfl h.x20) (regIs_keep hm₁ rfl h.core.x25) hK₂ hS hkc ⟨by omega, by omega⟩,
    regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h.x23), ?_, hB⟩⟩
  exact hkc 10720 _ (by omega) (Or.inl (by omega))
    (hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf)

/-- **The buffer's size checked** (`b73`). -/
theorem hash_b73 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {T : List UInt8}
    {m : MachineData} (h : HF r c z T m) (hT : T.length = 76) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b74Offset ∧ HF r c z T st.data) ⟨m, r.pc b73Offset⟩ := by
  have hk : KnownOK r m [(.X23, .lit 76)] := knownOK_lit h.x23 (knownOK_nil m)
  refine Run.frameBrG r hp hpre b73_in_code (j' := b74Offset) (by decide) (k := [(.X23, .lit 76)])
    (bs := []) (ws := []) run_b73 (by decide) h.e.keep hk trivial (r.litOK_nil m)
    (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
  intro m₁ hm₁ hK₁ hkb
  refine .done _ ⟨rfl, h.e.of_frame hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.e.x20)
    (regIs_keep hm₁ rfl h.e.x25), regIs_lit hm₁ rfl, ?_, ?_⟩
  · exact hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf
  · exact hkb 22544 _ (by rw [List.length_replicate]; omega)
      (by rw [List.length_replicate]; decide) h.st

/-- **The padded block's buffer** at `21248`. -/
structure HK (r : Run) (c z : Nat) (T : List UInt8) (m : MachineData) : Prop where
  e : HE r c z m
  x23 : Run.RegIs m .X23 (BitVec.ofNat 64 76)
  st : BytesAt m.dmem (r.off 22544) (List.replicate 200 0)
  k : BytesAt m.dmem (r.off 21248) (T ++ List.replicate 60 0)

/-- **The buffer copied to the padded block's buffer** (`b74`, `memcpy`). -/
theorem hash_b74 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {T : List UInt8} {m : MachineData} (h : HF r c z T m) (hT : T.length = 76) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b75Offset ∧ HK r c z T st.data) ⟨m, r.pc b74Offset⟩ := by
  have hk : KnownOK r m [(.X20, .ptr 0 10720), (.X23, .lit 76)] :=
    knownOK_ptr h.e.x20 (knownOK_lit h.x23 (knownOK_nil m))
  refine Run.memcpyCallG r hp hpre hc b74_in_code rfl (k := [(.X20, .ptr 0 10720), (.X23, .lit 76)])
    (bs := []) (ws := []) run_b74 (by decide) h.e.keep hk trivial (r.litOK_nil m) (a := 21248)
    (b := 10720) (n := 76) rfl rfl rfl (by unfold Scratch; decide) (by omega) (Or.inr (by omega))
    hT ?_
  intro m₁ hm₁ hK₁ hkb
  refine ⟨hkb 10720 _ (by omega) (noWriteIn_mono (n := 136) (by decide) le_rfl (by omega)) h.buf, ?_⟩
  intro m₂ hK₂ hS hkc hB
  refine .done _ ⟨rfl, h.e.of_call hm₁ hK₁ hkb (by decide) (regIs_ptr hm₁ rfl)
      (regIs_keep hm₁ rfl h.e.x25) hK₂ hS hkc ⟨by omega, by omega⟩,
    regIs_of_saved hS (by decide) (regIs_lit hm₁ rfl), ?_, ?_⟩
  · exact hkc 22544 _ (by rw [List.length_replicate]; omega) (Or.inr (by omega))
      (hkb 22544 _ (by rw [List.length_replicate]; omega)
        (by rw [List.length_replicate]; decide) h.st)
  · refine bytesAt_cat (n := 76) hT hB ?_
    exact hkc (21248 + 76) _ (by rw [List.length_replicate]; omega) (Or.inr (by omega))
      (write_zeros hm₁ (o := 21248 + 76) (n := 60) (by omega) (by decide))

/-- **After the hash** (`b75`): the state at `22544`. -/
structure HG (r : Run) (c z : Nat) (T : List UInt8) (m : MachineData) : Prop where
  e : HE r c z m
  x23 : Run.RegIs m .X23 (r.off 21248)
  out : BytesAt m.dmem (r.off 22544) (Keccak.keccakF (xorBlock (List.replicate 200 0) (finalBlock T)))

/-- **The padded block absorbed and permuted** (`b75`, `keccak_f`). -/
theorem hash_b75 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c z : Nat}
    {T : List UInt8} {m : MachineData} (h : HK r c z T m) (hT : T.length = 76) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b76Offset ∧ HG r c z T st.data) ⟨m, r.pc b75Offset⟩ := by
  have hk : KnownOK r m [(.X23, .lit 76)] := knownOK_lit h.x23 (knownOK_nil m)
  refine Run.keccakFCallG r hp hpre hc b75_in_code rfl (k := [(.X23, .lit 76)]) (bs := [])
    (ws := []) run_b75 (by decide) h.e.keep hk trivial (r.litOK_nil m) (a := 22544) rfl
    (by unfold Scratch; decide) ?_
  intro m₁ hm₁ hK₁ hkb
  have hwf := r.frame_wf hpre h.e.keep.1 (fun _ ↦ 0)
  have hblk : BytesAt (r.env m).mem0 (r.base + BitVec.ofNat 64 21248)
      (T ++ List.replicate (136 - 76) 0) := h.k
  have hxor := NativeRustcArm.InlineTh.xorFinal hm₁ hwf (r := 0) (b := r.base) (sz := 25776) rfl
    (oA := 22544) (oK := 21248) (L := 76) (by omega) (by decide +kernel) hT (by omega) hblk
  have hz : bytesOf (r.env m).mem0 (r.base + BitVec.ofNat 64 22544) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt h.st
    rwa [List.length_replicate] at this
  rw [hz] at hxor
  intro m₂ hK₂ hS hkc hB
  have hl : (xorBlock (List.replicate 200 0) (finalBlock T)).length = 200 := by
    rw [xorBlock, length_stateBytes]
  have hb' := bytesOf_of_bytesAt hxor
  rw [hl] at hb'
  refine .done _ ⟨rfl, h.e.of_call hm₁ hK₁ hkb (by decide) (regIs_keep hm₁ rfl h.e.x20)
      (regIs_keep hm₁ rfl h.e.x25) hK₂ hS hkc ⟨by omega, by omega⟩,
    regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl), ?_⟩
  have hb'' : bytesOf m₁.dmem (r.off 22544) 200 = xorBlock (List.replicate 200 0) (finalBlock T) := hb'
  rw [hb''] at hB
  exact hB

/-- **The node loop's end state**: after ten steps, the root at `17360`. -/
structure LvlEnd (r : Run) (c : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 28
  x13 : Run.RegIs m .X13 (r.off 16064)
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 10)
  x28 : Run.RegIs m .X28 (BitVec.ofNat 64 c)
  x26 : Run.RegIs m .X26 (r.leaf0 <<< 24).toBitVec
  x20 : Run.RegIs m .X20 (r.off 10720)
  x25 : Run.RegIs m .X25 (BitVec.ofNat 64 136)
  x23 : Run.RegIs m .X23 (r.off 21248)
  w40 : r.WordAt m 40 (r.addr (92 + 198 * c))
  cur : BytesAt m.dmem (r.off 17360) (r.forsUpTo c 10)

omit [Host] in
/-- **A node's hash is the first 18 bytes of the permuted state.** -/
theorem forsUpTo_state (r : Run) {c z : Nat} (hc : c < 28) (hz : z < 10) :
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

/-- **The node's value stored** (`b76`) and the loop's next turn. -/
theorem hash_b76 (hp : Placed code r.k) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : HG r c z (r.seed ++ r.nodeAdrsOf c z ++ r.childrenOf c z) m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (z + 1 < 10 ∧ st.pc = r.pc b52Offset ∧ LvlSt r c (z + 1) st.data) ∨
        (z + 1 = 10 ∧ st.pc = r.pc b77Offset ∧ LvlEnd r c st.data)) ⟨m, r.pc b76Offset⟩ := by
  have hc28 := h.e.hc
  have hz := h.e.hz
  generalize hT : r.seed ++ r.nodeAdrsOf c z ++ r.childrenOf c z = T at h
  have hS200 := length_keccakF' (xorBlock (List.replicate 200 0) (finalBlock T))
  generalize hS : Keccak.keccakF (xorBlock (List.replicate 200 0) (finalBlock T)) = S at h hS200
  have hfin : r.forsUpTo c (z + 1) = S.take 18 := by
    rw [← hS, ← hT]; exact forsUpTo_state r hc28 hz
  have hl14 : Labels.label ".LSphincsVerify_14" = r.pc b52Offset :=
    r.label_of_block hp b52_in_code (l := ".LSphincsVerify_14") rfl
  have hc10 : ∀ z : Nat, z < 10 → (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64
      (BitVec.ofNat 64 z) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 10))) = decide (z + 1 ≠ 10) := by
    decide +kernel
  have hcond : SBool.eval (r.env m) (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .X24) (.lit 1))
      (.lit 10)).not = decide (z + 1 ≠ 10) := by
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (m.regs.getXReg .X24).toBitVec
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 10))) = _
    rw [h.e.x24]
    exact hc10 z hz
  refine Run.condStep r hp hpre b76_in_code (j' := b77Offset) (by decide) (by decide) (k := [])
    run_b76 (by decide) h.e.keep (knownOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have h8 := bytesAt_slice' h.out 0 8
  have h16 := bytesAt_slice' h.out 8 8
  have h24 := bytesAt_slice' h.out 16 8
  rw [hS] at h8 h16 h24
  have hcur : BytesAt m₁.dmem (r.off 17360) (r.forsUpTo c (z + 1)) := by
    rw [hfin]
    refine bytesAt_18 (by simp [hS200]) ?_ ?_ ?_
    · rw [List.take_take]
      exact write_load hm₁ (o := 17360) (o' := 22544) (n := 8) (by omega) le_rfl (by decide)
        (by simp [hS200]) (by simpa using h8)
    · rw [show ((S.take 18).drop 8).take 8 = (S.drop 8).take 8 by
        simp [List.drop_take, List.take_take]]
      exact write_load hm₁ (o := 17360 + 8) (o' := 22544 + 8) (n := 8) (by omega) le_rfl
        (by decide) (by simp [hS200]) h16
    · rw [show ((S.take 18).drop 16).take 2 = ((S.drop 16).take 8).take 2 by
        simp [List.drop_take, List.take_take]]
      exact write_bytes hm₁ (o := 17360 + 16) (n := 2) (v := .load 0 22560 8) (by omega)
        (by decide) (bytes_load_take (vars := fun _ ↦ 0) h24 (by simp [hS200]) le_rfl (by omega))
  have hx24 : Run.RegIs m₁ .X24 (BitVec.ofNat 64 (z + 1)) := by
    unfold Run.RegIs
    rw [hm₁.regs .X24 _ rfl]
    show BinOp.apply .add .W64 (m.regs.getXReg .X24).toBitVec (BitVec.ofNat 64 1) = _
    rw [h.e.x24]
    simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]
    exact (BitVec.ofNat_add _ _).symm
  have hx26 : Run.RegIs m₁ .X26 (r.leaf0 <<< 24).toBitVec := by
    unfold Run.RegIs
    rw [hm₁.regs .X26 _ rfl]
    show UnOp.apply .trunc .W32 (m.regs.getXReg .X28).toBitVec = _
    rw [h.e.x28]
    exact trunc32_kp r
  have hx28 : Run.RegIs m₁ .X28 (BitVec.ofNat 64 c) := by
    unfold Run.RegIs
    rw [hm₁.regs .X28 _ rfl]
    exact h.e.x27
  have hw40 := hkb 40 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.e.w40
  have hex := h.e.ex.of_out hOut
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [hcond] at hc
    have hne : z + 1 ≠ 10 := by simpa using hc
    refine .done _ (Or.inl ⟨by omega, hl14, hK₁, hex, hc28, by omega, regIs_ptr hm₁ rfl, hx24,
      regIs_keep hm₁ rfl h.e.x19, hx28, hx26, regIs_keep hm₁ rfl h.e.x20,
      regIs_keep hm₁ rfl h.e.x25, hw40, hcur⟩)
  · rw [hcond] at hc
    have heq : z + 1 = 10 := by simpa using hc
    rw [heq] at hx24 hcur
    exact .done _ (Or.inr ⟨heq, rfl, hK₁, hex, hc28, regIs_ptr hm₁ rfl, hx24, hx28, hx26,
      regIs_keep hm₁ rfl h.e.x20, regIs_keep hm₁ rfl h.e.x25, regIs_keep hm₁ rfl h.x23, hw40, hcur⟩)

/-- **One node of a tree** (`b52` to `b76`): from the value after `z` steps to the value after
`z + 1`, at the next node's head or at the loop's end. -/
theorem lvl_step (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c z : Nat} {m : MachineData}
    (h : LvlSt r c z m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (z + 1 < 10 ∧ st.pc = r.pc b52Offset ∧ LvlSt r c (z + 1) st.data) ∨
        (z + 1 = 10 ∧ st.pc = r.pc b77Offset ∧ LvlEnd r c st.data)) ⟨m, r.pc b52Offset⟩ := by
  have hc28 := h.hc
  have hz := h.hz
  have l1 : (r.seed ++ r.nodeAdrsOf c z).length = 40 := by
    rw [List.length_append, r.length_seed, length_nodeAdrsOf]
  have l2 : (r.seed ++ r.nodeAdrsOf c z ++ r.childrenOf c z).length = 76 := by
    rw [List.length_append, l1, length_childrenOf r hc28 hz]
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
  refine r.stage (hash_b53 hp hpre h7) ?_
  intro m8 h8
  refine Eventually.bind (hash_b56 hp hpre h8 r.length_seed (by omega)) ?_
  rintro ⟨m9, pcm9⟩ ⟨hpc, h9, x26, x21⟩
  dsimp only at hpc h9  x26  x21
  subst hpc
  refine Eventually.bind (hash_b58 hp hpre h9 r.length_seed x26 x21) ?_
  rintro ⟨m10, pcm10⟩ ⟨hpc, h10, x26, x21, x22, x1⟩
  dsimp only at hpc h10  x26  x21  x22  x1
  subst hpc
  refine Eventually.bind (hash_b59 hp hpre h10 r.length_seed x26 x21 x22 x1) ?_
  rintro ⟨m11, pcm11⟩ ⟨hpc, h11, x26, x21, x22⟩
  dsimp only at hpc h11  x26  x21  x22
  subst hpc
  refine Eventually.bind (hash_b60 hp hpre hc h11 r.length_seed x26 x21 x22) ?_
  rintro ⟨m12, pcm12⟩ ⟨hpc, h12, x26, x21, x22⟩
  dsimp only at hpc h12  x26  x21  x22
  subst hpc
  refine Eventually.bind (hash_b61 hp hpre h12 l1 x26 x21 x22) ?_
  rintro ⟨m13, pcm13⟩ ⟨hpc, h13, x26, x21, x22⟩
  dsimp only at hpc h13  x26  x21  x22
  subst hpc
  refine r.stage (hash_b57 hp hpre h13 l1 x26 x21 x22) ?_
  intro m14 h14
  refine Eventually.bind (hash_b64 hp hpre h14 l1) ?_
  rintro ⟨m15, pcm15⟩ ⟨hpc, h15, x26, x21⟩
  dsimp only at hpc h15  x26  x21
  subst hpc
  refine Eventually.bind (hash_b66 hp hpre h15 l1 x26 x21) ?_
  rintro ⟨m16, pcm16⟩ ⟨hpc, h16, x26, x21, x22, x1⟩
  dsimp only at hpc h16  x26  x21  x22  x1
  subst hpc
  refine Eventually.bind (hash_b67 hp hpre h16 l1 x26 x21 x22 x1) ?_
  rintro ⟨m17, pcm17⟩ ⟨hpc, h17, x26, x21, x22⟩
  dsimp only at hpc h17  x26  x21  x22
  subst hpc
  refine Eventually.bind (hash_b68 hp hpre hc h17 l1 x26 x21 x22) ?_
  rintro ⟨m18, pcm18⟩ ⟨hpc, h18, x26, x21, x22⟩
  dsimp only at hpc h18  x26  x21  x22
  subst hpc
  refine Eventually.bind (hash_b69 hp hpre h18 l2 x22 x26 x21) ?_
  rintro ⟨m19, pcm19⟩ ⟨hpc, h19, x26, x21, x22⟩
  dsimp only at hpc h19  x26  x21  x22
  subst hpc
  refine r.stage (hash_b65 hp hpre h19 l2 x26 x21 x22) ?_
  intro m20 h20
  refine r.stage (hash_b72 hp hpre hc h20 l2) ?_
  intro m21 h21
  refine r.stage (hash_b73 hp hpre h21 l2) ?_
  intro m22 h22
  refine r.stage (hash_b74 hp hpre hc h22 l2) ?_
  intro m23 h23
  refine r.stage (hash_b75 hp hpre hc h23 l2) ?_
  intro m24 h24
  exact hash_b76 hp hpre h24

/-- **A tree's nodes** (`b52` to `b77`): from the leaf at height `z` to the root. -/
theorem lvl_loop (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} :
    ∀ (n z : Nat) (m : MachineData), z + n = 10 → LvlSt r c z m →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = r.pc b77Offset ∧ LvlEnd r c st.data) ⟨m, r.pc b52Offset⟩ := by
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

/-! ## The root's store (`b77`) -/

/-- The state the root's store starts from, tree `c`. -/
def t77 (c : Nat) : SState := fS [(.X13, .ptr 0 16064), (.X28, .lit c)]

/-- Region 0's bytes `o .. o + n` are each the newest write of `v`. -/
def chkW (S : SState) (o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun i ↦ decide (findWrite 0 (o + i) S.mem = some (v, i))

/-- **The checks of the root's store** at tree `c`, run on the literal state. -/
def chk77 (c : Nat) : Bool :=
  match exec b77 (t77 c) with
  | some (S, .cond (.lit b) l) =>
    keepOK S && (b == decide (c + 1 ≠ 28)) && decide (l = ".LSphincsVerify_13") &&
      chkW S (25136 + 18 * c) 8 (.load 0 17360 8) &&
      chkW S (25136 + 18 * c + 8) 8 (.load 0 17368 8) &&
      chkW S (25136 + 18 * c + 16) 2 (.load 0 17376 2) &&
      Run.noWriteIn S 32 8 && Run.noWriteIn S 48 8 && Run.noWriteIn S 23848 224 &&
      Run.noWriteIn S 25136 (18 * c) &&
      decide (S.reg .X8 = some (.load 0 48 8)) && decide (S.reg .X9 = some (.lit 198)) &&
      decide (S.reg .X10 = some (.ptr 0 92)) && decide (S.reg .X11 = some (.lit 3)) &&
      decide (S.reg .X21 = some (.ptr 0 22544)) && decide (S.reg .X22 = some (.ptr 0 10520)) &&
      decide (S.reg .X24 = some (.load 0 32 8)) && decide (S.reg .X28 = some (.lit (c + 1))) &&
      decide (S.reg .X19 = some (.reg .X19)) && decide (S.reg .X20 = some (.reg .X20)) &&
      decide (S.reg .X23 = some (.reg .X23)) && decide (S.reg .X25 = some (.reg .X25)) &&
      decide (S.reg .X26 = some (.reg .X26)) && decide (S.reg .X27 = some (.reg .X27))
  | _ => false

omit [Host] in
theorem chk77_all : ∀ c, c < 28 → chk77 c = true := by decide +kernel

/-- **The root stored and the next tree's head** (`b77`). -/
theorem root_store (hp : Placed code r.k) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LvlEnd r c m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (c + 1 < 28 ∧ st.pc = r.pc b46Offset ∧ Head r (c + 1) st.data) ∨
        (c + 1 = 28 ∧ st.pc = r.pc b78Offset ∧ r.AtForsEnd st.data)) ⟨m, r.pc b77Offset⟩ := by
  have hc28 := h.hc
  have hchk := chk77_all c hc28
  unfold chk77 at hchk
  split at hchk
  swap
  · simp at hchk
  rename_i S b l hx
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hb⟩, hl⟩, w1⟩, w2⟩, w3⟩, n32⟩, n48⟩, nL⟩, nR⟩, r8⟩, r9⟩, r10⟩, r11⟩, r21⟩, r22⟩, r24⟩, r28⟩, r19⟩, r20⟩, r23⟩, r25⟩, r26⟩, r27⟩ := hchk
  have hk0 : KnownOK r m [(.X13, .ptr 0 16064), (.X28, .lit c)] :=
    knownOK_ptr h.x13 (knownOK_lit h.x28 (knownOK_nil m))
  have hw : ∀ (o n : Nat) (v : Sym), chkW S o n v = true →
      ∀ i < n, findWrite 0 (o + i) S.mem = some (v, i) := by
    intro o n v hv i hi
    have := List.all_eq_true.mp hv i (List.mem_range.mpr hi)
    simpa using this
  have facts : ∀ m₁, Match (r.env m) S m₁ → Keep r m₁ → KB r S m m₁ →
      Ex r (c + 1) m₁ ∧ r.ForsRegs (c + 1) m₁ ∧ Run.RegIs m₁ .X22 (r.off 10520) ∧
        Run.RegIs m₁ .X23 (r.off 21248) := by
    intro m₁ hm₁ hK₁ hkb
    have hlr := r.length_roots (c := c) (by omega)
    have hroot : BytesAt m₁.dmem (r.off (25136 + 18 * c)) (r.forsRoot c) := by
      rw [r.forsRoot_eq hc28]
      obtain ⟨c1, c2, c3⟩ := bytesAt_18' h.cur
      refine bytesAt_18 (r.length_forsUpTo c 10) ?_ ?_ ?_
      · exact write_load hm₁ (o := 25136 + 18 * c) (o' := 17360) (n := 8) (by omega) le_rfl
          (hw _ _ _ w1) (by simp [r.length_forsUpTo]) c1
      · exact write_load hm₁ (o := 25136 + 18 * c + 8) (o' := 17360 + 8) (n := 8) (by omega) le_rfl
          (hw _ _ _ w2) (by simp [r.length_forsUpTo]) c2
      · exact write_load hm₁ (o := 25136 + 18 * c + 16) (o' := 17360 + 16) (n := 2) (by omega)
          (by omega) (hw _ _ _ w3) (by simp [r.length_forsUpTo]) c3
    have hl := r.leaves_length
    have hleaves : (wordsBytes (r.leaves.map Nat.toUInt64)).length = 224 := by
      rw [Proof.length_wordsBytes, List.length_map, hl]
    have hx8 : m₁.regs.getXReg .X8 = UInt64.ofBitVec ((r.env m).load 0 48 8) := by
      have := hm₁.regs .X8 _ r8
      rw [← UInt64.toBitVec_inj, UInt64.toBitVec_ofBitVec]
      exact this
    refine ⟨⟨by omega, hkb 32 _ (by rw [length_wordBytes]; omega)
      (by rw [length_wordBytes]; exact n32) h.ex.w32,
      hkb 48 _ (by rw [length_be64']; omega) (by rw [length_be64']; exact n48) h.ex.t48,
      hkb 23848 _ (by rw [hleaves]; omega) (by rw [hleaves]; exact nL) h.ex.leaves, ?_⟩,
      ⟨?_, regIs_lit hm₁ r9, regIs_ptr hm₁ r10, regIs_lit hm₁ r11, regIs_keep hm₁ r20 h.x20,
        regIs_ptr hm₁ r21, ?_, regIs_keep hm₁ r25 h.x25, regIs_keep hm₁ r26 h.x26,
        regIs_lit hm₁ r28⟩, regIs_ptr hm₁ r22, regIs_keep hm₁ r23 h.x23⟩
    · rw [List.range_succ, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil]
      exact bytesAt_cat (n := 18 * c) hlr (hkb 25136 _ (by rw [hlr]; omega)
        (by rw [hlr]; exact nR) h.ex.roots) hroot
    · rw [hx8, ← bytes_word]
      exact bytes_load (vars := fun _ ↦ 0) h.ex.t48 (by simp [length_be64']) le_rfl
    · unfold Run.RegIs
      rw [hm₁.regs .X24 _ r24]
      exact load_word h.ex.w32
  by_cases hlast : c + 1 = 28
  · have hb' : b = false := by simp [hb, hlast]
    subst hb'
    refine Run.frameBrG r hp hpre b77_in_code (j' := b78Offset) (by decide)
      (k := [(.X13, .ptr 0 16064), (.X28, .lit c)]) (bs := []) (ws := []) hx hk h.keep hk0 trivial
      (r.litOK_nil m) (fun env st hpc ↦ (pcOk_false hpc).trans (pc_next r _ _ _ (by decide))) ?_
    intro m₁ hm₁ hK₁ hkb
    obtain ⟨hex, hfr, h22, h23⟩ := facts m₁ hm₁ hK₁ hkb
    refine .done _ (Or.inr ⟨hlast, rfl, hK₁.1, hK₁.2.1, hK₁.2.2, ?_, hfr.1, hfr.2.2.2.2.2.1,
      hfr.2.2.2.2.2.2.2.2.1, h22, h23⟩)
    have := hex.roots
    rwa [hlast] at this
  · have hb' : b = true := by simp [hb, hlast]
    subst hb'
    have hl13 : Labels.label l = r.pc b46Offset := by
      rw [hl]; exact r.label_of_block hp b46_in_code (l := ".LSphincsVerify_13") rfl
    refine Run.frameBrG r hp hpre b77_in_code (j' := b46Offset) (by decide)
      (k := [(.X13, .ptr 0 16064), (.X28, .lit c)]) (bs := []) (ws := []) hx hk h.keep hk0 trivial
      (r.litOK_nil m) (fun env st hpc ↦ pcOk_true hl13 hpc) ?_
    intro m₁ hm₁ hK₁ hkb
    obtain ⟨hex, hfr, h22, h23⟩ := facts m₁ hm₁ hK₁ hkb
    exact .done _ (Or.inl ⟨by omega, rfl, hK₁, hex, by omega, hfr⟩)

end

end NativeRustcArm.SphincsVerifyProof.Fors
