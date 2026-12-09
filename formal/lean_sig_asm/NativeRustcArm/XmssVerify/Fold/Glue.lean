module

public import NativeRustcArm.XmssVerify.Fold.Exec

/-!
# The fold's model and glue

The fold as the code runs it: path node `z` (`sib`), the children of the node above level `z`
(`children`), that node (`foldStep`, `NativeRustc.Xmss.node`) and the value after `z` levels
(`foldUpTo`), whose 32 levels are the root `path_fold` reaches (`root_eq_foldUpTo`).

Bytes: path node `z` at `64 + 18 z` (`sib_bytes`), the key's root at `24` (`root_bytes`), the
node's bytes written from `nodeRegs` (`bytesAt_regs`) and loaded into them (`regs_load`), the bytes
of a symbolic load of a block's own writes (`bytes_loadSym`).

What every state of a level keeps (`Keep`: the frame, the inputs, the callee-saved registers the
loop reads) after a call (`Keep.of_call`) and after a block without writes (`Keep.of_same`).
-/

namespace NativeRustcArm.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

public section

/-! ## The model -/

section
variable (r : Run)

/-- Path node `z`. -/
@[expose] def sib (z : Nat) : List UInt8 := r.sig.path.getD z []

/-- The children of the node above level `z` from the value `cur`: bit `z` of `e` says which is
left. -/
@[expose] def children (cur : List UInt8) (z : Nat) : List UInt8 :=
  if r.e.toNat >>> z &&& 1 = 0 then cur ++ sib r z else sib r z ++ cur

/-- The node above level `z` from the value `cur`. -/
@[expose] def foldStep (cur : List UInt8) (z : Nat) : List UInt8 :=
  node r.pp (z + 1) (r.e.toNat >>> (z + 1)).toUInt32 (children r cur z)

/-- The value after `z` levels from the leaf. -/
@[expose] def foldUpTo (leaf : List UInt8) (z : Nat) : List UInt8 :=
  (List.range z).foldl (foldStep r) leaf

theorem foldUpTo_succ (leaf : List UInt8) (z : Nat) :
    foldUpTo r leaf (z + 1) = foldStep r (foldUpTo r leaf z) z := by
  rw [foldUpTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem length_path : r.sig.path.length = 32 := by
  simp [Run.sig, Signature.fromBytes]

/-- **The root is the value after 32 levels.** -/
theorem root_eq_foldUpTo (leaf : List UInt8) :
    root r.pp r.e r.sig.path leaf = foldUpTo r leaf 32 := by
  rw [root, pathFold, length_path]
  rfl

theorem length_foldStep (cur : List UInt8) (z : Nat) : (foldStep r cur z).length = 18 :=
  length_th _ _ _

end

/-! ## Bytes -/

section
variable {r : Run}

theorem length_sib {z : Nat} (hz : z < 32) : (sib r z).length = 18 := by
  have hl : z < r.sig.path.length := by rw [length_path]; exact hz
  rw [sib, getD_eq_getElem' _ _ hl]
  exact SigMemBytes.length_path_mem r.sigB r.hsig _ (List.getElem_mem hl)

/-- **Path node `z`** at `64 + 18 z`. -/
theorem sib_bytes {m : MachineData} (h : r.Inputs m) {z : Nat} (hz : z < 32) :
    BytesAt m.dmem (r.off (64 + 18 * z)) (sib r z) := by
  have hs := BytesAt.slice h.2 (18 * z) 18
  rw [r.off_add] at hs
  rw [sib, show r.sig = Signature.fromBytes r.sigB from rfl,
    ← SigMemBytes.sigMem_node r.sigB r.hsig hz]
  exact hs

/-- The key's root, its first 18 bytes, at `24`. -/
theorem root_bytes {m : MachineData} (h : r.Inputs m) :
    BytesAt m.dmem (r.off 24) r.pk.merkleRoot := by
  have := h.1
  rw [← List.take_append_drop 18 r.pkB] at this
  exact BytesAt.left this

theorem length_root : r.pk.merkleRoot.length = 18 := by
  simp [Run.pk, PublicKey.fromBytes, length_pkB]

/-- A register holding a byte: its byte `0`. -/
theorem byteOf_toUInt64 (b : UInt8) : byteOf b.toUInt64.toBitVec 0 = b := by
  apply UInt8.toNat_inj.mp
  simp [byteOf]

/-- A byte loaded: the byte as a word. -/
theorem ofInt_ofBytes_single (b : UInt8) :
    BitVec.ofInt 64 (Int.ofBytes [b]) = b.toUInt64.toBitVec := by
  rw [ofBytes_natCast, BitVec.ofInt_natCast, natOfBytes_eq_leNat]
  apply BitVec.eq_of_toNat_eq
  simp [leNat]

/-- The writes of the bytes of `nodeRegs` at `o`: byte `i` the low byte of register `i`. -/
@[expose] def regsAt (ws : List Write) (o : Nat) : Bool :=
  (List.range 18).all fun i ↦ findWrite 0 (o + i) ws == some (.reg (nodeRegs.getD i .X0), 0)

/-- **The node's bytes written from `nodeRegs`** at `o`. -/
theorem bytesAt_regs [Labels] {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') {o : Nat} (ho : o + 18 ≤ 5664) (hw : regsAt S.mem o = true)
    {v : List UInt8} (hv : v.length = 18) (hr : nodeRegs.map m.regs.getXReg = v.map UInt8.toUInt64) :
    BytesAt m'.dmem (r.off o) v := by
  intro i hi
  simp only [regsAt, List.all_eq_true, List.mem_range, beq_iff_eq] at hw
  have hi' : i < nodeRegs.length := by rw [show nodeRegs.length = 18 from rfl]; omega
  have hri : m.regs.getXReg (nodeRegs.getD i .X0) = v[i].toUInt64 := by
    have := congrArg (·[i]?) hr
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi,
      Option.map_some, Option.some.injEq] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact this
  show m'.dmem.get? (r.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = _
  rw [addr_add, hm.mem 0 r.base 5664 rfl (o + i) (by omega)]
  unfold memByte
  rw [hw i (by omega)]
  simp only [Sym.eval, Env.ofMachine_regs]
  rw [hri, byteOf_toUInt64]

/-- The registers `nodeRegs` set to the bytes at `o .. o + 18`. -/
@[expose] def loadsAt (S : SState) (o : Nat) : Bool :=
  (List.range 18).all fun i ↦ S.reg (nodeRegs.getD i .X0) == some (.load 0 (o + i) 1)

/-- **The node loaded into `nodeRegs`** from its bytes at `o`. -/
theorem regs_load [Labels] {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') {o : Nat} (hw : loadsAt S o = true) {v : List UInt8}
    (hv : v.length = 18) (h : BytesAt m.dmem (r.off o) v) :
    nodeRegs.map m'.regs.getXReg = v.map UInt8.toUInt64 := by
  apply List.ext_getElem (by simp [nodeRegs, hv])
  intro i h1 h2
  have hi' : i < nodeRegs.length := by simpa using h1
  have hi : i < 18 := hi'
  simp only [loadsAt, List.all_eq_true, List.mem_range, beq_iff_eq] at hw
  have hs := hw i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at hs
  rw [List.getElem_map, List.getElem_map]
  apply UInt64.toBitVec_inj.mp
  rw [hm.regs _ _ hs]
  have hb := BytesAt.slice h i 1
  rw [r.off_add, List.take_one, List.drop_eq_getElem_cons (by omega), List.head?_cons,
    Option.toList_some] at hb
  show (r.env m vars).load 0 (o + i) 1 = _
  rw [Env.load_of_bytesAt (env := r.env m vars) (r := 0) (off := o + i) (n := 1) (bs := [v[i]])
    rfl hb, ofInt_ofBytes_single]

/-- **A symbolic load of a block's own writes**: its bytes are those the block leaves. -/
theorem bytes_loadSym [Labels] (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m)
    {vars : Nat → BitVec 64} {S : SState} (hm : Match (r.env m vars) S m') {o n : Nat}
    (ho : o + n ≤ 5664) (hn : n ≤ 8) :
    (List.range n).map (byteOf ((Sym.loadSym S.mem 0 o n).eval (r.env m vars))) =
      bytesOf m'.dmem (r.off o) n := by
  have hwf := r.frame_wf hpre hF vars
  rw [Run.off, hm.bytesOf hwf (r := 0) (b := r.base) (sz := 5664) rfl ho]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  exact hm.byteOf_loadSym hwf (r := 0) (b := r.base) (sz := 5664) rfl ho hn ht

end

/-! ## What a level keeps -/

/-- **What every state of level `z` keeps** after the loop head: the frame, the inputs, X19 `1`,
X20 the next level, X21 the children `base + 5424`, X22 path node `z`, X23 `base + 5056`, X24 the
node `base + 5080`, X25 `2`, X26 the key, X27 the leaf index, X28 the address `base + 3256`. -/
structure Keep (r : Run) (z : Nat) (m : MachineData) : Prop where
  frame : r.Frame m
  inputs : r.Inputs m
  x19 : Run.RegIs m .X19 1
  x20 : Run.RegIs m .X20 (BitVec.ofNat 64 (z + 1))
  x21 : Run.RegIs m .X21 (r.off 5424)
  x22 : Run.RegIs m .X22 (r.off (64 + 18 * z))
  x23 : Run.RegIs m .X23 (r.off 5056)
  x24 : Run.RegIs m .X24 (r.off 5080)
  x25 : Run.RegIs m .X25 2
  x26 : Run.RegIs m .X26 (r.off 24)
  x27 : Run.RegIs m .X27 r.e.toUInt64.toBitVec
  x28 : Run.RegIs m .X28 (r.off 3256)

section
variable {r : Run}

/-- `Keep` in a state with the frame and the inputs, the callee-saved registers kept. -/
theorem Keep.of_saved {z : Nat} {m m' : MachineData} (h : Keep r z m) (hS : Saved m m')
    (hF : r.Frame m') (hI : r.Inputs m') : Keep r z m' :=
  ⟨hF, hI, RegIs.of_saved hS rfl h.x19, RegIs.of_saved hS rfl h.x20, RegIs.of_saved hS rfl h.x21,
    RegIs.of_saved hS rfl h.x22, RegIs.of_saved hS rfl h.x23, RegIs.of_saved hS rfl h.x24,
    RegIs.of_saved hS rfl h.x25, RegIs.of_saved hS rfl h.x26, RegIs.of_saved hS rfl h.x27,
    RegIs.of_saved hS rfl h.x28⟩

/-- **`Keep` after a block without writes**, keeping the callee-saved registers. -/
theorem Keep.of_same {z : Nat} {m m' : MachineData} (h : Keep r z m) (hS : Saved m m')
    (hd : m'.dmem = m.dmem) : Keep r z m' :=
  h.of_saved hS (h.frame.of_post hS (R := fun _ ↦ False) (fun p _ ↦ by rw [hd]) fun _ h ↦ h.elim)
    ⟨hd ▸ h.inputs.1, hd ▸ h.inputs.2⟩

variable [Labels]

/-- **`Keep` after a call** changing the frame's bytes `a .. a + n`, above the inputs. -/
theorem Keep.of_call (hpre : r.Pre) {z : Nat} {m m' : MachineData} (h : Keep r z m)
    (hS : Saved m m') {a n N : Nat} (ha : 1958 ≤ a) (han : a + n ≤ 5568) (hN : N ≤ hashStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : Keep r z m' :=
  h.of_saved hS (r.frame_of_call hpre h.frame hS han hN hout)
    ⟨r.bytesAt_of_call hpre h.frame (by omega) hN hout (by rw [length_pkB]; omega)
      (by rw [length_pkB]; omega) h.inputs.1,
     r.bytesAt_of_call hpre h.frame (by omega) hN hout (by rw [length_sigMem']; omega)
      (by rw [length_sigMem']; omega) h.inputs.2⟩

end


end

end NativeRustcArm.XmssVerifyProof.Fold
