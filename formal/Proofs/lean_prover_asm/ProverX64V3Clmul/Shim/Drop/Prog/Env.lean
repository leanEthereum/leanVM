module

public import ProverX64V3Clmul.Shim.Drop.Prog.Exec
public import ProverX64V3Clmul.Shim.Drop.VecLoop
public import ProverX64V3Clmul.Shim.Drop.Hints.Spec

/-!
# The `Program` drop: its blocks in the drop's order, its context, its environments

`programBlocks` (`ProverAsm/Model/End/Layout.lean`) in the stages of the drop (`all_eq`): `prog`'s
buffer (`b1s`), the hint map's blocks (`hb`), `fn_ranges`' names (`fnb`, a `Loop`'s) and buffer,
`src_lines`' and `stacked_bytecode`'s buffers, `bytecode.blocks`' inner `Vec`s (`ob`: each one's
elements' (`ib`, a `Loop`'s) then its buffer) and outer buffer.

`Cx`: what the run holds after the pushes; from it, the words the blocks read (the program's,
`Cx.pword`; an outer element's, `Cx.oword`), the environments' areas and the start states' matches.
-/

namespace ProverX64V3Clmul.Shim.Drop.Prog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.ProgramProgramProgram
open ProverX64V3Clmul.Shim.Drop.Hints (ups ups_succ ups_zero ups_prefix jtA arrayBlocks_eq)

@[expose] public section

/-- The drop's objects: the program's 216 bytes and the hint map's jump table. -/
abbrev objs [Kraken.Labels] (a : BitVec 64) : List Blk := [(a, 216), (jtA, 64)]

/-- A block's environment. -/
abbrev E (m0 m : MachineData) (rest : List Blk) (ret : BitVec 64 := 0) : Env :=
  Env.ofMachine m (frm pF m0 :: rest) (fun _ ↦ 0) ret

/-- The frame's word at `off` holds `v`. -/
abbrev LW [Kraken.Labels] (m0 : MachineData) (d : DataMem) (off v : Nat) : Prop :=
  wordOf d (stackBelow m0 (pF.P + 8) + BitVec.ofNat 64 off) 8 = v

/-- `free`'s GOT slot. -/
abbrev got [Kraken.Labels] : Blk := (gotAddr "free", 8)

/-- The program's word `j`. -/
abbrev pf (m0 : MachineData) (a : BitVec 64) (j : Nat) : Nat := fieldOf m0.dmem a j

/-- `bytecode.blocks`, the outer `Vec`, at byte `152`, its word `j`. -/
abbrev bf (m0 : MachineData) (a : BitVec 64) (j : Nat) : Nat := fieldOf m0.dmem (a + BitVec.ofNat 64 152) j

/-- The outer `Vec`'s `j`th element, an inner `Vec`. -/
abbrev oe (m0 : MachineData) (a : BitVec 64) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (bf m0 a 1) + BitVec.ofNat 64 (24 * j)

/-- The `j`th inner `Vec`'s word `f`: capacity, buffer, length. -/
abbrev of (m0 : MachineData) (a : BitVec 64) (j f : Nat) : Nat := fieldOf m0.dmem (oe m0 a j) f

/-- `prog`'s buffer. -/
abbrev b1s (m0 : MachineData) (a : BitVec 64) : List Blk := vecBlock 48 (pf m0 a 0) (pf m0 a 1)

/-- The hint map's blocks. -/
abbrev hb (m0 : MachineData) (a : BitVec 64) : List Blk := hintsBlocks m0.dmem (a + BitVec.ofNat 64 72)

/-- `fn_ranges`' `i`th name's buffer. -/
abbrev fnb (m0 : MachineData) (a : BitVec 64) : Nat → List Blk := Loop.bl m0.dmem 1 (BitVec.ofNat 64 (pf m0 a 4))

/-- The `j`th inner `Vec`'s `i`th element's `Vec<u16>`'s buffer. -/
abbrev ib (m0 : MachineData) (a : BitVec 64) (j : Nat) (i : Nat) : List Blk :=
  vecBlock 2 (fieldOf m0.dmem (BitVec.ofNat 64 (of m0 a j 1) + BitVec.ofNat 64 (32 * i)) 1)
    (fieldOf m0.dmem (BitVec.ofNat 64 (of m0 a j 1) + BitVec.ofNat 64 (32 * i)) 2)

/-- The `j`th inner `Vec`'s blocks: its elements', then its buffer. -/
abbrev ob (m0 : MachineData) (a : BitVec 64) (j : Nat) : List Blk :=
  ups (ib m0 a j) (of m0 a j 2) ++ vecBlock 32 (of m0 a j 0) (of m0 a j 1)

/-- The blocks given back before `fn_ranges`' loop. -/
abbrev D2 (m0 : MachineData) (a : BitVec 64) : List Blk := b1s m0 a ++ hb m0 a

/-- The blocks given back before `bytecode.blocks`. -/
abbrev D5 (m0 : MachineData) (a : BitVec 64) : List Blk :=
  D2 m0 a ++ ups (fnb m0 a) (pf m0 a 5) ++ vecBlock 32 (pf m0 a 3) (pf m0 a 4) ++
    vecBlock 4 (pf m0 a 6) (pf m0 a 7) ++ vecBlock 8 (pf m0 a 16) (pf m0 a 17)

/-- The blocks given back before the `j`th inner `Vec`. -/
abbrev D6 (m0 : MachineData) (a : BitVec 64) (j : Nat) : List Blk := D5 m0 a ++ ups (ob m0 a) j

/-- The outer buffer. -/
abbrev obuf (m0 : MachineData) (a : BitVec 64) : List Blk := vecBlock 24 (bf m0 a 0) (bf m0 a 1)

/-- **The run's context after the pushes.** -/
structure Cx [Host] (k kh : Nat) (rt : Runtime) (S Sf : Nat) (σ : RtState) (a : BitVec 64)
    (m0 mp : MachineData) : Prop where
  V : Pre pF rt S σ (objs a) (programBlocks m0.dmem a) m0
  P : Pushed pF rt S σ m0 mp
  hp : Placed ProverX64V3Clmul.Isa.ProgramProgramProgram.code k
  hph : Placed Isa.IsaRHintHashMap.code kh
  hdk : DfKept
  hfree : FreeSpec rt Sf
  hS : Sf + 96 ≤ S
  rdi : reg m0 .rdi = a
  ok : ProgramOk m0.dmem a
  jt : HintsJtAt m0.dmem

end

/-! ## The blocks in the drop's order -/

public section

theorem fieldOf_shift (d : DataMem) (x : BitVec 64) (i k : Nat) :
    fieldOf d (x + BitVec.ofNat 64 8 + BitVec.ofNat 64 (32 * i)) k =
      fieldOf d (x + BitVec.ofNat 64 (32 * i)) (k + 1) := by
  unfold fieldOf
  congr 1
  rw [show 8 * (k + 1) = 8 * k + 8 by omega, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (32 * i) = y
  generalize BitVec.ofNat 64 (8 * k) = z
  generalize BitVec.ofNat 64 8 = e
  rw [BitVec.add_assoc x e y, BitVec.add_comm e y, ← BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_assoc, BitVec.add_comm e z]

/-- **The program's blocks in the drop's stages.** -/
theorem all_eq (m0 : MachineData) (a : BitVec 64) :
    programBlocks m0.dmem a = D6 m0 a (bf m0 a 2) ++ obuf m0 a := by
  simp only [programBlocks, bytecodeBlocks, arrayBlocks_eq, D6, D5, D2, obuf, fnb, b1s, hb,
    List.append_assoc]

/-- An inner `Vec`'s elements' buffers, as a `Loop`'s: the cursor's `Vec` eight bytes into each. -/
theorem ib_eq (m0 : MachineData) (a : BitVec 64) (j : Nat) :
    ib m0 a j = Loop.bl m0.dmem 2 (BitVec.ofNat 64 (of m0 a j 1) + BitVec.ofNat 64 8) := by
  funext i
  simp only [ib, Loop.bl, Loop.w, fieldOf_shift]

variable [Host] {k kh : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState}

omit [Host] in
theorem Cx.obj_a [Kraken.Labels] : (a, 216) ∈ objs a := List.mem_cons_self
omit [Host] in
theorem Cx.obj_jt [Kraken.Labels] : (jtA, 64) ∈ objs a := .tail _ List.mem_cons_self

section
variable (C : Cx k kh rt S Sf σ a m0 mp)
include C

theorem Cx.lbl {l : Label} {j : Nat} (hl : ProverX64V3Clmul.Isa.ProgramProgramProgram.code[j]? = some (.label l)) :
    Kraken.label! l = Host.addrOf (k + j) :=
  C.hp.label hl

/-- The program's word `j`, `j` below `27`, at any state of the run. -/
theorem Cx.pword (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp d st) {o j : Nat} (ho : o = 8 * j)
    (hj : j < 27) : wordOf st.data.dmem (a + BitVec.ofNat 64 o) 8 = pf m0 a j := by
  subst ho
  exact T.wordOf_obj C.V C.P Cx.obj_a (within_add (C.V.obj _ Cx.obj_a).2.1 (by omega) (by decide))

/-- A byte of an object, at any state of the run. -/
theorem Cx.obj_get (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp d st) {o : Blk} (ho : o ∈ objs a)
    {x : BitVec 64} (hx : InRange o.1 o.2 x) : st.data.dmem.get? x = m0.dmem.get? x :=
  T.get_obj C.V C.P ho hx

/-- The program's area, the frame apart. -/
theorem Cx.pArea (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp d st) :
    (Mapped st.data.dmem a 216 ∧ NoWrap a 216) ∧ Apart (frm pF m0).1 (frm pF m0).2 a 216 :=
  C.V.area_obj (T.kept C.P) Cx.obj_a within_self (by decide)

theorem Cx.frmOk (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp d st) :
    Mapped st.data.dmem (frm pF m0).1 (frm pF m0).2 ∧ NoWrap (frm pF m0).1 (frm pF m0).2 :=
  ⟨C.V.frm_mapped (T.kept C.P), C.V.frm_noWrap⟩

theorem Cx.gotArea (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp d st) :
    (Mapped st.data.dmem got.1 got.2 ∧ NoWrap got.1 got.2) ∧ Apart (frm pF m0).1 (frm pF m0).2 got.1 got.2 :=
  C.V.area_got (T.kept C.P)

theorem Cx.p_got : Apart a 216 got.1 got.2 := C.V.apart_og Cx.obj_a within_self (by decide)

/-- `free`'s GOT slot holds `free`'s address, at any state of the run. -/
theorem Cx.got_byte (T : Tail pF rt S σ (programBlocks m0.dmem a) m0 mp d st) {j : Nat}
    (hj : j < 8) : st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j) := by
  rw [T.get_got C.V C.P hj]
  obtain ⟨hm, hw⟩ := (C.V.pre.2.2.2.2.1.1 "free" (by decide)).1
  rw [Hints.get?_of_wordOf hm hj, hw, LibcWitness.byteOf_eq]

end

/-! ## Areas -/

/-- The return address's slot of a call from the drop's frame is in the drop's stack. -/
theorem slot_scratch {F : Fr} {objs all : List Blk} (V : Pre F rt S σ objs all m0) {m : MachineData}
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 F.P) {x : BitVec 64} (h : InRange (rspOf m - 8#64) 8 x) :
    scratchRet m0 (S + F.P + 8) x := by
  have := V.T; have := V.top
  have hst : (rspOf m - 8#64).toNat = (rspOf m0).toNat - (F.P + 8) := by
    rw [hr, KeccakGkr.toNat_sub_of_le (S := 8) (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega),
      KeccakGkr.toNat_sub_of_le (by omega)]
    omega
  rw [inRange_num hst (by omega)] at h
  rw [scratchRet_iff V.T V.top]
  omega

omit [Host] in
/-- The hint map's jump table in memory that holds its 64 bytes. -/
theorem jtAt_congr [Kraken.Labels] {d d' : DataMem} (h : HintsJtAt d)
    (hs : ∀ i < 64, d'.get? (jtA + BitVec.ofNat 64 i) = d.get? (jtA + BitVec.ofNat 64 i)) : HintsJtAt d' := by
  obtain ⟨hm, hnw, hj⟩ := h
  refine ⟨fun i hi ↦ by rw [hs i hi]; exact hm i hi, hnw, fun j hj16 ↦ ?_⟩
  obtain ⟨v, hb, hv⟩ := hj j hj16
  refine ⟨v, fun i hi ↦ ?_, hv⟩
  simp only [List.length_map, List.length_range] at hi
  rw [add_add_ofNat, hs _ (by omega), ← add_add_ofNat]
  exact hb i (by simpa using hi)

omit [Host] in
/-- Two words compared. -/
theorem cmp_eq_nat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  rw [CmpOp.apply, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-! ## The start states' matches -/

section
variable [Kraken.Labels] {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 pF.P) (ret : BitVec 64)
include hr

omit [Host] in
theorem m_n : Match (E m0 m [] ret) nS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial trivial

omit [Host] in
theorem m_p (h13 : m.regs.get64 .r13 = a) : Match (E m0 m [(a, 216)] ret) pS m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, h13.trans (BitVec.add_zero _).symm, trivial⟩
    trivial trivial trivial

omit [Host] in
theorem m_pg (h13 : m.regs.get64 .r13 = a)
    (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) :
    Match (E m0 m [(a, 216), got] ret) pgS m :=
  m_got ret (r := 1) (match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hr.trans frm8.symm, h13.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩) rfl hg

omit [Host] in
theorem m_g (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) :
    Match (E m0 m [got] ret) gS m :=
  m_got ret (r := 0) (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial
    trivial ⟨(BitVec.add_zero _).symm, trivial⟩) rfl hg

omit [Host] in
theorem m_b (hbp : m.regs.get64 .rbp = (Kraken.label! "free").toBitVec) : Match (E m0 m [] ret) bS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans frm8.symm, hbp, trivial⟩ trivial trivial trivial

omit [Host] in
theorem m_t (h16 : LW m0 m.dmem 16 a.toNat)
    (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) :
    Match (E m0 m [(a, 216), got] ret) tS m :=
  m_got ret (r := 1) (match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial
    trivial ⟨(load_frame h16).trans (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, trivial⟩) rfl hg

omit [Host] in
theorem m_o {r : Reg64} {e : BitVec 64}
    (he : (oAddr r).eval (E m0 m [(e, 24)] ret) = e) :
    Match (E m0 m [(e, 24)] ret) (init [88, 24] [(.rsp, .ptr 0 8)] [] [] [(oAddr r, 1, 0)]) m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial
    ⟨he.trans (BitVec.add_zero _).symm, trivial⟩

end

/-- The outer element's address from the index and the buffer. -/
theorem oAddr_eval {env : Env} {r : Reg64} {p : BitVec 64} {j : Nat}
    (hr : env.regs r = p) (h13 : env.regs .r13 = BitVec.ofNat 64 j) :
    (oAddr r).eval env = p + BitVec.ofNat 64 (24 * j) := by
  show BinOp.apply .add .W64 (env.regs r) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.regs .r13)
    (BinOp.apply .mul .W64 (env.regs .r13) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  simp only [BinOp.apply, low_W64, ext_W64, hr, h13]
  rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_mul_ofNat, show (j + j * 2) * 8 = 24 * j by omega]

end

end ProverX64V3Clmul.Shim.Drop.Prog
