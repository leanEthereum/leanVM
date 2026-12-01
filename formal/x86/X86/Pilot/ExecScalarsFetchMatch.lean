module

public import X86.Pilot.ExecScalarsFetchEnv

/-!
# `cpu::execute::execute_scalars`: the fetch's start state

`matchA`: the machine at 301 matches `SA t` in `envA`'s environment, `t` the instruction's tag: the regions' bases
the aliases' values, the record's tag byte `t`, the jump table's entry `t` arm `t`'s label.
-/

namespace X86.Pilot.ExecScalarsFetch

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsLiveKit

@[expose] public section

theorem wordN1_eq {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) :
    ∃ y : UInt8, d.get? (a + BitVec.ofNat 64 0) = some y ∧ wordN d a 1 = BitVec.ofNat 64 y.toNat := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
  have hl := loadInt_of_get? d a 1 (fun _ => y) (fun i hi => by (obtain rfl : i = 0 := by omega); exact hy)
  refine ⟨y, hy, ?_⟩
  unfold wordN
  rw [hl, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast]
  simp [Nat.ofBytes]

theorem byte_wordN1 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) :
    d.get? (a + BitVec.ofNat 64 0) = some (byteOf (wordN d a 1) 0) := by
  obtain ⟨y, hy, he⟩ := wordN1_eq hm
  rw [hy, he]
  simp [byteOf]

theorem zext_merge {x : BitVec 64} {t : Nat} (ht : t < 256) :
    UnOp.apply (.zext .W8) .W32 (x.replaceLow (low .W8 (BitVec.ofNat 64 t))) = BitVec.ofNat 64 t := by
  simp only [UnOp.apply]
  rw [X86.Sym.Gf2.low8_replaceLow]
  apply BitVec.eq_of_toNat_eq
  simp [ext, low]
  omega

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem armL_eq {t : Nat} (ht : t < 6) : armLab t = armL t := by
  match t, ht with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl

/-- The fetch's walks start matched. -/
theorem matchA {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {x : MemW × S.G × AdvW}
    {st : MachineState}
    (hF : F1At GR k m s x st) (hj : JtOk m) {t : Nat} (ht : t < 6) (hlt : s.pc < (ctx m).nops)
    (htag : (wordN m.dmem (opA m s.pc) 1).toNat = t) :
    Match (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0) (SA t) st.data := by
  have bd := hF.bd
  have hs := bd.stk
  have hP := bd.prog
  obtain ⟨rM, rN, rW, rG, rH⟩ := hP.recs s.pc hlt
  have aR := agree_m bd rM rN rW rG
  have aH := agree_m bd hP.hMap hP.hNw hP.hW hP.hG
  have aJ := agree_m bd hj.map hj.nw hj.w hj.g
  have hF8 := f8_map hs bd
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 s.pc := hF.rbx
  have h0 : Match (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0)
      (init [1752, 4, 24, 40, 8] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hrsp8.trans (eval_ptr rfl 8).symm, trivial⟩ trivial
      trivial trivial
  unfold SA
  refine (((((h0.withAlias ?_).withAlias ?_).withAlias ?_).withKnownBytes ?_).withAlias ?_).withKnownBytes ?_
  · rw [Env.base_eq (r := 1) rfl]
    simp only [bcS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [load_eq (r := 0) rfl hF8.1 (by decide)]
    simp only [ofInt_natLit, add_ofNat_zero]
    have hr : (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).regs .rbx = BitVec.ofNat 64 s.pc :=
      hrbx
    have hP880 : word st.data.dmem (F8 m + BitVec.ofNat 64 896) = ptrAt st.data.dmem (at' (Fr m) 880) :=
      (congrArg (word st.data.dmem) (f8_at hs 888)).trans (congrArg (word st.data.dmem) (at_add _ 880 8).symm)
    rw [hr, hP880]
    unfold bcA
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  · rw [Env.base_eq (r := 2) rfl]
    simp only [Sym.eval]
    rw [load_eq (r := 0) rfl hF8.1 (by decide)]
    simp only [ofInt_natLit, add_ofNat_zero]
    exact (congrArg (word st.data.dmem) (f8_at hs 24)).trans bd.w24
  · rw [Env.base_eq (r := 3) rfl]
    simp only [opS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [load_eq (r := 2) rfl (Agree.mapped aH hP.hMap) (by decide), aH.atR (o := 8) (by decide)]
    simp only [ofInt_natLit, add_ofNat_zero]
    have hr : (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).regs .rbx = BitVec.ofNat 64 s.pc :=
      hrbx
    rw [hr]
    unfold opA at'
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  · intro i hi
    rw [Env.base_eq (r := 3) rfl]
    simp only [Env.ofMachine_mem0, Sym.eval]
    obtain rfl : i = 0 := by omega
    have hw : wordN m.dmem (opA m s.pc) 1 = BitVec.ofNat 64 t := by
      rw [← htag]
      exact (BitVec.eq_of_toNat_eq (by simp) : BitVec.ofNat 64 (wordN m.dmem (opA m s.pc) 1).toNat = _).symm
    rw [Nat.add_zero, aR 0 (by decide), byte_wordN1 (fun i hi => rM i (by omega)), hw]
  · rw [Env.base_eq (r := 4) rfl]
    simp only [jS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [zext_merge (by omega)]
    simp only [ofInt_natLit, add_ofNat_zero]
    unfold jtT jtL
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  · intro i hi
    rw [Env.base_eq (r := 4) rfl]
    simp only [Env.ofMachine_mem0, Sym.eval]
    have jN := hj.nw
    unfold NoWrap at jN
    have eJ : (jtT + BitVec.ofNat 64 (8 * t)).toNat = jtT.toNat + 8 * t := X86.Sym.toNat_add_ofNat _ _ (by omega)
    have p4 : Mapped st.data.dmem (jtT + BitVec.ofNat 64 (8 * t)) 8 :=
      (part_ok (Agree.mapped aJ hj.map) hj.nw (Kept.refl _) (by omega) (by omega)).1
    rw [Nat.zero_add, get?_of_word p4 hi, aJ.atR (o := 8 * t) (by omega), hj.jt t ht, armL_eq ht]

end

end X86.Pilot.ExecScalarsFetch
