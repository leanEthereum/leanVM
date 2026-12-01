module

public import X86.Pilot.LayKit

/-!
# `AdditiveNttF64::layers`: a layer's head

From 55 to 72 at `j = 0`: layer `i`'s half, shift, twiddle layer and block high bits (`l55`). The small-number
evaluations are decided over `g, i < 32`.
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Layers_5895b2a7

@[expose] public section

theorem r8_fin : ∀ g i : Fin 32, i < g → BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32
    (BitVec.ofNat 64 g)) (BitVec.ofNat 64 i)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (g.val - i.val) := by
  decide +kernel

theorem r13_fin : ∀ g i : Fin 32, i < g → BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .add .W32
    (BitVec.ofNat 64 g) (UnOp.apply .not .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 i)))) =
    BitVec.ofNat 64 (2 ^ (g.val - 1 - i.val)) := by decide +kernel

theorem shl_i (x : BitVec 64) {i : Nat} (hi : i < 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 i) = x <<< i := by
  simp only [BinOp.apply, ext_W64, shiftCount, shiftMask, low, Width.bits]
  congr 1
  have : (BitVec.setWidth 8 (BitVec.ofNat 64 i)).toNat = i := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [this]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) hi

theorem maxS_eval [Labels] (E : Env) {x : BitVec 64} (hx : E.regs .rcx = x) (h0 : x ≠ 0) :
    (maxS (.reg .rcx) (.lit 0)).eval E = x := by
  simp only [maxS, Sym.eval, SBool.eval, CmpOp.apply, low_W64, hx]
  have h1 : x.ult (BitVec.ofNat 64 0) = false := by simp [BitVec.ult]
  have h2 : (x == BitVec.ofNat 64 0) = false := by simpa using h0
  simp [h1, h2]

section
variable [AllocModel] [XHostV]

omit [XHostV] in
theorem Mem.congr {m : MachineData} {pb : BitVec 64} {d d' : MachineData} (h : Mem m pb d)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) : Mem m pb d' := by
  obtain ⟨⟨z, nz⟩, f, ⟨cw, cd, ck⟩, v⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, hdf.trans cd, ?_⟩, ?_⟩ <;> rw [hd] <;> assumption

/-- **A layer's head**: 55 to 72 at `j = 0`. -/
theorem l55 {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {pb : BitVec 64} {i : Nat}
    {st : MachineState} (hA : At55 k m pb i st) : Eventually (stepX) (At72 k m pb i 0) st := by
  have hi := hA.lt
  have hg := h.g32
  have hk := hA.mem.cf.kept
  let E := EF m st.data 0
  have hwf : E.WF := wf_F h hk 0
  have hm : Match E S55 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w55_ok with hsp hks hax h8 h13 hsi hdi h15 hmem hr
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hks
  obtain ⟨kbx, kcx, kdx, kbp, k12, k14⟩ := hks
  have hl : ∀ o, o + 8 ≤ 168 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) ho
  have w16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = idxOf m := 
    hA.wds (16, _) (by simp only [pw, List.mem_cons]; exact .inr (.inl rfl))
  have w24 : word st.data.dmem (B m + BitVec.ofNat 64 24) = reg m .rcx := 
    hA.wds (24, _) (by simp only [pw, List.mem_cons]; exact .inr (.inr (.inl rfl)))
  refine walk_then hp w55 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_, trivial⟩
  have hd := Match.dmem_eq hm1 hwf hmem
  have hpij : pij m i 0 = preP (tw m) (gOf m) (layOf m) (idxOf m) i := List.append_nil _
  refine ⟨hpc1, hi, Nat.zero_le _, (hm1.regs _ _ hsp).trans (eval_ptr rfl 8), (hm1.regs _ _ hax).trans
    (maxS_eval E hA.rcx (by rw [Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      exact Nat.pow_lt_pow_right (by decide) (by omega))]; exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))),
    (hm1.regs _ _ kcx).trans hA.rcx, (hm1.regs _ _ kbp).trans hA.rbp, (hm1.regs _ _ h8).trans ?_,
    (hm1.regs _ _ h13).trans ?_, (hm1.regs _ _ hsi).trans ?_, (hm1.regs _ _ hdi).trans ?_,
    hm1.regs _ _ h15, (hm1.regs _ _ k12).trans hA.r12, (hm1.regs _ _ k14).trans hA.r14,
    (hm1.regs _ _ kdx).trans hA.rdx, by rw [hd, hpij]; exact hA.wds, by rw [hd]; exact hA.pf, hA.mem.congr hd hm1.df,
    by rw [hd, hpij]; exact hA.vs⟩
  · show BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (reg st.data .r13))
      (reg st.data .rbp)) (BitVec.ofNat 64 63) = _
    rw [hA.r13, hA.rbp]
    exact r8_fin ⟨gOf m, hg⟩ ⟨i, by omega⟩ hi
  · show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .add .W32 (reg st.data .r13)
      (UnOp.apply .not .W32 (UnOp.apply .trunc .W32 (reg st.data .rbp)))) = _
    rw [hA.r13, hA.rbp]
    exact r13_fin ⟨gOf m, hg⟩ ⟨i, by omega⟩ hi
  · show BinOp.apply .add .W64 (E.load 0 24 8) (reg st.data .rbp) = _
    rw [hl 24 (by decide), w24, hA.rbp]
    simp only [BinOp.apply, low_W64, ext_W64]
  · show BinOp.apply .shl .W64 (E.load 0 16 8) (reg st.data .rbp) = _
    rw [hl 16 (by decide), w16, hA.rbp]
    exact shl_i _ (by omega)

end

end

end X86.Pilot.Lay
