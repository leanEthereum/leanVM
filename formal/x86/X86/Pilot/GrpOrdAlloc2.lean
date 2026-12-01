module

public import X86.Pilot.GrpOrdAlloc

/-!
# `child::group_order`: from 103 to the runs' loop

`noAlloc`: no group, `runs` dangling. `aCall2`: `__rust_alloc(16 groups, 8)` and its null test. `alloc`: the four
leaves of `w103` (the capacity check refuted).
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem test0 [Labels] (E : Env) {y : Sym} {v : Nat} (hy : y.eval E = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) {b : Bool}
    (hb : (SBool.cmp .eq .W64 (.bin .and .W64 y y) (.lit 0)).eval E = b) : b = true ↔ v = 0 := by
  change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (y.eval E) (y.eval E)) (BitVec.ofNat 64 0) = b at hb
  rw [hy] at hb
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at hb
  rw [← hb, beq_iff_eq]
  exact ⟨fun e => ofNat_inj64 hv (by decide) e, fun e => by rw [e]⟩

/-- What `w103`'s leaves without an allocation give. -/
theorem noAlloc {k : Nat} {m : MachineData} (h : Pre m) {ob : BitVec 64} {st : MachineState} (hA : At103 k m ob st)
    {ret : BitVec 64} {S : SState} (hS : w103N S = true) {st1 : MachineState}
    (hm : Match (EF m st.data ret) S st1.data) (hg : gN m = 0) :
    MemR m ob 8#64 st1.data ∧ OrdAt st1.data.dmem ob (ord m) (nOf m) ∧ rspOf st1.data = B m + BitVec.ofNat 64 16 ∧
      reg st1.data .rbx = ob ∧ reg st1.data .rsi = 8#64 ∧ reg st1.data .r12 = 0 ∧
      reg st1.data .r8 = BitVec.ofNat 64 (gN m) ∧
      word st1.data.dmem (B m + BitVec.ofNat 64 48) = 0 := by
  have hk := hA.mem.cf.kept
  have hwf := wf_F h hk ret
  unfold w103N at hS
  ok_split hS with hbx hsi h12 hsp hk8 s16 s24 s32 s40 s48 hww hr
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hk8
  obtain ⟨hf1r, -⟩ := fr_frame h hk hm hww (lo := 16) (hi := 56) (by decide) (by decide) (by decide)
  have hlv := live_W h hf1r fun q hq => inW h (by decide) (by decide) hq
  have hw : ∀ o, o + 8 ≤ 160 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (EF m st.data ret) := fun o ho =>
    hm.word hwf (r := 0) (sz := 160) (by rw [hr]; rfl) rfl ho
  have hwf0 : ∀ o, o + 8 ≤ 160 → (EF m st.data ret).load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) ho
  have hv : WordsAt st1.data.dmem (B m) [(16, BitVec.ofNat 64 (gN m)), (24, BitVec.ofNat 64 (nOf m)),
      (32, BitVec.ofNat 64 (gN m)), (40, 8#64)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (hw 16 (by decide)).trans (by rw [s16]; exact hA.r8)
    · exact (hw 24 (by decide)).trans (by rw [s24]; exact (hwf0 56 (by decide)).trans (hA.mem.vec (56, _) (by simp)))
    · exact (hw 32 (by decide)).trans (by rw [s32, hg]; rfl)
    · exact (hw 40 (by decide)).trans (by rw [s40]; rfl)
  obtain ⟨hR, hO⟩ := memR_of h hA.mem hf1r (fun q hq => .inl (by
      rw [inRange_iff ((h.frame.2.1.shift (o := 16) (n' := 40) (by decide) (by decide)))] at hq
      have fn := h.frame.2.1
      unfold NoWrap at fn
      rw [toNat_add_ofNat _ _ (by omega_only [fn])] at hq
      exact (inRange_iff ((h.frame.2.1.shift (o := 8) (n' := 48) (by decide) (by decide)))).mpr
        (by rw [toNat_add_ofNat _ _ (by omega_only [fn])]; omega_only [hq])))
    hm.df (hm.kept hwf) (fun _ => rfl) (fun e => absurd hg e) (fun q _ => hlv q) hv
  exact ⟨hR, hO _ _ (Nat.le_refl _) hA.srtd, (hm.regs _ _ hsp).trans (eval_ptr rfl 16),
    (hm.regs _ _ hbx).trans ((hwf0 64 (by decide)).trans (hA.mem.vec (64, ob) (by simp))), hm.regs _ _ hsi,
    hm.regs _ _ h12, (hm.regs _ _ hk8).trans hA.r8, (hw 48 (by decide)).trans (by rw [s48]; rfl)⟩

end

end

end X86.Pilot.GrpOrd
