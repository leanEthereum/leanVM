module

public import X86.Pilot.NewCall0SSteps5
public import X86.Pilot.NewCall0SSteps4
import all X86.Pilot.NewCall0W3
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `Enc`'s clones and its counter

`s839`, `s847`: the hasher at 1216 cloned to 2240 and back (`memcpy`); `s851`: the counter stored big endian at 136
and 208 (`bswap`, `movbe`), its four bytes at 208 absorbed by the hasher at 1216.
-/

namespace X86.Pilot.NewCall0SSteps6

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit3 X86.Pilot.HasherModel
  X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0W3 X86.Pilot.NewCall0SSteps5 X86.Pilot.NewCall0SSteps4

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData}

omit [XHost] in
/-- A hasher in the frame through a change missing it. -/
theorem hv_off (hpre : Pre m) {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) {o : Nat}
    (ho : o + 344 ≤ 3376) (hY : ∀ q, Y q → q.toNat < (R m).toNat + 16 + o ∨ (R m).toNat + 16 + o + 344 ≤ q.toNat)
    {inp : List UInt8} (h : HVs d (SP m + BitVec.ofNat 64 o) inp) : HVs d' (SP m + BitVec.ofNat 64 o) inp :=
  HasherVal.congr h hf fun j hj hq => by
    have := hY _ hq
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at this
    omega

omit [XHost] in
/-- A hasher in the frame copied. -/
theorem hv_copy (hpre : Pre m) {d d' : DataMem} (hk : Kept m.dmem d) (hk' : Kept m.dmem d') {o o' : Nat}
    (ho : o + 344 ≤ 3376) (ho' : o' + 344 ≤ 3376)
    (hb : bytesOf d' (SP m + BitVec.ofNat 64 o') 344 = bytesOf d (SP m + BitVec.ofNat 64 o) 344)
    {inp : List UInt8} (h : HVs d (SP m + BitVec.ofNat 64 o) inp) : HVs d' (SP m + BitVec.ofNat 64 o') inp := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hM := mapR hpre hk
  have hM' := mapR hpre hk'
  exact HasherVal.ofBytes h hb
    (part_ok hM.1 hM.2 (Kept.refl _) (by rw [sp_r, r_off hpre (by omega)]; omega)
      (by rw [sp_r, r_off hpre (by omega)]; omega)).1
    (part_ok hM'.1 hM'.2 (Kept.refl _) (by rw [sp_r, r_off hpre (by omega)]; omega)
      (by rw [sp_r, r_off hpre (by omega)]; omega)).1

/-- **`Enc`'s hasher cloned** (839 to 843): 1216 copied to 2240. -/
theorem s839 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    S839 k := by
  intro m hpre _ i d0 l st hX
  obtain ⟨hwf, hm⟩ := ematch hpre hX.sh hX.ek (Host.addrOf (k + 843)).toBitVec
  ok_split w839_ok with kp bx dx si di sp r12 r14 ra ww rg
  walk_open hp w839 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hv1 := hv_walk hpre hf1 hX.h1 (by decide)
  refine cpy_call (od := 2240) (os := 1216) (n := 344) hpre hX.sh hf1 (fun q hq => stk_ret hpre hq) hk1 hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ((reg_of hm1 di).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
    ((reg_of hm1 si).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)) (by rw [reg_of hm1 dx]; rfl) hmc hpc1
    fun st2 hpc2 _ hsh hb hcs hfn hk2 => .done _
      (xe_next hpre hX hpc2 hsh (hf1.trans hfn) (fun q hq => lo_call (o := 2240) (by decide) hq)
        (by rw [hcs .r14 rfl, reg_of hm1 r14]
            exact (eval_ptr rfl 224).trans ((sp_r m 208).symm.trans hX.ek.r14.symm))
        (by rw [hcs .r15 rfl]; exact reg_all hm1 kp (q := .r15) (by simp))
        (by rw [hcs .rbp rfl]; exact reg_all hm1 kp (q := .rbp) (by simp))
        (by rw [hcs .r12 rfl, reg_of hm1 r12]
            exact (eval_ptr rfl 1232).trans ((sp_r m 1216).symm.trans hX.ek.r12.symm))
        (by rw [hcs .rbx rfl, reg_of hm1 bx]
            exact (eval_ptr rfl 2256).trans ((sp_r m 2240).symm.trans hX.ek.rbx.symm))
        (by rw [hcs .r13 rfl]; exact reg_all hm1 kp (q := .r13) (by simp)) (by decide) (by decide)
        (hv_off hpre hfn (by decide) (fun q hq => by omega) hv1)
        fun _ => hv_copy hpre (hX.sh.sb.cf.kept.trans hk1) ((hX.sh.sb.cf.kept.trans hk1).trans hk2) (by decide)
          (by decide) hb hv1)

/-- **`Enc`'s hasher restored** (847 to 851): the clone at 2240 copied back to 1216. -/
theorem s847 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    S847 k := by
  intro m hpre _ i d0 l st hX
  obtain ⟨hwf, hm⟩ := ematch hpre hX.sh hX.ek (Host.addrOf (k + 851)).toBitVec
  ok_split w847_ok with kp bx dx si di sp r12 r14 ra ww rg
  walk_open hp w847 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hv2 := hv_walk hpre hf1 (hX.h2 (by decide)) (by decide)
  refine cpy_call (od := 1216) (os := 2240) (n := 344) hpre hX.sh hf1 (fun q hq => stk_ret hpre hq) hk1 hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ((reg_of hm1 di).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
    ((reg_of hm1 si).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) (by rw [reg_of hm1 dx]; rfl) hmc hpc1
    fun st2 hpc2 _ hsh hb hcs hfn hk2 => .done _
      (xe_next hpre hX hpc2 hsh (hf1.trans hfn) (fun q hq => lo_call (o := 1216) (by decide) hq)
        (by rw [hcs .r14 rfl, reg_of hm1 r14]
            exact (eval_ptr rfl 224).trans ((sp_r m 208).symm.trans hX.ek.r14.symm))
        (by rw [hcs .r15 rfl]; exact reg_all hm1 kp (q := .r15) (by simp))
        (by rw [hcs .rbp rfl]; exact reg_all hm1 kp (q := .rbp) (by simp))
        (by rw [hcs .r12 rfl, reg_of hm1 r12]
            exact (eval_ptr rfl 1232).trans ((sp_r m 1216).symm.trans hX.ek.r12.symm))
        (by rw [hcs .rbx rfl, reg_of hm1 bx]
            exact (eval_ptr rfl 2256).trans ((sp_r m 2240).symm.trans hX.ek.rbx.symm))
        (by rw [hcs .r13 rfl]; exact reg_all hm1 kp (q := .r13) (by simp)) (by decide) (by decide)
        (hv_copy hpre (hX.sh.sb.cf.kept.trans hk1) ((hX.sh.sb.cf.kept.trans hk1).trans hk2) (by decide)
          (by decide) hb hv2)
        fun _ => hv_off hpre hfn (by decide) (fun q hq => by omega) hv2)

end

end X86.Pilot.NewCall0SSteps6
