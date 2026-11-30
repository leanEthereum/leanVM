module

public import X86.Pilot.LayoutOfFinS407
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfFinWalks2

/-!
# `cpu::layout::layout_of`: into the placements' loop

Back from `__rust_alloc` (426): the block nonnull, the placements' `Vec` header at frame 504, the offsets' cursor
and end (`stepA426`, to the loop's head at column 0).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- `test x, x` of a nonzero word. -/
theorem andSelf_ne {x : BitVec 64} (hx : x ≠ 0) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = false := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne, ne_eq]
  exact hx

variable [XHost] [AllocModel]

/-- **Into the placements' loop.** -/
theorem stepA426 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q cb : BitVec 64}
    {cc : Nat} {ob : BitVec 64} (st : MachineState) (h : A426 k m d0 q cb cc ob st) :
    Eventually (stepX) (PLk k m d0 q cb cc ob (reg st.data .rax) 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h.ke.cf.kept
  have hk0 := h.ke.k0
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) 0
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have hne : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = false := andSelf_ne h.pbk.ne
  walk_open hp f426 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [hne] at hc; exact absurd hc (by decide)
  ok_split f426_ok with a1kp a1bx a1cx a1dx a1si a1sp a1r10 a1r15 a1w520 a1w528 a1w536 a1ww a1rg
  have hke1 : KE m d0 st1 := KE.walkR hpre h.ke (R := [(Fb m, 960)]) rfl hm1 hwf a1ww (by decide)
    (avoid_of (ws_off' m) (by omega) rfl) (avoidE m (by decide))
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hX1 : ∀ a, (∃ p ∈ [((0 : Nat), (520 : Nat), (544 : Nat))],
      (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2) →
      (d0.get? a).isSome ∨ st.data.dmem.get? a = none ∨ InRange base size a ∨ False :=
    fun a ha => .inl (lim_some hpre hk0 (by decide) ha)
  have hlv1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    obtain ⟨p, hp', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    have hwG := hpre.wG
    have hbw := AllocModel.base_nw
    unfold Apart at hwG
    unfold NoWrap at hbw
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    subst hp'; dsimp only at a b; omega
  have w1 : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 504 ∨ 528 ≤ o) →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho h1 => f1.word fun i hi hx => by
      obtain ⟨x, hx', a, b⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
      subst hx'; dsimp only at a b; omega
  have hw1 : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym f426.S1.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega)
  have hr15 : (Sym.bin .shr .W64 (.reg .r15) (.lit 4)).eval E = BitVec.ofNat 64 nCols := by
    show BinOp.apply .shr .W64 (reg st.data .r15) (BitVec.ofNat 64 4) = _
    rw [h.r15]; rfl
  have hrax : reg st1.data .rax = reg st.data .rax := reg_all hm1 a1kp (by simp)
  refine .done _ ⟨hpc1, by decide, ?_, hke1, h.q0, h.eb.keepG f1 hX1 (fun _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ h => h) fun x _ => hlv1 x, ?_, fun i _ hi => absurd hi (by omega), ?_, ?_, ?_, ?_, ?_, hrax, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((reg_of hm1 a1sp).trans (eval_ptr rfl 16)).trans (fb16 m)
  · exact h.pbk.keepG f1 hX1 (fun _ _ h => h) (hlv1 _)
  · rw [show F m + 16#64 = F m + BitVec.ofNat 64 16 from rfl, w1 16 (by omega) (.inl (by omega))]; exact h.w16
  · rw [show F m + 64#64 = F m + BitVec.ofNat 64 64 from rfl, w1 64 (by omega) (.inl (by omega))]; exact h.w64
  · rw [← h.w144]; unfold capAt
    rw [show F m + 144#64 = F m + BitVec.ofNat 64 144 from rfl, w1 144 (by omega) (.inl (by omega))]
  · rw [show F m + 504#64 = F m + BitVec.ofNat 64 504 from rfl, hw1 504 (by omega), a1w520]; exact hr15
  · rw [show F m + 512#64 = F m + BitVec.ofNat 64 512 from rfl, hw1 512 (by omega), a1w528]; rfl
  · exact (reg_of hm1 a1bx).trans ((ld0 hpre hk (o := 24) (by omega)).trans h.w24)
  · exact reg_of hm1 a1cx
  · refine (reg_of hm1 a1dx).trans ?_
    show BinOp.apply .add .W64 (reg st.data .r13) (BinOp.apply .mul .W64 (reg st.data .rbx) (BitVec.ofNat 64 8)) = _
    rw [h.r13, h.rbx]; rfl
  · refine (reg_of hm1 a1si).trans ?_
    show reg st.data .r13 = _
    rw [h.r13]; simp [cmt, committed]
  · exact (reg_all hm1 a1kp (by simp)).trans h.rbp
  · exact (reg_of hm1 a1r10).trans ((ld0 hpre hk (o := 72) (by omega)).trans h.w72)
  · exact (reg_all hm1 a1kp (by simp)).trans h.r12
  · exact (reg_all hm1 a1kp (by simp)).trans h.r13
  · exact (reg_all hm1 a1kp (by simp)).trans h.r14
  · exact (reg_of hm1 a1r15).trans hr15

end

end X86.Pilot.LayoutOf
