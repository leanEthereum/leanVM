module

public import X86.Pilot.LayoutBuildMidAlloc
public import X86.Pilot.LayoutBuildQAllocOk
public import X86.Pilot.LayoutBuildGenWalks
public import X86.Cfg.Tac2

/-!
# `cpu::layout::build`: the windows' vector, its allocation

`w77` from block 14 (the column count 158: the size checks pass, the count is nonzero) to `__rust_alloc(16 ncol, 8)`,
then `w93` to the fill loop's head (`At106` at entry 0).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildGenWalks
open X86.Cfg
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

section
variable [AllocModel]

theorem nc158 {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) : ncol m = 158 := h.ck.nc

theorem lw88 {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) :
    lw m 88 = BitVec.ofNat 64 158 := by
  apply BitVec.eq_of_toNat_eq
  rw [show (lw m 88).toNat = ncol m from rfl, nc158 h]
  rfl

/-- The stack and the layout's first `n` bytes. -/
def EL (m d : MachineData) (n : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(B0 m, 760), (layP m, n)] (fun _ => 0) ret

theorem eL_wf {D : Nat} {TP : MachineData → Prop} {m d : MachineData} (h : Pre D TP m) (hk : Kept m.dmem d.dmem)
    {n : Nat} (hn : n ≤ 208) (ret : BitVec 64) : (EL m d n ret).WF := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have lm : Mapped m.dmem (layP m) 208 := h.hMap (layP m, 208) (by simp [hdrs])
  have ln : NoWrap (layP m) 208 := h.hNw (layP m, 208) (by simp [hdrs])
  have lw : Apart (layP m) 208 (W D m) (wN D + 8) := h.hW (layP m, 208) (by simp [hdrs])
  have r0 := hN.r0
  have big := hN.big
  have hw := hN.w
  have hb := hN.b0
  unfold Apart at lw
  rw [hw] at lw
  have a0l : Apart (B0 m) 760 (layP m) n := by
    unfold Apart
    rw [hb]
    omega_only [lw, r0, big, hn]
  refine Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, ⟨(lm.mono hn).of_kept hk, ln.mono hn⟩, trivial⟩ ?_
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact a0l

/-- A word of the layout in `EL`. -/
theorem eL_load {D : Nat} {TP : MachineData → Prop} {m d : MachineData} (h : Pre D TP m) (hkp : Keep D m d.dmem)
    {n o : Nat} (ho : o + 8 ≤ n) (hn : n ≤ 208) (ret : BitVec 64) : (EL m d n ret).load 1 o 8 = lw m o := by
  have lm : Mapped m.dmem (layP m) 208 := h.hMap (layP m, 208) (by simp [hdrs])
  have lmd : Mapped d.dmem (layP m) n := fun i hi => by
    rw [layByte h hkp (by omega)]
    exact lm i (by omega)
  unfold EL
  rw [load_eq (r := 1) rfl lmd ho]
  unfold lw
  exact word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact layByte h hkp (by omega)

variable [XHostV]

/-- **The windows' fill loop** (directive 106) at entry `i`: RAX past entry `i`'s pointer, RCX the entries left. -/
structure At106 (D k : Nat) (m : MachineData) (G Q Wp : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 106)
  i_lt : i < ncol m
  rsp : rspOf st.data = F m
  rax : reg st.data .rax = Wp + BitVec.ofNat 64 (16 * i + 8)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (ncol m - i)
  rbx : reg st.data .rbx = plP m
  rbp : reg st.data .rbp = Q
  r10 : reg st.data .r10 = Wp
  r11 : reg st.data .r11 = BitVec.ofNat 64 (ncol m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (qn m)
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (ncol m)
  r15 : reg st.data .r15 = outOf m
  fw : WordsAt st.data.dmem (F m) (L14w m G)
  win : WinsW st.data.dmem Wp (fun _ => (8#64, 0#64)) i
  kk : MK D m G Q (bs3 m G Q Wp) st.data

omit [AllocModel] [XHostV] in
theorem l14w_off {m : MachineData} {G : BitVec 64} : ∀ p ∈ L14w m G, 16 ≤ p.1 ∧ p.1 ≤ 744 := by
  intro p hp
  simp only [L14w, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- `MK` at block 14. -/
theorem mk14 {D k : Nat} {m : MachineData} {G Q : BitVec 64} {st : MachineState} (h14 : At14 D k m G Q st) :
    MK D m G Q [(G, 8 * gpn m), (Q, 8 * qn m)] st.data := by
  refine ⟨h14.cf, fun b hb => ?_, h14.dj, h14.gV, h14.qZ, h14.kp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact h14.gB
  · exact h14.qB

end

end

end X86.Pilot.LayoutBuild
