module

public import X86.Pilot.ProjJoin
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: the closure and `dispatch`

From the join (`A72`), `w72` writes the task's closure and calls `dispatch(tasks, New_call_35, &closure)` at a dispatch
entry `DAt`; `dispatch`'s contract over `fam X m p` leaves the parts (`A88`, `step72`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Code.F.Project X86.Pilot.ProjWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **After `dispatch`** (88): the parts at `p`, the counts in the callee-saved registers. -/
structure A88 (D k : Nat) (X : PIx) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 88)
  fx : Fx D X m (ws4 m) st.data
  parts : Parts X m st.data.dmem p
  rbx : st.data.regs.get64 .rbx = tmP m
  rbp : st.data.regs.get64 .rbp = rowW m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (nSeq m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (24 * tot m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (tot m)
  r15 : st.data.regs.get64 .r15 = p

/-- `New_call_35`'s label, zero-extended from 32 bits. -/
theorem callE {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) (E : Env) :
    Int64.ofBitVec ((Sym.un .trunc .W32 (.label taskL)).eval E) = Labels.label X86.Code.F.New_call_35.sym := by
  have hz : (Labels.label taskL).toBitVec.toNat < 2 ^ 32 := h.z32
  have e : (Sym.un .trunc .W32 (.label taskL)).eval E = (Labels.label taskL).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .trunc .W32 (Labels.label taskL).toBitVec).toNat = _
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  rw [e]
  rfl

/-- The frame's words miss `dispatch`'s writes. -/
theorem dX {D : Nat} {X : PIx} {m md : MachineData} {p : BitVec 64} (h : Pre D X m) (hD : DAt D X m p md) {o : Nat}
    (h1 : 8 ≤ o) (h2 : o + 8 ≤ 168) {j : Nat} (hj : j < 8) :
    ¬((fam X m p).out md 0 (nOf md) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      Win D (fam X m p) md (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
  obtain ⟨b0m, b0n, b0g, -, -⟩ := reg0 h
  have hN := nums h
  have zR := hN.zR
  have z456 := hN.z456
  have bN := hN.bN
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hb : (B m + BitVec.ofNat 64 (o + j)).toNat = (B m).toNat + (o + j) := frame_nat b0n (by omega)
  rintro (hx | hx | hx)
  · rw [hD.n] at hx
    change InRange (p + BitVec.ofNat 64 (24 * 0)) (24 * (tot m - 0)) _ at hx
    rcases Nat.eq_zero_or_pos (tot m) with h0 | h0
    · rw [h0] at hx
      unfold InRange at hx
      omega
    · have := b0m (o + j) (by omega)
      rw [part_none hD h0 (Nat.le_refl _) hx] at this
      exact absurd this (by decide)
  · obtain ⟨hrsp, hW⟩ := winN h hD
    change InRange (stackWin (D + X.S) md) (D + X.S) _ at hx
    have := inN (by unfold NoWrap at b0n; omega) hx
    rw [hW, hb] at this
    omega
  · exact nboth b0g b0n base_nw (show InRange (B m) 168 _ from (inRange_iff b0n).mpr (by omega)) hx

/-- **From the join to `dispatch`'s return.** -/
theorem step72 {D k : Nat} {X : PIx} (hp : Placed code k) (hd : ADispatchSpec D) (hT : TaskSpec D X)
    {m : MachineData} (h : Pre D X m) {st : MachineState} (hA : A72 D k X m st) :
    Eventually stepX (A88 D k X m (st.data.regs.get64 .r15)) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g, -, -⟩ := reg0 h
  have hk := hA.fx.cf.kept
  let E := Env.ofMachine st.data [(B m, 168)] (fun _ => 0) (Host.addrOf (k + 88)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hA.fx.rsp
  have hm : Match E S72 st.data := by match_with using [S72] [hrsp] []
  ok_split w72_ok with c_cs c_k c_ax c_dx c_si c_di c_sp c_ret c_104 c_96 c_88 c_80 c_72 c_64 c_56 c_ww c_rg
  refine walk_then hp w72 hwf (by walk_ret) hA.pc hm ⟨fun st4 ⟨hm4, _, hpc4⟩ => ?_, trivial⟩
  have hww : SameOutside st.data.dmem st4.data.dmem (InRange (B m + BitVec.ofNat 64 0) (112 - 0)) :=
    hm4.sameOutside_range hwf c_ww (r := 0) (sz := 168) (lo := 0) (hi := 112) rfl (b0n.mono (by decide))
      (by decide)
  obtain ⟨hf4, hl4⟩ := fx_walk h (by decide) hA.fx.f hA.fx.lv hww
  have hlv4 : ∀ a, live st4.data.dmem a = live st.data.dmem a := live_eq hww fun i hi hx =>
    notK h hi (inK0 h (by decide) hx)
  have hk4 : Kept st.data.dmem st4.data.dmem := hm4.kept hwf
  have cf4 : CallFrame m (B m) (ws4 m) st4.data :=
    X86.Cfg.CallFrame.walk1 hA.fx.cf hm4 hwf c_ww (r := 0) (sz := 168) rfl rfl rfl
  have hW := words_walk hm4 hwf (r := 0) (sz' := 168) (by rw [c_rg]; rfl) rfl s72_ok
  have tC := h.totC
  let p := st.data.regs.get64 .r15
  have hDA : DAt D X m p st4.data := by
    refine ⟨(reg_of hm4 c_sp).trans (ptr0 rfl), ?_, ?_, (reg_of hm4 c_dx).trans (eval_ptr rfl 56), fun w hw => ?_,
      fun ht => ?_, hl4, hf4, cf4.kept, cf4.df.trans h.df⟩
    · show (reg st4.data .rdi).toNat = tot m
      rw [show reg st4.data .rdi = _ from reg_of hm4 c_di]
      show (st.data.regs.get64 .r14).toNat = tot m
      rw [hA.r14, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by show tot m < 2 ^ 64; omega_only [tC])
    · unfold callOf
      rw [show reg st4.data .rsi = _ from reg_of hm4 c_si]
      exact callE h E
    · simp only [clW, List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cf4.words _ (by simp [ws4, ws3, ws2, ws1, ws0, wsS])
      · exact cf4.words _ (by simp [ws4, ws3, ws2, ws1, ws0, wsS])
      · exact cf4.words _ (by simp [ws4, ws3, ws2, ws1, ws0, wsS])
      · exact cf4.words _ (by simp [ws4, ws3, ws2, ws1, ws0, wsS])
      · exact (wAt (o := 56) (s := .ptr 0 24) hW (by simp [clS])).trans (eval_ptr rfl 24)
      · exact (wAt (o := 64) (s := .ptr 0 48) hW (by simp [clS])).trans (eval_ptr rfl 48)
      · exact (wAt (o := 72) (s := .ptr 0 40) hW (by simp [clS])).trans (eval_ptr rfl 40)
      · exact (wAt (o := 80) (s := .reg .rbx) hW (by simp [clS])).trans hA.rbx
      · exact (wAt (o := 88) (s := .reg .r8) hW (by simp [clS])).trans hA.r8
      · exact (wAt (o := 96) (s := .ptr 0 32) hW (by simp [clS])).trans (eval_ptr rfl 32)
      · exact wAt (o := 104) (s := .reg .r15) hW (by simp [clS])
    · obtain ⟨h0, hF, hl⟩ := hA.sl ht
      exact ⟨h0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk4, hF.2.2.2⟩, (hlv4 _).trans hl⟩
  refine adispatch_step hd (fam X m p) cf4 hpc4 (dapre hT h hDA)
    (fun w hw j hj => dX h hDA (ws4_le w hw).1 (ws4_le w hw).2 hj)
    (fun w hw j hj => by
      have := ws4_le w hw
      have e := b0m.of_kept cf4.kept (w.1 + j) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add])
    fun st5 hpc5 hsp5 hq5 hcf5 hcs5 => .done _ ?_
  have zR := hN.zR
  have z456 := hN.z456
  have kN := hN.kN
  obtain ⟨hrsp4, hW4⟩ := winN h hDA
  refine ⟨hpc5, ⟨by rw [hsp5, hDA.rsp], hcf5, (hf4.trans hq5.2.1).mono fun a ha => ?_, fun a ha => ?_⟩,
    parts_of hDA hq5, (hcs5 .rbx rfl).trans ((reg_cs hm4 c_cs rfl).trans hA.rbx),
    (hcs5 .rbp rfl).trans ((reg_cs hm4 c_cs rfl).trans hA.rbp),
    (hcs5 .r13 rfl).trans ((reg_cs hm4 c_cs rfl).trans hA.r13),
    (hcs5 .r12 rfl).trans ((reg_cs hm4 c_cs rfl).trans hA.r12),
    (hcs5 .r14 rfl).trans ((reg_cs hm4 c_cs rfl).trans hA.r14), (hcs5 .r15 rfl).trans (reg_cs hm4 c_cs rfl)⟩
  · rcases ha with ha | ha | ha | ha | ha
    · exact ha
    · rw [hDA.n] at ha
      change InRange (p + BitVec.ofNat 64 (24 * 0)) (24 * (tot m - 0)) a at ha
      rcases Nat.eq_zero_or_pos (tot m) with h0 | h0
      · rw [h0] at ha
        unfold InRange at ha
        omega
      · exact .inr (.inr (part_none hDA h0 (Nat.le_refl _) ha))
    · change InRange (stackWin (D + X.S) st4.data) (D + X.S) a at ha
      have hw := h.wNw
      unfold NoWrap at hw
      have := inN (by omega) ha
      rw [hW4] at this
      exact .inl ((inRange_iff (by omega)).mpr (by omega))
    · exact .inr (.inl ha)
    · exact .inr (.inr (none_of_md hDA ha))
  · rw [hq5.2.2.1 a (hDA.kept a ha)]
    exact hl4 a ha

end

end

end X86.Pilot.Proj
