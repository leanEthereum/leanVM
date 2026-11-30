module

public import X86.Pilot.TWPJoin
public import X86.Pilot.TWPDisp
public meta import X86.Code.F.Table_write_pairs
public meta import X86.Sym

/-!
# `write_pairs`: the closure and `dispatch`

From the join (`A45`), `w45` writes the task's closure and calls `dispatch(blocks, New_call_6, &closure)` at a dispatch
entry `DAt` (`atCall`); `dispatch`'s contract over `fam X m q` fills every slot and every chunk's rows (`A61`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks X86.Pilot.DispatchKit
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Code.F.Table_write_pairs
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **After `dispatch`** (61): every slot and every chunk's rows. -/
structure A61 (D k : Nat) (X : Ix) (m : MachineData) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 61)
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  sl : ∀ b < nT m, SlotOk X m q b st.data.dmem
  rows : ∀ i < nC m, X.rows m i st.data.dmem
  r12 : reg st.data .r12 = BitVec.ofNat 64 (64 * nT m)
  r13 : reg st.data .r13 = reg m .r8
  rbx : reg st.data .rbx = B0 m + BitVec.ofNat 64 168
  r15 : reg st.data .r15 = B0 m + BitVec.ofNat 64 136
  r14 : reg st.data .r14 = B0 m + BitVec.ofNat 64 216
  cf : CallFrame m (B0 m) (wsC m q) st.data
  own : 0 < nT m → q ≠ 0 ∧ Fresh m.dmem st.data.dmem q (64 * nT m) ∧ live st.data.dmem q = some (64 * nT m)
  lv : ∀ p, (m.dmem.get? p).isSome → live st.data.dmem p = live m.dmem p
  f : SameOutside m.dmem st.data.dmem (FrO D X m)

/-- `New_call_6`'s label, zero-extended from 32 bits. -/
theorem callE {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) (E : Env) :
    Int64.ofBitVec ((Sym.un .trunc .W32 (.label taskL)).eval E) = Labels.label X86.Code.F.New_call_6.sym := by
  have hz : (Labels.label taskL).toBitVec.toNat < 2 ^ 32 := h.z32
  have e : (Sym.un .trunc .W32 (.label taskL)).eval E = (Labels.label taskL).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .trunc .W32 (Labels.label taskL).toBitVec).toNat = _
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  rw [e]
  rfl

/-- The frame's words at offsets from 24 miss `dispatch`'s writes. -/
theorem dX {D : Nat} {X : Ix} {m md : MachineData} {q : BitVec 64} (h : Pre D X m) (hD : DAt D X m q md) {o : Nat}
    (h1 : 24 ≤ o) (h2 : o + 8 ≤ 352) {j : Nat} (hj : j < 8) :
    ¬((fam X m q).out md 0 (nOf md) (B0 m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      Win D (fam X m q) md (B0 m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
  obtain ⟨b0m, b0n, -, -, b0o⟩ := reg0 h
  have hN := nums h
  have zR := hN.zR
  have z336 := hN.z336
  have bN := hN.bN
  have r16 := hN.r16
  have ho := hN.oN
  unfold NoWrap at b0n
  unfold Apart at b0o
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hb : (B0 m + BitVec.ofNat 64 (o + j)).toNat = (B0 m).toNat + (o + j) := toNat_add_ofNat _ _ (by omega)
  rintro (hx | hx)
  · rcases out0 h hD hx with hx | hx
    · have := b0m (o + j) (by omega)
      rw [hx] at this
      exact absurd this (by decide)
    · have := (inRange_iff ho).mp hx
      rw [hb] at this
      omega
  · obtain ⟨hrsp, hW⟩ := winN h hD
    change InRange (stackWin (D + X.S) md) (D + X.S) _ at hx
    have := inN (by omega) hx
    rw [hW, hb] at this
    omega

/-- **From the join to `dispatch`'s return.** -/
theorem step45 {D k : Nat} {X : Ix} (hp : Placed code k) (hd : DispatchSpec D) (hT : TaskSpec D X)
    {m : MachineData} (h : Pre D X m) {st : MachineState} (hA : A45 D k X m st) :
    Eventually stepX (A61 D k X m (reg st.data .rax)) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g, -, -⟩ := reg0 h
  have hk := hA.cf.kept
  let E := Env.ofMachine st.data [(B0 m, 352)] (fun _ => 0) (Host.addrOf (k + 61)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E T8 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w45_ok with c_di c_si c_dx c_14 c_sp c_k c_sy c_ret c_ww c_rg
  refine walk_then hp w45 hwf (by walk_ret) hA.pc hm ⟨fun st4 ⟨hm4, _, hpc4⟩ => ?_, trivial⟩
  have hww : SameOutside st.data.dmem st4.data.dmem (InRange (B0 m + BitVec.ofNat 64 0) (256 - 0)) :=
    hm4.sameOutside_range hwf c_ww (r := 0) (sz := 352) (lo := 0) (hi := 256) rfl (b0n.mono (by decide))
      (by decide)
  rw [BitVec.add_zero, Nat.sub_zero] at hww
  have hlv4 : ∀ p, live st4.data.dmem p = live st.data.dmem p := live_eq hww fun i hi hx =>
    not_inRange_of_apart (b0g.mono (m := 256) (by decide) (Nat.le_refl _)).symm base_nw (b0n.mono (by decide)) hi hx
  have hk4 : Kept st.data.dmem st4.data.dmem := hm4.kept hwf
  have cf4 : CallFrame m (B0 m) (wsJ m) st4.data :=
    hA.cf.walk hm4 hwf c_ww (r := 0) (sz := 352) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact absurd rfl hne
  have hWt := words_walk hm4 hwf (r := 0) (sz := 352) (by rw [c_rg]; rfl) rfl c_sy
  have hfK : SameOutside m.dmem st4.data.dmem (Fr D X m) := (hA.f.trans hww).mono fun p hp => by
    rcases hp with hp | hp
    · exact hp
    · exact .inl (inK h ((inRange_iff (b0n.mono (by decide))).mpr (by
        have := inN (b0n.mono (by decide)) hp
        omega)))
  have t128 := hN.t128
  have hDA : DAt D X m (reg st.data .rax) st4.data := by
    refine ⟨(hm4.regs .rsp _ c_sp).trans (ptr0 rfl), ?_, ?_, (hm4.regs .rdx _ c_dx).trans (eval_ptr rfl 216),
      fun w hw => ?_, fun ht => ?_, hfK, cf4.kept, cf4.df.trans h.df⟩
    · show (reg st4.data .rdi).toNat = nT m
      rw [show reg st4.data .rdi = _ from hm4.regs .rdi _ c_di]
      show (reg st.data .rbp).toNat = nT m
      rw [hA.rbp, BitVec.toNat_ofNat]
      omega
    · unfold callOf
      rw [show reg st4.data .rsi = _ from hm4.regs .rsi _ c_si]
      exact callE h E
    · simp only [clW, List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl
      · exact cf4.words _ (by simp [wsJ, wsA, wsS])
      · exact cf4.words _ (by simp [wsJ, wsA, wsS])
      · exact cf4.words _ (by simp [wsJ, wsA, wsS])
      · exact cf4.words _ (by simp [wsJ, wsA, wsS])
      · exact cf4.words _ (by simp [wsJ, wsA, wsS])
      · exact cf4.words _ (by simp [wsJ, wsA, wsS])
      · exact cf4.words _ (by simp [wsJ, wsA, wsS])
      · exact cf4.words _ (by simp [wsJ, wsA, wsS])
      · exact cf4.words _ (by simp [wsJ, wsA, wsS])
      · exact cf4.words _ (by simp [wsJ, wsA, wsS])
      · exact cf4.words _ (by simp [wsJ, wsA, wsS])
      · exact cf4.words _ (by simp [wsJ, wsA, wsS])
      · exact (wAt (o := 216) (s := .ptr 0 23) hWt (by simp)).trans (eval_ptr rfl 23)
      · exact (wAt (o := 224) (s := .ptr 0 120) hWt (by simp)).trans (eval_ptr rfl 120)
      · exact (wAt (o := 232) (s := .ptr 0 128) hWt (by simp)).trans (eval_ptr rfl 128)
      · exact (wAt (o := 240) (s := .ptr 0 200) hWt (by simp)).trans (eval_ptr rfl 200)
      · exact wAt (o := 248) (s := .reg .rax) hWt (by simp)
    · obtain ⟨h0, hF, hl⟩ := hA.sl ht
      exact ⟨h0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk4, hF.2.2.2⟩, (hlv4 _).trans hl⟩
  have cfC : CallFrame m (B0 m) (wsC m (reg st.data .rax)) st4.data := by
    refine ⟨fun w hw => ?_, cf4.df, cf4.kept⟩
    simp only [wsC, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with hw | rfl | rfl
    · exact cf4.words w (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
    · exact cf4.words _ List.mem_cons_self
    · exact wAt (o := 32) (s := .reg .rax) hWt (by simp)
  refine dispatch_step hd (fam X m (reg st.data .rax)) cfC hpc4 (dpre hT h hDA)
    (fun w hw j hj => dX h hDA (wsC_le w hw).1 (wsC_le w hw).2 hj) fun st5 hpc5 hsp5 hq5 hcf5 hcs5 => .done _ ?_
  have zR := hN.zR
  have z336 := hN.z336
  have ho := hN.oN
  have kN := hN.kN
  obtain ⟨hrsp, hW⟩ := winN h hDA
  have winK : ∀ p, Win D (fam X m (reg st.data .rax)) st4.data p → InRange (K D X m) (Z D X) p := fun p hx => by
    change InRange (stackWin (D + X.S) st4.data) (D + X.S) _ at hx
    have := inN (by omega) hx
    rw [hW] at this
    exact (inRange_iff (by omega)).mpr (by omega)
  have hlv5 : ∀ p, live st5.data.dmem p = live st4.data.dmem p := live_eq hq5.2.1 fun i hi hx => by
    have hg := h.wG
    have bg := base_nw (self := ‹AllocModel›)
    have oG := h.oG
    have hw := h.wNw
    unfold NoWrap at hw bg
    unfold Apart at hg oG
    have hb : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hx with (hx | hx) | hx
    · rw [hDA.n] at hx
      have ht : 0 < nT m := by
        rcases Nat.eq_zero_or_pos (nT m) with h0 | h0
        · rw [h0] at hx
          unfold InRange at hx
          omega
        · exact h0
      obtain ⟨-, hF, -⟩ := hDA.slots ht
      rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at hx
      exact not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hi hx
    · have := (inRange_iff ho).mp (rows_out ho hx)
      omega
    · have := (inRange_iff (by omega)).mp (winK _ hx)
      omega
  refine ⟨hpc5, by rw [hsp5, hDA.rsp], slots_of hDA hq5.1, rows_of h hDA hq5.1,
    (hcs5 .r12 rfl).trans ((keepR hm4 c_k (by simp)).trans hA.r12),
    (hcs5 .r13 rfl).trans ((keepR hm4 c_k (by simp)).trans hA.r13),
    (hcs5 .rbx rfl).trans ((keepR hm4 c_k (by simp)).trans hA.rbx),
    (hcs5 .r15 rfl).trans ((keepR hm4 c_k (by simp)).trans hA.r15),
    (hcs5 .r14 rfl).trans ((hm4.regs .r14 _ c_14).trans (eval_ptr rfl 216)), hcf5, fun ht => ?_,
    fun p hp => (hlv5 p).trans ((hlv4 p).trans (hA.lv p hp)), (hfK.trans hq5.2.1).mono fun p hp => ?_⟩
  · obtain ⟨h0, hF, hl⟩ := hDA.slots ht
    exact ⟨h0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hq5.2.2.2.1, hF.2.2.2⟩, (hlv5 _).trans hl⟩
  · rcases hp with hp | hp | hp
    · exact .inr hp
    · rcases out0 h hDA hp with hp | hp
      · exact .inr (.inr (.inr hp))
      · exact .inl hp
    · exact .inr (.inl (winK p hp))

end

end

end X86.Pilot.TWP
