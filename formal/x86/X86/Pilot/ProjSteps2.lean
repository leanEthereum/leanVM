module

public import X86.Pilot.ProjSteps1
public import X86.Pilot.ProjKit2
public import X86.Pilot.RustAllocKit
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: `n_ranges`, the tasks and the parts' buffer

`w44` stores `n_ranges` and computes the tasks: no tasks go to the join with the dangling 8 (`A72`), else
`__rust_alloc(24 tasks, 8)` (`A63`); the capacity trap (more than `isize::MAX / 24` tasks) is excluded by `Pre.totC`
(`step44`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Project
open X86.Pilot.ProjWalks
open X86.Pilot.TransposeProg (inN fresh_none)

@[expose] public section

/-- `__rust_alloc`'s label. -/
def raL : Label := X86.Code.F.Rustc_rust_alloc.sym

section
variable [AllocModel] [XHost]

/-- `__rust_alloc`'s stack, called with RSP `B`. -/
theorem rstk {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) : RStk 160 m := by
  have hN := nums h
  have hz := hN.zR
  have kN := hN.kN
  have r8 := hN.r8
  have := hN.z456
  have hW : (WR 160 m).toNat = (rspOf m).toNat - (stack + 32 + 160) := toNat_below (by omega)
  obtain ⟨m1, n1, g1, -⟩ := sub h (b := WR 160 m) (n := stack + 40 + 160) (by omega) (by omega)
  exact ⟨by omega, m1, n1, g1, h.df⟩

/-- **After `__rust_alloc`** (63): the parts' buffer at RAX, fresh and live. -/
structure A63 (D k : Nat) (X : PIx) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 63)
  fx : Fx D X m (ws3 m) st.data
  pos : 0 < tot m
  rax : st.data.regs.get64 .rax ≠ 0
  own : Fresh m.dmem st.data.dmem (st.data.regs.get64 .rax) (24 * tot m)
  lvp : live st.data.dmem (st.data.regs.get64 .rax) = some (24 * tot m)
  rbx : st.data.regs.get64 .rbx = tmP m
  rbp : st.data.regs.get64 .rbp = rowW m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (nSeq m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (24 * tot m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (tot m)
  r15 : st.data.regs.get64 .r15 = sqP m

/-- **At the join** (72): the parts' buffer in R15 (fresh and live when there are tasks), the capacity stored. -/
structure A72 (D k : Nat) (X : PIx) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 72)
  fx : Fx D X m (ws4 m) st.data
  sl : 0 < tot m → st.data.regs.get64 .r15 ≠ 0 ∧
    Fresh m.dmem st.data.dmem (st.data.regs.get64 .r15) (24 * tot m) ∧
    live st.data.dmem (st.data.regs.get64 .r15) = some (24 * tot m)
  rbx : st.data.regs.get64 .rbx = tmP m
  rbp : st.data.regs.get64 .rbp = rowW m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (nSeq m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (24 * tot m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (tot m)
  r8 : st.data.regs.get64 .r8 = sqP m

/-- **From the third division**: the join (no tasks) or `__rust_alloc`'s return. -/
theorem step44 {D k : Nat} {X : PIx} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre D X m)
    {st : MachineState} (hq : Dq D k X m (ws2 m) 43 (nB m) (per m) st) :
    Eventually stepX (fun st' => A63 D k X m st' ∨ A72 D k X m st') st := by
  obtain ⟨b0m, b0n, b0g, -, -⟩ := reg0 h
  have hN := nums h
  have bN := hN.bN
  have r8 := hN.r8
  have hk := hq.fx.cf.kept
  let E := Env.ofMachine st.data [(B m, 168)] (fun _ => 0) (Host.addrOf (k + 63)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hq.fx.rsp
  have hm : Match E S44 st.data := by match_with using [S44] [hrsp] []
  have hnR : nRS.eval E = BitVec.ofNat 64 (nR m) := nRS_eval (nB_le m) hq.b0 hq.rax hq.rdx
  have htot : totS.eval E = BitVec.ofNat 64 (tot m) := totS_eval hnR hq.rg.r13
  have hsz : szS.eval E = BitVec.ofNat 64 (24 * tot m) := szS_eval htot
  have tC := h.totC
  have t24 : 24 * tot m < 2 ^ 64 := by omega_only [tC]
  ok_split s44_ok with a_k a_14 a_15 a_12 a_sp a_sy a_ww a_rg b_k b_12 b_di b_si b_sp b_14 b_15 b_sy b_ww b_rg
  refine walk_then hp w44 hwf (by walk_ret) hq.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_, trivial⟩
  · -- No tasks: the join.
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (szS.eval E) (szS.eval E)) (BitVec.ofNat 64 0) = true :=
      hc1.1
    rw [andZ, hsz, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at c1
    simp only [Nat.zero_mod, decide_eq_true_eq, Nat.mod_eq_of_lt t24] at c1
    have t0 : tot m = 0 := by omega_only [c1]
    have hww : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) (32 - 8)) :=
      hm1.sameOutside_range hwf a_ww (r := 0) (sz := 168) (lo := 8) (hi := 32) rfl (b0n.mono (by decide))
        (by decide)
    obtain ⟨hf1, hl1⟩ := fx_walk h (by decide) hq.fx.f hq.fx.lv hww
    have hcf := hq.fx.cf.walk hm1 hwf a_ww (r := 0) (sz := 168) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl <;> exact absurd rfl hne
    have hW := words_walk hm1 hwf (r := 0) (sz' := 168) (by rw [a_rg]; rfl) rfl a_sy
    refine .done _ (.inr ⟨hpc1, ⟨(reg_of hm1 a_sp).trans (eval_ptr rfl 8), ⟨fun w hw => ?_, hcf.df, hcf.kept⟩, hf1,
      hl1⟩, fun ht => absurd ht (by omega_only [ht, t0]), (reg_all hm1 a_k (by simp)).trans hq.rg.rbx,
      (reg_all hm1 a_k (by simp)).trans hq.rg.rbp, (reg_all hm1 a_k (by simp)).trans hq.rg.r13,
      (reg_of hm1 a_12).trans hsz, (reg_of hm1 a_14).trans htot, (reg_all hm1 a_k (by simp)).trans hq.rg.r8⟩)
    simp only [ws4, ws3, List.mem_cons] at hw
    rcases hw with rfl | rfl | hw
    · rw [t0]
      exact hW _ List.mem_cons_self
    · exact (hW _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans hnR
    · exact hcf.words w hw
  · -- `__rust_alloc(24 tasks, 8)`.
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (szS.eval E) (szS.eval E)) (BitVec.ofNat 64 0) = false :=
      hc1.1
    rw [andZ, hsz, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at c1
    simp only [Nat.zero_mod, decide_eq_false_iff_not, Nat.mod_eq_of_lt t24] at c1
    have t1 : 0 < tot m := by
      refine Nat.pos_of_ne_zero fun e => c1 ?_
      rw [e]
    have hs := rstk h
    obtain ⟨hWn, -⟩ := hs.nat
    have hsp1 : rspOf st1.data = R 160 m := (reg_of hm1 b_sp).trans (ptr0 rfl)
    have hk1 : Kept m.dmem st1.data.dmem := fun p hp' => hm1.kept hwf p (hk p hp')
    have hww : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 0) (32 - 0)) :=
      hm1.sameOutside_range hwf b_ww (r := 0) (sz := 168) (lo := 0) (hi := 32) rfl (b0n.mono (by decide))
        (by decide)
    obtain ⟨hf1, hl1⟩ := fx_walk h (by decide) hq.fx.f hq.fx.lv hww
    have hcf0 := hq.fx.cf.walk hm1 hwf b_ww (r := 0) (sz := 168) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl <;> exact absurd rfl hne
    have hW := words_walk hm1 hwf (r := 0) (sz' := 168) (by rw [b_rg]; rfl) rfl b_sy
    have cf1 : CallFrame m (B m) (ws3 m) st1.data := by
      refine ⟨fun w hw => ?_, hcf0.df, hcf0.kept⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (hW _ List.mem_cons_self).trans hnR
      · exact hcf0.words w hw
    have hdi : (reg st1.data .rdi).toNat = 24 * tot m := by
      rw [show reg st1.data .rdi = _ from (reg_of hm1 b_di).trans hsz, BitVec.toNat_ofNat]
      omega_only [tC]
    have hal : RustAlloc.alignOf st1.data = 2 ^ (RustAlloc.alignOf st1.data).log2 := by
      unfold RustAlloc.alignOf
      rw [show reg st1.data .rsi = BitVec.ofNat 64 8 from reg_of hm1 b_si]
      show (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2
      decide +kernel
    have hdf : st1.data.df = m.df := hm1.df.trans hq.fx.cf.df
    refine call_leaf hpc1 hra (rustAllocPre hs hsp1 hk1 hdf hal) fun st2 hpc2 hsp2 hq2 => .done _ (.inl ?_)
    obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq2
    obtain ⟨hF, -, hadd, hfr⟩ := hok h0
    unfold RustAlloc.sizeOf at hF hadd hfr
    rw [hdi] at hF hadd hfr
    rw [hs.atCall hsp1] at hfr
    have own : Fresh m.dmem st2.data.dmem (reg st2.data .rax) (24 * tot m) := by
      refine ⟨hF.1, fun i hi => ?_, hF.2.2.1, hF.2.2.2⟩
      rcases e : m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with _ | v
      · rfl
      · have := hk1 _ (by rw [e]; rfl)
        rw [hF.2.1 i hi] at this
        exact absurd this (by decide)
    have inW : ∀ q, InRange (WR 160 m) (stack + 32) q → InRange (K D X m) (Z D X) q := fun q hq' => by
      have kN := hN.kN
      have zR := hN.zR
      have hz := hN.z456
      have hw0 := hs.wNw
      unfold NoWrap at hw0
      have hw1 := h.wNw
      unfold NoWrap at hw1
      have := (inRange_iff (hs.wNw.mono (by omega_only []))).mp hq'
      rw [hWn] at this
      refine (inRange_iff (x := K D X m) (n := Z D X) (by omega_only [hw1])).mpr ?_
      omega_only [this, kN, zR, hWn, hw0, hz]
    have cf2 : CallFrame m (B m) (ws3 m) st2.data := cf1.call hsv hfr fun w hw j hj hx => by
      have ho := ws4_le w (ws3_sub w hw)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · exact RustAlloc.not_fresh hF ((b0m.of_kept hk1) _ (by omega_only [ho, hj])) hx
      · exact not_inRange_of_apart b0g b0n base_nw (by omega_only [ho, hj]) hx
      · have hb : (B m + BitVec.ofNat 64 (w.1 + j)).toNat = (B m).toNat + (w.1 + j) :=
          toNat_add_ofNat _ _ (by omega_only [bN, r8, ho, hj, hN.zR, hN.z456])
        have hw0 := hs.wNw
        unfold NoWrap at hw0
        have := (inRange_iff (x := WR 160 m) (n := stack + 32) (by omega_only [hw0])).mp hx
        rw [hb, hWn] at this
        omega_only [this, bN, ho, hN.zR, hN.z456]
    refine ⟨hpc2, ⟨by rw [hsp2, hsp1]; rfl, cf2, (hf1.trans hfr).mono fun q hq' => ?_, fun p hp' => ?_⟩, t1, h0, own,
      hadd.1, (hsv.1 .rbx rfl).trans ((reg_all hm1 b_k (by simp)).trans hq.rg.rbx),
      (hsv.1 .rbp rfl).trans ((reg_all hm1 b_k (by simp)).trans hq.rg.rbp),
      (hsv.1 .r13 rfl).trans ((reg_all hm1 b_k (by simp)).trans hq.rg.r13),
      (hsv.1 .r12 rfl).trans ((reg_of hm1 b_12).trans hsz), (hsv.1 .r14 rfl).trans ((reg_of hm1 b_14).trans htot),
      (hsv.1 .r15 rfl).trans ((reg_of hm1 b_15).trans hq.rg.r8)⟩
    · rcases hq' with hq' | hq' | hq' | hq'
      · exact hq'
      · exact .inr (.inr (fresh_none own hq'))
      · exact .inr (.inl hq')
      · exact .inl (inW q hq')
    · rw [hadd.2 p fun e => by
        have := own.2.1 0 (by omega_only [t1])
        rw [BitVec.add_zero, ← e] at this
        rw [this] at hp'
        exact absurd hp' (by decide)]
      exact hl1 p hp'
  · -- The capacity trap: excluded.
    exfalso
    have c1 : (CmpOp.apply .ult .W64 (totS.eval E) (BitVec.ofNat 64 384307168202282325) ||
      CmpOp.apply .eq .W64 (totS.eval E) (BitVec.ofNat 64 384307168202282325)) = false := hc1.1
    rw [htot, ultN, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at c1
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at c1
    omega_only [c1, tC]

end

end

end X86.Pilot.Proj
