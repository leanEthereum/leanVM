module

public import X86.Pilot.NodeAggSortEnd4
import all X86.Pilot.NodeAggWalksSort
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: past the last child's sort check (174 to 273)

Walk `wT174` at `j = n`: the turn to 180 refuted (RDX is the end), the overflow `ud2` refuted (`nX < 2^57`); with
`nX = 0` to 257 (`from257`), else `__rust_alloc` (`after_alloc`). Then `SortEndOk`.
-/

namespace X86.Pilot.NodeAggSortEnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggWalks
open X86.Pilot.NodeAggSort X86.Code.F.Node_aggregate_with

@[expose] public section

theorem shl6' {n : Nat} (hn : n < 2 ^ 57) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * n) := by
  have h : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [shl6 _ (by rw [h]; exact hn), h]

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **Past the last child** (174, `j = n`): to 273. -/
theorem exit174 (hp : Placed code k) (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st : MachineState}
    (hA : At k K m 174 (ISort m (nC m)) st) : Eventually stepX (At k K m 273 (IResX m)) st := by
  have hB := hA.bd
  have hI := hA.inv
  have hL := hI.2.2
  have hnx := nrx_lt hpre
  have hnx' : nRx m < 2 ^ 57 := by omega
  have hwf := env174 (k := k) hpre hB
  have hm := match174 hpre hA
  have heq : st.data.regs.get64 .rdx = st.data.regs.get64 .rax := by rw [hL.rdx, hL.rax, nC_eq]
  have hX : Mapped st.data.dmem (rxH m) 24 := ro_kept hpre hB (r := (rxH m, 24)) (by simp [roL])
  have hlx : (E174 k m st).load 1 16 8 = BitVec.ofNat 64 (nRx m) :=
    (load_eq (r := 1) rfl hX (by decide)).trans (rx_n hpre hB)
  have hlp : (E174 k m st).load 1 8 8 = PushKit.ptrAt m.dmem (rxH m) :=
    (load_eq (r := 1) rfl hX (by decide)).trans (rx_p hpre hB)
  have hlt : ((E174 k m st).load 1 16 8).toNat < 2 ^ 57 := by
    rw [hlx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hnx'
  have hz : SBool.eval (E174 k m st) (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 1 16 8) (.lit 6))
      (.bin .shl .W64 (.load 1 16 8) (.lit 6))) (.lit 0)) = decide (nRx m = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [hlx, shl6' hnx', andZ, z_iff _ (by omega)]
  have hS1 := safe_lim (m := m) (d := st.data.dmem) (lim := [(0, 64, 72)]) hpre (by decide)
  have hS2 := safe_lim (m := m) (d := st.data.dmem) (lim := [(0, 24, 32), (0, 64, 72)]) hpre (by decide)
  ok_split wT174_ok with k3 cx3 dx3 r83 sp3 m3 rg3 k1 ax1 dx1 di1 sp1 r151 l64 ww1 rg1 k2 ax2 bx2 dx2 si2 di2 sp2
    r152 l24' l64' ww2 rg2
  refine walk_then hp wT174 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · have h : ovf.eval (E174 k m st) = true := hc1.1
    rw [ovf_false hlt] at h
    exact absurd h (by decide)
  · have hn0 : nRx m = 0 := by
      have h := hc1.1
      dsimp only at h
      rw [hz] at h
      exact of_decide_eq_true h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 64, 72)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp1).trans ((eval_ptr rfl 32).trans (r0_g m))
    have hB1 : Body K m st1 := body_r0 hpre hB hf1 (by decide) (hm1.kept hwf) hm1.df hsp1
    have M1 := m174_keep hpre (m174_of hL) hB.ko hS1 hf1 (hm1.kept hwf)
      fun q _ => live_lim hpre hf1 (by decide) q
    have w32 : word st1.data.dmem (fa m 32) = rxH m := by
      rw [← r0_fa m 32, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg1]; rfl) rfl (by omega), l64]
      exact hL.r15
    exact from257 hp hc hpre hpc1 hB1 hI.2.1 M1 w32 hn0 ((reg_of hm1 dx1).trans hlx)
      ((reg_all hm1 k1 (q := .r12) (by simp)).trans hL.r12) ((reg_all hm1 k1 (q := .r13) (by simp)).trans hL.r13)
      ((reg_all hm1 k1 (q := .r14) (by simp)).trans hL.r14) ((reg_of hm1 r151).trans hlp)
  · have hn : nRx m ≠ 0 := by
      have h := hc1.1
      dsimp only at h
      rw [hz] at h
      exact of_decide_eq_false h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32), (0, 64, 72)]) :=
      frR hm1 hwf ww2 (r := 0) rfl (by decide)
    have M1 := m174_keep hpre (m174_of hL) hB.ko hS2 hf1 (hm1.kept hwf)
      fun q _ => live_lim hpre hf1 (by decide) q
    have w32 : word st1.data.dmem (fa m 32) = rxH m := by
      rw [← r0_fa m 32, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg2]; rfl) rfl (by omega), l64']
      exact hL.r15
    exact after_alloc hp hc hpre hB hpc1 hI.2.1 M1 hf1 (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp2).trans (eval_ptr rfl 24)) ((reg_of hm1 di2).trans (by
        show BinOp.apply .shl .W64 ((E174 k m st).load 1 16 8) (BitVec.ofNat 64 6) = _
        rw [hlx, shl6' hnx'])) ((reg_of hm1 si2).trans rfl) ((reg_of hm1 bx2).trans hlx)
      ((reg_all hm1 k2 (q := .r12) (by simp)).trans hL.r12) ((reg_all hm1 k2 (q := .r13) (by simp)).trans hL.r13)
      ((reg_all hm1 k2 (q := .r14) (by simp)).trans hL.r14) ((reg_of hm1 r152).trans hlp) w32 hn
  · have h := hc1.1
    dsimp only at h
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at h
    rw [show (E174 k m st).regs .rdx = (E174 k m st).regs .rax from heq] at h
    simp at h

/-- **Past the last child** (174 to 273). -/
theorem sortEndOk : SortEndOk F k K Kc D := fun hp hc _ hpre _ hA => exit174 hp hc hpre hA

end

end X86.Pilot.NodeAggSortEnd
