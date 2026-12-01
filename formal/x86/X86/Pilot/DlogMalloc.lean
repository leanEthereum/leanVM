module

public import X86.Pilot.DlogBox

/-!
# `GPow::dlog`: `malloc(40)`

`mallocStep`: from `At36`, `w36` to `malloc(40)` (`NonNull`), back at 39 with a new block (`At39`).
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog_53c7eb9e
  X86.Pilot.DlogWalks X86.Pilot.RustAllocKit X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- Back from `malloc(40)`: the block in RAX, new, the giant step in RBP. -/
structure At39 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 39)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  nz : reg st.data .rax ≠ 0
  bN : NewIn m.dmem (reg st.data .rax) 40
  bM : Mapped st.data.dmem (reg st.data .rax) 40
  bW : NoWrap (reg st.data .rax) 40
  bG : Apart (reg st.data .rax) 40 base size
  bL : live st.data.dmem (reg st.data .rax) = some 40
  bT : mN st.data.dmem (H m) ≠ 0 →
    Apart (reg st.data .rax) 40 (mP st.data.dmem (H m)) (24 * mN st.data.dmem (H m))
  rbp : reg st.data .rbp = giantM
  r13 : reg st.data .r13 = selfOf m
  r14 : reg st.data .r14 = trunc32 (reg m .rcx)
  r15 : reg st.data .r15 = xOf m
  cf : CallFrame m (F m) (ws m) st.data
  mem : Mem22 m nBaby st.data.dmem

/-- **`malloc(40)`**: from `At36` to `At39`. -/
theorem mallocStep {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (NonNull Alloc.MallocPost)) {m : MachineData}
    (hpre : Pre m) {st : MachineState} (hH : At36 k m st) : Eventually (stepX) (At39 k m) st := by
  have g := hpre.geo
  have gf := g.f
  have gh := g.h
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨fM, fN⟩ := hpre.frame hH.cf.kept
  have fN' := fN
  unfold NoWrap at fN'
  let E := Env.ofMachine st.data [(F m, 104)] (fun _ => 0) (Host.addrOf (k + 39)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E S36 st.data := by match_auto using [S36] [hH.rsp]
  ok_split w36_ok with c1 c2 c3 c4 c5 c6 c7
  have hrax : st.data.regs.get64 .rax = giantM := hH.rax
  have hr13 : st.data.regs.get64 .r13 = selfOf m := hH.r13
  have hr14 : st.data.regs.get64 .r14 = trunc32 (reg m .rcx) := hH.r14
  have hr15 : st.data.regs.get64 .r15 = xOf m := hH.r15
  walk_leaves hp w36 hwf hH.pc hm []
  have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (F m) 8) := by
    have h := hm'.sameOutside_range hwf c6 (r := 0) (lo := 0) (hi := 8) rfl (fN.mono (by decide)) (by decide)
    rw [BitVec.add_zero] at h
    exact h
  have hk1 := hm'.kept hwf
  have hcf1 : CallFrame m (F m) (ws m) st'.data := by cf_walk hH.cf hm' hwf c6
  have hsp1 : rspOf st'.data = F m := by rauto []
  obtain ⟨hM1, -, -⟩ := Mem22.win hpre hH.mem hf1 hk1 (fN.mono (by decide)) (by omega) (by omega)
    (by unfold Apart; omega)
  have hwin : (Alloc.win st'.data).toNat = (rspOf m).toNat - 96 - stack := by
    unfold Alloc.win
    rw [hsp1, toNat_below (by omega), gf]
  have wn := hpre.wNw
  have wG := hpre.wG
  unfold NoWrap at wn
  unfold Apart at wG
  obtain ⟨bM, bN⟩ := hpre.win hM1.gl.kp (b := Alloc.win st'.data) (n := stack + 8) (by omega) (by omega)
  have hdf : st'.data.df = false := hm'.df.trans (hH.cf.df.trans hpre.df)
  have hBase : Alloc.MallocPre st'.data :=
    ⟨by rw [hsp1, gf]; omega, bM, bN, by unfold Apart; omega, hdf⟩
  have hrdi : (reg st'.data .rdi).toNat = 40 := by
    rw [show reg st'.data .rdi = BitVec.ofNat 64 40 from by rauto []]
    rfl
  have hX : ∀ p ∈ ws m, ∀ i < 8, ¬(st'.data.dmem.get? (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) = none ∨
      InRange base size (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange (Alloc.win st'.data) stack (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) := by
    intro p hp i hi hx
    have ho : 8 ≤ p.1 ∧ p.1 ≤ 96 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (F m).toNat + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx | hx
    · have := (fM.of_kept hk1) (p.1 + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hx] at this
      exact absurd this (by simp)
    · rw [inRange_iff base_nw, e] at hx
      omega
    · rw [inRange_iff (nwOf (by omega)), e, hwin] at hx
      omega
  refine CallFrame.step (env := E) hcf1 hpc' hmal hBase
    (X := fun q => st'.data.dmem.get? q = none ∨ InRange base size q ∨ InRange (Alloc.win st'.data) stack q)
    (fun d' hq => ⟨?_, hq.1.2.2⟩) hX fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · obtain ⟨⟨-, h2, -⟩, hne⟩ := hq
    obtain ⟨hF, -, -, hA⟩ := h2 hne
    rw [hrdi] at hF hA
    refine hA.mono fun q hq => ?_
    rcases hq with hq | hq | hq
    · obtain ⟨e, hlt⟩ := inRange_at hq
      rw [e]
      exact .inl (hF.2.1 _ hlt)
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
  · obtain ⟨⟨-, h2, hsv⟩, hne⟩ := hq
    obtain ⟨hF, -, hAd, hA⟩ := h2 hne
    rw [hrdi] at hF hA hAd
    have hB : ∀ q, InRange (reg st2.data .rax) 40 q → st'.data.dmem.get? q = none := fun q hq => by
      obtain ⟨e, hlt⟩ := inRange_at hq
      rw [e]
      exact hF.2.1 _ hlt
    obtain ⟨hM2, hP2, hN2⟩ := Mem22.alloc hpre hM1 hA hB (by omega) (by omega) hsv.2.1 fun q hq =>
      hAd.2 q fun h => by
      have := hF.2.1 0 (by decide)
      rw [BitVec.add_zero, ← h] at this
      rw [this] at hq
      exact absurd hq (by simp)
    refine ⟨hpc2, by rw [hsp2, hsp1], hne, fun i hi => none_back hM1.gl.kp (hF.2.1 i hi), hF.2.2.1, hF.1,
      hF.2.2.2, hAd.1, fun hn => ?_, ?_, ?_, ?_, ?_, hcf2, hM2⟩
    · rw [hP2, hN2]
      rw [hN2] at hn
      obtain ⟨t1, t2, -⟩ := hM1.ok.tbl hn
      exact apart_none t1 t2 (by omega) (by decide) hF.2.1
    · exact (hcs2 .rbp rfl).trans ((reg_of hm' c2).trans hrax)
    · exact (hcs2 .r13 rfl).trans ((reg_all hm' c4 (by simp)).trans hr13)
    · exact (hcs2 .r14 rfl).trans ((reg_all hm' c4 (by simp)).trans hr14)
    · exact (hcs2 .r15 rfl).trans ((reg_all hm' c4 (by simp)).trans hr15)

end

end

end X86.Pilot.Dlog
