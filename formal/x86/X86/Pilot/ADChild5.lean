module

public import X86.Pilot.ADChild4
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s children: the padding, `ChildOk`

A zero absorbed (`step145`, 145 to 151), the padding's count incremented (`step151`): back to 145, or past the last
zero the next child (77) or the cells observed (158). `childOk`: `ADCuts.ChildOk` by the loops over the coordinates,
the two claims and the padding.
-/

namespace X86.Pilot.ADChild

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims
open X86.Pilot.SampleVecModel

@[expose] public section

/-- The padding's test: the zero absorbed was the last. -/
theorem condZ [Labels] (E : Env) {p z : Nat} (hz : z < p)
    (h12 : E.regs .r12 = BitVec.ofNat 64 (18446744073709551616 - (p - z))) {b : Bool}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .r12) (.lit 1)) (.lit 0))).eval E = b) :
    b = !decide (z + 1 = p) := by
  simp only [SBool.eval, Sym.eval, h12, addN, eqN, BitVec.toNat_ofNat] at h
  rw [← h]
  congr 1
  exact decide_eq_decide.mpr (by omega)

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- After a zero (151), `z + 1` zeros absorbed. -/
structure A151 (k K : Nat) (m : MachineData) (i z : Nat) (st : MachineState) : Prop extends CB K m i st where
  pc : st.pc = Host.addrOf (k + 151)
  w8 : word st.data.dmem (fa m 8) = BitVec.ofNat 64 i
  zl : z < padN (2 * vars m + 4)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (18446744073709551616 - (padN (2 * vars m + 4) - z))
  fs : FsAt m st.data.dmem
    (obsAll (f0 (inOf m)) (cellsTo (inOf m) i ++ childX (inOf m) i ++ List.replicate (z + 1) 0))

/-- **A zero absorbed** (145 to 151). -/
theorem step145 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {i z : Nat}
    {st : MachineState} (hA : L145 k K m i z st) : Eventually stepX (A151 k K m i z) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 151)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 496 := hA.r14.trans (r0_fa m rfl).symm
  have hm : Match E S145 st.data := by match_with using [S145] [hrsp, hr14] []
  ok_split w145_ok with k0 hcx hdx hsi hdi hsp h14 r0 hww hrg
  walk_open hp w145 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 488 := (reg_of hm1 hdi).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = 0 := reg_of hm1 hsi
  have hdx1 : reg st1.data .rdx = 0 := reg_of hm1 hdx
  have hcx1 : reg st1.data .rcx = 1 := reg_of hm1 hcx
  refine cb_ab hc hpre hA.toCB (lim := [(0, 0, 8)]) (by decide) hf1 hk1 hm1.df hsp1 hdi1
    ((reg_of hm1 h14).trans ((eval_ptr rfl 496).trans hr14.symm)) hA.fs (pend_ok m _) hpc1
    fun st2 hpc2 hC2 hfs2 hsv2 hkw => .done _ ⟨hC2, hpc2, ?_, hA.zl, ?_, ?_⟩
  · rw [← r0_fa m (o := 8) rfl, hkw 16 (by decide) (by decide), lim_word hf1 (by omega) (by decide) (by decide),
      r0_fa m rfl]
    exact hA.w8
  · rw [hsv2.1 .r12 rfl, reg_all hm1 k0 (by simp)]; exact hA.r12
  · rw [hsi1, hdx1, hcx1, ← obs_zero, ← obsAll_snoc] at hfs2
    rw [List.replicate_succ', ← List.append_assoc]
    exact hfs2

/-- **Past a zero** (151 to 145, 77 or 158). -/
theorem step151 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {i z : Nat} {st : MachineState}
    (hA : A151 k K m i z st) :
    Eventually stepX (fun st' => L145 k K m i (z + 1) st' ∨ C1 k K m (i + 1) st' ∨ C2 k K m st') st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 151)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 496 := hA.r14.trans (r0_fa m rfl).symm
  have hm : Match E S151 st.data := by match_with using [S151] [hrsp, hr14] []
  obtain ⟨h16, h32⟩ := loads_cb hpre hA.toCB hA.w8 (Host.addrOf (k + 151)).toBitVec
  have hlt := hA.lt
  have hn32 := hpre.n32
  have hzl := hA.zl
  have hp3 : padN (2 * vars m + 4) ≤ 3 := by unfold padN; omega
  ok_split w151_ok with k0 sp0 r120 r140 mem0 rg0 k1 ax1 sp1 r121 r141 mem1 rg1
  refine walk_then hp w151 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hz : z + 1 ≠ padN (2 * vars m + 4) := by
      have := condZ E hzl hA.r12 hc1.1
      exact fun h => by simp [h] at this
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    refine .done _ (.inl ⟨cb_keep hpre hA.toCB (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
      (by rw [hd]; exact Kept.refl _) hm1.df ((reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m)))
      ((reg_of hm1 r140).trans ((eval_ptr rfl 496).trans hr14.symm)), hpc1, ?_, by omega, ?_, ?_⟩)
    · rw [hd]; exact hA.w8
    · rw [reg_of hm1 r120]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
      rw [hA.r12, addN, show 18446744073709551616 - (padN (2 * vars m + 4) - z) + 1 =
        18446744073709551616 - (padN (2 * vars m + 4) - (z + 1)) by omega]
    · rw [hd]; exact hA.fs
  all_goals
    have hz : z + 1 = padN (2 * vars m + 4) := by
      have := condZ E hzl hA.r12 hc1.2.1
      exact Decidable.byContradiction fun h => by simp [h] at this
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem1
    have hC1 : CB K m i st1 := cb_keep hpre hA.toCB (X := fun _ => False) (fun q _ => by rw [hd])
      (fun _ h => h.elim) (by rw [hd]; exact Kept.refl _) hm1.df
      ((reg_of hm1 sp1).trans ((eval_ptr rfl 8).trans (r0_8 m)))
      ((reg_of hm1 r141).trans ((eval_ptr rfl 496).trans hr14.symm))
    have hfs1 : FsAt m st1.data.dmem (obsAll (f0 (inOf m)) (cellsTo (inOf m) (i + 1))) := by
      rw [hd, ← cells_next hpre hlt, ← hz]; exact hA.fs
    have hcI := condI E hn32 hlt h16 h32 hc1.1
  · have hn : i + 1 ≠ npi m := fun h => by simp [h] at hcI
    refine .done _ (.inr (.inl (exit77 hC1 hpc1 (by omega) ?_ hfs1)))
    rw [reg_of hm1 ax1]
    show BinOp.apply .add .W64 (E.load 0 16 8) (BitVec.ofNat 64 1) = _
    rw [h16, addN]
  · have he : i + 1 = npi m := Decidable.byContradiction fun h => by simp [h] at hcI
    exact .done _ (.inr (.inr (exit158 hC1 hpc1 he hfs1)))

/-! ## The loops -/

/-- The coordinates' loop, from coordinate `t` to the claim's value. -/
theorem coordLoop {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {i j t : Nat}
    {st : MachineState} (h : L118 k K m i j t st) : Eventually stepX (A135 k K m i j) st :=
  Sym.loop (Q := A135 k K m i j) (fun r st => ∃ t, r = vars m - t ∧ L118 k K m i j t st)
    (fun _ st ⟨t, hr, ht⟩ => (step118 hp hc hpre ht).bind fun _ h1 => Eventually.mono (step125 hp hc hpre h1)
      fun st' h' => h'.elim (fun h' => .inr ⟨_, by have := ht.tl; have := h'.tl; omega, t + 1, rfl, h'⟩)
        fun h' => .inl h'.2)
    ⟨t, rfl, h⟩

/-- The claims' loop, from claim `j` to the next child, the cells observed or the padding. -/
theorem claimLoop {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {i : Nat} :
    ∀ n j, j + n = 1 → ∀ st, L110 k K m i j st →
      Eventually stepX (fun st' => C1 k K m (i + 1) st' ∨ C2 k K m st' ∨ L145 k K m i 0 st') st := by
  intro n
  induction n with
  | zero =>
    intro j hn st h
    refine (step110 hp hpre h).bind fun _ h1 => (coordLoop hp hc hpre h1).bind fun _ h2 =>
      Eventually.mono (step135 hp hpre h2) fun st' h' => ?_
    rcases h' with ⟨hj, -⟩ | h' | h' | ⟨-, h'⟩
    · omega
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')
  | succ n ih =>
    intro j hn st h
    refine (step110 hp hpre h).bind fun _ h1 => (coordLoop hp hc hpre h1).bind fun st2 h2 =>
      (step135 hp hpre h2).bind fun st' h' => ?_
    rcases h' with ⟨-, h'⟩ | h' | h' | ⟨-, h'⟩
    · exact ih 1 (by omega) st' h'
    · exact .done _ (.inl h')
    · exact .done _ (.inr (.inl h'))
    · exact .done _ (.inr (.inr h'))

/-- The padding's loop, from `z` zeros to the next child or the cells observed. -/
theorem padLoopC {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {i z : Nat}
    {st : MachineState} (h : L145 k K m i z st) :
    Eventually stepX (fun st' => C1 k K m (i + 1) st' ∨ C2 k K m st') st :=
  Sym.loop (Q := fun st' => C1 k K m (i + 1) st' ∨ C2 k K m st')
    (fun r st => ∃ z, r = padN (2 * vars m + 4) - z ∧ L145 k K m i z st)
    (fun _ st ⟨z, hr, hz⟩ => (step145 hp hc hpre hz).bind fun _ h1 => Eventually.mono (step151 hp hpre h1)
      fun st' h' => h'.elim (fun h' => .inr ⟨_, by have := hz.zl; have := h'.zl; omega, z + 1, rfl, h'⟩) .inl)
    ⟨z, rfl, h⟩

/-- **A child** (77 to 77 or 158). -/
theorem childOk {k : Nat} : ChildOk k K Kc D := fun hp hc _ hpre _ _ h =>
  (step77 hp hc hpre h).bind fun _ h1 => (step93 hp hc hpre h1).bind fun _ h2 =>
    (step98 hp hpre h2).bind fun st3 h3 => (claimLoop hp hc hpre 1 0 rfl st3 h3).bind fun _ h4 =>
      h4.elim (fun h => .done _ (.inl h)) fun h => h.elim (fun h => .done _ (.inr h)) (padLoopC hp hc hpre)

end

end

end X86.Pilot.ADChild
