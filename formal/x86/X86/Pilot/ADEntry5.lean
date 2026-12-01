module

public import X86.Pilot.ADEntry4
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s entry: the count's padding

RBX set to three (`step55`), the padding's loop at 56 (`L56 t`, `t` zeros absorbed): `absorb(0, 0)` (`turn56`), the
decrement at 62 (`step62`): back to 56, or past the third zero the children's loop at 77 (`C1 0`) or, with no
children, the cells observed (`C2`).
-/

namespace X86.Pilot.ADEntry

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
open X86.Pilot.SampleVecModel

@[expose] public section

/-- The children's count as the entry computes it: `npi` when there are `2 npi` claims. -/
theorem cnt_if {x y : BitVec 64} (h : x.toNat = 2 * y.toNat) :
    (if y.ult (x - x.ushiftRight (shiftCount Width.W64 1#64)) = true then y
      else x - x.ushiftRight (shiftCount Width.W64 1#64)) = y := by
  have hs : x - x.ushiftRight (shiftCount Width.W64 1#64) = y := by
    apply BitVec.eq_of_toNat_eq
    have h1 : shiftCount Width.W64 1#64 = 1 := rfl
    have h2 : (x.ushiftRight 1).toNat = x.toNat / 2 := by
      show (x >>> 1).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h1, BitVec.toNat_sub, h2, h]
    have := y.isLt
    omega
  rw [hs]
  exact ite_self _

theorem cnt_eval [Labels] (E : Env) (h : (E.load 0 1016 8).toNat = 2 * (E.regs .r14).toNat) :
    cntS.eval E = E.regs .r14 := by
  simp only [cntS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  exact cnt_if h

theorem cellsTo_zero (I : In) : cellsTo I 0 = [I.cnt] ++ List.replicate 3 0 := rfl

variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [AllocModel] in
theorem inOf_npi (m : MachineData) : (inOf m).npi = npi m := by simp only [inOf]

/-- The padding's loop at 56, `t` zeros absorbed. -/
structure L56 (k K : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop extends EB K m st where
  pc : st.pc = Host.addrOf (k + 56)
  lt : t < 3
  r13 : st.data.regs.get64 .r13 = fa m 488
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (3 - t)
  fs : FsAt m st.data.dmem (obsAll (f0 (inOf m)) ([(inOf m).cnt] ++ List.replicate t 0))

/-- **RBX set to three** (55 to 56). -/
theorem step55 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {st : MachineState} (hA : A55 k K m st) :
    Eventually stepX (L56 k K m 0) st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 56)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 496 := hA.r13.trans (r0_fa m rfl).symm
  have hrbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 496 := hA.rbx.trans (r0_fa m rfl).symm
  have hm : Match E S55 st.data := by match_with using [S55] [hrsp, hr13, hrbx] []
  ok_split w55_ok with k55 hbx hsp h13 hmem hrg
  walk_open hp w55 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 hsp).trans ((eval_ptr rfl 8).trans (r0_8 m))
  refine .done _ ⟨eb_step hpre hA.toEB (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
    (fun _ h => h.elim) (by rw [hd]; exact Kept.refl _) hm1.df hsp1 (reg_all hm1 k55 (by simp)), hpc1, by decide,
    ?_, ?_, ?_⟩
  · rw [reg_of hm1 h13]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
  · exact reg_of hm1 hbx
  · rw [hd]
    exact hA.fs

/-- After a zero's `absorb` (62), `t` zeros absorbed before it. -/
structure A62 (k K : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop extends EB K m st where
  pc : st.pc = Host.addrOf (k + 62)
  lt : t < 3
  r13 : st.data.regs.get64 .r13 = fa m 488
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (3 - t)
  fs : FsAt m st.data.dmem (obsAll (f0 (inOf m)) ([(inOf m).cnt] ++ List.replicate (t + 1) 0))

/-- **A zero absorbed** (56 to 62). -/
theorem turn56 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {t : Nat} {st : MachineState}
    (hA : L56 k K m t st) : Eventually stepX (A62 k K m t) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 62)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 496 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E S56 st.data := by match_with using [S56] [hrsp, hr13] []
  ok_split w56_ok with k56 hcx hdx hsi hdi hsp h13 r0 hww hrg
  walk_open hp w56 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 488 := (reg_of hm1 hdi).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1
    (fun q h => lo_nat hpre (inLim_nat h (by decide)).1 (inLim_nat h (by decide)).2.1) hk1 hm1.df
  have hfs1 := fs_low hpre hA.fs hf1 fun q h => lim_lt (m := m) (a := 496) (by decide) h
  have hp0 := obsAll_pend (f := f0 (inOf m)) (by rw [f0_inOf]; exact (by decide : (0 : BitVec 64).toNat ≤ 4))
    ([(inOf m).cnt] ++ List.replicate t 0)
  have hP := ab_pre hpre hE1 hsp1 hdi1 hfs1 hp0
  refine call_leaf hpc1 hc.ab hP fun st2 hpc2 hsp2 hq => .done _ ?_
  have hfs2 := ab_fs hpre hsp1 hdi1 hP hq hfs1
  obtain ⟨-, -, hf2, hsv2⟩ := hq
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  refine ⟨eb_call hpre hA.toEB hf1 hf2 (fun q h => ?_) hk1 hsv2 hm1.df hsp2' (reg_all hm1 k56 (by simp)), hpc2,
    hA.lt, ?_, ?_, ?_⟩
  · rcases h with h | h
    · exact inLim_nat h (by decide)
    · rcases ab_fr hpre hsp1 hdi1 h with h | h <;> omega
  · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
  · rw [hsv2.1 .rbx rfl, reg_all hm1 k56 (by simp)]; exact hA.rbx
  · have hsi1 : reg st1.data .rsi = 0 := reg_of hm1 hsi
    have hdx1 : reg st1.data .rdx = 0 := reg_of hm1 hdx
    have hcx1 : reg st1.data .rcx = 1 := reg_of hm1 hcx
    rw [hsi1, hdx1, hcx1, ← obs_zero, ← obsAll_snoc] at hfs2
    rw [List.replicate_succ', ← List.append_assoc]
    exact hfs2

end

end X86.Pilot.ADEntry
