module

public import X86.Pilot.ADChild2
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s children: a claim's coordinates and value

A coordinate absorbed (`step118`, 118 to 125); past it, the next coordinate (back to 118) or, past the last, the
claim's value absorbed (`step125`, to 135).
-/

namespace X86.Pilot.ADChild

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
open X86.Pilot.SampleVecModel

@[expose] public section

/-- The coordinates' test: the next coordinate is the point's end. -/
theorem cond125 [Labels] (E : Env) {p : BitVec 64} {a b : Nat} (hb : 16 * b < 2 ^ 64) (ha : a ≤ b)
    (h13 : E.regs .r13 = p + BitVec.ofNat 64 (16 * a)) (hbp : E.regs .rbp = p + BitVec.ofNat 64 (16 * b))
    {bb : Bool} (h : (SBool.not (.cmp .eq .W64 (.reg .r13) (.reg .rbp))).eval E = bb) : bb = !decide (a = b) := by
  simp only [SBool.eval, Sym.eval, h13, hbp, eqN] at h
  have e : (p + BitVec.ofNat 64 (16 * a)).toNat = (p + BitVec.ofNat 64 (16 * b)).toNat ↔ a = b := by
    rw [BitVec.toNat_inj, BitVec.add_right_inj]
    constructor
    · intro h'
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      omega
    · intro h'
      rw [h']
  rw [← h]
  simp only [e]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [AllocModel] in
theorem inOf_pt (m : MachineData) (c : Nat) : (inOf m).pt c = elV m.dmem (ptP m c) (ptN m c) := by simp only [inOf]

omit [AllocModel] in
theorem inOf_val (m : MachineData) (c : Nat) : (inOf m).val c = word128 m.dmem (cla m c + 24#64) := by
  simp only [inOf]

omit [AllocModel] in
theorem pt_take (m : MachineData) {c t : Nat} (ht : t < ptN m c) : ((inOf m).pt c).take (t + 1) =
    ((inOf m).pt c).take t ++ [word128 m.dmem (ptP m c + BitVec.ofNat 64 (16 * t))] := by
  rw [inOf_pt, List.take_add_one]
  simp [elV, List.getElem?_range ht]

omit [AllocModel] in
theorem pt_len (m : MachineData) (c : Nat) : ((inOf m).pt c).length = ptN m c := by
  rw [inOf_pt]
  simp [elV]

/-- After a coordinate (125). -/
structure A125 (k K : Nat) (m : MachineData) (i j t : Nat) (st : MachineState) : Prop extends CB K m i st where
  pc : st.pc = Host.addrOf (k + 125)
  lt2 : j < 2
  tl : t < vars m
  w8 : word st.data.dmem (fa m 8) = BitVec.ofNat 64 i
  w0 : word st.data.dmem (fa m 0) = cla m (2 * i + 2)
  rbx : st.data.regs.get64 .rbx = cla m (2 * i + j)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (2 + j * (vars m + 1))
  r13 : st.data.regs.get64 .r13 = ptP m (2 * i + j) + BitVec.ofNat 64 (16 * (t + 1))
  rbp : st.data.regs.get64 .rbp = ptP m (2 * i + j) + BitVec.ofNat 64 (16 * vars m)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (vars m)
  fs : FsAt m st.data.dmem (obsAll (f0 (inOf m))
    (cellsTo (inOf m) i ++ [(inOf m).pi i 0, (inOf m).pi i 1] ++ clTo (inOf m) i j ++
      ((inOf m).pt (2 * i + j)).take (t + 1)))

/-- The claim of child `i`'s claim `j`. -/
theorem c_lt (hpre : Pre K Kc m) {i j : Nat} (hi : i < npi m) (hj : j < 2) : 2 * i + j < nc m := by
  have := hpre.c2; omega

/-- Coordinate `t` of claim `c`. -/
theorem co_part (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {c t : Nat} (hc : c < nc m)
    (ht : t < vars m) : RoPart m st.data.dmem (ptP m c + BitVec.ofNat 64 (16 * t)) 16 := by
  have hN := (hpre.ptMap c hc).2
  have hl := hpre.ptLen c hc
  unfold NoWrap at hN
  refine pt_part hpre hB hc ?_ ?_ (by decide) <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega

/-- **A coordinate absorbed** (118 to 125). -/
theorem step118 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {i j t : Nat}
    {st : MachineState} (hA : L118 k K m i j t st) : Eventually stepX (A125 k K m i j t) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  have hcl := c_lt hpre hA.lt hA.lt2
  have hR := r0_map hpre hA.bd.ko
  have hP := co_part hpre hA.bd hcl hA.tl
  let E := Env.ofMachine st.data [(R0 m, 1032), (ptP m (2 * i + j) + BitVec.ofNat 64 (16 * t), 16)] (fun _ => 0)
    (Host.addrOf (k + 125)).toBitVec
  have hwf : E.WF := by env_with [hR, ⟨hP.map, hP.nw⟩] [hP.r0]
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 496 := hA.r14.trans (r0_fa m rfl).symm
  have halias : (Sym.reg .rax).eval E = E.base 1 + BitVec.ofInt 64 0 := hA.rax.trans (ptr0 (env := E) (r := 1) rfl).symm
  have hm : Match E S118 st.data := by
    match_with using [S118] [hrsp, hr14] []
    all_goals exact halias
  ok_split w118_ok with k0 hcx hdx hsi hdi hsp h13 h14 r0 hww hrg
  walk_open hp w118 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 488 := (reg_of hm1 hdi).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = word m.dmem (ptP m (2 * i + j) + BitVec.ofNat 64 (16 * t)) :=
    (reg_of hm1 hsi).trans (by
      show E.load 1 0 8 = _
      rw [load_eq (r := 1) rfl hP.map (by decide), hP.word (o := 0) (by decide), BitVec.add_zero])
  have hdx1 : reg st1.data .rdx = word m.dmem (ptP m (2 * i + j) + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 8) :=
    (reg_of hm1 hdx).trans (by
      show E.load 1 8 8 = _
      rw [load_eq (r := 1) rfl hP.map (by decide), hP.word (o := 8) (by decide)])
  have hcx1 : reg st1.data .rcx = BitVec.ofNat 64 1 := reg_of hm1 hcx
  refine cb_ab hc hpre hA.toCB (lim := [(0, 0, 8)]) (by decide) hf1 hk1 hm1.df hsp1 hdi1
    ((reg_of hm1 h14).trans ((eval_ptr rfl 496).trans hr14.symm)) hA.fs (pend_ok m _) hpc1
    fun st2 hpc2 hC2 hfs2 hsv2 hkw => .done _ ⟨hC2, hpc2, hA.lt2, hA.tl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← r0_fa m (o := 8) rfl, hkw 16 (by decide) (by decide), lim_word hf1 (by omega) (by decide) (by decide),
      r0_fa m rfl]
    exact hA.w8
  · rw [← r0_fa m (o := 0) rfl, hkw 8 (by decide) (by decide), lim_word hf1 (by omega) (by decide) (by decide),
      r0_fa m rfl]
    exact hA.w0
  · rw [hsv2.1 .rbx rfl, reg_all hm1 k0 (by simp)]; exact hA.rbx
  · rw [hsv2.1 .r12 rfl, reg_all hm1 k0 (by simp)]; exact hA.r12
  · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 16) = _
    rw [hA.rax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (t + 1) = 16 * t + 16 by omega]
  · rw [hsv2.1 .rbp rfl, reg_all hm1 k0 (by simp)]; exact hA.rbp
  · rw [hsv2.1 .r15 rfl, reg_all hm1 k0 (by simp)]; exact hA.r15
  · rw [hsi1, hdx1, hcx1, obs_w128, ← obsAll_snoc] at hfs2
    rw [pt_take m (by rw [hpre.ptLen _ hcl]; exact hA.tl), ← List.append_assoc]
    exact hfs2

/-- After a claim's value (135), claims `≤ j` absorbed. -/
structure A135 (k K : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop extends CB K m i st where
  pc : st.pc = Host.addrOf (k + 135)
  lt2 : j < 2
  w8 : word st.data.dmem (fa m 8) = BitVec.ofNat 64 i
  w0 : word st.data.dmem (fa m 0) = cla m (2 * i + 2)
  r13 : st.data.regs.get64 .r13 = cla m (2 * i + j + 1)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (2 + j * (vars m + 1))
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (vars m)
  fs : FsAt m st.data.dmem (obsAll (f0 (inOf m))
    (cellsTo (inOf m) i ++ [(inOf m).pi i 0, (inOf m).pi i 1] ++ clTo (inOf m) i (j + 1)))

/-- **Past a coordinate** (125 to 118 or 135): the next coordinate, or past the last the claim's value absorbed. -/
theorem step125 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {i j t : Nat}
    {st : MachineState} (hA : A125 k K m i j t st) :
    Eventually stepX (fun st' => L118 k K m i j (t + 1) st' ∨ (t + 1 = vars m ∧ A135 k K m i j st')) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  have hcl := c_lt hpre hA.lt hA.lt2
  have hR := r0_map hpre hA.bd.ko
  have hP := cl_part hpre hA.bd hcl
  let E := Env.ofMachine st.data [(R0 m, 1032), (cla m (2 * i + j), 40)] (fun _ => 0)
    (Host.addrOf (k + 135)).toBitVec
  have hwf : E.WF := by env_with [hR, ⟨hP.map, hP.nw⟩] [hP.r0]
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 496 := hA.r14.trans (r0_fa m rfl).symm
  have halias : (Sym.reg .rbx).eval E = E.base 1 + BitVec.ofInt 64 0 := hA.rbx.trans (ptr0 (env := E) (r := 1) rfl).symm
  have hm : Match E S125 st.data := by
    match_with using [S125] [hrsp, hr14] []
    all_goals exact halias
  have htl := hA.tl
  have v40 := hpre.v40
  have hb16 : 16 * vars m < 2 ^ 64 := by omega
  ok_split w125_ok with k0 ax0 sp0 r140 mem0 rg0 k1 ax1 cx1 dx1 si1 di1 sp1 r131 r141 m1 ww1 rg1
  walk_open hp w125 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have ht : t + 1 ≠ vars m := by
      have := cond125 E hb16 (show t + 1 ≤ vars m by omega) hA.r13 hA.rbp hc1.1
      exact fun h => by simp [h] at this
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    refine .done _ (.inl ⟨cb_keep hpre hA.toCB (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
      (by rw [hd]; exact Kept.refl _) hm1.df ((reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m)))
      ((reg_of hm1 r140).trans ((eval_ptr rfl 496).trans hr14.symm)), hpc1, hA.lt2, by omega, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩)
    · rw [hd]; exact hA.w8
    · rw [hd]; exact hA.w0
    · rw [reg_all hm1 k0 (by simp)]; exact hA.rbx
    · rw [reg_all hm1 k0 (by simp)]; exact hA.r12
    · rw [reg_of hm1 ax0]; exact hA.r13
    · rw [reg_all hm1 k0 (by simp)]; exact hA.rbp
    · rw [reg_all hm1 k0 (by simp)]; exact hA.r15
    · rw [hd]; exact hA.fs
  · have ht : t + 1 = vars m := by
      have := cond125 E hb16 (show t + 1 ≤ vars m by omega) hA.r13 hA.rbp hc1.1
      exact Decidable.byContradiction fun h => by simp [h] at this
    have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = fa m 488 := (reg_of hm1 di1).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
    have hsi1 : reg st1.data .rsi = word m.dmem (cla m (2 * i + j) + 24#64) :=
      (reg_of hm1 si1).trans (by
        show E.load 1 24 8 = _
        rw [load_eq (r := 1) rfl hP.map (by decide), hP.word (o := 24) (by decide)])
    have hdx1 : reg st1.data .rdx = word m.dmem (cla m (2 * i + j) + 24#64 + BitVec.ofNat 64 8) :=
      (reg_of hm1 dx1).trans (by
        show E.load 1 32 8 = _
        rw [load_eq (r := 1) rfl hP.map (by decide), hP.word (o := 32) (by decide), BitVec.add_assoc,
          ← BitVec.ofNat_add])
    have hcx1 : reg st1.data .rcx = BitVec.ofNat 64 1 := reg_of hm1 cx1
    refine cb_ab hc hpre hA.toCB (lim := [(0, 0, 8)]) (by decide) hf1 hk1 hm1.df hsp1 hdi1
      ((reg_of hm1 r141).trans ((eval_ptr rfl 496).trans hr14.symm)) hA.fs (pend_ok m _) hpc1
      fun st2 hpc2 hC2 hfs2 hsv2 hkw => .done _ (.inr ⟨ht, hC2, hpc2, hA.lt2, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [← r0_fa m (o := 8) rfl, hkw 16 (by decide) (by decide), lim_word hf1 (by omega) (by decide) (by decide),
        r0_fa m rfl]
      exact hA.w8
    · rw [← r0_fa m (o := 0) rfl, hkw 8 (by decide) (by decide), lim_word hf1 (by omega) (by decide) (by decide),
        r0_fa m rfl]
      exact hA.w0
    · rw [hsv2.1 .r13 rfl, reg_of hm1 r131]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 40) = _
      rw [hA.rbx]
      simp only [BinOp.apply, low_W64, ext_W64, cla]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 40 * (2 * i + j + 1) = 40 * (2 * i + j) + 40 by omega]
    · rw [hsv2.1 .r12 rfl, reg_all hm1 k1 (by simp)]; exact hA.r12
    · rw [hsv2.1 .r15 rfl, reg_all hm1 k1 (by simp)]; exact hA.r15
    · rw [hsi1, hdx1, hcx1, obs_w128, ← obsAll_snoc, ← inOf_val] at hfs2
      rw [ht, ← hpre.ptLen _ hcl, ← pt_len m, List.take_length] at hfs2
      rw [clTo_succ, ← List.append_assoc, ← List.append_assoc]
      exact hfs2

end

end

end X86.Pilot.ADChild
