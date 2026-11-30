module

public import X86.Pilot.ADChild0
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s children: the public input

From the children's loop head (77): child `i`'s index stored at 8, its public input's two elements absorbed (`step77`
to 93, `step93` to 98).
-/

namespace X86.Pilot.ADChild

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims
open X86.Pilot.SampleVecModel

@[expose] public section

theorem shl5 (i : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * i) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 5) = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

/-- The child's claims left, two. -/
theorem r13_eval [Labels] (E : Env) {n i : Nat} (hn : E.load 0 1016 8 = BitVec.ofNat 64 n)
    (ha : E.regs .rax = BitVec.ofNat 64 i) (h : 2 * i + 2 ≤ n) (h64 : n < 2 ^ 64) :
    r13S.eval E = BitVec.ofNat 64 2 := by
  have e : BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 i)) =
      BitVec.ofNat 64 (n - 2 * i) := by
    rw [addN, subN (by omega)]
    congr 1
    omega
  simp only [r13S, Sym.eval, SBool.eval, hn, ha, e, ultN, BitVec.toNat_ofNat]
  rw [ite_eq_left (by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega)]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [AllocModel] in
theorem inOf_pi (m : MachineData) (i h : Nat) :
    (inOf m).pi i h = word128 m.dmem (piP m + BitVec.ofNat 64 (32 * i + 16 * h)) := by simp only [inOf]

/-- Child `i`'s public input. -/
theorem pi_part (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {i : Nat} (hi : i < npi m) {n : Nat}
    (hn : n ≤ 32) (h0 : n ≠ 0) : RoPart m st.data.dmem (piP m + BitVec.ofNat 64 (32 * i)) n := by
  have hr : (piP m, 32 * npi m) ∈ roL m := by simp [roL]
  have hN := (hpre.roMap _ hr).2
  unfold NoWrap at hN
  dsimp only at hN
  refine ro_part hpre hB hr ?_ ?_ h0 <;> dsimp only <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega

omit [XHost] [AllocModel] in
/-- A word of region 0 a walk's frame misses. -/
theorem lim_word {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (InLim m lim)) {o : Nat}
    (hr : (R0 m).toNat + 1032 ≤ 2 ^ 64) (ho : o + 8 ≤ 1032)
    (hl : lim.all (fun p => decide (p.2.2 ≤ o ∨ o + 8 ≤ p.2.1)) = true) :
    word d' (R0 m + BitVec.ofNat 64 o) = word d (R0 m + BitVec.ofNat 64 o) :=
  keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q ⟨p, hp, a, b⟩ => by
    have := of_decide_eq_true (List.all_eq_true.mp hl p hp)
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- After the public input's first element (93). -/
structure A93 (k K : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop extends CB K m i st where
  pc : st.pc = Host.addrOf (k + 93)
  w8 : word st.data.dmem (fa m 8) = BitVec.ofNat 64 i
  rbx : st.data.regs.get64 .rbx = piP m
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (32 * i)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (2 * i)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 2
  fs : FsAt m st.data.dmem (obsAll (f0 (inOf m)) (cellsTo (inOf m) i ++ [(inOf m).pi i 0]))

/-- **The public input's first element** (77 to 93). -/
theorem step77 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {i : Nat} {st : MachineState}
    (hA : C1 k K m i st) : Eventually stepX (A93 k K m i) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  have hC := cb_of hA
  have hR := r0_map hpre hA.bd.ko
  have hP := pi_part hpre hA.bd hA.lt (n := 16) (by decide) (by decide)
  let E := Env.ofMachine st.data [(R0 m, 1032), (piP m + BitVec.ofNat 64 (32 * i), 16)] (fun _ => 0)
    (Host.addrOf (k + 93)).toBitVec
  have hwf : E.WF := by env_with [hR, ⟨hP.map, hP.nw⟩] [hP.r0]
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 496 := hA.r14.trans (r0_fa m rfl).symm
  have hpi : word st.data.dmem (fa m 16) = piP m := hA.ws (16, piP m) (by simp)
  have hax : E.regs .rax = BitVec.ofNat 64 i := hA.rax
  have hl24 : E.load 0 24 8 = piP m := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 16) rfl, hpi]
  have halias : (Sym.bin .add .W64 (.load 0 24 8) (.bin .shl .W64 (.reg .rax) (.lit 5))).eval E =
      E.base 1 + BitVec.ofInt 64 0 := by
    refine Eq.trans ?_ (ptr0 (env := E) (r := 1) rfl).symm
    show BinOp.apply .add .W64 (E.load 0 24 8) (BinOp.apply .shl .W64 (E.regs .rax) (BitVec.ofNat 64 5)) = _
    rw [hl24, hax, shl5]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hm : Match E S77 st.data := by
    match_with using [S77] [hrsp, hr14] []
    all_goals exact halias
  ok_split w77_ok with k77 hbx hcx hdx hsi hdi hbp hsp hr12 h14 h15 r0 w16 hww hrg
  ok_split w77_r13 with h13
  walk_open hp w77 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8), (0, 16, 24)]) :=
    frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 488 := (reg_of hm1 hdi).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
  have hw8 : word st1.data.dmem (R0 m + BitVec.ofNat 64 16) = BitVec.ofNat 64 i := by
    rw [hm1.word hwf (r := 0) (sz' := 1032) (by rw [hrg]; rfl) rfl (by decide), w16]
    exact hax
  have hsi1 : reg st1.data .rsi = word m.dmem (piP m + BitVec.ofNat 64 (32 * i)) :=
      (reg_of hm1 hsi).trans (by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl hP.map (by decide), hP.word (o := 0) (by decide), BitVec.add_zero])
  have hdx1 : reg st1.data .rdx = word m.dmem (piP m + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 8) :=
      (reg_of hm1 hdx).trans (by
    show E.load 1 8 8 = _
    rw [load_eq (r := 1) rfl hP.map (by decide), hP.word (o := 8) (by decide)])
  have hcx1 : reg st1.data .rcx = BitVec.ofNat 64 1 := reg_of hm1 hcx
  refine cb_ab hc hpre hC (lim := [(0, 0, 8), (0, 16, 24)]) (by decide) hf1 hk1 hm1.df hsp1 hdi1
    ((reg_of hm1 h14).trans ((eval_ptr rfl 496).trans hr14.symm)) hA.fs (pend_ok m _) hpc1
    fun st2 hpc2 hC2 hfs2 hsv2 hkw => .done _ ⟨hC2, hpc2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← r0_fa m (o := 8) rfl, hkw 16 (by decide) (by decide), hw8]
  · rw [hsv2.1 .rbx rfl, reg_of hm1 hbx]
    exact hl24
  · rw [hsv2.1 .r15 rfl, reg_of hm1 h15]
    show BinOp.apply .shl .W64 (E.regs .rax) (BitVec.ofNat 64 5) = _
    rw [hax, shl5]
  · rw [hsv2.1 .rbp rfl, reg_of hm1 hbp]
    show BinOp.apply .add .W64 (E.regs .rax) (E.regs .rax) = _
    rw [hax, addN, show i + i = 2 * i by omega]
  · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]
    have := hpre.c2
    have := hA.lt
    exact r13_eval E (nc_load hpre hA.bd (ret := (Host.addrOf (k + 93)).toBitVec)) hax (by omega) (nc_lt m)
  · rw [hsi1, hdx1, hcx1, obs_w128, ← obsAll_snoc] at hfs2
    rw [inOf_pi, Nat.mul_zero, Nat.add_zero]
    exact hfs2

/-- After the public input (98). -/
structure A98 (k K : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop extends CB K m i st where
  pc : st.pc = Host.addrOf (k + 98)
  w8 : word st.data.dmem (fa m 8) = BitVec.ofNat 64 i
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (2 * i)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 2
  fs : FsAt m st.data.dmem (obsAll (f0 (inOf m)) (cellsTo (inOf m) i ++ [(inOf m).pi i 0, (inOf m).pi i 1]))

/-- **The public input's second element** (93 to 98). -/
theorem step93 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {i : Nat} {st : MachineState}
    (hA : A93 k K m i st) : Eventually stepX (A98 k K m i) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  have hP := pi_part hpre hA.bd hA.lt (n := 32) (by decide) (by decide)
  let E := Env.ofMachine st.data [(R0 m, 1032), (piP m + BitVec.ofNat 64 (32 * i), 32)] (fun _ => 0)
    (Host.addrOf (k + 98)).toBitVec
  have hwf : E.WF := by env_with [hR, ⟨hP.map, hP.nw⟩] [hP.r0]
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 496 := hA.r14.trans (r0_fa m rfl).symm
  have halias : (Sym.bin .add .W64 (.reg .rbx) (.reg .r15)).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    refine Eq.trans ?_ (ptr0 (env := E) (r := 1) rfl).symm
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r15) = _
    rw [hA.rbx, hA.r15]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hm : Match E S93 st.data := by
    match_with using [S93] [hrsp, hr14] []
    all_goals exact halias
  ok_split w93_ok with k93 hcx hdx hsi hdi hsp h14 r0 hww hrg
  walk_open hp w93 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 488 := (reg_of hm1 hdi).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
  have hb16 : piP m + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 16 = piP m + BitVec.ofNat 64 (32 * i + 16) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsi1 : reg st1.data .rsi = word m.dmem (piP m + BitVec.ofNat 64 (32 * i + 16)) :=
      (reg_of hm1 hsi).trans (by
    show E.load 1 16 8 = _
    rw [load_eq (r := 1) rfl hP.map (by decide), hP.word (o := 16) (by decide), hb16])
  have hdx1 : reg st1.data .rdx = word m.dmem (piP m + BitVec.ofNat 64 (32 * i + 16) + BitVec.ofNat 64 8) :=
      (reg_of hm1 hdx).trans (by
    show E.load 1 24 8 = _
    rw [load_eq (r := 1) rfl hP.map (by decide), hP.word (o := 24) (by decide), BitVec.add_assoc,
      ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc])
  have hcx1 : reg st1.data .rcx = BitVec.ofNat 64 1 := reg_of hm1 hcx
  refine cb_ab hc hpre hA.toCB (lim := [(0, 0, 8)]) (by decide) hf1 hk1 hm1.df hsp1 hdi1
    ((reg_of hm1 h14).trans ((eval_ptr rfl 496).trans hr14.symm)) hA.fs (pend_ok m _) hpc1
    fun st2 hpc2 hC2 hfs2 hsv2 hkw => .done _ ⟨hC2, hpc2, ?_, ?_, ?_, ?_⟩
  · rw [← r0_fa m (o := 8) rfl, hkw 16 (by decide) (by decide), lim_word hf1 (by omega) (by decide) (by decide),
      r0_fa m rfl]
    exact hA.w8
  · rw [hsv2.1 .rbp rfl, reg_all hm1 k93 (by simp)]
    exact hA.rbp
  · rw [hsv2.1 .r13 rfl, reg_all hm1 k93 (by simp)]
    exact hA.r13
  · rw [hsi1, hdx1, hcx1, obs_w128, ← obsAll_snoc] at hfs2
    rw [show [(inOf m).pi i 0, (inOf m).pi i 1] = [(inOf m).pi i 0] ++ [(inOf m).pi i 1] from rfl,
      ← List.append_assoc, inOf_pi m i 1, Nat.mul_one]
    exact hfs2

end

end

end X86.Pilot.ADChild
