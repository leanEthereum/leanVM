module

public import X86.Pilot.PSumStep
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# `sumcheck::product_sumcheck`: the chunks' count (32 to 62, or to 142)

`a.len / (2 width)` and `b.len / (2 width)` by two `DIV`s (`w32`, the first at 38, `w39`, the second at 42, `w43`),
their minimum `nch` to frame 96; no chunk: the sums zero, at 142; else the cursors at chunk 0, at 62. One environment
for the three walks: the stack, `a`'s header (1), `b`'s (2).
-/

namespace X86.Pilot.PSumHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumChunk X86.Pilot.PSumStep X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.ADCallees (blkR)

@[expose] public section

/-- Two ranges of a separated list, the first before the second. -/
theorem sep_at {l : List (BitVec 64 × Nat)} (h : X86.Pilot.ADCallees.Sep l) {i j : Nat} (hij : i < j)
    {a b : BitVec 64 × Nat} (ha : l[i]? = some a) (hb : l[j]? = some b) :
    a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2 := by
  unfold X86.Pilot.ADCallees.Sep at h
  rw [List.pairwise_iff_getElem] at h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact h i j hi hj hij

theorem add_ev (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- `DIV` at 64 bits. -/
theorem udiv_eval (x y : BitVec 64) : BinOp.apply .udiv .W64 x y = x / y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- The smaller quotient. -/
theorem qmin {x y d : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hd : d < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 x / BitVec.ofNat 64 d) (BitVec.ofNat 64 y / BitVec.ofNat 64 d)
      then BitVec.ofNat 64 x / BitVec.ofNat 64 d else BitVec.ofNat 64 y / BitVec.ofNat 64 d) =
      BitVec.ofNat 64 (min (x / d) (y / d)) := by
  have ha : (BitVec.ofNat 64 x / BitVec.ofNat 64 d).toNat = x / d := by
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hd]
  have hb : (BitVec.ofNat 64 y / BitVec.ofNat 64 d).toNat = y / d := by
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hd]
  have hxd : x / d ≤ x := Nat.div_le_self _ _
  have hyd : y / d ≤ y := Nat.div_le_self _ _
  have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 x / BitVec.ofNat 64 d) (BitVec.ofNat 64 y / BitVec.ofNat 64 d) =
      decide (x / d < y / d) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, ha, hb]
  rw [hc]
  apply BitVec.eq_of_toNat_eq
  by_cases h : x / d < y / d
  · simp only [h, decide_true, ite_true, ha, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, hb, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

section
variable [AllocModel] [XHost]

/-- The head's environment: the stack, `a`'s header, `b`'s. -/
abbrev EH (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(r0 m, 232), (aV m, 24), (bV m, 24)] (fun _ => 0) 0

/-- The stack, the two headers: apart. -/
theorem sep3 {m : MachineData} (hpre : Pre m) :
    Apart (Stack m).1 (Stack m).2 (aV m) 24 ∧ Apart (Stack m).1 (Stack m).2 (bV m) 24 ∧ Apart (aV m) 24 (bV m) 24 := by
  have hs := hpre.sep
  have hn : (Stack m).2 ≠ 0 := by simp [Stack]
  have h24 : (24 : Nat) ≠ 0 := by decide
  exact ⟨sep_at hs (i := 0) (j := 3) (by decide) rfl rfl hn h24, sep_at hs (i := 0) (j := 4) (by decide) rfl rfl hn h24,
    sep_at hs (i := 3) (j := 4) (by decide) rfl rfl h24 h24⟩

theorem eh_wf {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) : (EH m st).WF := by
  obtain ⟨hsp, hhi, -, hr, hs, hsz, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  obtain ⟨a1, a2, a3⟩ := sep3 hpre
  unfold Apart at a1 a2 a3
  rw [hs, hsz] at a1 a2
  have hw := hpre.wMap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
  obtain ⟨-, -, ⟨aM, aN⟩, ⟨bM, bN⟩⟩ := hw
  refine Env.wf_of ⟨r0_ok hpre bd, ⟨mapped_wr hpre bd (r := (aV m, 24)) (by simp [wrL]) aM, aN⟩,
    ⟨mapped_wr hpre bd (r := (bV m, 24)) (by simp [wrL]) bM, bN⟩, trivial⟩ ?_
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · show Apart (r0 m) 232 (aV m) 24; unfold Apart; rw [hr]; omega
    · show Apart (r0 m) 232 (bV m) 24; unfold Apart; rw [hr]; omega
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact a3
  · intro e he
    cases he

/-- **The chunks' count.** -/
theorem headOk {k : Nat} (hp : Placed code k) : HeadOk k := by
  intro m g st hpre hA
  have bd := hA.rd.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, -⟩ := geo hpre
  have hwf := eh_wf hpre bd
  have hsp : rspOf st.data = r0 m + BitVec.ofNat 64 16 := bd.rsp.trans (b_r0 m)
  have hm0 : Match (EH m st) (init [232, 24, 24] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hm : Match (EH m st) S32 st.data :=
    (((hm0.withAlign (r := 0) (k := 4) (r0_al hpre)).withAlias (x := .reg .r13) (r := 1) (o := 0)
      (by rw [Env.base_eq (r := 1) rfl]; show reg st.data .r13 = _; rw [hA.r13]; simp)).withAlias
      (x := .reg .rbx) (r := 2) (o := 0)
      (by rw [Env.base_eq (r := 2) rfl]; show reg st.data .rbx = _; rw [hA.rbx]; simp)).withVReg .mm7
      (hA.v7.trans (LayerMulAdd.tV_val _).symm)
  -- the values
  have hw1 := hpre.w1
  have hw32 := hpre.w32
  have h2w : (EH m st).load 0 56 8 = BitVec.ofNat 64 (2 * wOf m) := by
    rw [load_eq (r := 0) rfl (r0_ok hpre bd).1 (by decide), show (56 : Nat) = 40 + 16 from rfl, r0_add]
    exact bd.ws (40, _) (List.mem_append_right _ (by simp only [rWs, List.mem_cons]; exact .inr (.inl rfl)))
  have hbM : Mapped st.data.dmem (bV m) 24 :=
    mapped_wr hpre bd (r := (bV m, 24)) (by simp [wrL]) (hpre.wMap (bV m, 24) (by simp)).1
  have hlb : (EH m st).load 2 16 8 = BitVec.ofNat 64 g.b.length := by
    rw [load_eq (r := 2) rfl hbM (by decide), ← hA.rd.eb]
    simp only [vecP, elP, List.length_map, List.length_range, lenAt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hla : g.a.length < 2 ^ 64 := by
    rw [← hA.rd.ea]; simp only [vecP, elP, List.length_map, List.length_range, lenAt]; exact BitVec.isLt _
  have hlbn : g.b.length < 2 ^ 64 := by
    rw [← hA.rd.eb]; simp only [vecP, elP, List.length_map, List.length_range, lenAt]; exact BitVec.isLt _
  have hqM : qM.eval (EH m st) = BitVec.ofNat 64 (nch m g) := by
    show (if CmpOp.apply .ult .W64 (BinOp.apply .udiv .W64 (reg st.data .rax) ((EH m st).load 0 56 8))
      (BinOp.apply .udiv .W64 ((EH m st).load 2 16 8) ((EH m st).load 0 56 8))
      then BinOp.apply .udiv .W64 (reg st.data .rax) ((EH m st).load 0 56 8)
      else BinOp.apply .udiv .W64 ((EH m st).load 2 16 8) ((EH m st).load 0 56 8)) = _
    rw [udiv_eval, udiv_eval, hA.rax, h2w, hlb]
    exact qmin hla hlbn (by omega)
  ok_split w32_ok with hcs hk hcx hdx hdi hsp1 h8 h9 hv7 hmem hr
  ok_split div_dx with d1 d2 d3 d4
  refine walk_then hp w32 hwf (by walk_ret) hA.pc hm ⟨fun ⟨q1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp w32_d
  have hdp : (divD .W64 .r9 :: code.drop 39).IsInfixAt Host.prog (k + 38) :=
    List.IsInfixAt.trans (show (divD .W64 .r9 :: code.drop 39).IsInfixAt code 38 from
      ⟨[], by rw [List.append_nil]; exact (by decide +kernel : code.drop 38 = divD .W64 .r9 :: code.drop 39).symm⟩)
      hp.1 (List.cons_ne_nil _ _)
  have hnz : ∀ (q : MachineData) (S : SState), Match (EH m st) S q → S.getR (.low .r9 .W64) = some (.load 0 56 8) →
      (q.regs.get (.low .r9 .W64)).toNat ≠ 0 := fun q S hq h => by
    rw [hq.getR h]
    show ((EH m st).load 0 56 8).toNat ≠ 0
    rw [h2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' (by rw [hm1.getR d1]; rfl) (hnz _ _ hm1 d2))
    fun st2 ⟨hm2, hpc2⟩ => ?_
  have hst : S39 = S' := by rw [S39, l32, hS']; rfl
  subst hst
  refine walk_then hp w39 hwf (by walk_ret) hpc2 hm2 ⟨fun ⟨q3, pc3⟩ ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc3
  subst hpc3
  obtain ⟨S'', hS''⟩ := Option.isSome_iff_exists.mp w39_d
  have hdp2 : (divD .W64 .r9 :: code.drop 43).IsInfixAt Host.prog (k + 42) :=
    List.IsInfixAt.trans (show (divD .W64 .r9 :: code.drop 43).IsInfixAt code 42 from
      ⟨[], by rw [List.append_nil]; exact (by decide +kernel : code.drop 42 = divD .W64 .r9 :: code.drop 43).symm⟩)
      hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (div_ok rfl hdp2 hwf hm3 hS'' (by rw [hm3.getR d3]; rfl) (hnz _ _ hm3 d4))
    fun st4 ⟨hm4, hpc4⟩ => ?_
  have hst : S43 = S'' := by rw [S43, l39, hS'']; rfl
  subst hst
  ok_split w43_ok with k0 a0 b0 c0 x0 sp0 r12a w0 ww0 rg0 k1 a1 b1 c1 x1 si1 di1 sp1 r81 r91 r121 v71 w1 ww1 rg1
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at k0 k1
  obtain ⟨-, -, -, -, k014, -⟩ := k0
  obtain ⟨-, -, -, -, k114, -⟩ := k1
  -- what both leaves keep
  have post : ∀ (S : SState) (st5 : MachineState), Match (EH m st) S st5.data →
      S.reg .rsp = some (.ptr 0 16) → S.reg .r14 = some (.reg .r14) → writesWithin S [(0, 112, 120)] = true →
      loadSym S.mem 0 112 8 = qM → S.regions = [232, 24, 24] →
      Rd m g st5 ∧ Tr m st5.data.dmem (restG m g) (2 * g.pt.length) ∧
        word st5.data.dmem (fa m 96) = BitVec.ofNat 64 (nch m g) ∧
        ptrAt st5.data.dmem (aV m) = ptrAt st.data.dmem (aV m) ∧
        ptrAt st5.data.dmem (bV m) = ptrAt st.data.dmem (bV m) := by
    intro S st5 hm5 hsp5 h145 hww5 hw5 hr5
    have hf : SameOutside st.data.dmem st5.data.dmem (Scr m) :=
      (hm5.sameOutside_range hwf hww5 (r := 0) (sz := 232) (lo := 112) (hi := 120) rfl
        ((r0_ok hpre bd).2.mono (by decide)) (by simp [List.all_cons])).mono fun _ hq =>
        scr_r0 hpre (.inr ⟨by decide, by decide, by decide⟩) hq
    have hrsp : rspOf st5.data = B m := (hm5.regs .rsp _ hsp5).trans ((eval_ptr rfl 16).trans (b_r0 m).symm)
    obtain ⟨hrd, htr⟩ := hA.rd.keep hpre (inStk_scr hpre) hA.tr hf (hm5.kept hwf) hrsp (hm5.df.trans bd.df)
      ((hm5.regs .r14 _ h145).trans hA.rd.r14)
    have hh := (inStk_scr hpre).hdr hpre
    refine ⟨hrd, htr, ?_, (hdr_keep hf (hh _ (by simp [vs0]))).2.1, (hdr_keep hf (hh _ (by simp [vs0]))).2.1⟩
    have := hm5.word hwf (r := 0) (sz := 232) (o := 112) (by rw [hr5]; rfl) rfl (by decide)
    rw [hw5, hqM, r0_add] at this
    exact this
  have hcond : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (qM.eval (EH m st)) (qM.eval (EH m st)))
      (BitVec.ofNat 64 0) = decide (nch m g = 0) := by
    have hn : nch m g < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_left _ _) (Nat.div_le_self _ _)) hla
    rw [hqM]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    by_cases h0 : nch m g = 0
    · simp [h0]
    · simp only [h0, decide_false]
      refine decide_eq_false fun h => h0 ?_
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  refine walk_then hp w43 hwf (by walk_ret) hpc4 hm4 ⟨fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (.inr ?_),
    fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (.inl ?_), trivial⟩
  · -- no chunk: the sums zero
    have h0 : nch m g = 0 := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (qM.eval (EH m st)) (qM.eval (EH m st)))
        (BitVec.ofNat 64 0) = true := hc5.1
      rw [hcond] at h
      exact of_decide_eq_true h
    obtain ⟨hrd, htr, -, -, -⟩ := post _ st5 hm5 sp0 k014 ww0 w0 rg0
    have hsm : sm m g = (z0, z0) := by
      unfold sm sums lows
      rw [show min (g.a.length / (2 * wOf m)) (g.b.length / (2 * wOf m)) = 0 from h0]
      rfl
    refine ⟨hpc5, hrd, htr, ?_⟩
    rw [hsm]
    exact ⟨reg_of hm5 x0, reg_of hm5 c0, reg_of hm5 r12a, reg_of hm5 b0⟩
  · -- the cursors at chunk 0
    have h0 : nch m g ≠ 0 := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (qM.eval (EH m st)) (qM.eval (EH m st)))
        (BitVec.ofNat 64 0) = false := hc5.1
      rw [hcond] at h
      exact of_decide_eq_false h
    obtain ⟨hrd, htr, h96, hpa, hpb⟩ := post _ st5 hm5 sp1 k114 ww1 w1 rg1
    have hl1 : (EH m st).load 1 8 8 = ptrAt st.data.dmem (aV m) :=
      load_eq (r := 1) rfl (mapped_wr hpre bd (r := (aV m, 24)) (by simp [wrL])
        (hpre.wMap (aV m, 24) (by simp)).1) (by decide)
    have hl2 : (EH m st).load 2 8 8 = ptrAt st.data.dmem (bV m) := load_eq (r := 2) rfl hbM (by decide)
    have h14 : reg st.data .r14 = BitVec.ofNat 64 (16 * wOf m) := hA.rd.r14
    have e8 : ∀ p : BitVec 64, BitVec.ofNat 64 8 + p = p + BitVec.ofNat 64 (32 * wOf m * 0 + 8) := fun p => by
      rw [Nat.mul_zero, Nat.zero_add, BitVec.add_comm]
    have e16 : ∀ p : BitVec 64, p + (BitVec.ofNat 64 (16 * wOf m) + BitVec.ofNat 64 8) =
        p + BitVec.ofNat 64 (32 * wOf m * 0 + 16 * wOf m + 8) := fun p => by
      rw [← BitVec.ofNat_add, Nat.mul_zero, Nat.zero_add]
    refine ⟨hpc5, hrd, htr, Nat.pos_of_ne_zero h0, reg_of hm5 a1, ⟨?_, ?_, ?_, ?_⟩, ?_, h96,
      (hm5.vregs .mm7 _ v71).trans (LayerMulAdd.tV_val _)⟩
    · refine (reg_of hm5 di1).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) ((EH m st).load 1 8 8) = _
      rw [add_ev, hl1, hpa, e8]
    · refine (reg_of hm5 r81).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) ((EH m st).load 2 8 8) = _
      rw [add_ev, hl2, hpb, e8]
    · refine (reg_of hm5 r91).trans ?_
      show BinOp.apply .add .W64 ((EH m st).load 1 8 8) (BinOp.apply .add .W64 (reg st.data .r14)
        (BitVec.ofNat 64 8)) = _
      rw [add_ev, add_ev, hl1, hpa, h14, e16]
    · refine (reg_of hm5 si1).trans ?_
      show BinOp.apply .add .W64 ((EH m st).load 2 8 8) (BinOp.apply .add .W64 (reg st.data .r14)
        (BitVec.ofNat 64 8)) = _
      rw [add_ev, add_ev, hl2, hpb, h14, e16]
    · rw [Nat.zero_mul]
      exact ⟨reg_of hm5 x1, reg_of hm5 c1, reg_of hm5 r121, reg_of hm5 b1⟩

end

end

end X86.Pilot.PSumHead
