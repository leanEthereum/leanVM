module

public import X86.Pilot.NC35FinS649c
import all X86.Pilot.NC35FinWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): a claim's range and its `dot`

Past the range's `max` and `min` (664, `C664`): an empty range skips the claim (to 649, 633 or 702); else the range
inside the claim's `gamma` and the task's blocks (the three `ud2`s refuted), `dot(gamma[rs..re], q[..])`, back at
684 (`step664`). The claim walks' regions (`R4`), their environment (`env4`) and `Match` (`m649`, `m659`); `dot`'s
precondition (`pre664`) and its result as the model's (`val664`).
-/

namespace X86.Pilot.NC35FinS649b

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinKit2
open X86.Pilot.NC35FinWalks X86.Pilot.NC35FinS649c

@[expose] public section

/-- `dot`'s label. -/
def dotL : Label := X86.Code.F.Field_dot.sym

/-- The claim walks' regions: the frame, the claim's index, `Terms`, the claim. -/
def R4 (m : MachineData) (p i : Nat) : List (BitVec 64 × Nat) :=
  [(F m, 5920), (pcP m p + BitVec.ofNat 64 (8 * i), 8), (tmP m, 72), (cla m (pcl m p i), 40)]

/-- A claim with an empty range: the next claim, pattern or the end; past a nonempty one, the call. -/
def sk664 (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 32) && kps S [.rbx, .rbp, .r8, .r9, .r10, .r13, .r15] &&
    S.reg .r14 == some (.bin .add .W64 (.lit 8) (.reg .r14)) && S.mem == [] && S.regions == [5920, 8, 72, 40]

theorem w664_ok : (sk664 w664.S0 && sk664 w664.S1 &&
    w664.S1.reg .rax == some (.bin .add .W64 (.load 0 288 8) (.lit 1)) &&
    w664.S5.reg .rsp == some (.ptr 0 24) && kps w664.S5 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    w664.S5.reg .rdi == some (.bin .add .W64 (.load 3 8 8) (.bin .shl .W64 (.reg .rdi) (.lit 4))) &&
    w664.S5.reg .rsi == some (.bin .sub .W64 (.reg .rax) (.reg .rdi)) &&
    w664.S5.reg .rdx == some (.bin .add .W64 (.load 0 128 8)
      (.bin .shl .W64 (.bin .sub .W64 (.reg .rdi) (.reg .r10)) (.lit 4))) &&
    w664.S5.reg .rcx == some (.bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.reg .r10))
      (.bin .sub .W64 (.reg .rdi) (.reg .r10))) &&
    writesWithin w664.S5 [(0, 24, 32)] && w664.S5.regions == [5920, 8, 72, 40]) = true := by
  decide +kernel

theorem rr_facts (m : MachineData) (t c : Nat) : bS m t ≤ rsOf m t c ∧ cS m c ≤ rsOf m t c ∧
    (rsOf m t c = cS m c ∨ rsOf m t c = bS m t) ∧ reOf m t c ≤ cE m c ∧ reOf m t c ≤ bE m t ∧
    (reOf m t c = cE m c ∨ reOf m t c = bE m t) := by
  unfold rsOf reOf; omega

theorem add3 (a : BitVec 64) (x y z w : Nat) (h : x + y + z = w) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y + BitVec.ofNat 64 z = a + BitVec.ofNat 64 w := by
  rw [add_off, add_off, ← h, Nat.add_assoc]

variable [AllocModel] [XHost]

/-- **The claim walks' environment** and its loads: the claim's index, `Terms`, the claim, at the entry's values. -/
theorem env4 {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hB : Body m t d0 A st) {p i : Nat} (hlt : p < paN m) (hi : i < pcN m p) (ret : BitVec 64) :
    (Env.ofMachine st.data (R4 m p i) (fun _ => 0) ret).WF ∧
    (Env.ofMachine st.data (R4 m p i) (fun _ => 0) ret).load 1 0 8 = BitVec.ofNat 64 (pcl m p i) ∧
    (∀ j, j + 8 ≤ 72 → (Env.ofMachine st.data (R4 m p i) (fun _ => 0) ret).load 2 j 8 = ew m (tmP m) j) ∧
    (∀ j, j + 8 ≤ 40 →
      (Env.ofMachine st.data (R4 m p i) (fun _ => 0) ret).load 3 j 8 = ew m (cla m (pcl m p i)) j) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hk : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have hcl := hP.pcl p hlt i hi
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmC, hnC⟩ := ro_map hP (o := .pcl p) hlt hk
  obtain ⟨hmT, hnT⟩ := ro_map hP (o := .terms) trivial hk
  obtain ⟨hmL, hnL⟩ := ro_map hP (o := .claims) trivial hk
  have pC : 0 < (oAt m (.pcl p)).2 := (by simp only [oAt]; omega_only [hi])
  have pL : 0 < (oAt m .claims).2 := (by simp only [oAt]; omega_only [hcl])
  have zC := (hP.ro (.pcl p) hlt pC).2.2.1
  have zT := (hP.ro .terms trivial).2.2.1
  have zL := (hP.ro .claims trivial pL).2.2.1
  have aCT := hP.ap (.pcl p) .terms hlt trivial (by intro h; cases h) pC
  have aCL := hP.ap (.pcl p) .claims hlt trivial (by intro h; cases h) pC pL
  have aTL := hP.ap .terms .claims trivial trivial (by decide) (hp' := pL)
  dsimp only [oAt] at hmC hnC hmT hnT hmL hnL zC zT zL aCT aCL aTL
  unfold Apart at zC zT zL aCT aCL aTL
  unfold NoWrap at hnC hnL
  have hpt : (pcP m p + BitVec.ofNat 64 (8 * i)).toNat = (pcP m p).toNat + 8 * i :=
    toNat_add_ofNat _ _ (by omega_only [hnC, hi])
  have hct : (cla m (pcl m p i)).toNat = (clP m).toNat + 40 * pcl m p i :=
    toNat_add_ofNat _ _ (by omega_only [hnL, hcl])
  have hm1 : Mapped st.data.dmem (pcP m p + BitVec.ofNat 64 (8 * i)) 8 :=
    mapped_sub hmC hnC (by omega_only [hpt]) (by omega_only [hpt, hi])
  have hn1 : NoWrap (pcP m p + BitVec.ofNat 64 (8 * i)) 8 := by unfold NoWrap; omega_only [hpt, hnC, hi]
  have hm3 : Mapped st.data.dmem (cla m (pcl m p i)) 40 :=
    mapped_sub hmL hnL (by omega_only [hct]) (by omega_only [hct, hcl])
  have hn3 : NoWrap (cla m (pcl m p i)) 40 := by unfold NoWrap; omega_only [hct, hnL, hcl]
  refine ⟨by env_with [⟨hmF, hnF⟩, ⟨hm1, hn1⟩, ⟨hmT, hnT⟩, ⟨hm3, hn3⟩]
      [zC, zT, zL, aCT, aCL, aTL, hpt, hct, hi, hcl, f1, f2, g0, g1] using [R4], ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [load_eq (r := 1) rfl hm1 (by decide), add_ofNat_zero]
    have := ro_word hpre hP (o := .pcl p) hlt hB.k0 hB.hi hB.h0 hB.fr (j := 8 * i)
      (by dsimp only [oAt]; omega_only [hi])
    dsimp only [oAt] at this
    rw [this]
    exact toN _
  · rw [load_eq (r := 2) rfl hmT hj]
    exact ro_word hpre hP (o := .terms) trivial hB.k0 hB.hi hB.h0 hB.fr hj
  · rw [load_eq (r := 3) rfl hm3 hj]
    have := ro_word hpre hP (o := .claims) trivial hB.k0 hB.hi hB.h0 hB.fr (j := 40 * pcl m p i + j)
      (by dsimp only [oAt]; omega_only [hj, hcl])
    dsimp only [oAt] at this
    unfold ew cla
    rw [add_off, this]

/-- **`Match` at a claim's head** (649). -/
theorem m649 {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hB : Body m t d0 A st) {p i : Nat} (hlt : p < paN m) (hi : i < pcN m p) (ret : BitVec 64)
    (h8 : st.data.regs.get64 .r8 = tmP m) (h13 : st.data.regs.get64 .r13 = pcP m p)
    (h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 * i)) :
    Match (Env.ofMachine st.data (R4 m p i) (fun _ => 0) ret) S649 st.data := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  obtain ⟨-, l1, l2, -⟩ := env4 hpre hP hB hlt hi ret
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have h0 : Match (Env.ofMachine st.data (R4 m p i) (fun _ => 0) ret)
      ((init [5920, 8, 72, 40] [(.rsp, .ptr 0 32)]).withAlign 0 5) st.data := by
    match_with [hrsp] [hal]
    exact hrsp.trans (eval_ptr rfl 32).symm
  refine ((h0.withAlias ?_).withAlias ?_).withAlias ?_
  · rw [Env.base_eq (r := 1) rfl]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .r14) = _
    rw [h13, h14]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
  · rw [Env.base_eq (r := 2) rfl]
    show st.data.regs.get64 .r8 = _
    rw [h8]
    simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
  · rw [Env.base_eq (r := 3) rfl]
    show BinOp.apply .add .W64 ((Env.ofMachine st.data (R4 m p i) (fun _ => 0) ret).load 2 8 8)
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 ((Env.ofMachine st.data (R4 m p i) (fun _ => 0) ret).load 1 0 8)
        (BinOp.apply .mul .W64 ((Env.ofMachine st.data (R4 m p i) (fun _ => 0) ret).load 1 0 8)
          (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
    rw [l2 8 (by decide), l1, mulN, addN, mulN, show (pcl m p i + pcl m p i * 4) * 8 = 40 * pcl m p i by omega]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
    rfl

/-- **`Match` past the range's `max`** (659, 664): the claim also at RCX `+ 8` RDX. -/
theorem m659 {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hB : Body m t d0 A st) {p i : Nat} (hlt : p < paN m) (hi : i < pcN m p) (ret : BitVec 64)
    (h8 : st.data.regs.get64 .r8 = tmP m) (h13 : st.data.regs.get64 .r13 = pcP m p)
    (h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 * i)) (hcx : st.data.regs.get64 .rcx = clP m)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (5 * pcl m p i)) :
    Match (Env.ofMachine st.data (R4 m p i) (fun _ => 0) ret) S659 st.data := by
  refine (m649 hpre hP hB hlt hi ret h8 h13 h14).withAlias ?_
  rw [Env.base_eq (r := 3) rfl]
  show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx)
    (BitVec.ofNat 64 8)) = _
  rw [hcx, hdx, mulN, show 5 * pcl m p i * 8 = 40 * pcl m p i by omega]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
  rfl

/-- `FB` across a walk that writes no memory. -/
theorem fb_mv {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64}
    {st st' : MachineState} (hF : FB m t d0 A rc rp st) (hd : st'.data.dmem = st.data.dmem)
    (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h15 : st'.data.regs.get64 .r15 = st.data.regs.get64 .r15) : FB m t d0 A rc rp st' :=
  fb_gen hpre hF (X := fun _ => False) (lim := []) (fun p _ => by rw [hd]) (fun _ h => h.elim) (by decide)
    (fun q h => by rw [hd]; exact h) (fun q _ => by rw [hd]) hdf hsp (hbp.trans hF.bd.rbp) (h15.trans hF.bd.r15)

/-- **Past the range's `min`** (664) for claim `i` of pattern `p`: RDI, RAX the range cut to the task's; R12 the
claim, RCX, RDX its address as `claims + 8 (5 c)`. -/
structure C664 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (p i : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 664)
  fb : FB m t d0 A rc rp st
  lt : p < paN m
  ilt : i < pcN m p
  r8 : st.data.regs.get64 .r8 = tmP m
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (bE m t)
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (bS m t)
  r13 : st.data.regs.get64 .r13 = pcP m p
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 * i)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * pcN m p)
  wc : WordsAt st.data.dmem (G m) (tbC m rp)
  wp : WordsAt st.data.dmem (G m) [(96, A.qp + BitVec.ofNat 64 (16 * (p * bL m t))), (256, BitVec.ofNat 64 p)]
  row : RowAt m st.data.dmem rp (rowPI m t (fS m t).q p i)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (pcl m p i)
  rcx : st.data.regs.get64 .rcx = clP m
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (5 * pcl m p i)
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (rsOf m t (pcl m p i))
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (reOf m t (pcl m p i))


omit [AllocModel] [XHost] in
/-- `q`'s chunks of the patterns up to `p` fit in `q`. -/
theorem nq_ge {m : MachineData} {t p : Nat} (hlt : p < paN m) : p * bL m t + bL m t ≤ nq m t := by
  have := Nat.mul_le_mul_right (bL m t) hlt
  rw [Nat.succ_mul] at this
  exact this

/-- **`dot`'s precondition** at the call (RSP 8 below `G`): `gamma[rs..re]`, `q`'s slice, 952 bytes of stack,
`field::mul`'s table, all apart. -/
theorem pre664 {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc}
    {st st1 : MachineState} (hB : Body m t d0 A st) (hk1 : Kept st.data.dmem st1.data.dmem) {p i : Nat}
    (hlt : p < paN m) (hi : i < pcN m p) (hd : rsOf m t (pcl m p i) < reOf m t (pcl m p i))
    (hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24)
    (ha : FieldDot.aP st1.data = gamP m (pcl m p i) + BitVec.ofNat 64 (16 * rsOf m t (pcl m p i)))
    (hsi : FieldDot.nOf st1.data = reOf m t (pcl m p i) - rsOf m t (pcl m p i))
    (hcx : FieldDot.mOf st1.data = reOf m t (pcl m p i) - rsOf m t (pcl m p i))
    (hb : FieldDot.bP st1.data = A.qp + BitVec.ofNat 64 (16 * (p * bL m t)) +
      BitVec.ofNat 64 (16 * (rsOf m t (pcl m p i) - bS m t))) : FieldDot.Pre st1.data := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hs := hpre.sp
  have hSl := (SA m).isLt
  have hk0 := hB.k0
  have hk : Kept m.dmem st1.data.dmem := (hk0.trans hB.kp).trans hk1
  have hH := hB.heap
  have hcl := hP.pcl p hlt i hi
  have rr := rr_facts m t (pcl m p i)
  have hgam := hP.gam _ hcl
  have hne := hP.ne t hB.lo hB.hi
  have hpb := nq_ge (t := t) hlt
  have hbl : bL m t = bE m t - bS m t := rfl
  have hqc := hH.qcap
  have hq0' : A.qc.toNat ≠ 0 := by omega_only [hqc, hpb, hbl, hne]
  have hq0 : A.qc ≠ 0 := fun e => hq0' (by rw [e]; rfl)
  have hqb := hH.qb hq0
  have hqn := hqb.nw
  unfold NoWrap at hqn
  obtain ⟨hmG, hnG⟩ := ro_map hP (o := .gamma (pcl m p i)) hcl hk
  have pG : 0 < (oAt m (.gamma (pcl m p i))).2 := (by simp only [oAt]; omega_only [rr, hd, hgam])
  have zG := (hP.ro (.gamma (pcl m p i)) hcl pG).2.2.1
  have mG0 := (hP.ro (.gamma (pcl m p i)) hcl pG).1.of_kept hk0
  dsimp only [oAt] at hmG hnG zG mG0
  have hnG' := hnG
  unfold NoWrap at hnG'
  unfold Apart at zG
  have aqZ := apart_fresh (hpre.kMap.of_kept hk0) hpre.kNw (by omega_only []) hqb.fresh hqb.nw (by omega_only [hq0'])
  have agq := apart_fresh mG0 hnG (by omega_only [rr, hd, hgam]) hqb.fresh hqb.nw (by omega_only [hq0'])
  unfold Apart at aqZ agq
  have hga : (gamP m (pcl m p i) + BitVec.ofNat 64 (16 * rsOf m t (pcl m p i))).toNat =
      (gamP m (pcl m p i)).toNat + 16 * rsOf m t (pcl m p i) :=
    toNat_add_ofNat _ _ (by omega_only [hnG', rr, hd, hgam])
  have hq1 : (A.qp + BitVec.ofNat 64 (16 * (p * bL m t))).toNat = A.qp.toNat + 16 * (p * bL m t) :=
    toNat_add_ofNat _ _ (by omega_only [hqn, hqc, hpb, hbl, hne])
  have hqa : (A.qp + BitVec.ofNat 64 (16 * (p * bL m t)) + BitVec.ofNat 64 (16 * (rsOf m t (pcl m p i) - bS m t))).toNat
      = A.qp.toNat + 16 * (p * bL m t) + 16 * (rsOf m t (pcl m p i) - bS m t) := by
    rw [toNat_add_ofNat _ _ (by rw [hq1]; omega_only [hqn, hqc, hpb, hbl, rr, hd, hne]), hq1]
  have hT : (FieldDot.T st1.data).toNat = (F m).toNat - 920 := by
    unfold FieldDot.T
    rw [BitVec.toNat_sub, hsp1, f_add hpre (by decide), BitVec.toNat_ofNat]
    omega_only [f1, f2, g0, g1]
  refine ⟨by rw [hsp1, f_add hpre (by decide)]; omega_only [f1],
    (mapped_sub hpre.kMap hpre.kNw (by rw [hT]; omega_only [f1])
      (by rw [hT]; omega_only [f1, f2, g0, g1, hs])).of_kept hk,
    by unfold NoWrap; rw [hT]; omega_only [f1, f2, hSl], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ => hsi.trans hcx.symm, (ro_map hP (o := .ft) trivial hk).1, (hP.ro .ft trivial).2.1, hP.ftAl, ?_⟩
  · rw [ha, hsi]; exact mapped_sub hmG hnG (by omega_only [hga]) (by omega_only [hga, rr, hd, hgam])
  · rw [ha, hsi]; unfold NoWrap; omega_only [hga, hnG', rr, hd, hgam]
  · rw [hb, hcx]
    exact mapped_sub (hqb.map.of_kept hk1) hqb.nw (by omega_only [hqa])
      (by omega_only [hqa, hqc, hpb, hbl, rr, hd, hne])
  · rw [hb, hcx]; unfold NoWrap; omega_only [hqa, hqn, hqc, hpb, hbl, rr, hd, hne]
  · rw [ha, hsi]; unfold Apart; rw [hga, hT]; omega_only [zG, f1, f2, g0, g1, hs, rr, hd, hgam]
  · rw [hb, hcx]; unfold Apart; rw [hqa, hT]; omega_only [aqZ, f1, f2, g0, g1, hs, hqc, hpb, hbl, rr, hd, hne]
  · rw [ha, hsi, hb, hcx]; unfold Apart; rw [hga, hqa]; omega_only [agq, rr, hd, hgam, hqc, hpb, hbl, hne]
  · have zt := (hP.ro .ft trivial).2.2.1
    dsimp only [oAt] at zt
    unfold Apart at zt ⊢
    rw [hT]
    omega_only [zt, f1, f2, g0, g1, hs]

/-- **`dot`'s result** at the call is the model's (`dv`): `gamma`'s words and the table at the entry's values, `q`'s
words the model's. -/
theorem val664 {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc}
    {st st1 : MachineState} (hB : Body m t d0 A st) {p i : Nat} (hlt : p < paN m) (hi : i < pcN m p)
    (hd : rsOf m t (pcl m p i) < reOf m t (pcl m p i)) (hfr : SameOutside d0 st1.data.dmem (W0 m d0))
    (hps : PsMem m t st1.data.dmem A (fS m t))
    (ha : FieldDot.aP st1.data = gamP m (pcl m p i) + BitVec.ofNat 64 (16 * rsOf m t (pcl m p i)))
    (hsi : FieldDot.nOf st1.data = reOf m t (pcl m p i) - rsOf m t (pcl m p i))
    (hcx : FieldDot.mOf st1.data = reOf m t (pcl m p i) - rsOf m t (pcl m p i))
    (hb : FieldDot.bP st1.data = A.qp + BitVec.ofNat 64 (16 * (p * bL m t)) +
      BitVec.ofNat 64 (16 * (rsOf m t (pcl m p i) - bS m t))) (cc : Nat) :
    FieldDot.rv st1.data cc = dv m t (fS m t).q p i cc := by
  have hcl := hP.pcl p hlt i hi
  have rr := rr_facts m t (pcl m p i)
  have hgam := hP.gam _ hcl
  have hne := hP.ne t hB.lo hB.hi
  have hpb := nq_ge (t := t) hlt
  have hbl : bL m t = bE m t - bS m t := rfl
  have hg : FieldDot.gOf st1.data = word128 m.dmem FieldMul.tableAddr := by
    have h0 := ro_word hpre hP (o := .ft) trivial hB.k0 hB.hi hB.h0 hfr (j := 0) (by show 0 + 8 ≤ 16; decide)
    have h8 := ro_word hpre hP (o := .ft) trivial hB.k0 hB.hi hB.h0 hfr (j := 8) (by show 8 + 8 ≤ 16; decide)
    dsimp only [oAt] at h0 h8
    rw [add_ofNat_zero] at h0
    unfold FieldDot.gOf word128
    rw [h0, h8]
  rw [rv_dot st1.data hsi hcx cc, hg]
  unfold dv
  refine dotW_congr _ cc (fun x hx => ?_) (fun x hx => ?_)
  · show word st1.data.dmem (FieldDot.aP st1.data + BitVec.ofNat 64 (8 * x)) = _
    rw [ha, add_off]
    exact ro_word hpre hP (o := .gamma (pcl m p i)) hcl hB.k0 hB.hi hB.h0 hfr
      (j := 16 * rsOf m t (pcl m p i) + 8 * x) (by dsimp only [oAt]; omega_only [hx, rr, hd, hgam])
  · show word st1.data.dmem (FieldDot.bP st1.data + BitVec.ofNat 64 (8 * x)) = _
    rw [hb, add3 _ _ _ _ (8 * (2 * (p * bL m t + (rsOf m t (pcl m p i) - bS m t)) + x)) (by omega)]
    exact hps.q _ (by omega_only [hx, hpb, hbl, rr, hd, hne])


/-- **Past the range's `min`** (664 to 649, 633 or 702 for an empty range, else through `dot` and its store). -/
theorem step664 {k : Nat} (hp : Placed code k) (hdot : Spec (Labels.label dotL) FieldDot.Pre FieldDot.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} {p i : Nat}
    (st : MachineState) (hA : C664 k m t d0 A rc rp p i st) :
    Eventually stepX (fun st' => C649 k m t d0 A rc rp p (i + 1) st' ∨ C633 k m t d0 A rc rp (p + 1) st' ∨
      C702 k m t d0 A rc rp st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hs := hpre.sp
  have hSl := (SA m).isLt
  have hF := hA.fb
  have hB := hF.bd
  have hk0 := hB.k0
  have hk : Kept m.dmem st.data.dmem := hk0.trans hB.kp
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hcl := hP.pcl p hA.lt i hA.ilt
  have rr := rr_facts m t (pcl m p i)
  have hgam := hP.gam _ hcl
  have hne := hP.ne t hB.lo hB.hi
  have hbE : bE m t ≤ (nbW m).toNat := Nat.min_le_right _ _
  have hnb := hP.nb57
  have hbl : bL m t = bE m t - bS m t := rfl
  have hcS : cS m (pcl m p i) < 2 ^ 64 := (ew m (cla m (pcl m p i)) 24).isLt
  have hgN : gamN m (pcl m p i) < 2 ^ 64 := (ew m (cla m (pcl m p i)) 16).isLt
  have hrs64 : rsOf m t (pcl m p i) < 2 ^ 64 := by omega_only [rr, hcS, hne, hbE, hnb]
  have hre64 : reOf m t (pcl m p i) < 2 ^ 64 := by omega_only [rr, hne, hbE, hnb]
  have hbL64 : bL m t < 2 ^ 64 := by omega_only [hbl, hne, hbE, hnb]
  let E := Env.ofMachine st.data (R4 m p i) (fun _ => 0) (Host.addrOf (k + 684)).toBitVec
  obtain ⟨hwf, -, -, l3⟩ := env4 hpre hP hB hA.lt hA.ilt (Host.addrOf (k + 684)).toBitVec
  have hm : Match E S659 st.data := m659 hpre hP hB hA.lt hA.ilt _ hA.r8 hA.r13 hA.r14 hA.rcx hA.rdx
  have ld : ∀ o v, (o, v) ∈ tbl m t A ∨ (o, v) ∈ tbC m rp ∨
      (o, v) ∈ [(96, A.qp + BitVec.ofNat 64 (16 * (p * bL m t))), (256, BitVec.ofNat 64 p)] →
      E.load 0 (o + 32) 8 = v := fun o v h => by
    have ho : o + 32 + 8 ≤ 5920 := by
      rcases h with h | h | h <;>
        simp only [tbl, tbC, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;> omega
    rw [load_eq (r := 0) rfl hmF ho, f_g m o]
    rcases h with h | h | h
    · exact hB.ws (o, v) h
    · exact hA.wc (o, v) h
    · exact hA.wp (o, v) h
  have lg : E.load 3 8 8 = gamP m (pcl m p i) := l3 8 (by decide)
  have lN : E.load 3 16 8 = BitVec.ofNat 64 (gamN m (pcl m p i)) := (l3 16 (by decide)).trans (toN _)
  have l112 : E.load 0 112 8 = BitVec.ofNat 64 (bL m t) := ld 80 _ (.inl (by simp [tbl]))
  have l128 : E.load 0 128 8 = A.qp + BitVec.ofNat 64 (16 * (p * bL m t)) := ld 96 _ (.inr (.inr (by simp)))
  have l288 : E.load 0 288 8 = BitVec.ofNat 64 p := ld 256 _ (.inr (.inr (by simp)))
  have l544 : E.load 0 544 8 = BitVec.ofNat 64 (paN m) := ld 512 _ (.inr (.inl (by simp [tbC])))
  have hp8 := pcN8 hpre hP hA.lt
  have hpa : paN m < 2 ^ 64 := (ew m (tmP m) 40).isLt
  have hnx := nx_eval (E := E) hp8 hA.ilt hA.rbx hA.r14
  have hpa' := pa_eval (E := E) hpa hA.lt l288 l544
  have cSkip : (SBool.or (.cmp .ult .W64 (.reg .rax) (.reg .rdi)) (.cmp .eq .W64 (.reg .rax) (.reg .rdi))).eval E =
      decide (reOf m t (pcl m p i) ≤ rsOf m t (pcl m p i)) := by
    rw [le_eval]
    show decide ((st.data.regs.get64 .rax).toNat ≤ (st.data.regs.get64 .rdi).toNat) = _
    rw [hA.rax, hA.rdi, lt64 hre64, lt64 hrs64]
  have cGam : (SBool.and (.not (.cmp .ult .W64 (.reg .rax) (.load 3 16 8)))
      (.not (.cmp .eq .W64 (.reg .rax) (.load 3 16 8)))).eval E =
      decide (gamN m (pcl m p i) < reOf m t (pcl m p i)) := by
    rw [gt_eval]
    show decide ((E.load 3 16 8).toNat < (st.data.regs.get64 .rax).toNat) = _
    rw [lN, hA.rax, lt64 hre64, lt64 hgN]
  have dT : (SBool.or (.cmp .ult .W64 (.reg .rax) (.reg .rdi)) (.cmp .eq .W64 (.reg .rax) (.reg .rdi))).eval E =
      true → ¬rsOf m t (pcl m p i) < reOf m t (pcl m p i) := fun h => by
    rw [cSkip] at h; have := of_decide_eq_true h; omega_only [this]
  have dF : (SBool.or (.cmp .ult .W64 (.reg .rax) (.reg .rdi)) (.cmp .eq .W64 (.reg .rax) (.reg .rdi))).eval E =
      false → rsOf m t (pcl m p i) < reOf m t (pcl m p i) := fun h => by
    rw [cSkip] at h; have := of_decide_eq_false h; omega_only [this]
  ok_split w664_ok with s0 s1 s1ax c5sp c5kp c5di c5si c5dx c5cx c5ww c5rg
  have skip : ∀ (S : SState) (st' : MachineState), Match E S st'.data → sk664 S = true →
      ¬rsOf m t (pcl m p i) < reOf m t (pcl m p i) →
      FB m t d0 A rc rp st' ∧ WordsAt st'.data.dmem (G m) (tbC m rp) ∧
      WordsAt st'.data.dmem (G m) [(96, A.qp + BitVec.ofNat 64 (16 * (p * bL m t))), (256, BitVec.ofNat 64 p)] ∧
      RowAt m st'.data.dmem rp (rowPI m t (fS m t).q p (i + 1)) ∧
      st'.data.regs.get64 .r8 = tmP m ∧ st'.data.regs.get64 .r9 = BitVec.ofNat 64 (bE m t) ∧
      st'.data.regs.get64 .r10 = BitVec.ofNat 64 (bS m t) ∧ st'.data.regs.get64 .r13 = pcP m p ∧
      st'.data.regs.get64 .r14 = BitVec.ofNat 64 (8 * (i + 1)) ∧
      st'.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * pcN m p) := by
    intro S st' hm' hS hns
    simp only [sk664, Bool.and_eq_true, beq_iff_eq] at hS
    obtain ⟨⟨⟨⟨hsp, hkp⟩, h14⟩, hmem⟩, -⟩ := hS
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    have hsp' : rspOf st'.data = G m := (reg_of hm' hsp).trans ((eval_ptr rfl 32).trans (f32 m))
    refine ⟨fb_mv hpre hF hd hm'.df hsp' (reg_all hm' hkp (q := .rbp) (by simp))
      (reg_all hm' hkp (q := .r15) (by simp)), by rw [hd]; exact hA.wc, by rw [hd]; exact hA.wp,
      by rw [hd, rowPI_succ, clStep_skip hns]; exact hA.row, (reg_all hm' hkp (q := .r8) (by simp)).trans hA.r8,
      (reg_all hm' hkp (q := .r9) (by simp)).trans hA.r9, (reg_all hm' hkp (q := .r10) (by simp)).trans hA.r10,
      (reg_all hm' hkp (q := .r13) (by simp)).trans hA.r13, ?_, (reg_all hm' hkp (q := .rbx) (by simp)).trans hA.rbx⟩
    rw [reg_of hm' h14]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .r14) = _
    rw [hA.r14, addN, show 8 + 8 * i = 8 * (i + 1) by omega]
  walk_open hp w664 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- An empty range, the next claim.
    have hns := dT hc1.2.1
    obtain ⟨hF1, hwc1, hwp1, hrow1, h8, h9, h10, h13, h14, hbx⟩ := skip _ _ hm1 s0 hns
    have h : (!(SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E) = true := hc1.1
    rw [hnx] at h
    have hi1 : i + 1 < pcN m p := by
      have := hA.ilt; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; omega_only [this, h]
    exact .done _ (.inl ⟨hpc1, hF1, hA.lt, hi1, h8, h9, h10, h13, h14, hbx, hwc1, hwp1, hrow1⟩)
  · -- An empty range, the next pattern.
    have hns := dT hc1.2.2.1
    obtain ⟨hF1, hwc1, -, hrow1, h8, h9, h10, -, -, -⟩ := skip _ _ hm1 s1 hns
    have h : (!(SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E) = false := hc1.2.1
    rw [hnx] at h
    have hi1 : i + 1 = pcN m p := by simpa only [Bool.not_eq_false', decide_eq_true_eq] using h
    have h' : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 288 8) (.lit 1)) (.load 0 544 8)).eval E = true := hc1.1
    rw [hpa'] at h'
    have hax : st1.data.regs.get64 .rax = BitVec.ofNat 64 (p + 1) := by
      rw [reg_of hm1 s1ax]
      show BinOp.apply .add .W64 (E.load 0 288 8) (BitVec.ofNat 64 1) = _
      rw [l288, addN]
    refine .done _ (.inr (.inl ⟨hpc1, hF1, of_decide_eq_true h', hax, h8, h9, h10, hwc1, ?_⟩))
    rw [rowP_succ, ← hi1]; exact hrow1
  · -- An empty range, the claims' end.
    have hns := dT hc1.2.2.1
    obtain ⟨hF1, -, -, hrow1, h8, -, -, -, -, -⟩ := skip _ _ hm1 s1 hns
    have h : (!(SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E) = false := hc1.2.1
    rw [hnx] at h
    have hi1 : i + 1 = pcN m p := by simpa only [Bool.not_eq_false', decide_eq_true_eq] using h
    have h' : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 288 8) (.lit 1)) (.load 0 544 8)).eval E = false :=
      hc1.1
    rw [hpa'] at h'
    have hp1 : p + 1 = paN m := by have := of_decide_eq_false h'; omega_only [this, hA.lt]
    refine .done _ (.inr (.inr ⟨hpc1, hF1, h8, ?_⟩))
    rw [rowClaims_eq, ← hp1, rowP_succ, ← hi1]; exact hrow1
  · -- `re` past `gamma`: refuted by `BP.gam`.
    exfalso
    have h : (SBool.and (.not (.cmp .ult .W64 (.reg .rax) (.load 3 16 8)))
      (.not (.cmp .eq .W64 (.reg .rax) (.load 3 16 8)))).eval E = true := hc1.1
    rw [cGam] at h
    have := of_decide_eq_true h
    omega_only [this, rr, hgam]
  · -- `re - start < rs - start`: refuted, `rs < re`.
    exfalso
    have hd' := dF hc1.2.2.1
    have h : (SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .rax) (.reg .r10))
      (.bin .sub .W64 (.reg .rdi) (.reg .r10))).eval E = true := hc1.1
    rw [ult_eval] at h
    change decide ((BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r10)).toNat <
      (BinOp.apply .sub .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .r10)).toNat) = true at h
    rw [hA.rax, hA.rdi, hA.r10, subN (show bS m t ≤ reOf m t (pcl m p i) by omega_only [rr, hd']),
      subN (show bS m t ≤ rsOf m t (pcl m p i) by omega_only [rr]),
      lt64 (show reOf m t (pcl m p i) - bS m t < 2 ^ 64 by omega_only [hre64]),
      lt64 (show rsOf m t (pcl m p i) - bS m t < 2 ^ 64 by omega_only [hrs64])] at h
    have := of_decide_eq_true h
    omega_only [this, rr, hd']
  · -- `re - start` past the task's blocks: refuted, `re ≤ end`.
    exfalso
    have hd' := dF hc1.2.2.2.1
    have h : (SBool.and (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .rax) (.reg .r10)) (.load 0 112 8)))
      (.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rax) (.reg .r10)) (.load 0 112 8)))).eval E = true := hc1.1
    rw [gt_eval] at h
    change decide ((E.load 0 112 8).toNat <
      (BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r10)).toNat) = true at h
    rw [l112, hA.rax, hA.r10, subN (show bS m t ≤ reOf m t (pcl m p i) by omega_only [rr, hd']), lt64 hbL64,
      lt64 (show reOf m t (pcl m p i) - bS m t < 2 ^ 64 by omega_only [hre64])] at h
    have := of_decide_eq_true h
    omega_only [this, rr, hd', hbl]
  · -- `dot`.
    have hd' := dF hc1.2.2.2.1
    have hbs : bS m t ≤ rsOf m t (pcl m p i) := rr.1
    have hbr : bS m t ≤ reOf m t (pcl m p i) := by omega_only [rr, hd']
    have hf1 := frR hm1 hwf c5ww (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hX1 : ∀ q : BitVec 64, (∃ w ∈ [(0, 24, 32)], (F m).toNat + w.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + w.2.2) → (Z m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat := fun q h => by
      have := inLim (lo := 24) (hi := 32) (by decide) h
      exact ⟨by omega_only [this, f1], by omega_only [this, f0, g3]⟩
    have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 c5sp).trans (eval_ptr rfl 24)
    have hcf1 := hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (by have := hX1 q h; omega_only [this, g4]))
      hm1.df hk1
    have hfr1 : SameOutside d0 st1.data.dmem (W0 m d0) := (hB.fr.trans hf1).mono fun q h =>
      h.elim id fun h => .inl (stk_z hpre (X := fun q => (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat)
        (fun _ h => h) (by have := hX1 q h; exact ⟨this.1, by omega_only [this, g4]⟩))
    have hps1 := ps_stk hpre hf1 (fun q h => by have := hX1 q h; exact ⟨this.1, by omega_only [this, g4]⟩) hk0
      hB.heap hF.ps
    have ha1 : FieldDot.aP st1.data = gamP m (pcl m p i) + BitVec.ofNat 64 (16 * rsOf m t (pcl m p i)) := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 c5di]
      show BinOp.apply .add .W64 (E.load 3 8 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .rdi)
        (BitVec.ofNat 64 4)) = _
      rw [lg, hA.rdi]
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, shl4]
    have hsi1 : FieldDot.nOf st1.data = reOf m t (pcl m p i) - rsOf m t (pcl m p i) := by
      unfold FieldDot.nOf
      rw [reg_of hm1 c5si]
      show (BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rdi)).toNat = _
      rw [hA.rax, hA.rdi, subN (Nat.le_of_lt hd'),
        lt64 (show reOf m t (pcl m p i) - rsOf m t (pcl m p i) < 2 ^ 64 by omega_only [hre64])]
    have hcx1 : FieldDot.mOf st1.data = reOf m t (pcl m p i) - rsOf m t (pcl m p i) := by
      unfold FieldDot.mOf
      rw [reg_of hm1 c5cx]
      show (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r10))
        (BinOp.apply .sub .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .r10))).toNat = _
      rw [hA.rax, hA.rdi, hA.r10, subN hbr, subN hbs,
        subN (show rsOf m t (pcl m p i) - bS m t ≤ reOf m t (pcl m p i) - bS m t by omega_only [hd']),
        show reOf m t (pcl m p i) - bS m t - (rsOf m t (pcl m p i) - bS m t) =
          reOf m t (pcl m p i) - rsOf m t (pcl m p i) by omega_only [hbs, hd'],
        lt64 (show reOf m t (pcl m p i) - rsOf m t (pcl m p i) < 2 ^ 64 by omega_only [hre64])]
    have hb1 : FieldDot.bP st1.data = A.qp + BitVec.ofNat 64 (16 * (p * bL m t)) +
        BitVec.ofNat 64 (16 * (rsOf m t (pcl m p i) - bS m t)) := by
      show st1.data.regs.get64 .rdx = _
      rw [reg_of hm1 c5dx]
      show BinOp.apply .add .W64 (E.load 0 128 8) (BinOp.apply .shl .W64 (BinOp.apply .sub .W64
        (st.data.regs.get64 .rdi) (st.data.regs.get64 .r10)) (BitVec.ofNat 64 4)) = _
      rw [l128, hA.rdi, hA.r10, subN hbs]
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, shl4]
    have hPre := pre664 hpre hP hB hk1 hA.lt hA.ilt hd' hsp1 ha1 hsi1 hcx1 hb1
    have hv := val664 hpre hP hB hA.lt hA.ilt hd' hfr1 hps1 ha1 hsi1 hcx1 hb1
    have hT : (FieldDot.T st1.data).toNat = (F m).toNat - 920 := by
      unfold FieldDot.T
      rw [BitVec.toNat_sub, hsp1, f_add hpre (by decide), BitVec.toNat_ofNat]
      omega_only [f1, f2, g0, g1]
    have hXd : ∀ q, InRange (FieldDot.T st1.data) 944 q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat :=
      fun q h => by
        rw [inRange_iff (by rw [hT]; omega_only [f1, f2, hSl]), hT] at h
        omega_only [h, f1, f0, g3]
    refine CallFrame.step hcf1 hpc1 hdot hPre (X := InRange (FieldDot.T st1.data) 944)
      (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (sv_safe hpre (hk.trans hk1) fun q h => .inl (by
        have := hXd q h; omega_only [this, g4])) fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
    have hS : ∀ q, ((∃ w ∈ [(0, 24, 32)], (F m).toNat + w.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + w.2.2) ∨
        InRange (FieldDot.T st1.data) 944 q) → StkW m [] q := fun q h => by
      have : (Z m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat := h.elim (hX1 q) (hXd q)
      exact ⟨⟨this.1, by omega_only [this, g4]⟩, .inr (.inl this.2)⟩
    have hf12 := hf1.trans hq2.2.2.1
    have hk2 : Kept st1.data.dmem st2.data.dmem := hq2.2.2.2.2.1
    have kG := hpre.kG
    have hbw := AllocModel.base_nw
    unfold Apart at kG
    unfold NoWrap at hbw
    have hlv : ∀ q, live st2.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf12 fun j hj h => by
      have := (hS _ h).1
      rw [toNat_add_ofNat _ _ (by omega_only [hbw, hj])] at this
      omega_only [this, kG, hj, g0, g1, hs]
    have hsp2' : rspOf st2.data = G m := by rw [rsp_back hsp1 hsp2]; exact f32 m
    have hF2 : FB m t d0 A rc rp st2 := fb_gen hpre hF hf12 (lim := []) (fun q h => .inl (hS q h)) (by decide)
      (hk1.trans hk2) (fun q _ => hlv q) (hq2.2.2.2.2.2.trans hm1.df) hsp2'
      (by rw [hcs2 .rbp rfl, reg_all hm1 c5kp (q := .rbp) (by simp)]; exact hB.rbp)
      (by rw [hcs2 .r15 rfl, reg_all hm1 c5kp (q := .r15) (by simp)]; exact hB.r15)
    have hr : ∀ q, calleeSaved q = true → q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] →
        st2.data.regs.get64 q = st.data.regs.get64 q := fun q hc hq => (hcs2 q hc).trans (reg_all hm1 c5kp hq)
    exact step684 hp hpre hP st2 ⟨hpc2, hF2, hA.lt, hA.ilt, hd', hq2.1.trans (hv 0), hq2.2.1.trans (hv 1),
      (hr .r12 rfl (by simp)).trans hA.r12, (hr .r13 rfl (by simp)).trans hA.r13,
      (hr .r14 rfl (by simp)).trans hA.r14, (hr .rbx rfl (by simp)).trans hA.rbx,
      ws_keep hpre hA.wc hf12 [] (fun q h => (hS q h).2) [224, 128, 416, 512] rfl (by decide),
      ws_keep hpre hA.wp hf12 [] (fun q h => (hS q h).2) [96, 256] rfl (by decide),
      row_gen hpre hk0 hf12 (fun q h => .inl (hS q h).1) hF.rcap hF.rb hA.row⟩

end

end X86.Pilot.NC35FinS649b
