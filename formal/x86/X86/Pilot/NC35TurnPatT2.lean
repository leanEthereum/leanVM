module

public import X86.Pilot.NC35TurnPatT1
import all X86.Pilot.NC35TurnWalks
import all X86.Pilot.NC35TurnPatTW

/-!
# `Terms::project`'s pool task (`New_call_35`): a pattern's turn, the first scan's body

From 300 at claim `j` (`step300`): the claim index in range (302), its claim's range against `h` (306, 308): missed, on
to claim `j + 1` (297); held, `q`'s index at 184 and, by the flag at 44, `dot_block` (349) or the second scan (315).
-/

namespace X86.Pilot.NC35TurnPatT2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit
open X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst X86.Pilot.NC35TurnPatTM
open X86.Pilot.NC35TurnPatTC X86.Pilot.NC35TurnPatTW X86.Pilot.NC35TurnPatT0 X86.Pilot.NC35TurnPatT1

@[expose] public section

/-- A claim's range test `cmpq x, 24(...)`, `ja`: past `x` exactly when taken. -/
theorem claimT [Labels] {E : Env} {X Y : Sym} {b : Bool}
    (h : (SBool.and (.not (.cmp .ult .W64 X Y)) (.not (.cmp .eq .W64 X Y))).eval E = b) :
    b = decide ((Y.eval E).toNat < (X.eval E).toNat) := by
  simp only [SBool.eval, ultN, eqN] at h
  subst h
  by_cases a : (X.eval E).toNat < (Y.eval E).toNat <;> by_cases c : (X.eval E).toNat = (Y.eval E).toNat <;>
    simp only [a, c, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_self, Bool.and_false,
      Bool.false_and] <;> (symm; simp only [decide_eq_true_eq, decide_eq_false_iff_not]) <;> omega

theorem claimF [Labels] {E : Env} {X Y : Sym}
    (h : (SBool.and (.not (.cmp .ult .W64 X Y)) (.not (.cmp .eq .W64 X Y))).eval E = false) :
    (X.eval E).toNat ≤ (Y.eval E).toNat := by
  have := claimT h
  rw [eq_comm, decide_eq_false_iff_not] at this
  omega

/-- The flag test at 312: the block equal to `last` exactly when not taken. -/
theorem flagT [Labels] {E : Env} {s b : Bool} (hl : E.load 0 76 1 = if s then 1 else 0)
    (h : (SBool.cmp .eq .W8 (.load 0 76 1) (.lit 0)).eval E = b) : s = !b := by
  rw [show (SBool.cmp .eq .W8 (.load 0 76 1) (.lit 0)).eval E = CmpOp.apply .eq .W8 (E.load 0 76 1)
    (BitVec.ofNat 64 0) from rfl, hl] at h
  subst h
  cases s <;> decide

/-- `8 j + 8`. -/
theorem rdi8 (j : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BitVec.ofNat 64 (8 * j)) =
    BitVec.ofNat 64 (8 * (j + 1)) := by
  rw [addN, show 8 + 8 * j = 8 * (j + 1) by omega]

/-- `v + 4 v`, times 8, as 303 and 305 address a claim. -/
theorem five8 (v : BitVec 64) : BinOp.apply .mul .W64 (BinOp.apply .add .W64 v (BinOp.apply .mul .W64 v
    (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (40 * v.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.add_mod_mod,
    Nat.mul_mod_mod]
  rw [show (v.toNat + v.toNat * 4) * 8 = 40 * v.toNat by omega]

section
variable [AllocModel] [XHost]

/-- A claim's words at any cut. -/
theorem cl_w {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hB : Body m t d0 A st) {c o : Nat} (hc : c < clN m) (ho : o + 8 ≤ 40) :
    word st.data.dmem (cla m c + BitVec.ofNat 64 o) = ew m (cla m c) o := by
  have := ro_w hpre hP (o := .claims) trivial hB (j := 40 * c + o) (by dsimp only [oAt]; omega_only [hc, ho])
  dsimp only [oAt] at this
  unfold ew cla
  rw [add_off]
  exact this

/-- A claim index's word at any cut. -/
theorem pcl_w {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hB : Body m t d0 A st) {p j : Nat} (hp : p < paN m) (hj : j < pcN m p) :
    word st.data.dmem (pcP m p + BitVec.ofNat 64 (8 * j)) = ew m (pcP m p) (8 * j) :=
  ro_w hpre hP (o := .pcl p) hp hB (j := 8 * j) (by dsimp only [oAt]; omega_only [hj])

/-- The claim scans' environment facts: the claim index (`pcl`) and its claim's regions, mapped, apart from the frame
and each other. -/
theorem scanRegions {m : MachineData} (hpre : Pre m) (hP : BP m) {d : DataMem} (hk : Kept m.dmem d) {p j : Nat}
    (hp : p < paN m) (hj : j < pcN m p) :
    (Mapped d (pcP m p + BitVec.ofNat 64 (8 * j)) 8 ∧ NoWrap (pcP m p + BitVec.ofNat 64 (8 * j)) 8) ∧
    (Mapped d (cla m (pcl m p j)) 40 ∧ NoWrap (cla m (pcl m p j)) 40) ∧
    Apart (F m) 5920 (pcP m p + BitVec.ofNat 64 (8 * j)) 8 ∧ Apart (F m) 5920 (cla m (pcl m p j)) 40 ∧
    Apart (pcP m p + BitVec.ofNat 64 (8 * j)) 8 (cla m (pcl m p j)) 40 ∧
    (pcP m p + BitVec.ofNat 64 (8 * j)).toNat = (pcP m p).toNat + 8 * j ∧
    (cla m (pcl m p j)).toNat = (clP m).toNat + 40 * pcl m p j := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hc := hP.pcl p hp j hj
  obtain ⟨m1, n1⟩ := ro_map hP (o := .pcl p) hp hk
  obtain ⟨m2, n2⟩ := ro_map hP (o := .claims) trivial hk
  have p1 : 0 < (oAt m (.pcl p)).2 := (by simp only [oAt]; omega_only [hj])
  have p2 : 0 < (oAt m .claims).2 := (by simp only [oAt]; omega_only [hc])
  have z1 := (hP.ro (.pcl p) hp p1).2.2.1
  have z2 := (hP.ro .claims trivial p2).2.2.1
  have a12 := hP.ap (.pcl p) .claims hp trivial (fun h => by cases h) p1 p2
  dsimp only [oAt] at m1 n1 m2 n2 z1 z2 a12
  unfold Apart at z1 z2 a12
  have n1' := n1
  have n2' := n2
  unfold NoWrap at n1' n2'
  have e1 : (pcP m p + BitVec.ofNat 64 (8 * j)).toNat = (pcP m p).toNat + 8 * j :=
    toNat_add_ofNat _ _ (by omega_only [n1', hj])
  have e2 : (cla m (pcl m p j)).toNat = (clP m).toNat + 40 * pcl m p j := by
    unfold cla; exact toNat_add_ofNat _ _ (by omega_only [n2', hc])
  refine ⟨⟨mapped_sub m1 n1 (by omega_only [e1]) (by omega_only [e1, hj]), by unfold NoWrap; omega_only [e1, n1', hj]⟩,
    ⟨mapped_sub m2 n2 (by omega_only [e2]) (by omega_only [e2, hc]), by unfold NoWrap; omega_only [e2, n2', hc]⟩,
    ?_, ?_, ?_, e1, e2⟩
  · unfold Apart; omega_only [z1, e1, hj, f1, f2, g0, g1]
  · unfold Apart; omega_only [z2, e2, hc, f1, f2, g0, g1]
  · unfold Apart; omega_only [a12, e1, e2, hj, hc]

omit [XHost] in
/-- A walk's writes in frame windows (region 0, offsets from `F m`) as windows from `G m` (decided). -/
theorem fr_win {m : MachineData} (hpre : Pre m) {lim3 : List (Nat × Nat × Nat)} {lim : List (Nat × Nat)}
    (hd : lim3.all (fun q => lim.any fun w => decide (w.1 + 32 ≤ q.2.1) && decide (q.2.2 ≤ w.2 + 32) &&
      decide (w.2 ≤ 5888)) = true) {q : BitVec 64}
    (h : ∃ p ∈ lim3, (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) :
    ((Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∧ ((∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧
      q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  obtain ⟨p, hp, a, b⟩ := h
  obtain ⟨w, hw, hw'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hd p hp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
  exact ⟨⟨by omega_only [a, f1], by omega_only [b, hw', f0, g3, g4]⟩,
    .inl ⟨w, hw, by omega_only [a, hw', f0, g3], by omega_only [b, hw', f0, g3]⟩⟩

/-- **`PK` through a walk** writing frame windows. -/
theorem pk_fr {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {p : Nat} {st st' : MachineState}
    (hK : PK m t h d0 A p st) {lim3 : List (Nat × Nat × Nat)}
    (hf : SameOutside st.data.dmem st'.data.dmem fun q => ∃ p ∈ lim3,
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) (lim : List (Nat × Nat))
    (hd : lim3.all (fun q => lim.any fun w => decide (w.1 + 32 ≤ q.2.1) && decide (q.2.2 ≤ w.2 + 32) &&
      decide (w.2 ≤ 5888)) = true) (hd1 : winOk lim = true) (hd2 : fdOk lim = true) (hd3 : pkOk lim = true)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : PK m t h d0 A p st' :=
  pk_stk hpre hK hf (fun _ h => (fr_win hpre hd h).1) lim (fun _ h => (fr_win hpre hd h).2) hd1 hd2 hd3 hk hdf hsp
    hbp h15

/-- `h` is below `2 ^ 57`. -/
theorem h57 {m : MachineData} (hP : BP m) {t h : Nat} (hh : h < bE m t) : h < 2 ^ 57 := by
  have := hP.nb57
  unfold bE at hh
  omega_only [this, hh]

/-- **The first scan's body** (300). -/
theorem step300 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 300))
    (hS : Sc m t h d0 A p j st) (hj : j < pcN m p) :
    Eventually (stepX) (fun st' => (st'.pc = Host.addrOf (k + 297) ∧ Sc m t h d0 A p (j + 1) st') ∨
      L349 k m t h d0 A p 0 st' ∨ (st'.pc = Host.addrOf (k + 315) ∧ Sc2 m t h d0 A p 0 st')) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hS.pk
  have hB := hK.fb.bd
  have hk := hB.cf.kept
  have hlt := hK.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨⟨m1, n1⟩, ⟨m2, n2⟩, a01, a02, a12, e1, e2⟩ := scanRegions hpre hP hk hlt hj
  have hcl := hP.pcl p hlt j hj
  let E := Env.ofMachine st.data [(F m, 5920), (pcP m p + BitVec.ofNat 64 (8 * j), 8), (cla m (pcl m p j), 40)]
    (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, trivial⟩
    (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact a01
      · exact a02) (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact a12) (.cons (fun _ h => absurd h List.not_mem_nil) .nil)))
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have l10 : E.load 1 0 8 = ew m (pcP m p) (8 * j) := by
    rw [load_eq (r := 1) rfl m1 (by decide), BitVec.add_zero]
    exact pcl_w hpre hP hB hlt hj
  have hrax := hS.rax
  have hrdi := hS.rdi
  have hrdx := hS.rdx
  have hm : Match E S300 st.data := by
    match_with using [S300] [hrsp] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rdi) = _
      rw [hrax, hrdi, Env.base_eq rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      rfl
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx)
        (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.load 1 0 8) (BinOp.apply .mul .W64 (E.load 1 0 8)
          (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
      rw [five8, l10, hrdx, Env.base_eq rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      rfl
  have l10' : E.load 1 0 8 = BitVec.ofNat 64 (pcl m p j) := l10.trans (toN _)
  have hrsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (clN m) := hS.rsi.trans (toN _)
  have l224 : E.load 2 24 8 = BitVec.ofNat 64 (cS m (pcl m p j)) := by
    rw [load_eq (r := 2) rfl m2 (by decide), cl_w hpre hP hB hcl (by decide)]
    exact toN _
  have l232 : E.load 2 32 8 = BitVec.ofNat 64 (cE m (pcl m p j)) := by
    rw [load_eq (r := 2) rfl m2 (by decide), cl_w hpre hP hB hcl (by decide)]
    exact toN _
  have hr12 := hS.r12
  have hh57 := h57 hP hK.fb.hi
  have c64 : pcl m p j < 2 ^ 64 := (ew m (pcP m p) (8 * j)).isLt
  have n64 : clN m < 2 ^ 64 := (ew m (tmP m) 16).isLt
  have s64 : cS m (pcl m p j) < 2 ^ 64 := (ew m (cla m (pcl m p j)) 24).isLt
  have t64 : cE m (pcl m p j) < 2 ^ 64 := (ew m (cla m (pcl m p j)) 32).isLt
  have hfl : E.load 0 76 1 = if sm m t h then 1 else 0 := ld_flag (by
    rw [Env.base_eq rfl, show F m + BitVec.ofNat 64 76 = G m + BitVec.ofNat 64 44 from f_g m 44]
    exact hK.fb.b44)
  have hwd0 : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  ok_split w300_ok with adi asp akp avk aww bdi bsp bkp bvk bww cbx c12 c14 csp ckp cvz c432 c216 cww crg ddi dsp dkp
    dvk d216 dww drg
  walk_open hp w300 hwf hpc hm [l10', hrsi] [hcl, c64, n64] as st1 hm1 hc1 hpc1
  · -- The claim starts past `h`: on to claim `j + 1`.
    have hgt : h < cS m (pcl m p j) := by leaf_only hc1 [l10', hrsi, l224, hr12] [hh57, s64, c64, n64]
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ kNoDi, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 akp hq
    have hK1 := pk_none hpre hK hf1 (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp [kNoDi])).trans hB.rbp)
      ((hkr .r15 (by simp [kNoDi])).trans hB.r15)
    have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
      hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp avk r hr))
    refine .done _ (.inl ⟨hpc1, ⟨hK1, vk_keep hS.vk hvk (hkr .r11 (by simp [kNoDi])),
      (hkr .r12 (by simp [kNoDi])).trans hr12, (hkr .r14 (by simp [kNoDi])).trans hS.r14,
      (hkr .r10 (by simp [kNoDi])).trans hS.r10, (hkr .rbx (by simp [kNoDi])).trans hS.rbx,
      (hkr .r13 (by simp [kNoDi])).trans hS.r13, (hkr .rax (by simp [kNoDi])).trans hrax,
      (hkr .rcx (by simp [kNoDi])).trans hS.rcx, (hkr .rdx (by simp [kNoDi])).trans hrdx,
      (hkr .rsi (by simp [kNoDi])).trans hS.rsi, ?_, (hkr .r9 (by simp [kNoDi])).trans hS.r9,
      by omega_only [hj], fun i hi => ?_⟩⟩)
    · rw [reg_of hm1 adi]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.regs .rdi) = _
      rw [show E.regs .rdi = _ from hrdi, rdi8]
    · rcases Nat.lt_or_ge i j with c | c
      · exact hS.miss i c
      · obtain rfl : i = j := by omega_only [hi, c]
        exact fun hc => by omega_only [hc.1, hgt]
  · -- The claim ends at or before `h`: on to claim `j + 1`.
    have hge : cE m (pcl m p j) ≤ h := by leaf_only hc1 [l10', hrsi, l232, hr12] [hh57, t64, c64, n64]
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ kNoDi, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 bkp hq
    have hK1 := pk_none hpre hK hf1 (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp [kNoDi])).trans hB.rbp)
      ((hkr .r15 (by simp [kNoDi])).trans hB.r15)
    have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
      hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp bvk r hr))
    refine .done _ (.inl ⟨hpc1, ⟨hK1, vk_keep hS.vk hvk (hkr .r11 (by simp [kNoDi])),
      (hkr .r12 (by simp [kNoDi])).trans hr12, (hkr .r14 (by simp [kNoDi])).trans hS.r14,
      (hkr .r10 (by simp [kNoDi])).trans hS.r10, (hkr .rbx (by simp [kNoDi])).trans hS.rbx,
      (hkr .r13 (by simp [kNoDi])).trans hS.r13, (hkr .rax (by simp [kNoDi])).trans hrax,
      (hkr .rcx (by simp [kNoDi])).trans hS.rcx, (hkr .rdx (by simp [kNoDi])).trans hrdx,
      (hkr .rsi (by simp [kNoDi])).trans hS.rsi, ?_, (hkr .r9 (by simp [kNoDi])).trans hS.r9,
      by omega_only [hj], fun i hi => ?_⟩⟩)
    · rw [reg_of hm1 bdi]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.regs .rdi) = _
      rw [show E.regs .rdi = _ from hrdi, rdi8]
    · rcases Nat.lt_or_ge i j with c | c
      · exact hS.miss i c
      · obtain rfl : i = j := by omega_only [hi, c]
        exact fun hc => by omega_only [hc.2, hge]
  · -- The claim holds `h`, the block differs from `last`: `dot_block`.
    have hlt' : h < cE m (pcl m p j) := by leaf_only hc1 [l10', hrsi, l232, hr12] [hh57, t64, c64, n64]
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    have hle' : cS m (pcl m p j) ≤ h := by
      have h3 : (E.load 2 24 8).toNat ≤ (E.regs .r12).toNat := claimF hc.2.2.1
      rw [show E.regs .r12 = _ from hr12, l224, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt s64, Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega_only [hh57])] at h3
      omega_only [h3]
    have hsm : sm m t h = false := flagT hfl hc.1
    have hact : active m p h = true := act_true hj ⟨hle', hlt'⟩
    have hf1 := frR hm1 hwf cww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 csp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ [Reg64.r13, .rbp, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      reg_all hm1 ckp hq
    have hK1 := pk_fr hpre hK hf1 [(184, 192), (400, 408)] (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp)).trans hB.rbp) ((hkr .r15 (by simp)).trans hB.r15)
    have hwd : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = (loadSym w300.S3.mem 0 (o + 32) 8).eval E := fun o ho => by
      unfold fwd
      rw [← f_g]
      exact hm1.word hwf (r := 0) (sz := 5920) (by rw [crg]; rfl) rfl (by omega_only [ho])
    refine .done _ (.inr (.inl ⟨hpc1, hK1, ?_, ?_, hact, by rw [hsm]; rfl, (hkr .r13 (by simp)).trans hS.r13,
      (reg_of hm1 c12).trans ((eval_ptr rfl 1728).trans (f_g m 1696)),
      (reg_of hm1 c14).trans ((eval_ptr rfl 3776).trans (f_g m 3744)), (reg_of hm1 cbx).trans rfl, by decide,
      fun u hu => (hm1.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp cvz u (List.mem_range.mpr hu)))).trans rfl⟩))
    · rw [hwd 184 (by decide), show 184 + 32 = 216 from rfl, c216]
      show BinOp.apply .add .W64 (E.load 0 424 8) (BinOp.apply .mul .W64 (E.regs .r9) (E.load 0 112 8)) = _
      rw [show E.load 0 424 8 = _ from (hwd0 392 (by decide)).trans hK.w392, show E.regs .r9 = _ from hS.r9,
        show E.load 0 112 8 = _ from (hwd0 80 (by decide)).trans (hB.ws _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.head _))))))), qi_eval]
    · rw [hwd 400 (by decide), show 400 + 32 = 432 from rfl, c432]
      exact hS.rbx
  · -- The claim holds `h`, the block equals `last`: the second scan.
    have hlt' : h < cE m (pcl m p j) := by leaf_only hc1 [l10', hrsi, l232, hr12] [hh57, t64, c64, n64]
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    have hle' : cS m (pcl m p j) ≤ h := by
      have h3 : (E.load 2 24 8).toNat ≤ (E.regs .r12).toNat := claimF hc.2.2.1
      rw [show E.regs .r12 = _ from hr12, l224, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt s64, Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega_only [hh57])] at h3
      omega_only [h3]
    have hsm : sm m t h = true := flagT hfl hc.1
    have hact : active m p h = true := act_true hj ⟨hle', hlt'⟩
    have hf1 := frR hm1 hwf dww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 dsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .r10, .r11, .r12, .r13, .r14, .rbp, .r15],
        st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 dkp hq
    have hK1 := pk_fr hpre hK hf1 [(184, 192)] (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp)).trans hB.rbp) ((hkr .r15 (by simp)).trans hB.r15)
    have hwd : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = (loadSym w300.S4.mem 0 (o + 32) 8).eval E := fun o ho => by
      unfold fwd
      rw [← f_g]
      exact hm1.word hwf (r := 0) (sz := 5920) (by rw [drg]; rfl) rfl (by omega_only [ho])
    have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
      hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp dvk r hr))
    refine .done _ (.inr (.inr ⟨hpc1, ⟨hK1, vk_keep hS.vk hvk (hkr .r11 (by simp)), (hkr .r12 (by simp)).trans hr12,
      (hkr .r14 (by simp)).trans hS.r14, (hkr .r10 (by simp)).trans hS.r10, (hkr .rbx (by simp)).trans hS.rbx,
      (hkr .r13 (by simp)).trans hS.r13, (hkr .rax (by simp)).trans hrax, (hkr .rcx (by simp)).trans hS.rcx,
      (hkr .rdx (by simp)).trans hrdx, (hkr .rsi (by simp)).trans hS.rsi, (reg_of hm1 ddi).trans rfl, ?_, hact, hsm,
      Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩))
    rw [hwd 184 (by decide), show 184 + 32 = 216 from rfl, d216]
    show BinOp.apply .add .W64 (E.load 0 424 8) (BinOp.apply .mul .W64 (E.regs .r9) (E.load 0 112 8)) = _
    rw [show E.load 0 424 8 = _ from (hwd0 392 (by decide)).trans hK.w392, show E.regs .r9 = _ from hS.r9,
      show E.load 0 112 8 = _ from (hwd0 80 (by decide)).trans (hB.ws _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.head _))))))), qi_eval]

end

end

end X86.Pilot.NC35TurnPatT2
