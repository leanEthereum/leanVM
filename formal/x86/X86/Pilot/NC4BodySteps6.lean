module

public import X86.Pilot.NC4BodyModel2
public import X86.Pilot.NC4BodyWalks2
public import X86.Pilot.NC4BodySteps1

/-!
# `skip::sums`' fold body (`New_call_4`), stage 2: rows and steps

What a point of `block_sums`' loops keeps through a frame walk (`kz_keep`, `rz_keep`); from 117 to row 0's head
(`s117`), a row's head to step 0's (`s120`), a step's head to run 0's (`s126`).
-/

namespace X86.Pilot.NC4BodySteps6

open X86.Sym X86.Cfg X86.Code.F.New_call_4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyWalks2 X86.Pilot.NC4BodySteps1

@[expose] public section

/-- A write `Kz` survives: a body step's, off frame words 64 to 80 and 136 and the rows. -/
def Kw (m : MachineData) (p : BitVec 64) : Prop :=
  Bw m p ∧ (p.toNat < (F m).toNat + 64 ∨ (F m).toNat + 80 ≤ p.toNat) ∧
    (p.toNat < (F m).toNat + 136 ∨ (F m).toNat + 144 ≤ p.toNat) ∧
    (p.toNat < (F m).toNat + 58592 ∨ (F m).toNat + 91872 ≤ p.toNat)

/-- A write `Rz` survives: also off frame words 104 to 128 and the positions. -/
def Rw (m : MachineData) (p : BitVec 64) : Prop :=
  Kw m p ∧ (p.toNat < (F m).toNat + 104 ∨ (F m).toNat + 136 ≤ p.toNat) ∧
    (p.toNat < (F m).toNat + 160 ∨ (F m).toNat + 200 ≤ p.toNat)

/-- **What `Kz` keeps.** -/
theorem kz_keep {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {ra : Nat → Nat → BitVec 64}
    {st st' : MachineState} (hK : Kz c m i j ra st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → Kw m p)
    (hsp : rspOf st'.data = F m + BitVec.ofNat 64 32) (h12 : st'.data.regs.get64 .r12 = 0)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) (h13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13) :
    Kz c m i j ra st' := by
  have hw : ∀ o, (64 ≤ o ∧ o + 8 ≤ 80 ∨ 136 ≤ o ∧ o + 8 ≤ 144 ∨ 58592 ≤ o ∧ o + 8 ≤ 91872) →
      fw m st'.data.dmem o = fw m st.data.dmem o :=
    fun o h0 => fw_keep hpre hf (by omega) fun p hp => by
      have hp' := hX p hp
      unfold Kw at hp'
      omega
  refine ⟨bk_keep hpre hK.bk hf (fun p hp => (hX p hp).1) hsp h12 hrbp hdf hk, h13.trans hK.r13,
    (hw 64 (by omega)).trans hK.w64, (hw 72 (by omega)).trans hK.w72, (hw 136 (by omega)).trans hK.w136,
    fun t ht x hx => (hw _ (by omega)).trans (hK.rows t ht x hx)⟩

/-- **What `Rz` keeps.** -/
theorem rz_keep {c : Cf} {m : MachineData} (hpre : Pre m) {i j r z : Nat} {ra : Nat → Nat → BitVec 64}
    {st st' : MachineState} (hR : Rz c m i j r z ra st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → Rw m p)
    (hsp : rspOf st'.data = F m + BitVec.ofNat 64 32) (h12 : st'.data.regs.get64 .r12 = 0)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) (h13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13) :
    Rz c m i j r z ra st' := by
  have hw : ∀ o, (104 ≤ o ∧ o + 8 ≤ 136 ∨ 160 ≤ o ∧ o + 8 ≤ 200) → fw m st'.data.dmem o = fw m st.data.dmem o :=
    fun o h0 => fw_keep hpre hf (by omega) fun p hp => by
      have hp' := hX p hp
      unfold Rw at hp'
      omega
  exact ⟨kz_keep hpre hR.kz hf (fun p hp => (hX p hp).1) hsp h12 hrbp hdf hk h13, hR.lr, hR.lz,
    (hw 104 (by omega)).trans hR.w104, (hw 112 (by omega)).trans hR.w112, (hw 120 (by omega)).trans hR.w120,
    (hw 128 (by omega)).trans hR.w128, fun c hc => (hw _ (by omega)).trans (hR.pos c hc)⟩

/-- A frame walk's ranges, decided, are `Kw` writes. -/
theorem limF_kw {m : MachineData} (g : (T0 m).toNat + 1776 ≤ (F m).toNat) {lim : List (Nat × Nat × Nat)}
    (hl : limIn lim 0 92032 = true) (h1 : limAv lim 32 80 = true) (h2 : limAv lim 80 104 = true)
    (h3 : limAv lim 1568 6752 = true) (h4 : limAv lim 136 144 = true) (h5 : limAv lim 58592 91872 = true) :
    ∀ p, limF m lim p → Kw m p := by
  intro p hp
  have hb := limF_bw g hl (limAv_mono h1) h2 h3 p hp
  obtain ⟨q, hq, a, b⟩ := hp
  have c1 := List.all_eq_true.mp h1 q hq
  have c4 := List.all_eq_true.mp h4 q hq
  have c5 := List.all_eq_true.mp h5 q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c1 c4 c5
  exact ⟨hb, by omega, by omega, by omega⟩
where
  limAv_mono {lim : List (Nat × Nat × Nat)} (h : limAv lim 32 80 = true) : limAv lim 32 64 = true :=
    List.all_eq_true.mpr fun q hq => by
      have := List.all_eq_true.mp h q hq
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this ⊢
      omega

/-- Position `c`'s value. -/
theorem eval_posS [Labels] (E : Env) (c : Nat) : (posS c).eval E = E.regs .rax + BitVec.ofNat 64 (64 * c) := by
  induction c with
  | zero => show E.regs .rax = _; rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm
  | succ c ih =>
    show BinOp.apply .add .W64 (BitVec.ofNat 64 64) ((posS c).eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [ih, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

section
variable [Host]

/-- **From 117 to row 0's head**: the rows zero. -/
theorem s117 {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat}
    (st : MachineState) (hM : M117 k c m i j st) :
    Eventually (step1 Host.exe) (H120 k c m i j 0 fun _ _ => 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hM.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (fr []) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  ok_split w117_ok with f0 rax0 rcx0 kp0 mem0 rg0
  unfold kp at kp0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  walk_leaves hp w117 hwf hM.pc hm []
  have hww : writesWithin w117.S0 [] = true := by rw [writesWithin, mem0]; rfl
  have hf1 := frW hm' hwf hww rfl (by decide)
  have hK : Kz c m i j (fun _ _ => 0) st :=
    ⟨hM.bk, hM.r13, hM.w64, hM.w72, hM.w136, fun t ht x hx => hM.rows t ht x hx⟩
  refine .done _ ⟨hpc', kz_keep hpre hK hf1 (fun p hp => ?_) (by reg_auto [hI.rsp]) (by reg_auto [hI.r12])
    (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf) (by reg_auto []), by decide, by reg_auto [], by reg_auto []⟩
  obtain ⟨q, hq, -⟩ := hp
  exact absurd hq (List.not_mem_nil)

/-- **A row's head to step 0's.** -/
theorem s120 {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j r : Nat}
    {ra : Nat → Nat → BitVec 64} (st : MachineState) (hH : H120 k c m i j r ra st) :
    Eventually (step1 Host.exe) (H126 k c m i j r 0 ra) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hH.kz
  have hI := hK.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (fr []) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  ok_split w120_ok with f0 rbx0 rcx0 kp0 h104 h112 ww0 rg0
  unfold kp at kp0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  walk_leaves hp w120 hwf hH.pc hm []
  have hf1 := frW hm' hwf ww0 rfl (by decide)
  have hW : ∀ o, o + 8 ≤ 92032 → fw m st'.data.dmem o = (loadSym w120.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 92032) (by rw [rg0]; rfl) rfl ho
  have hc1 : rcx1.eval E = BitVec.ofNat 64 (r + 1) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hH.rcx, ← BitVec.ofNat_add]
  refine .done _ ⟨hpc', kz_keep hpre hK hf1 (limF_kw g1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by reg_auto [hI.rsp]) (by reg_auto [hI.r12]) (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf)
    (by reg_auto []), hH.lt, by decide, by reg_auto [], ?_, ?_, ?_⟩
  · rw [show jsN r 0 0 = 320 * r by unfold jsN; omega]
    reg_auto [hH.rax]
  · rw [hW 104 (by decide), h104, hc1]
  · rw [hW 112 (by decide), h112]
    exact hH.rax

/-- **A step's head to run 0's**: the five positions stored. -/
theorem s126 {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j r z : Nat}
    {ra : Nat → Nat → BitVec 64} (st : MachineState) (hH : H126 k c m i j r z ra st) :
    Eventually (step1 Host.exe) (H144 k c m i j r z 0 ra) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hH.kz
  have hI := hK.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (fr []) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  ok_split w126_ok with f0 rbx0 r150 kp0 h120 h128 hpos ww0 rg0
  unfold kp at kp0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  walk_leaves hp w126 hwf hH.pc hm []
  have hf1 := frW hm' hwf ww0 rfl (by decide)
  have hW : ∀ o, o + 8 ≤ 92032 → fw m st'.data.dmem o = (loadSym w126.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 92032) (by rw [rg0]; rfl) rfl ho
  have hX : ∀ p, limF m [(0, 120, 136), (0, 160, 200), (0, 928, 968)] p →
      (F m).toNat + 120 ≤ p.toNat ∧ p.toNat < (F m).toNat + 968 := by
    rintro p ⟨q, hq, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only at a b <;> omega
  have hK1 := kz_keep hpre hK hf1 (limF_kw g1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by reg_auto [hI.rsp]) (by reg_auto [hI.r12]) (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf)
    (by reg_auto [])
  have hw : ∀ o, o + 8 ≤ 120 → fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho =>
    fw_keep hpre hf1 (by omega) fun p hp => by have := hX p hp; omega
  refine .done _ ⟨hpc', ⟨hK1, hH.lr, hH.lz, (hw 104 (by omega)).trans hH.w104, (hw 112 (by omega)).trans hH.w112,
    ?_, ?_, fun c hc => ?_⟩, by decide, by reg_auto [], ?_, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  · rw [hW 120 (by decide), h120]
    exact hH.rax
  · rw [hW 128 (by decide), h128]
    exact hH.rbx
  · rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hpos c (List.mem_range.mpr hc)), eval_posS,
      show E.regs .rax = st.data.regs.get64 .rax from rfl, hH.rax, ← BitVec.ofNat_add]
    unfold jsN
    congr 1
  · rw [Nat.mul_zero, Nat.add_zero]
    reg_auto []

end

end

end X86.Pilot.NC4BodySteps6
