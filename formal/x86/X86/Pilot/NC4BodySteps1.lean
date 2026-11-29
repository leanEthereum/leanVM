module

public import X86.Pilot.NC4BodyModel
public import X86.Pilot.NC4BodyWalks1
public import X86.Pilot.NC4Steps1

/-!
# `skip::sums`' fold body (`New_call_4`), stage 1: the `block` array zeroed

What a body step keeps (`bk_keep`), the task's head to the zeroing loop (`zstep0`), and one row of it (`zturn`), the
last on to 81.
-/

namespace X86.Pilot.NC4BodySteps1

open X86.Sym X86.Cfg X86.Code.F.New_call_4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyWalks1

@[expose] public section

/-- A body step's writes: below the aligned area, off the constants, the frame words 40 to 64 and the accumulator. -/
def Bw (m : MachineData) (p : BitVec 64) : Prop :=
  Lo m p ∧ Cs m p ∧ (p.toNat < (F m).toNat + 40 ∨ (F m).toNat + 64 ≤ p.toNat) ∧
    (p.toNat < (F m).toNat + 1568 ∨ (F m).toNat + 6752 ≤ p.toNat)

/-- **What a body step keeps.** -/
theorem bk_keep {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {st st' : MachineState} (hB : Bk c m i j st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → Bw m p)
    (hsp : rspOf st'.data = F m + BitVec.ofNat 64 32) (h12 : st'.data.regs.get64 .r12 = 0)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Bk c m i j st' := by
  have hI := hB.it
  have hw : ∀ o, 40 ≤ o → o + 8 ≤ 64 → fw m st'.data.dmem o = fw m st.data.dmem o := fun o h1 h2 =>
    fw_keep hpre hf (by omega) fun p hp => by have := (hX p hp).2.2.1; omega
  exact ⟨⟨hI.ge, hI.lt, hsp, h12, fx_keep hpre hI.fx hf (fun p hp => ⟨(hX p hp).1, (hX p hp).2.1⟩) hrbp hdf hk,
    dn_keep hpre (Nat.le_of_lt hI.lt) hI.dn hf (fun p hp => (hX p hp).1)⟩, hB.ge, hB.lt,
    (hw 40 (by omega) (by omega)).trans hB.w40, (hw 48 (by omega) (by omega)).trans hB.w48,
    (hw 56 (by omega) (by omega)).trans hB.w56, acc_keep hpre hB.acc hf fun p hp => (hX p hp).2.2.2⟩

/-- A frame walk's ranges, decided off the constants and the accumulator, are such writes. -/
theorem limF_bw {m : MachineData} (g : (T0 m).toNat + 1776 ≤ (F m).toNat) {lim : List (Nat × Nat × Nat)}
    (hl : limIn lim 0 92032 = true) (h1 : limAv lim 32 64 = true) (h2 : limAv lim 80 104 = true)
    (h3 : limAv lim 1568 6752 = true) : ∀ p, limF m lim p → Bw m p := by
  intro p hp
  have hlo := limF_lo g hl p hp
  obtain ⟨q, hq, a, b⟩ := hp
  have c1 := List.all_eq_true.mp h1 q hq
  have c2 := List.all_eq_true.mp h2 q hq
  have c3 := List.all_eq_true.mp h3 q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c1 c2 c3
  exact ⟨hlo, by unfold Cs; omega, by omega, by omega⟩

theorem t48_bk {k : Nat} [Host] {c : Cf} {m : MachineData} {i j : Nat} {st : MachineState} (hT : T48 k c m i j st) :
    Bk c m i j st := ⟨hT.it, hT.ge, hT.lt, hT.w40, hT.w48, hT.w56, hT.acc⟩

theorem fw_split (m : MachineData) (d : DataMem) (a b : Nat) :
    fw m d (a + b) = word d (F m + BitVec.ofNat 64 a + BitVec.ofNat 64 b) := by
  unfold fw
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [Host]

/-- **The task's head**: the zero source, the zeroing loop's first row. -/
theorem zstep0 {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat}
    (st : MachineState) (hT : T48 k c m i j st) : Eventually (step1 Host.exe) (Z61 k c m i j 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hT.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SZ0 st.data := by match_auto using [SZ0, fr] [hI.rsp, hI.fx.rbp]
  ok_split wZ0_ok with f0 rax0 kp0 z0 ww0 rg0
  unfold kp at kp0
  walk_leaves hp wZ0 hwf hT.pc hm []
  have hf1 := frW hm' hwf ww0 rfl (by decide)
  unfold frOk at f0
  ok_split f0 with hsp hbp
  have hW : ∀ o, o + 8 ≤ 92032 → fw m st'.data.dmem o = (loadSym wZ0.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 92032) (by rw [rg0]; rfl) rfl ho
  refine .done _ ⟨hpc', bk_keep hpre (t48_bk hT) hf1 (limF_bw g1 (by decide) (by decide) (by decide) (by decide))
    (by reg_auto [hI.rsp]) (by reg_auto [hI.r12]) (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf),
    by reg_auto [hT.r8], by decide, by rw [Nat.mul_zero]; reg_auto [], fun x hx => ?_,
    fun t' ht' => absurd ht' (Nat.not_lt_zero _)⟩
  rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp z0 x (List.mem_range.mpr hx))]
  rfl

/-- **A row of the zeroing loop**: the next row's head, or 81 after the last. -/
theorem zturn {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j t : Nat}
    (st : MachineState) (hZ : Z61 k c m i j t st) :
    Eventually (step1 Host.exe) (fun st' => Z61 k c m i j (t + 1) st' ∨ V81 k c m i j st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hZ.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  have ht := hZ.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmF0 : Mapped st.data.dmem (F m) 58592 := mapped_sub hmF hnF (by omega) (by omega)
  have hrow : (F m + BitVec.ofNat 64 (58592 + 256 * t)).toNat = (F m).toNat + (58592 + 256 * t) :=
    f_add hpre (by omega)
  have hmR : Mapped st.data.dmem (F m + BitVec.ofNat 64 (58592 + 256 * t)) 256 :=
    mapped_sub hmF hnF (by omega) (by omega)
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 58592), (SA m, 56), (F m + BitVec.ofNat 64 (58592 + 256 * t), 256)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hal : rowS.eval E = E.base 2 + BitVec.ofInt 64 (-58560) := by
    rw [show BitVec.ofInt 64 (-58560) = BitVec.ofInt 64 ((18446744073709493056 : Nat) : Int) by decide]
    apply alias_nat rfl
    have hax : (Sym.reg .rax).eval E = BitVec.ofNat 64 (256 * t) := hZ.rax
    show (BinOp.apply .add .W64 ((Sym.ptr 0 32).eval E) ((Sym.reg .rax).eval E)).toNat = _
    have hp32 : (Sym.ptr 0 32).eval E = F m + BitVec.ofNat 64 32 := eval_ptr rfl 32
    rw [hp32, hax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_add, f_add hpre (by omega), BitVec.toNat_ofNat, hrow]
    omega
  have hm : Match E SZ st.data := by
    have h0 : Match E (init [58592, 56, 256] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40)]) st.data := by
      match_auto [hI.rsp, hI.fx.rbp]
    exact ((h0.withAlign (by apply align_nat rfl; omega)).withAlias hal).withAlign (by apply align_nat rfl; omega)
  have e1 : (256#64 + BitVec.ofNat 64 (256 * t)).toNat = 256 * (t + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  ok_split wZ_ok with f0 rax0 kp0 z0 ww0 rg0
  unfold kp at kp0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  -- what both leaves give
  have post : ∀ st' : MachineState, Match E wZ.S0 st'.data →
      Bk c m i j st' ∧ st'.data.regs.get64 .r8 = BitVec.ofNat 64 j ∧
        st'.data.regs.get64 .rax = BitVec.ofNat 64 (256 * (t + 1)) ∧ Z32 m st'.data.dmem 6752 ∧
        ∀ t' < t + 1, Z32 m st'.data.dmem (58592 + 256 * t') := by
    intro st' hm'
    have hf1 := frR hm' hwf ww0 (r := 2) (b := F m + BitVec.ofNat 64 (58592 + 256 * t)) (sz := 256) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(2, 0, 256)], (F m + BitVec.ofNat 64 (58592 + 256 * t)).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (F m + BitVec.ofNat 64 (58592 + 256 * t)).toNat + q.2.2) →
        (F m).toNat + 58592 + 256 * t ≤ p.toNat ∧ p.toNat < (F m).toNat + 58592 + 256 * t + 256 := by
      rintro p ⟨q, hq, a, b⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      rw [hrow] at a b
      exact ⟨by simp only at a; omega, by simp only at b; omega⟩
    have hkp : ∀ o, o + 8 ≤ 58592 + 256 * t → fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho =>
      fw_keep hpre hf1 (by omega) fun p hp => by have := hX p hp; omega
    refine ⟨bk_keep hpre hB hf1 (fun p hp => by have := hX p hp; unfold Bw Lo Cs; omega) (by reg_auto [hI.rsp])
      (by reg_auto [hI.r12]) (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf), by reg_auto [hZ.r8],
      by reg_auto [hZ.rax], fun x hx => (hkp _ (by omega)).trans (hZ.src x hx), fun t' ht' x hx => ?_⟩
    rcases Nat.lt_or_ge t' t with h | h
    · exact (hkp _ (by omega)).trans (hZ.rows t' h x hx)
    · obtain rfl : t' = t := by omega
      rw [fw_split, hm'.word hwf (r := 2) (sz := 256) (by rw [rg0]; rfl) rfl (o := 8 * x) (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp z0 x (List.mem_range.mpr hx))]
      show E.load 0 (6752 + 8 * x) 8 = 0
      rw [load_eq rfl hmF0 (by omega)]
      exact hZ.src x hx
  walk_leaves hp wZ hwf hZ.pc hm []
  · have hlt : t + 1 < 130 := by leaf_nat hc [hZ.rax]
    obtain ⟨h1, h2, h3, h4, h5⟩ := post st' hm'
    exact .done _ (.inl ⟨hpc', h1, h2, hlt, h3, h4, h5⟩)
  · have heq : t = 129 := by leaf_nat hc [hZ.rax]
    obtain ⟨h1, h2, -, -, h5⟩ := post st' hm'
    exact .done _ (.inr ⟨hpc', h1, h2, fun t' ht' => h5 t' (by omega)⟩)

end

end

end X86.Pilot.NC4BodySteps1
