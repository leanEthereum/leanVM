module

public import X86.Pilot.NewCall0Model
public import X86.Pilot.NewCall0Walks
public import X86.Spec.EnvKit
public import X86.Spec.CallStep
public import X86.Cfg.Tac
public import X86.Cfg.Tac2
import all X86.Pilot.NewCall0Walks
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the frame and the entry

The frame's place below the entry's RSP (`geo`), and the prologue to the first head or, with no index, the return
(`entry`, `w0`).
-/

namespace X86.Pilot.NewCall0Steps1

open X86.Sym X86.Cfg X86.Code.F.New_call X86.Pilot.NewCall0Walks X86.Pilot.NewCall0Model X86.Alloc X86.AllocModel

@[expose] public section

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A register a walk keeps. -/
theorem keep_reg [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) (q : Reg64) (hq : q ∈ qs) : d.regs.get64 q = (Sym.reg q).eval E :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

theorem r_add (m : MachineData) : R m + BitVec.ofNat 64 3384 = rspOf m := BitVec.sub_add_cancel _ _

theorem r_sa (m : MachineData) : R m + BitVec.ofNat 64 3336 = SA m := by
  unfold R SA
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem r_ret8 (m : MachineData) : R m + BitVec.ofNat 64 3392 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 3392 = BitVec.ofNat 64 3384 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, r_add]

variable [AllocModel]

/-- The frame as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (R m).toNat = (rspOf m).toNat - 3384 ∧ (SA m).toNat = (rspOf m).toNat - 48 ∧
      (Z m).toNat = (rspOf m).toNat - (stack + KS) ∧ stack + KS ≤ (rspOf m).toNat ∧
      (Z m).toNat + (stack + KS + 8) ≤ 2 ^ 64 ∧ (R m).toNat % 16 = 0 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hl := hpre.sp
  have hal := hpre.al
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk : KS = 65536 := rfl
  have hR : (R m).toNat = (rspOf m).toNat - 3384 := by
    unfold R; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hS : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hZ : (Z m).toNat = (rspOf m).toNat - (stack + KS) := by
    unfold Z; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hR, hS, hZ, hl, k0, ?_, by omega⟩
  rw [hR]
  omega

theorem r_off {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 3392) :
    (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := geo hpre
  have hk : KS = 65536 := rfl
  rw [toNat_add_ofNat (R m) o (by omega)]

/-- The frame's region, inside the stack window. -/
theorem mapR {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (R m) 3392 ∧ NoWrap (R m) 3392 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-- A byte of the frame's region is in the stack window. -/
theorem r_in_Z {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : (R m).toNat ≤ q.toNat)
    (h' : q.toNat < (R m).toNat + 3392) : InRange (Z m) (stack + KS + 8) q := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  rw [inRange_iff (by omega)]
  omega

/-- The saves and the return address: frame offsets 3336 to 3392. -/
theorem svWs_off {m : MachineData} (hpre : Pre m) : ∀ p ∈ svWs m, ∀ j < 8,
    (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (R m).toNat + 3336 + p.1 + j ∧ p.1 ≤ 48 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  intro p hp j hj
  have hp1 : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine ⟨?_, hp1⟩
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- The registry's entries through writes inside the stack window. -/
theorem live_Z {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (Z m) (stack + KS + 8) q) : ∀ q, live d' q = live d q :=
  fun q => congrFun (AllocModel.live_congr fun _ hi =>
    hf _ fun hx => not_inRange_of_apart hpre.kG.symm AllocModel.base_nw hpre.kNw hi (hX _ hx)) q

/-- No slot below `s`. -/
theorem done_le {m : MachineData} {RV : SlotV} {BL : SlotB} {d : DataMem} {b : Nat} (h : b ≤ sOf m) :
    Done m RV BL d b :=
  ⟨fun _ => d, fun _ h1 h2 => absurd h2 (by omega), fun _ _ h1 h2 h3 => absurd h3 (by omega)⟩

section
variable [XHost]

/-- **The entry**: the pushes, the frame's constants; the first head, or with no index the return. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (RV : SlotV) (BL : SlotB) :
    Eventually (stepX) (fun st => At42 k m RV BL (sOf m) st ∨ Ret RV BL m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hr := (rspOf m).isLt
  obtain ⟨hmR, hnR⟩ := mapR hpre (Kept.refl _)
  have hCm := hpre.cMap
  have hCn := hpre.cNw
  have hCa := hpre.cK
  unfold Apart at hCa
  have c0 := hCn
  unfold NoWrap at c0
  have a1 : Apart (R m) 3392 (clOf m) 88 := by unfold Apart; omega
  let E := Env.ofMachine m [(R m, 3392), (clOf m, 88)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmR, hnR⟩, ⟨hCm, hCn⟩, trivial⟩ (List.pairwise_pair.mpr a1)
  have hm : Match E S0 m := by
    have h0 : Match E (init [3392, 88] [(.rsp, .ptr 0 3384)]) m :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 3384).trans (r_add m)).symm, trivial⟩ trivial trivial
        trivial
    exact (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega)).withAlias
      (ptr0 rfl).symm
  have hcl : ∀ o, o + 8 ≤ 88 → (Sym.load 1 o 8).eval E = cw m o := fun o ho => load_eq (r := 1) rfl hCm ho
  have hld : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = fwd m m.dmem o := fun o ho => load_eq (r := 0) rfl hmR ho
  ok_split w0_ok with e0cs e0kp e0sp e0dx e0bx e012 e013 e014 e015 e0bp e0ww e0rg e1kp e1ax e1bp e1sp e112 e113
    e115 e1072 e1080 e1104 e1112 e1120 e1128 e1088 e1096 e832 e1136 e1144 e1160 e1152 e1168 e1bx e1r12 e1r13 e1r14
    e1r15 e1rbp e1ww e1rg
  -- What a leaf keeps: the bytes outside its writes in region 0, the return address.
  have keep : ∀ (S : SState) (st' : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st'.data →
      writesWithin S lim = true → lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 3384)) = true →
      SameOutside m.dmem st'.data.dmem (fun q => (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3384) := by
    intro S st' lim hm' hw hl
    refine (hm'.sameOutside_within hwf hw).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    have hq := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    rw [show E.regions = [(R m, 3392), (clOf m, 88)] from rfl, hq.1] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    omega
  have toZ : ∀ (d : DataMem),
      SameOutside m.dmem d (fun q => (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3384) →
      ∀ b, SameOutside m.dmem d (XT m b) := fun d hf b => hf.mono fun q hq => .inr (.inr (.inl
        (r_in_Z hpre hq.1 (by omega))))
  have hret : word m.dmem (R m + BitVec.ofNat 64 3384) = word m.dmem (rspOf m) := by rw [r_add]
  have hlv : ∀ (d : DataMem),
      SameOutside m.dmem d (fun q => (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3384) →
      ∀ q, live d q = live m.dmem q := fun d hf =>
    live_Z hpre hf fun q hq => r_in_Z hpre hq.1 (by omega)
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No index: the return.
    have hes0 : (m.regs.get64 .rdx).toNat ≤ (m.regs.get64 .rsi).toNat := by
      have h1 := hc
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, ultN, and_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Nat.not_lt] at h1
      exact h1
    have hes : eOf m ≤ sOf m := hes0
    have hf := keep _ st' _ hm' e0ww (by decide)
    refine ⟨exit_ret (r := 0) (sz := 3392) (o := 3384) rfl hmR (by decide) hret hpc',
      exit_rsp hm' rfl e0sp (r_ret8 m), ⟨done_le hes, toZ _ hf _, fun q _ => hlv _ hf q,
      fun q hq => reg_cs hm' e0cs hq, hm'.kept hwf, hm'.df⟩⟩
  · -- The first head.
    have hlt0 : (m.regs.get64 .rsi).toNat < (m.regs.get64 .rdx).toNat := by
      have h1 := hc
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, ultN, and_true, Bool.not_eq_false', decide_eq_true_eq] at h1
      exact h1
    have hlt : sOf m < eOf m := hlt0
    have hf := keep _ st' _ hm' e1ww (by decide)
    have hw : ∀ o, o + 8 ≤ 3392 → fwd m st'.data.dmem o = (loadSym w0.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 3392) (by rw [e1rg]; rfl) rfl ho
    have hcf : CallFrame m (SA m) (svWs m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩
      have e : ∀ o, o ≤ 48 → SA m + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (3336 + o) := fun o _ => by
        rw [← r_sa, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [e 0 (by decide)]; exact (hw 3336 (by decide)).trans (by rw [e1bx]; rfl)
      · rw [e 8 (by decide)]; exact (hw 3344 (by decide)).trans (by rw [e1r12]; rfl)
      · rw [e 16 (by decide)]; exact (hw 3352 (by decide)).trans (by rw [e1r13]; rfl)
      · rw [e 24 (by decide)]; exact (hw 3360 (by decide)).trans (by rw [e1r14]; rfl)
      · rw [e 32 (by decide)]; exact (hw 3368 (by decide)).trans (by rw [e1r15]; rfl)
      · rw [e 40 (by decide)]; exact (hw 3376 (by decide)).trans (by rw [e1rbp]; rfl)
      · show word st'.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
        rw [e 48 (by decide), hf.word fun j hj h => by
          have e1 := r_off hpre (o := 3384) (by omega)
          rw [show 3336 + 48 = 3384 from rfl, toNat_add_ofNat (R m + BitVec.ofNat 64 3384) j (by omega), e1] at h
          omega, hret]
    refine ⟨⟨hpc', Nat.le_refl _, hlt, (keep_reg hm' e1kp .rsi (by simp)).trans (toN _),
      (reg_of hm' e112).trans (eval_ptr rfl 1232), (reg_of hm' e113).trans (eval_ptr rfl 1247),
      (reg_of hm' e115).trans (eval_ptr rfl 592), reg_of hm' e1bp, (reg_of hm' e1sp).trans (eval_ptr rfl 16), hcf,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, toZ _ hf _⟩, done_le (Nat.le_refl _),
      fun q _ => hlv _ hf q⟩
    · exact (hw 832 (by decide)).trans (by rw [e832]; exact hcl 64 (by decide))
    · exact (hw 1072 (by decide)).trans (by rw [e1072]; rfl)
    · exact (hw 1080 (by decide)).trans (by rw [e1080]; exact hcl 40 (by decide))
    · exact (hw 1088 (by decide)).trans (by rw [e1088]; exact hcl 56 (by decide))
    · exact (hw 1096 (by decide)).trans (by rw [e1096]; exact hcl 72 (by decide))
    · refine (hw 1104 (by decide)).trans ?_
      rw [e1104]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 128) ((Sym.load 1 32 8).eval E) = _
      rw [hcl 32 (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · exact (hw 1112 (by decide)).trans (by rw [e1112]; exact hcl 32 (by decide))
    · exact (hw 1120 (by decide)).trans (by rw [e1120]; exact hcl 16 (by decide))
    · exact (hw 1128 (by decide)).trans (by rw [e1128]; exact hcl 24 (by decide))
    · exact (hw 1136 (by decide)).trans (by rw [e1136]; exact hcl 48 (by decide))
    · exact (hw 1144 (by decide)).trans (by rw [e1144]; exact hcl 8 (by decide))
    · exact (hw 1152 (by decide)).trans (by rw [e1152]; exact hcl 80 (by decide))
    · exact (hw 1160 (by decide)).trans (by rw [e1160]; exact hcl 0 (by decide))
    · exact (hw 1168 (by decide)).trans (by rw [e1168]; rfl)

end

end

end X86.Pilot.NewCall0Steps1
