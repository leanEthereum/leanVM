module

public import X86.Pilot.NC35Model
public import X86.Pilot.NC35Walks
public import X86.Spec.EnvKit
public import X86.Spec.CallStep
public import X86.Cfg.Tac
import all X86.Pilot.NC35Walks
public meta import X86.Code.F.New_call_35
public meta import X86.Sym

/-!
# `Terms::project`'s pool task (`New_call_35`): the frame, the entry and the exit

The frame's place below the saves (`geo`), the prologue to the first task's head or the exit (`entry`: `wE`, `wP`),
and the exit's pops and return (`exitStep`: `wX`).
-/

namespace X86.Pilot.NC35Steps1

open X86.Sym X86.Cfg X86.Code.F.New_call_35 X86.Pilot.NC35Walks X86.Pilot.NC35Model X86.Alloc X86.AllocModel

@[expose] public section

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

/-- A register a walk keeps. -/
theorem keep_reg [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) (q : Reg64) (hq : q ∈ qs) : d.regs.get64 q = (Sym.reg q).eval E :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

/-- RSP after the prologue's alignment: the frame's base plus 5888. -/
theorem rsp_al {m : MachineData} (x : BitVec 64) (hx : x = SA m) :
    BinOp.apply .and .W64 x (BitVec.ofNat 64 18446744073709551584) = G m + BitVec.ofNat 64 5888 := by
  subst hx
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold G
  exact (BitVec.sub_add_cancel _ _).symm

def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]

theorem wX_pops : popsOk wX.S0 0 pops = true := by decide +kernel

variable [AllocModel]

omit [AllocModel] in
theorem geo_nat (r s : Nat) (hl : s + 8192 ≤ r) (k0 : r - (s + 8192) + (s + 8200) ≤ 2 ^ 64) :
    (32 * ((r - 48) / 32) - 5888) % 32 = 0 ∧ r - (s + 8192) + s + 2000 ≤ 32 * ((r - 48) / 32) - 5888 ∧
      32 * ((r - 48) / 32) - 5888 + 5888 ≤ r - 48 ∧ r - (s + 8192) + (s + 8200) ≤ 2 ^ 64 := by
  refine ⟨?_, ?_, ?_, k0⟩ <;> clear k0 <;> omega

theorem geo {m : MachineData} (hpre : Pre m) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (Z m).toNat = (rspOf m).toNat - (stack + 8192) ∧ (G m).toNat % 32 = 0 ∧
      (Z m).toNat + stack + 2000 ≤ (G m).toNat ∧ (G m).toNat + 5888 ≤ (SA m).toNat ∧
      (Z m).toNat + (stack + 8200) ≤ 2 ^ 64 := by
  have hl := hpre.sp
  have k0 := hpre.kNw
  have hr := (rspOf m).isLt
  unfold NoWrap at k0
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hz : (Z m).toNat = (rspOf m).toNat - (stack + 8192) := by
    unfold Z; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  have hg : (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 5888 := by
    unfold G; rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]; omega
  rw [hz] at k0
  obtain ⟨n1, n2, n3, n4⟩ := geo_nat _ _ hl k0
  rw [hsa, hz, hg]
  exact ⟨rfl, rfl, n1, n2, n3, n4⟩

theorem g_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 5888) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega)]

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o n : Nat} (h : o + n ≤ 5888) :
    Mapped d (G m + BitVec.ofNat 64 o) n ∧ NoWrap (G m + BitVec.ofNat 64 o) n := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have e := g_add hpre (o := o) (by omega)
  exact part_ok hpre.kMap hpre.kNw hk (by rw [e]; omega) (by rw [e]; omega)

theorem mapG0 {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 5888 ∧ NoWrap (G m) 5888 := by
  have h := mapG hpre hk (o := 0) (n := 5888) (by decide)
  rwa [BitVec.add_zero] at h

/-- The saves' region, inside the stack. -/
theorem mapSA {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (SA m) 56 ∧ NoWrap (SA m) 56 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-- The saves and the return address lie above the frame. -/
theorem svWs_G {m : MachineData} (hpre : Pre m) : ∀ p ∈ svWs m, ∀ j < 8,
    ¬((G m).toNat ≤ (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat ∧
      (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat < (G m).toNat + 5888) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  intro p hp j hj hL
  have hp1 : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hL
  omega

/-- No slot below `s`. -/
theorem done_le {m : MachineData} {V : MachineData → Nat → Nat → BitVec 64} {d : DataMem} {b : Nat}
    (h : b ≤ sOf m) : Done m V d b :=
  ⟨fun _ h1 h2 => absurd h2 (by omega), fun _ _ h1 h2 h3 => absurd h3 (by omega)⟩

section
variable [Host]

/-- The pushes: the saves and the return address as `CallFrame` has them, RSP at the frame's base plus 5888. -/
theorem push_cf {m : MachineData} (hpre : Pre m) {st1 : MachineState}
    (hm1 : Match (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0) wE.S0 st1.data) :
    CallFrame m (SA m) (svWs m) st1.data ∧ rspOf st1.data = G m + BitVec.ofNat 64 5888 ∧
      st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 ∧
      SameOutside m.dmem st1.data.dmem (InRange (SA m + BitVec.ofNat 64 0) 48) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hSA := mapSA hpre (Kept.refl _)
  have hwf0 : (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨hSA, trivial⟩ (List.pairwise_singleton _ _)
  ok_split wE_ok with hkp hbp1 hsp1 hs0 hs1 hs2 hs3 hs4 hs5 hww1 hrg1
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (SA m + BitVec.ofNat 64 0) 48) :=
    hm1.sameOutside_range hwf0 hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hSA.2.mono (by omega))
      (by decide)
  have hw : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (SA m + BitVec.ofNat 64 o) =
      (loadSym wE.S0.mem 0 o 8).eval (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0) :=
    fun o ho => hm1.word hwf0 (r := 0) (sz := 56) (by rw [hrg1]; rfl) rfl ho
  refine ⟨⟨fun p hp => ?_, hm1.df, hm1.kept hwf0⟩, ?_, (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40), hf1⟩
  · simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hw 0 (by decide)).trans (by rw [hs0]; rfl)
    · exact (hw 8 (by decide)).trans (by rw [hs1]; rfl)
    · exact (hw 16 (by decide)).trans (by rw [hs2]; rfl)
    · exact (hw 24 (by decide)).trans (by rw [hs3]; rfl)
    · exact (hw 32 (by decide)).trans (by rw [hs4]; rfl)
    · exact (hw 40 (by decide)).trans (by rw [hs5]; rfl)
    · show word st1.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
      rw [hf1.word fun j hj h => by
        rw [inRange_iff (by rw [BitVec.add_zero]; omega), BitVec.add_zero,
          toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
        omega, sa48]
  · rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    exact rsp_al _ (ptr0 rfl)

/-- **The entry**: the pushes, the frame, the closure's copies; the first task's head, or no tasks. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m)
    (V : MachineData → Nat → Nat → BitVec 64) :
    Eventually (step1 Host.exe) (fun st => At32 k m V (sOf m) st ∨ EX k m V st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hSA := mapSA hpre (Kept.refl _)
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨hSA, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  refine walk_then hp wE hwf0 (by walk_ret) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hrsp1, hrbp1, hf1⟩ := push_cf hpre hm1
  ok_split wE_ok with hkp hbp1 hsp1 hs0 hs1 hs2 hs3 hs4 hs5 hww1 hrg1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrdi1 : st1.data.regs.get64 .rdi = clOf m := keep_reg hm1 hkp .rdi (by simp)
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := keep_reg hm1 hkp .rsi (by simp)
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := keep_reg hm1 hkp .rdx (by simp)
  have hmG := mapG0 hpre hk1
  have hCm := hpre.cMap
  have hCn := hpre.cNw
  have hCa := hpre.cK
  unfold Apart at hCa
  have c0 := hCn
  unfold NoWrap at c0
  let EP := Env.ofMachine st1.data [(G m, 5888), (clOf m, 56)] (fun _ => 0) 0
  have a1 : Apart (G m) 5888 (clOf m) 56 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨hmG, ⟨hCm.of_kept hk1, hCn⟩, trivial⟩ (by simp [EP, a1])
  have hcl1 : ∀ o, o + 8 ≤ 56 → (Sym.load 1 o 8).eval EP = cw m o := fun o ho => by
    have e : (clOf m + BitVec.ofNat 64 o).toNat = (clOf m).toNat + o := toNat_add_ofNat _ _ (by omega)
    refine (load_eq (r := 1) rfl (hCm.of_kept hk1) ho).trans (keepW hf1 (by rw [e]; omega) fun p hp => ?_)
    rw [inRange_iff (by rw [BitVec.add_zero]; omega), BitVec.add_zero] at hp
    rw [e]
    omega
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [5888, 56] [(.rsp, .ptr 0 5888)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 5888).symm, trivial⟩ trivial trivial trivial
    exact (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 5888) rfl]; omega)).withAlias
      (hrdi1.trans (ptr0 rfl).symm)
  ok_split wP_ok with p0cs p0kp p0sp p0ww p0rg p1kp p1bx p1r13 p1ax p1r8 p1r14 p1r15 p1sp p116 p148 p1320 p1328
    p1344 p1352 p1360 p1ww p1rg
  -- What the prologue's walk keeps: the saves and the return address, its writes inside the stack.
  have keep : ∀ (S : SState) (st' : MachineState) (lim : List (Nat × Nat × Nat)), Match EP S st'.data →
      writesWithin S lim = true → lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 5888)) = true →
      CallFrame m (SA m) (svWs m) st'.data ∧ SameOutside m.dmem st'.data.dmem (InRange (Z m) (stack + 8200)) := by
    intro S st' lim hm' hw hl
    have hf := hm'.sameOutside_within hwfP hw
    have hX : ∀ q : BitVec 64, (∃ p ∈ lim, ∃ b sz, EP.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < b.toNat + p.2.2) → (G m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat + 5888 := by
      intro q ⟨p, hp, b, sz, hb, h1, h2⟩
      have hq := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
      rw [show EP.regions = [(G m, 5888), (clOf m, 56)] from rfl, hq.1] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      omega
    refine ⟨hcf1.keep hf (fun p hp j hj h => svWs_G hpre p hp j hj (hX _ h)) hm'.df (hm'.kept hwfP),
      (hf1.trans hf).mono fun q hq => ?_⟩
    rw [inRange_iff (by omega)]
    rcases hq with hq | hq
    · rw [inRange_iff (by rw [BitVec.add_zero]; omega), BitVec.add_zero] at hq
      omega
    · have := hX q hq
      omega
  refine walk_then hp wP hwfP (by walk_ret) hpc1 hmP ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No tasks.
    have hes0 : (m.regs.get64 .rdx).toNat ≤ (m.regs.get64 .rsi).toNat := by leaf_nat hc [hrsi1, hrdx1]
    have hes : eOf m ≤ sOf m := hes0
    obtain ⟨hcf, hfr⟩ := keep _ st' _ hm' p0ww (by decide)
    exact ⟨hpc', (reg_cs hm' p0cs (q := .rbp) rfl).trans hrbp1, hcf, done_le hes,
      hfr.mono fun q hq => .inr (.inr (.inl hq))⟩
  · -- The first task's head.
    have hlt0 : (m.regs.get64 .rsi).toNat < (m.regs.get64 .rdx).toNat := by leaf_nat hc [hrsi1, hrdx1]
    have hlt : sOf m < eOf m := hlt0
    obtain ⟨hcf, hfr⟩ := keep _ st' _ hm' p1ww (by decide)
    have hw : ∀ o, o + 8 ≤ 5888 → fwd m st'.data.dmem o = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 5888) (by rw [p1rg]; rfl) rfl ho
    refine ⟨⟨hpc', Nat.le_refl _, hlt, (reg_of hm' p1bx).trans (hrsi1.trans (toN _)),
      (reg_of hm' p1r13).trans hrdx1, (reg_of hm' p1ax).trans (hcl1 0 (by decide)),
      (reg_of hm' p1r8).trans (hcl1 24 (by decide)), (reg_of hm' p1r14).trans (eval_ptr rfl 1696),
      (reg_of hm' p1r15).trans (eval_ptr rfl 544), (reg_of hm' p1sp).trans (ptr0 rfl),
      (keep_reg hm' p1kp .rbp (by simp)).trans hrbp1, hcf, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      hfr.mono fun q hq => .inr (.inr (.inl hq))⟩, done_le (Nat.le_refl _)⟩
    · exact (hw 16 (by decide)).trans (by rw [p116]; exact hcl1 24 (by decide))
    · exact (hw 48 (by decide)).trans (by rw [p148]; exact hcl1 32 (by decide))
    · exact (hw 320 (by decide)).trans (by rw [p1320]; exact hcl1 0 (by decide))
    · exact (hw 328 (by decide)).trans (by rw [p1328]; exact hcl1 48 (by decide))
    · exact (hw 344 (by decide)).trans (by rw [p1344]; exact hcl1 16 (by decide))
    · exact (hw 352 (by decide)).trans (by rw [p1352]; exact hcl1 8 (by decide))
    · exact (hw 360 (by decide)).trans (by rw [p1360]; exact hcl1 40 (by decide))

/-- **The exit**: the saves popped, the return. -/
theorem exitStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m)
    {V : MachineData → Nat → Nat → BitVec 64} (st : MachineState) (hX : EX k m V st) :
    Eventually (step1 Host.exe) (Ret V m) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hcf := hX.cf
  obtain ⟨hmS, hnS⟩ := mapSA hpre hcf.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with s0kp s0bx s0bp s0sp s012 s013 s014 s015 s0mem s0rg
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
  have hw : ∀ p ∈ svWs m, word st.data.dmem (SA m + BitVec.ofNat 64 p.1) = p.2 := hcf.words
  refine ⟨exit_ret (sz := 56) (o := 48) rfl hmS (by decide) (hw (48, word m.dmem (rspOf m)) (by simp [svWs])) hpc',
    exit_rsp hm' rfl s0sp (by rw [← sa48 m, BitVec.add_assoc]; rfl), hd ▸ hX.done, hd ▸ hX.frame,
    exit_saved hm' rfl hmS wX_pops (fun p hp => ?_)
      (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved, pops])).elim), hd ▸ hcf.kept,
    hm'.df.trans hcf.df⟩
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hw (0, m.regs.get64 .rbx) (by simp [svWs])⟩
  · exact ⟨by decide, hw (8, m.regs.get64 .r12) (by simp [svWs])⟩
  · exact ⟨by decide, hw (16, m.regs.get64 .r13) (by simp [svWs])⟩
  · exact ⟨by decide, hw (24, m.regs.get64 .r14) (by simp [svWs])⟩
  · exact ⟨by decide, hw (32, m.regs.get64 .r15) (by simp [svWs])⟩
  · exact ⟨by decide, hw (40, m.regs.get64 .rbp) (by simp [svWs])⟩

end

end

end X86.Pilot.NC35Steps1
