module

public import X86.Pilot.NC35Steps1
import all X86.Pilot.NC35Walks
public meta import X86.Code.F.New_call_35
public meta import X86.Sym

/-!
# `Terms::project`'s pool task (`New_call_35`): the entry and the exit keep the registry

`NC35Steps1.entry` and `NC35Steps1.exitStep` with what their walks also give: the entry writes only the stack, so the
registry (`live`) is as at the call; the exit writes no memory.
-/

namespace X86.Pilot.NC35RegEntry

open X86.Sym X86.Cfg X86.Code.F.New_call_35 X86.Pilot.NC35Walks X86.Pilot.NC35Model X86.Alloc X86.AllocModel
open X86.Pilot.NC35Steps1

@[expose] public section

section
variable [AllocModel]

/-- A change within the stack keeps the registry. -/
theorem live_z {m : MachineData} (hpre : Pre m) {d : DataMem}
    (h : SameOutside m.dmem d (InRange (Z m) (stack + 8200))) : live d = live m.dmem :=
  live_congr fun _ hi => h _ (hpre.kG.notIn0 hpre.kNw base_nw (Nat.le_refl _) hi)

variable [XHost]

/-- **The entry** (`NC35Steps1.entry`), the registry as at the call. -/
theorem entryR {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m)
    (V : MachineData → Nat → Nat → BitVec 64) :
    Eventually (stepX) (fun st => (At32 k m V (sOf m) st ∨ EX k m V st) ∧ live st.data.dmem = live m.dmem)
      ⟨m, Host.addrOf k⟩ := by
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
  refine walk_then hp wP hwfP (by walk_ret) hpc1 hmP ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, trivial⟩
  · -- No tasks.
    have hes0 : (m.regs.get64 .rdx).toNat ≤ (m.regs.get64 .rsi).toNat := by leaf_nat hc [hrsi1, hrdx1]
    have hes : eOf m ≤ sOf m := hes0
    obtain ⟨hcf, hfr⟩ := keep _ st' _ hm' p0ww (by decide)
    exact ⟨.inr ⟨hpc', (reg_cs hm' p0cs (q := .rbp) rfl).trans hrbp1, hcf, done_le hes,
      hfr.mono fun q hq => .inr (.inr (.inl hq))⟩, live_z hpre hfr⟩
  · -- The first task's head.
    have hlt0 : (m.regs.get64 .rsi).toNat < (m.regs.get64 .rdx).toNat := by leaf_nat hc [hrsi1, hrdx1]
    have hlt : sOf m < eOf m := hlt0
    obtain ⟨hcf, hfr⟩ := keep _ st' _ hm' p1ww (by decide)
    have hw : ∀ o, o + 8 ≤ 5888 → fwd m st'.data.dmem o = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 5888) (by rw [p1rg]; rfl) rfl ho
    refine ⟨.inl ?_, live_z hpre hfr⟩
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

/-- **The exit** (`NC35Steps1.exitStep`), the memory unchanged. -/
theorem exitR {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m)
    {V : MachineData → Nat → Nat → BitVec 64} (st : MachineState) (hX : EX k m V st) :
    Eventually (stepX) (fun st' => Ret V m st' ∧ st'.data.dmem = st.data.dmem) st := by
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
  refine ⟨⟨exit_ret (sz := 56) (o := 48) rfl hmS (by decide) (hw (48, word m.dmem (rspOf m)) (by simp [svWs])) hpc',
    exit_rsp hm' rfl s0sp (by rw [← sa48 m, BitVec.add_assoc]; rfl), hd ▸ hX.done, hd ▸ hX.frame,
    exit_saved hm' rfl hmS wX_pops (fun p hp => ?_)
      (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved, pops])).elim), hd ▸ hcf.kept,
    hm'.df.trans hcf.df⟩, hd⟩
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

end X86.Pilot.NC35RegEntry
