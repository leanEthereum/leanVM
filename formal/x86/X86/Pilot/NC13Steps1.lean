module

public import X86.Pilot.NC13Inv
public import X86.Cfg.Tac
public import X86.Spec.Bytes
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_48a0ed0b
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): the entry and the exit

The prologue to the first block's head or the exit (`entry`: `wE`, `wP`), and the exit's pops and return (`exitStep`:
`wX`).
-/

namespace X86.Pilot.NC13Steps1

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv

@[expose] public section

/-- A register a walk keeps. -/
theorem keep_reg [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) (q : Reg64) (hq : q ∈ qs) : d.regs.get64 q = (Sym.reg q).eval E :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

/-- RSP after the prologue's alignment: the frame's base plus 32. -/
theorem rsp_al {m : MachineData} (x : BitVec 64) (hx : x = SA m) :
    BinOp.apply .sub .W64 (BinOp.apply .and .W64 x (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 2336) =
      G m + BitVec.ofNat 64 32 := by
  subst hx
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold G
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
  omega

def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]

theorem wX_pops : popsOk wX.S0 0 pops = true := by decide +kernel

section
variable [XHostV]

/-- The pushes: the saves and the return address as `CallFrame` has them, RSP at the frame's base plus 32. -/
theorem push_cf {m : MachineData} (hpre : Pre m) {st1 : MachineState}
    (hm1 : Match (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0) wE.S0 st1.data) :
    CallFrame m (SA m) (svWs m) st1.data ∧ rspOf st1.data = G m + BitVec.ofNat 64 32 ∧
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

/-- **The entry**: the pushes, the frame, the closure's copies; the first block's head, or no blocks. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreX m) :
    Eventually (stepX) (fun st => At22 k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hSA := mapSA hP (Kept.refl _)
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨hSA, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  refine walk_then hp wE hwf0 (by walk_ret) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hrsp1, hrbp1, hf1⟩ := push_cf hP hm1
  ok_split wE_ok with hkp hbp1 hsp1 hs0 hs1 hs2 hs3 hs4 hs5 hww1 hrg1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrdi1 : st1.data.regs.get64 .rdi = clP m := keep_reg hm1 hkp .rdi (by simp)
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := keep_reg hm1 hkp .rsi (by simp)
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := keep_reg hm1 hkp .rdx (by simp)
  have hmG := mapG0 hP hk1
  obtain ⟨hCm, hCn, hCa⟩ := envQ hP (q := (clP m, 40)) (by simp [env0])
  dsimp only at hCm hCn hCa
  unfold Apart at hCa
  have c0 := hCn
  unfold NoWrap at c0
  let EP := Env.ofMachine st1.data [(G m, 2368), (clP m, 40)] (fun _ => 0) 0
  have a1 : Apart (G m) 2368 (clP m) 40 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨hmG, ⟨hCm.of_kept hk1, hCn⟩, trivial⟩ (by simp [EP, a1])
  have hcl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EP = cw m o := fun o ho => by
    have e : (clP m + BitVec.ofNat 64 o).toNat = (clP m).toNat + o := toNat_add_ofNat _ _ (by omega)
    refine (load_eq (r := 1) rfl (hCm.of_kept hk1) ho).trans (keepW hf1 (by rw [e]; omega) fun p hp => ?_)
    rw [inRange_iff (by rw [BitVec.add_zero]; omega), BitVec.add_zero] at hp
    rw [e]
    omega
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [2368, 40] [(.rsp, .ptr 0 32)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    exact (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias
      (hrdi1.trans (ptr0 rfl).symm)
  ok_split wP_ok with p0cs p0kp p0sp p0128 p0ww p0rg p1cs p1kp p1ax p1cx p1sp p196 p1112 p1120 p1104 p1128 p1ww p1rg
  -- What the prologue's walk keeps: the saves and the return address, its writes inside the stack.
  have keep : ∀ (S : SState) (st' : MachineState) (lim : List (Nat × Nat × Nat)), Match EP S st'.data →
      writesWithin S lim = true → lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2368)) = true →
      CallFrame m (SA m) (svWs m) st'.data ∧ SameOutside m.dmem st'.data.dmem (InRange (Z m) 8200) := by
    intro S st' lim hm' hw hl
    have hf := hm'.sameOutside_within hwfP hw
    have hX : ∀ q : BitVec 64, (∃ p ∈ lim, ∃ b sz, EP.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < b.toNat + p.2.2) → (G m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat + 2368 := by
      intro q ⟨p, hp, b, sz, hb, h1, h2⟩
      have hq := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
      rw [show EP.regions = [(G m, 2368), (clP m, 40)] from rfl, hq.1] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      omega
    refine ⟨hcf1.keep hf (fun p hp j hj h => svWs_G hP p hp j hj (hX _ h)) hm'.df (hm'.kept hwfP),
      (hf1.trans hf).mono fun q hq => ?_⟩
    rw [inRange_iff (by omega)]
    rcases hq with hq | hq
    · rw [inRange_iff (by rw [BitVec.add_zero]; omega), BitVec.add_zero] at hq
      omega
    · have := hX q hq
      omega
  refine walk_then hp wP hwfP (by walk_ret) hpc1 hmP ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No blocks.
    have hes0 : (m.regs.get64 .rdx).toNat ≤ (m.regs.get64 .rsi).toNat := by leaf_nat hc [hrsi1, hrdx1]
    have hes : eOf m ≤ sOf m := hes0
    obtain ⟨hcf, hfr⟩ := keep _ st' _ hm' p0ww (by decide)
    exact ⟨hpc', (reg_cs hm' p0cs (q := .rbp) rfl).trans hrbp1, hcf, hfr.mono fun q hq => .inr (.inr hq),
      ⟨fun b' h1 h2 => absurd h2 (by omega), fun b' _ _ _ h2 hg => absurd hg.1 (by omega)⟩⟩
  · -- The first block's head.
    have hlt0 : (m.regs.get64 .rsi).toNat < (m.regs.get64 .rdx).toNat := by leaf_nat hc [hrsi1, hrdx1]
    have hlt : sOf m < eOf m := hlt0
    obtain ⟨hcf, hfr⟩ := keep _ st' _ hm' p1ww (by decide)
    have hw : ∀ o, o + 8 ≤ 2368 → fwd m st'.data.dmem o = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 2368) (by rw [p1rg]; rfl) rfl ho
    refine ⟨hpc', (reg_of hm' p1ax).trans (hrsi1.trans (toN _)),
      ⟨Nat.le_refl _, hlt, hfr.mono fun q hq => .inr (.inr hq),
        ⟨fun b' h1 h2 => absurd h2 (by omega), fun b' _ _ _ h2 hg => absurd h2 (by have := hg.1; omega)⟩⟩,
      ⟨(reg_of hm' p1sp).trans (eval_ptr rfl 32), (reg_cs hm' p1cs (q := .rbp) rfl).trans hrbp1, hcf,
        ⟨?_, ?_, ?_, ?_, ?_⟩⟩⟩
    · exact (hw 96 (by decide)).trans (by rw [p196]; exact hcl1 24 (by decide))
    · exact (hw 104 (by decide)).trans (by rw [p1104]; exact hcl1 32 (by decide))
    · exact (hw 112 (by decide)).trans (by rw [p1112]; exact hcl1 16 (by decide))
    · exact (hw 120 (by decide)).trans (by rw [p1120]; exact hcl1 8 (by decide))
    · exact (hw 128 (by decide)).trans (by rw [p1128]; exact hrdx1)

/-- The bytes written, the return slot apart: its word as at the entry, so its bytes too. -/
theorem retFrame {m : MachineData} (hpre : Pre m) {d : DataMem} {b : Nat} (hf : SameOutside m.dmem d (Fr m b))
    (hk : Kept m.dmem d) (hw : word d (rspOf m) = word m.dmem (rspOf m)) : SameOutside m.dmem d (WrP m) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hl := hpre.kLo
  obtain ⟨hm0, -⟩ := part_ok (b := rspOf m) (n := 8) hpre.kMap hpre.kNw (fun _ h => h) (by omega) (by omega)
  obtain ⟨hm1, -⟩ := part_ok (b := rspOf m) (n := 8) hpre.kMap hpre.kNw hk (by omega) (by omega)
  intro p hp
  by_cases hr : InRange (rspOf m) 8 p
  · obtain ⟨i, hi, rfl⟩ : ∃ i < 8, p = rspOf m + BitVec.ofNat 64 i :=
      ⟨_, hr, by rw [← toN, BitVec.add_comm, BitVec.sub_add_cancel]⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm1 i hi)
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp (hm0 i hi)
    have b1 := byteOf_word hm1 hw hi
    have b0 := byteOf_word hm0 rfl hi
    rw [hy, Option.getD_some] at b1
    rw [hy', Option.getD_some] at b0
    rw [hy, hy', b1, b0]
  · refine hf p fun h => hp ?_
    rcases h with h | ⟨b', task, t, j, -, hg, h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨b', task, t, j, hg, h⟩)
    · refine .inr (.inr ?_)
      have hr' : ¬ ((rspOf m).toNat ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8) := fun h' =>
        hr ((inRange_iff (by omega)).2 h')
      rw [inRange_iff (by omega)] at h ⊢
      omega

/-- **The exit**: the saves popped, the return. -/
theorem exitStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : EX k m st) : Eventually (stepX) (Ret m) st := by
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
    exit_rsp hm' rfl s0sp (by rw [← sa48 m, BitVec.add_assoc]; rfl), ⟨fun b h1 h2 t ht c hc w hw' => ?_,
      fun b task t j hg q hq => ?_, ?_,
    exit_saved hm' rfl hmS wX_pops (fun p hp => ?_)
      (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved, pops])).elim), hd ▸ hcf.kept,
    hm'.df.trans hcf.df⟩⟩
  · rw [hd]
    exact hX.done.out b h1 h2 t ht c hc w hw'
  · rw [hd]
    exact hX.done.grp b task t j hg.2.1 hg q hq
  · rw [hd]
    have h48 : word st.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m) :=
      hw (48, word m.dmem (rspOf m)) (by simp [svWs])
    rw [sa48] at h48
    exact retFrame hpre hX.frame hcf.kept h48
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw (0, m.regs.get64 .rbx) (by simp [svWs])⟩
    · exact ⟨by decide, hw (8, m.regs.get64 .r12) (by simp [svWs])⟩
    · exact ⟨by decide, hw (16, m.regs.get64 .r13) (by simp [svWs])⟩
    · exact ⟨by decide, hw (24, m.regs.get64 .r14) (by simp [svWs])⟩
    · exact ⟨by decide, hw (32, m.regs.get64 .r15) (by simp [svWs])⟩
    · exact ⟨by decide, hw (40, m.regs.get64 .rbp) (by simp [svWs])⟩

end

end

end X86.Pilot.NC13Steps1
