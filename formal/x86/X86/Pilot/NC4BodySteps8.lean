module

public import X86.Pilot.NC4BodySteps7
public import X86.Pilot.NC4BodyWalks2P

/-!
# `skip::sums`' fold body (`New_call_4`), stage 2: the packs moved

Back from `embed_run` for run `q` (153): the packs to their slots (`extended[ternary(q)] = extended[q]`), on to the
next run's head or, after the last, to 190 (`pstep`).
-/

namespace X86.Pilot.NC4BodySteps8

open X86.Sym X86.Cfg X86.Code.F.New_call_4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyWalks2P X86.Pilot.NC4BodySteps1
open X86.Pilot.NC4BodySteps6 X86.Pilot.NC4BodySteps7

@[expose] public section

section
variable [Host]

/-- What a leaf of run `q`'s pack walk gives. -/
theorem ppost {c : Cf} {m : MachineData} (hpre : Pre m) {k i j r z q : Nat} {ra : Nat → Nat → BitVec 64}
    {st st' : MachineState} (hC : C153 k c m i j r z q ra st) {E : Env}
    (hE : E = Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0) (hwf : E.WF) {S : SState}
    (hm' : Match E S st'.data) (hreg : S.regions = [92032, 56]) (hsp : S.reg .rsp = some (.ptr 0 32))
    (hbp : S.reg .rbp = some (.ptr 1 40)) (h13 : S.reg .r13 = some (.reg .r13))
    (h12 : S.reg .r12 = some (.lit 0))
    (hpk : ((List.range 32).all fun n => (List.range 8).all fun i =>
      loadSym S.mem 0 (6752 + 10368 * q + 64 * NC4BodyModel2.tern n + 8 * i) 8 ==
        .load 0 (6752 + 10368 * q + 64 * n + 8 * i) 8) = true)
    (hww : writesWithin S [(0, 6752 + 10368 * q, 6752 + 10368 * q + 10368)] = true) :
    Rz c m i j r z ra st' ∧ ExtD m st'.data.dmem j r z (q + 1) := by
  subst hE
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hR := hC.rz
  have hI := hR.kz.bk.it
  have hq := hC.lq
  obtain ⟨hmF, hnF⟩ := mapF hpre hI.fx.cf.kept
  have hl : limIn [(0, 6752 + 10368 * q, 6752 + 10368 * q + 10368)] 0 92032 = true := by
    simp only [limIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_self_eq_true,
      decide_eq_true_eq, true_and]
    omega
  have hf1 := frW hm' hwf hww (m := m) (sz := 92032) rfl hl
  have hX : ∀ p, limF m [(0, 6752 + 10368 * q, 6752 + 10368 * q + 10368)] p →
      (F m).toNat + 6752 + 10368 * q ≤ p.toNat ∧ p.toNat < (F m).toNat + 6752 + 10368 * q + 10368 := by
    rintro p ⟨q', hq', a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    subst hq'
    simp only at a b
    omega
  have hsp' : rspOf st'.data = F m + BitVec.ofNat 64 32 := by
    rw [← rsp_fold, reg_of hm' hsp]; exact eval_ptr rfl 32
  have h12' : st'.data.regs.get64 .r12 = 0 := by rw [reg_of hm' h12]; rfl
  have hbp' : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by
    rw [reg_of hm' hbp, hI.fx.rbp]; exact eval_ptr rfl 40
  have h13' : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13 := by rw [reg_of hm' h13]; rfl
  refine ⟨rz_keep hpre hR hf1 (fun p hp => by have := hX p hp; unfold Rw Kw Bw Lo Cs; omega) hsp' h12' hbp'
    hm'.df (hm'.kept hwf) h13', fun q' hq' n hn x hx => ?_⟩
  have htn : NC4BodyModel2.tern n ≤ 121 := by unfold NC4BodyModel2.tern; omega
  rcases Nat.lt_or_ge q' q with h | h
  · rw [fw_keep hpre hf1 (by omega) fun p hp => by have := hX p hp; omega]
    exact hC.ext q' h n hn x hx
  · obtain rfl : q' = q := by omega
    unfold fw
    rw [hm'.word hwf (r := 0) (sz := 92032) (by rw [hreg]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hpk n (List.mem_range.mpr hn)) x
        (List.mem_range.mpr hx)),
      show (Sym.load 0 (6752 + 10368 * q' + 64 * n + 8 * x) 8).eval _ =
        Env.load _ 0 (6752 + 10368 * q' + 64 * n + 8 * x) 8 from rfl, load_eq rfl hmF (by omega)]
    exact hC.out n hn x hx

/-- **The packs of run `q` moved**: to run `q + 1`'s head, or 190 after the last. -/
theorem pstep {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j r z q : Nat}
    {ra : Nat → Nat → BitVec 64} (st : MachineState) (hC : C153 k c m i j r z q ra st) :
    Eventually (step1 Host.exe) (fun st' => H144 k c m i j r z (q + 1) ra st' ∨ H190 k c m i j r z ra st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hC.rz.kz.bk.it
  have hk := hI.fx.cf.kept
  have hq := hC.lq
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  obtain ⟨lf, hfe, hE⟩ := wP_some hq
  unfold pLeaf at hE
  ok_split hE with hreg hfr hkp h12 hif hpk hww
  unfold kp at hkp
  unfold frOk at hfr
  ok_split hfr with hsp hbp
  simp only [List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hkp
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hbx0 : st.data.regs.get64 .rbx = (Sym.ptr 0 (8736 + 10368 * (q : Int))).eval E := by
    rw [hC.rbx]; exact (ptr_q (E := E) rfl 8736 q).symm
  have h140 : st.data.regs.get64 .r14 = (Sym.ptr 0 (6752 + 10368 * (q : Int))).eval E := by
    rw [hC.r14]; exact (ptr_q (E := E) rfl 6752 q).symm
  have h120 : st.data.regs.get64 .r12 = (Sym.lit 0).eval E := by rw [hI.r12]; rfl
  have hm : Match E (NC4BodyWalks2P.SP q) st.data := by
    have h0 : Match E (init [92032, 56] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.r14, .ptr 0 (6752 + 10368 * q)),
        (.rbx, .ptr 0 (8736 + 10368 * q)), (.r15, .lit q), (.r12, .lit 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 32).symm,
        hI.fx.rbp.trans (eval_ptr rfl 40).symm, h140, hbx0, hC.r15, h120, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by apply align_nat rfl; omega)
  split at hif
  · next hq4 =>
    ok_split hif with hstop h15 hbx
    refine walk_then hp hfe hwf ⟨by show lf.stop.RetOk E k; rw [hstop]; trivial, trivial⟩ hC.pc hm
      ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
    rw [hstop] at hpc'
    obtain ⟨h1, h2⟩ := ppost hpre hC rfl hwf hm' hreg hsp hbp hkp h12 hpk hww
    refine .done _ (.inl ⟨hpc', h1, by omega, by reg_auto [], ?_, h2⟩)
    rw [reg_of hm' hbx]
    exact ptr_q (E := E) rfl 8736 (q + 1)
  · next hq4 =>
    refine walk_then hp hfe hwf ⟨by show lf.stop.RetOk E k; rw [beq_iff_eq.mp hif]; trivial, trivial⟩ hC.pc hm
      ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
    rw [beq_iff_eq.mp hif] at hpc'
    obtain ⟨h1, h2⟩ := ppost hpre hC rfl hwf hm' hreg hsp hbp hkp h12 hpk hww
    obtain rfl : q = 4 := by omega
    exact .done _ (.inr ⟨hpc', h1, h2⟩)

end

end

end X86.Pilot.NC4BodySteps8
