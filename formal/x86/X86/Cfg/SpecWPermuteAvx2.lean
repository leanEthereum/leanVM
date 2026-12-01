module

public import X86.Pilot.PermuteAvx2
public import X86.Cfg.SpecWMemKit
public meta import X86.Code.F.Lanes_permute_a37c7c33
public meta import X86.Sym
public meta import X86.Pilot.PermuteAvx2

/-!
# `lanes::permute::<Avx2>`, every step's writes confined

The pilot's walks over `wstep (Wt m)`, `Wt m` what its `Post` frames: the four states and the frame. Each half turn
writes only the frame below its return address (`restOk`'s `writesBelow`, `covG`), the exit the states too (`covAG`).
-/

namespace X86.Pilot.PermuteAvx2

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_permute_a37c7c33
open X86.Pilot.KeccakF (rcL rcBytes rc_word rcBytes_length tbl a leBytes rounds rounds_succ rounds_24)

@[expose] public section

-- The exit walk again, so that its state unfolds here.
sym_walk mExitL := run code jumps cutsP 513 SX
theorem exit_okL : ((List.range 25).all fun j => (List.range 4).all fun s =>
      Gf2.norm (loadSym mExitL.S0.mem 0 (32 * j + 8 * s) 8) == Gf2.norm (vl j s)) &&
    ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64).all (fun q => mExitL.S0.reg q == some (.reg q)) &&
    mExitL.S0.reg .rsp == some (.ptr 1 848) && writesBelow mExitL.S0 [(0, 800), (1, 840)] = true := by decide +kernel

theorem rest_wb {r : Nat} {S : SState} (h : restOk r S = true) : writesBelow S [(1, 840)] = true := by
  simp only [restOk, Bool.and_eq_true] at h
  exact h.1.2

theorem entry_wb : writesBelow mEntry.S0 [(1, 840)] = true := by
  have h := entry_ok
  simp only [Bool.and_eq_true] at h
  exact rest_wb h.2

section
variable [XHostV]

/-- What every step may write: the four states, the frame below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (a m) 800 p ∨ InRange (G m) 840 p

theorem covG {m : MachineData} (hpre : Pre m) {env : Env} (r1 : env.regions[1]? = some (G m, 848)) {q : BitVec 64}
    (h : ∃ p ∈ [(1, 840)], ∃ b sz, env.regions[p.1]? = some (b, sz) ∧ b.toNat ≤ q.toNat ∧
      q.toNat < b.toNat + p.2) : Wt m q := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  simp only [r1, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact .inr (inRange_of_nat (hpre.gNw.mono (by omega)) h1 h2)

theorem covAG {m : MachineData} (hpre : Pre m) {env : Env} (r0 : env.regions[0]? = some (a m, 800))
    (r1 : env.regions[1]? = some (G m, 848)) {q : BitVec 64}
    (h : ∃ p ∈ [(0, 800), (1, 840)], ∃ b sz, env.regions[p.1]? = some (b, sz) ∧ b.toNat ≤ q.toNat ∧
      q.toNat < b.toNat + p.2) : Wt m q := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [r0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl (inRange_of_nat hpre.aNw h1 h2)
  · exact covG hpre r1 ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩

/-- **A turn's first round.** -/
theorem half1_stepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hH : Head k m r st) : Eventually (wstep (Wt m)) (Mid k m r) st := by
  have h := half1_ok r hH.lt
  unfold half1 at h
  split at h
  · rename_i lf hlv
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hstop, -⟩, hok⟩, hrest⟩ := h
    have hm := match_layout hpre (by decide) (by decide) hH.holds hH.keep
    obtain ⟨d, pc⟩ := st
    have hpc : pc = Host.addrOf (k + 73) := hH.pc
    subst hpc
    refine Eventually.monoW (run_reachesW hp hlv (wf_RR hpre hH.keep.kept _) (fun lf' hlf' => by
      simp only [List.mem_singleton] at hlf'; subst hlf'; rw [hstop]; trivial) (fun lf' hlf' a hw => by
      simp only [List.mem_singleton] at hlf'
      subst hlf'
      exact covG hpre rfl (written_below (rest_wb hrest) hw)) hm)
      fun st' ⟨lf', hlf', hm', _, hpc'⟩ => ?_
    simp only [List.mem_singleton] at hlf'
    subst hlf'
    rw [hstop] at hpc'
    obtain ⟨hH', hK'⟩ := layout_after hpre hH.keep (by decide) (by decide) (by decide) (by have := hH.lt; omega) hm' hok
      hrest
    exact ⟨hpc', hH.lt, hH', hK'⟩
  · cases h

/-- **A turn's second round**: the head with one more turn done, or past the last the exit. -/
theorem half2_stepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hM : Mid k m r st) :
    Eventually (wstep (Wt m)) (fun st' => (r < 11 ∧ Head k m (r + 1) st') ∨ (r = 11 ∧ AtExit k m st')) st := by
  have h := half2_ok r hM.lt
  unfold half2 at h
  split at h
  · rename_i lf hlv
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hstop, -⟩, hok⟩, hrest⟩ := h
    have hm := match_layout hpre (by decide) (by decide) hM.holds hM.keep
    obtain ⟨d, pc⟩ := st
    have hpc : pc = Host.addrOf (k + 287) := hM.pc
    subst hpc
    refine Eventually.monoW (run_reachesW hp hlv (wf_RR hpre hM.keep.kept _) (fun lf' hlf' => by
      simp only [List.mem_singleton] at hlf'; subst hlf'; rw [hstop]; split <;> trivial) (fun lf' hlf' a hw => by
      simp only [List.mem_singleton] at hlf'
      subst hlf'
      exact covG hpre rfl (written_below (rest_wb hrest) hw)) hm)
      fun st' ⟨lf', hlf', hm', _, hpc'⟩ => ?_
    simp only [List.mem_singleton] at hlf'
    subst hlf'
    rw [hstop] at hpc'
    obtain ⟨hH', hK'⟩ := layout_after hpre hM.keep (by decide) (by decide) (by decide) (by have := hM.lt; omega) hm'
      hok hrest
    have hA : (fun s => round (round (Ar m r s) (keccakRC.getD (2 * r) 0)) (keccakRC.getD (2 * r + 1) 0)) =
        Ar m (r + 1) := funext fun s => (Ar_succ m hM.lt s).symm
    rw [hA] at hH'
    by_cases h11 : r = 11
    · subst h11
      exact .inr ⟨rfl, hpc', hH', hK'⟩
    · simp only [h11, ↓reduceIte] at hpc'
      exact .inl ⟨by have := hM.lt; omega, hpc', by have := hM.lt; omega, hH', hK'⟩
  · cases h

/-- **The entry**: the lanes loaded into the head's layout, no turn done. -/
theorem entry_stepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (Head k m 0) ⟨m, Host.addrOf k⟩ := by
  have a0 := hpre.aNw
  unfold NoWrap at a0
  have hwf := wf_RR hpre (m := m) (d := m) (fun _ h => h) (fun _ => 0)
  have h0 : Match (Env.ofMachine m (RR m)) (init [800, 848, 192, 32, 32] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 840)]
      [(rcL, 2), (m0L, 3), (m1L, 4)]) m := by
    refine match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, ?_, trivial⟩
      ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
    show rspOf m = G m + BitVec.ofInt 64 840
    rw [← G_add]; rfl
  have hm : Match (Env.ofMachine m (RR m)) SE m := h0.withAlign (r := 0) (k := 5) hpre.aAl
  have hld : ∀ j < 25, ∀ s < 4, (ld j s).eval (Env.ofMachine m (RR m)) = (lane (At m s)
    j).toBitVec := fun j hj s hs => by
    rw [lane_At hj]
    exact load_eq (r := 0) rfl hpre.aMap (by omega)
  refine walk_thenW hp mEntry hwf (by walk_ret)
    ⟨fun a hw => covG hpre rfl (written_below entry_wb hw), trivial⟩ rfl hm ⟨fun st ⟨hm', _, hpc⟩ => .done _ ?_,
      trivial⟩
  have hok := entry_ok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hH, hK⟩ := layout_of_ok hpre hwf (fun _ _ => rfl) (fun _ h => h) (fun _ _ => rfl) rfl hm' (by decide)
    (vals_of_lanesOkAll (by decide) (by decide) (by decide) hld hok.1) hok.2
  exact ⟨hpc, by decide, hH, hK⟩

/-- **The exit**: the lanes stored back, RSP restored, the machine returns. -/
theorem exit_stepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : AtExit k m st) :
    Eventually (wstep (Wt m)) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data)
      st := by
  have g0 := hpre.gNw
  have a0 := hpre.aNw
  have aG := hpre.aG
  unfold NoWrap at g0 a0
  unfold Apart at aG
  have hK := hX.keep
  let EX := Env.ofMachine st.data (RR m) (lvars (Ar m 12))
  have hwf : EX.WF := wf_RR hpre hK.kept _
  have hm : Match EX SX st.data := match_layout hpre (by decide) (by decide) hX.holds hK
  have hok := exit_okL
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range] at hok
  obtain ⟨⟨⟨hL, hcs⟩, hsp⟩, hwr⟩ := hok
  have hload : ∀ o, o + 8 ≤ 848 → EX.load 1 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl (hpre.gMap.of_kept hK.kept) ho
  refine walk_thenW hp mExitL hwf (by walk_ret)
    ⟨fun a hw => covAG hpre rfl rfl (written_below hwr hw), trivial⟩ hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨?_,
      ?_, ?_⟩, trivial⟩
  · simp only [Stop.Ok, Sym.eval] at hpc'
    rw [hpc', hload 840 (by decide), G_add, hK.frame.word fun t ht => by rw [← G_add]; range_omega]
    rfl
  · refine (hm'.regs .rsp _ hsp).trans ?_
    show G m + BitVec.ofInt 64 848 = rspOf m + 8#64
    rw [← G_add, BitVec.add_assoc]; rfl
  · have hfr : SameOutside st.data.dmem st'.data.dmem fun q => InRange (a m) 800 q ∨ InRange (G m) 840 q :=
      (hm'.sameOutside_below hwf hwr).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [EX, RR, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)
        · simp only [EX, RR, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inr ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)
    refine ⟨fun s hs j hj => ?_, fun q hq => (hfr q hq).trans (hK.frame q fun h => hq (.inr h)), fun q hq => ?_,
      hK.kept.trans (hm'.kept hwf), hm'.df.trans hK.df⟩
    · rw [hm'.word hwf (r := 0) (sz := 800) rfl rfl (by omega),
      Gf2.eval_eq_of_norm (hL j hj s hs), eval_vl hs, ← rounds_24]
      rfl
    · exact (hm'.regs q _ (hcs q (mem_saved hq))).trans (hK.saved q hq)

/-- **The contract**: placed anywhere, `lanes::permute::<Avx2>` returns with each of the four states Keccak-f[1600] of
its input, as `formal/` defines it, the rest of memory as it was but its stack, the callee-saved registers kept. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entry_stepW hp hpre) fun st hH => ?_
  exact Eventually.bindW (Sym.loop (tr := wstep (Wt m)) (Q := AtExit k m) (fun j st => ∃ r, j = 12 - r ∧ Head k m r st)
    (fun j st ⟨r, hj, hH⟩ => Eventually.bindW (half1_stepW hp hpre st hH) fun st' hM =>
      Eventually.monoW (half2_stepW hp hpre st' hM) fun st'' h =>
        h.elim (fun ⟨hr, hH'⟩ => .inr ⟨12 - (r + 1), by omega, r + 1, rfl, hH'⟩) fun ⟨_, hX⟩ => .inl hX)
    (n := 12 - 0) ⟨0, rfl, hH⟩) (exit_stepW hp hpre)

end

end

end X86.Pilot.PermuteAvx2
