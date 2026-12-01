module

public import X86.Pilot.Permute
public import X86.Cfg.SpecWMemKit
public meta import X86.Code.F.Lanes_permute_d8b14267
public meta import X86.Sym
public meta import X86.Pilot.Permute

/-!
# `lanes::permute::<u64>`, every step's writes confined

The pilot's walks over `wstep (Wt m)`, `Wt m` what its `Post` frames: the lanes and the stack below the return
address. Each half turn writes only the frame's first 240 bytes (`layoutOk`'s `writesBelow`, `covG`), the entry the
frame, the exit the lanes too (`covAG`).
-/

namespace X86.Pilot.Permute

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_permute_d8b14267
open X86.Pilot.KeccakF (rcL rcBytes rc_word rcBytes_length tbl a A lanesAt rounds rounds_succ rounds_24 lane_A)

@[expose] public section

theorem layout_wb {rl rp : List (Reg64 × Nat)} {sl : List (Nat × Nat)} {L : Nat → Sym} {r : Nat} {S : SState}
    (h : layoutOk rl rp sl L r S = true) : writesBelow S [(1, 240)] = true := by
  simp only [layoutOk, Bool.and_eq_true] at h
  exact h.1.2

-- The entry and exit walks again, so that their states unfold here.
sym_walk mEntryL := run code jumps cutsP 0 SE
sym_walk mExitL := run code jumps cutsP 438 SX

theorem entry_okL : (regLanes0.all fun p => (mEntryL.S0.reg p.1).any fun v => Gf2.norm v == Gf2.norm (ld p.2)) &&
    (regPar0.all fun p => (mEntryL.S0.reg p.1).any fun v => Gf2.norm v == Gf2.norm (cS ld p.2)) &&
    (slots0.all fun p => Gf2.norm (loadSym mEntryL.S0.mem 1 p.1 8) == Gf2.norm (ld p.2)) &&
    loadSym mEntryL.S0.mem 1 152 8 == .lit (ctr 0) && loadSym mEntryL.S0.mem 1 192 8 == .ptr 0 0 &&
    (saveSlots.all fun p => loadSym mEntryL.S0.mem 1 p.2 8 == .reg p.1) && mEntryL.S0.reg .rsp == some (.ptr 1 128) &&
    writesBelow mEntryL.S0 [(1, 288)] = true := by decide +kernel

theorem exit_okL : ((List.range 25).all fun j => Gf2.norm (loadSym mExitL.S0.mem 0 (8 * j) 8) == Gf2.norm (vl j)) &&
    (saveSlots.all fun p => mExitL.S0.reg p.1 == some (.load 1 p.2 8)) && mExitL.S0.reg .rsp == some (.ptr 1 296) &&
    writesBelow mExitL.S0 [(0, 200), (1, 288)] = true := by decide +kernel

section
variable [XHostV]

/-- What every step may write: the lanes, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (a m) 200 p ∨ InRange (G m) 288 p

theorem covG {m : MachineData} (hpre : Pre m) {env : Env} (r1 : env.regions[1]? = some (G m, 296)) {n : Nat}
    (hn : n ≤ 288) {q : BitVec 64} (h : ∃ p ∈ [(1, n)], ∃ b sz, env.regions[p.1]? = some (b, sz) ∧ b.toNat ≤ q.toNat ∧
      q.toNat < b.toNat + p.2) : Wt m q := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  simp only [r1, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact .inr (inRange_of_nat (hpre.gNw.mono (by omega)) h1 (by simp only at h2; omega))

theorem covAG {m : MachineData} (hpre : Pre m) {env : Env} (r0 : env.regions[0]? = some (a m, 200))
    (r1 : env.regions[1]? = some (G m, 296)) {q : BitVec 64}
    (h : ∃ p ∈ [(0, 200), (1, 288)], ∃ b sz, env.regions[p.1]? = some (b, sz) ∧ b.toNat ≤ q.toNat ∧
      q.toNat < b.toNat + p.2) : Wt m q := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [r0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl (inRange_of_nat hpre.aNw h1 h2)
  · exact covG hpre r1 (Nat.le_refl _) ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩

/-- **A turn's first round.** -/
theorem half1_stepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hH : Head k m r st) : Eventually (wstep (Wt m)) (Mid k m r) st := by
  have h := half1_ok r hH.lt
  unfold half1 at h
  split at h
  · rename_i lf hlv
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hstop, -⟩, hok⟩ := h
    obtain ⟨hwf, hm⟩ := match_layout hpre (by decide) (by decide) (by decide) hH.holds hH.keep
    obtain ⟨d, pc⟩ := st
    have hpc : pc = Host.addrOf (k + 76) := hH.pc
    subst hpc
    refine Eventually.monoW (run_reachesW hp hlv hwf (fun lf' hlf' => by
      simp only [List.mem_singleton] at hlf'; subst hlf'; rw [hstop]; trivial) (fun lf' hlf' a hw => by
        simp only [List.mem_singleton] at hlf'
        subst hlf'
        exact covG hpre rfl (by decide) (written_below (layout_wb hok) hw)) hm)
      fun st' ⟨lf', hlf', hm', _, hpc'⟩ => ?_
    simp only [List.mem_singleton] at hlf'
    subst hlf'
    rw [hstop] at hpc'
    obtain ⟨hH', hK'⟩ := layout_after hpre hH.keep (by decide) (by decide) (by decide) (by have := hH.lt; omega) hwf
      hm' hok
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
    obtain ⟨⟨hstop, -⟩, hok⟩ := h
    obtain ⟨hwf, hm⟩ := match_layout hpre (by decide) (by decide) (by decide) hM.holds hM.keep
    obtain ⟨d, pc⟩ := st
    have hpc : pc = Host.addrOf (k + 262) := hM.pc
    subst hpc
    refine Eventually.monoW (run_reachesW hp hlv hwf (fun lf' hlf' => by
      simp only [List.mem_singleton] at hlf'; subst hlf'; rw [hstop]; split <;> trivial) (fun lf' hlf' a hw => by
        simp only [List.mem_singleton] at hlf'
        subst hlf'
        exact covG hpre rfl (by decide) (written_below (layout_wb hok) hw)) hm)
      fun st' ⟨lf', hlf', hm', _, hpc'⟩ => ?_
    simp only [List.mem_singleton] at hlf'
    subst hlf'
    rw [hstop] at hpc'
    obtain ⟨hH', hK'⟩ := layout_after hpre hM.keep (by decide) (by decide) (by decide) (by have := hM.lt; omega) hwf
      hm' hok
    rw [← Ar_succ m hM.lt] at hH'
    by_cases h11 : r = 11
    · subst h11
      exact .inr ⟨rfl, hpc', hH', hK'⟩
    · simp only [h11, ↓reduceIte] at hpc'
      exact .inl ⟨by have := hM.lt; omega, hpc', by have := hM.lt; omega, hH', hK'⟩
  · cases h

/-- **The entry**: the lanes loaded into the head's layout, no turn done. -/
theorem entry_stepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (Head k m 0) ⟨m, Host.addrOf k⟩ := by
  have g0 := hpre.gNw
  unfold NoWrap at g0
  let RE : List (BitVec 64 × Nat) := [(a m, 200), (G m, 296)]
  have hwf : (Env.ofMachine m RE).WF := Env.wf_of ⟨⟨hpre.aMap, hpre.aNw⟩, ⟨hpre.gMap, hpre.gNw⟩, trivial⟩
    (by simp [RE, List.pairwise_cons, hpre.aG])
  have hm : Match (Env.ofMachine m RE) SE m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, ?_, trivial⟩ trivial trivial trivial
    show rspOf m = G m + BitVec.ofInt 64 288
    rw [← G_add]; rfl
  have hld : ∀ j < 25, (ld j).eval (Env.ofMachine m RE) = (lane (A m) j).toBitVec := fun j hj => by
    rw [lane_A hj]
    exact load_eq (r := 0) rfl hpre.aMap (by omega)
  have hok := entry_okL
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hL, hP⟩, hS⟩, hc⟩, hpt⟩, hsv⟩, hsp⟩, hwr⟩ := hok
  refine walk_thenW hp mEntryL hwf (by walk_ret)
    ⟨fun a hw => covG hpre rfl (by decide) (written_below hwr hw), trivial⟩ rfl hm
    ⟨fun st ⟨hm', _, hpc⟩ => .done _ ⟨hpc, by decide,
    ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, ⟨?_, ?_, fun p hp => ?_, ?_, ?_, hm'.kept hwf, hm'.df⟩⟩, trivial⟩
  · obtain ⟨v, hv, hn⟩ := hL p hp
    exact (hm'.regs p.1 v hv).trans ((Gf2.eval_eq_of_norm hn).trans (hld _ (by
      simp only [regLanes0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))
  · obtain ⟨v, hv, hn⟩ := hP p hp
    exact (hm'.regs p.1 v hv).trans ((Gf2.eval_eq_of_norm hn).trans (eval_cS hld (by
      simp only [regPar0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)))
  · have h25 : p.2 < 25 ∧ p.1 + 8 ≤ 240 := by
      have := List.all_eq_true.mp (show slots0.all (fun p => p.2 < 25 && p.1 + 8 ≤ 240) = true by decide) p hp
      simpa using this
    exact (hm'.word hwf (r := 1) rfl rfl (by omega)).trans ((Gf2.eval_eq_of_norm (hS p hp)).trans (hld _ h25.1))
  · exact (hm'.word hwf (r := 1) rfl rfl (by decide)).trans (by rw [hc]; rfl)
  · exact (hm'.word hwf (r := 1) rfl rfl (by decide)).trans (by rw [hpt]; exact BitVec.add_zero _)
  · have h288 : p.2 + 8 ≤ 296 := by
      simp only [saveSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hm'.word hwf (r := 1) rfl rfl h288).trans (by rw [hsv p hp]; rfl)
  · exact (hm'.regs .rsp _ hsp).trans rfl
  · exact (hm'.sameOutside_below hwf hwr).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp only [RE, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact (inRange_iff (by omega)).mpr ⟨h1, h2⟩

/-- **The exit**: the lanes stored back, the saves restored, the machine returns. -/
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
  let RX : List (BitVec 64 × Nat) := [(a m, 200), (G m, 296)]
  let EX := Env.ofMachine st.data RX (lvars (Ar m 12) (a m))
  have hwf : EX.WF := Env.wf_of ⟨⟨hpre.aMap.of_kept hK.kept, hpre.aNw⟩, ⟨hpre.gMap.of_kept hK.kept, hpre.gNw⟩, trivial⟩
    (by simp [EX, RX, List.pairwise_cons, hpre.aG])
  have ha : ∀ j < 25, (vl j).eval EX = (lane (Ar m 12) j).toBitVec := fun j hj => eval_vl hj
  have h0 : Match EX (init [200, 296] ((regLanes0.map fun p => (p.1, vl p.2)) ++ [(.rsp, .ptr 1 128)])) st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ (allOf_of_forall fun q hq => ?_) trivial trivial trivial
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      show st.data.regs.get64 p.1 = (vl p.2).eval _
      rw [ha _ (by simpa using List.all_eq_true.mp (show regLanes0.all (·.2 < 25) = true by decide) p hp)]
      exact hX.holds.lanes p hp
    · simp only [List.mem_singleton] at hq
      subst hq
      exact hK.rsp
  have hm : Match EX SX st.data := by
    refine h0.withKnownWords fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      have := List.all_eq_true.mp (show slots0.all (fun p => p.2 < 25 && p.1 + 8 ≤ 240) = true by decide) p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨rfl, G m, 296, rfl, (hpre.gMap.shift (show p.1 + 8 ≤ 296 by omega)).of_kept hK.kept,
        (hX.holds.slots p hp).trans (ha _ this.1).symm⟩
    · simp only [List.mem_singleton] at hw
      subst hw
      exact ⟨rfl, G m, 296, rfl, (hpre.gMap.shift (show 192 + 8 ≤ 296 by decide)).of_kept hK.kept,
        hK.ptr.trans (BitVec.add_zero _).symm⟩
  have hok := exit_okL
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range] at hok
  obtain ⟨⟨⟨hL, hsv⟩, hsp⟩, hwr⟩ := hok
  have hload : ∀ o, o + 8 ≤ 296 → EX.load 1 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl (hpre.gMap.of_kept hK.kept) ho
  refine walk_thenW hp mExitL hwf (by walk_ret)
    ⟨fun a hw => covAG hpre rfl rfl (written_below hwr hw), trivial⟩ hX.pc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨?_, ?_, ?_⟩, trivial⟩
  · simp only [Stop.Ok, Sym.eval] at hpc'
    rw [hpc', hload 288 (by decide), G_add, hK.frame.word fun t ht => by rw [← G_add]; range_omega]
    rfl
  · refine (hm'.regs .rsp _ hsp).trans ?_
    show G m + BitVec.ofInt 64 296 = rspOf m + 8#64
    rw [← G_add, BitVec.add_assoc]; rfl
  · have hfr : SameOutside st.data.dmem st'.data.dmem fun q => InRange (a m) 200 q ∨ InRange (G m) 288 q :=
      (hm'.sameOutside_below hwf hwr).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [EX, RX, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)
        · simp only [EX, RX, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inr ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)
    refine ⟨fun j hj => ?_, fun q hq => (hfr q hq).trans (hK.frame q fun h => hq (.inr h)), fun r hr => ?_,
      hK.kept.trans (hm'.kept hwf), hm'.df.trans hK.df⟩
    · rw [hm'.word hwf (r := 0) rfl rfl (by omega), Gf2.eval_eq_of_norm (hL j hj), ha j hj, ← rounds_24]
      rfl
    · have hs : ∀ p ∈ saveSlots, st'.data.regs.get64 p.1 = m.regs.get64 p.1 := fun p hp => by
        have h288 : p.2 + 8 ≤ 296 := by
          simp only [saveSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hm'.regs p.1 _ (hsv p hp)]
        exact (hload _ h288).trans (hK.saves p hp)
      cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact hs (.rbx, 240) (by simp [saveSlots])
      · exact hs (.rbp, 280) (by simp [saveSlots])
      · exact hs (.r12, 248) (by simp [saveSlots])
      · exact hs (.r13, 256) (by simp [saveSlots])
      · exact hs (.r14, 264) (by simp [saveSlots])
      · exact hs (.r15, 272) (by simp [saveSlots])

/-- **The contract**: placed anywhere, `lanes::permute::<u64>` returns with the lanes Keccak-f[1600] of the input, as
`formal/` defines it, the rest of memory as it was but its stack, the callee-saved registers kept. -/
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

end X86.Pilot.Permute
