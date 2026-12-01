module

public import X86.Pilot.EqSumsXorKit

/-!
# `multilinear::eq_sums`: the exit's kit

`freeCallC`: `free(p)` with only the frame kept (`CallFrame`), the change as `Ch`. `out_fr`: the output's walk writes
the output's header and below `B + 16`. `Bk.notMapped`, `mapped_notIn`: a block allocated since the entry and a range
the entry maps share no byte. `cmp0`: a positive number is not zero.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

theorem cmp0 {n : Nat} (h0 : 0 < n) (h : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) = false := by
  simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne]
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  omega

section
variable [AllocModel]

/-- A block allocated since the entry has no byte of a range the entry maps. -/
theorem Bk.notMapped {m : MachineData} {d : DataMem} {q a : BitVec 64} {k n : Nat} (hq : Bk m d q k)
    (hM : Mapped m.dmem a n) : ∀ i < k, ¬InRange a n (q + BitVec.ofNat 64 i) := fun i hi h => by
  obtain ⟨j, hj, e⟩ := X86.Pilot.DispatchAlloc.inRange_rep h
  have h1 := hq.fresh.2.1 i hi
  have h2 := hM j hj
  rw [e] at h1
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- A range the entry maps has no byte of a block allocated since the entry. -/
theorem mapped_notIn {m : MachineData} {d : DataMem} {q a : BitVec 64} {k n : Nat} (hq : Bk m d q k)
    (hM : Mapped m.dmem a n) : ∀ j < n, ¬InRange q k (a + BitVec.ofNat 64 j) := fun j hj h => by
  obtain ⟨i, hi, e⟩ := X86.Pilot.DispatchAlloc.inRange_rep h
  have h1 := hq.fresh.2.1 i hi
  have h2 := hM j hj
  rw [e, h1] at h2
  exact absurd h2 (by decide)

/-- The output's bytes outside `Lw` and the registry. -/
theorem out_notLG {D : Nat} {m : MachineData} [XHostV] (hpre : Pre D m) :
    ∀ j < 24, ¬(Lw D m (outOf m + BitVec.ofNat 64 j) ∨ InRange base size (outOf m + BitVec.ofNat 64 j)) := by
  intro j hj h
  have hs := hpre.stk
  have w0 := hs.wNw
  rcases h with h | h
  · exact not_inRange_of_apart (hpre.oW.mono (Nat.le_refl _) (by omega)) hpre.oN (w0.mono (by omega)) hj (lw_fx hs h)
  · exact not_inRange_of_apart hpre.oG hpre.oN base_nw hj h

/-- **The output's walk**: its header and below `B + 16`. -/
theorem out_fr [Labels] {D : Nat} {m d : MachineData} {o : BitVec 64} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} (hs : Stk (fr D) m)
    (hm : Match (Env.ofMachine d [(B m, 336), (o, 24)] vars ret) S st.data)
    (hwf : (Env.ofMachine d [(B m, 336), (o, 24)] vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : lim.all (fun p => p == (0, 8, 16) || p == (1, 0, 24)) = true) (hoN : NoWrap o 24) :
    SameOutside d.dmem st.data.dmem (fun q => InRange o 24 q ∨ Lw D m q) := by
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have w0 := hs.wNw
  unfold NoWrap at w0
  refine (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hb', h1, h2⟩ => ?_
  have hp' := List.all_eq_true.mp hl p hp
  simp only [Bool.or_eq_true, beq_iff_eq] at hp'
  rcases hp' with rfl | rfl
  · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine .inr ?_
    unfold Lw
    rw [inRange_iff (by omega_only [w0])]
    omega_only [h1, h2, hW, hB, hsp, fr_eq D]
  · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine .inl ?_
    rw [inRange_iff hoN]
    omega_only [h1, h2]

section
variable [XHostV]

/-- **A call of `free(p)`** at RSP `B + 8`, `p` a block allocated since the entry, only the frame kept. -/
theorem freeCallC {D k i : Nat} {env : Env} (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre D m) {st : MachineState} (hpc : Stop.Ok env k st (.call "free" i))
    (hcf : CallFrame m (B m) (ws m) st.data) (hsp : rspOf st.data = B m + n64 8) {p : BitVec 64} {n : Nat}
    (hdi : reg st.data .rdi = p) (hb : Bk m st.data.dmem p n) (hn : 0 < n) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + n64 16 → CallFrame m (B m) (ws m) st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Ch D m st.data.dmem st'.data.dmem p n →
      Eventually stepX R st') : Eventually stepX R st := by
  have hs := hpre.stk
  have hk := hcf.kept
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have hB8 : (B m + n64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hw : (win st.data).toNat = (B m).toNat + 8 - stack := by
    unfold win
    rw [hsp, toNat_below (by rw [hB8]; omega_only [hsp0, hB, fr_eq D]), hB8]
  have aW : Apart p n (W (fr D) m) (stack + fr D + 8) :=
    AllocZeroed.fresh_apart hb.fresh hn hs.wMap (by omega) hs.wNw
  unfold Apart at aW
  have hP : FreePre st.data := ⟨allocBase hs hsp hk (hcf.df.trans hs.df), .inr ⟨n, by
    rw [hdi]
    exact ⟨hb.lv, hb.fresh.2.2.1, hb.fresh.1, hb.fresh.2.2.2, by
      unfold Apart; rw [hw]; omega_only [aW, hsp0, hW, hB, fr_eq D]⟩⟩⟩
  refine call_leaf hpc hfree hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨-, -, hlvo, hfr, hso⟩ := hq.2 n (by rw [hdi]; exact hb.lv) (by rw [hdi]; exact hb.ne)
  rw [hdi] at hlvo hfr hso
  have hfr' : SameOutside st.data.dmem st2.data.dmem (fun q => InRange p n q ∨ Lw D m q ∨ InRange base size q) :=
    hfr.mono fun q h => by
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl (win_lw hs hsp (h.mono (by omega))))
  have pin : ∀ q, InRange p n q → m.dmem.get? q = none := fun q h => by
    obtain ⟨j, hj, rfl⟩ := X86.Pilot.DispatchAlloc.inRange_rep h
    exact hb.none hj
  have hBm := frameM hs (Kept.refl m.dmem)
  have hcf2 : CallFrame m (B m) (ws m) st2.data := ⟨frame_keep3 hs hk hfr' (by simp [ws]) (fun w hw j hj h => by
      have ho : w.1 + 8 ≤ 336 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have := hBm.1 (w.1 + j) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, pin _ h] at this
      exact absurd this (by decide)) hcf.words, hso.2.2.trans hcf.df,
    fun q hq => hso.2.1 q (fun h => by rw [pin q h] at hq; exact absurd hq (by decide)) (hk q hq)⟩
  exact cont st2 hpc2 (rsp_back hsp hsp2) hcf2 hso.1 ⟨hfr', hso.2.1, hlvo⟩

end

end

end

end X86.Pilot.EqSums
