module

public import X86.Pilot.GetOrInsertInv

/-!
# `cpu::hints::WordMap::get_or_insert`'s entry

`wA` from the entry: no rehash, `AtFin` at the final `slot` call with the old table (`noGrow`); a rehash, the frame
at directive 29 (`atGrow`); a table past `magic`, the trap the precondition excludes.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The entry's environment: the frame, the header. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(G m, 176), (selfOf m, 32)] (fun _ => 0) (Host.addrOf (k + 111)).toBitVec

theorem EA_wf {k : Nat} {m : MachineData} (hpre : Pre m) : (EA k m).WF := by
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hw := hpre.hW
  have hnw := hpre.hNw
  unfold Apart at hw
  unfold NoWrap at hnw
  have m0 := (stk hpre (Kept.refl _) (b := G m) (n := 176) (by omega) (by omega)).1
  have m1 := hpre.hMap
  env_auto

theorem EA_match {k : Nat} {m : MachineData} (hpre : Pre m) : Match (EA k m) SA m := by
  have g := hpre.geo
  have gg := g.g
  have glo := g.lo
  have gal := g.al
  have hsp : rspOf m = G m + BitVec.ofNat 64 168 := (below_add _ _).symm
  have hdi : reg m .rdi = selfOf m := rfl
  match_auto using [SA] [hsp, hdi]

/-- The header's words at the entry. -/
theorem EA_load {k : Nat} {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o + 8 ≤ 32) :
    (Sym.load 1 o 8).eval (EA k m) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
  load_eq (r := 1) rfl hpre.hMap ho

/-- The entry walk's writes: the frame from 8 to 168. -/
theorem EA_frame {k : Nat} {m : MachineData} (hpre : Pre m) {S : SState} {d : MachineData}
    (hm : Match (EA k m) S d) {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 0 && decide (8 ≤ p.2.1) && decide (p.2.2 ≤ 168)) = true) :
    SameOutside m.dmem d.dmem (fun q => (G m).toNat + 8 ≤ q.toNat ∧ q.toNat < (G m).toNat + 168) := by
  refine (hm.sameOutside_within (EA_wf hpre) hww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  have hpl := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpl
  obtain ⟨⟨hp0, hlo⟩, hhi⟩ := hpl
  rw [hp0] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  exact ⟨by omega, by omega⟩

/-- The pushes and the return address in the frame: the caller's words. -/
theorem EA_words {k : Nat} {m : MachineData} (hpre : Pre m) {S : SState} {d : MachineData}
    (hm : Match (EA k m) S d) (hpu : pushOk S = true) (hrg : S.regions = [176, 32]) :
    WordsAt d.dmem (G m) (ws m) := by
  have hwf := EA_wf (k := k) hpre
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hm0 := (stk hpre (Kept.refl m.dmem) (b := G m) (n := 176) (by omega) (by omega)).1
  have hW : ∀ o, o + 8 ≤ 176 → word d.dmem (G m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (EA k m) :=
    fun o ho => hm.word hwf (r := 0) (sz := 176) (by rw [hrg]; rfl) rfl ho
  unfold pushOk at hpu
  ok_split hpu with h1 h2 h3 h4 h5 h6 h7
  intro pr hpr
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hW 120 (by decide)).trans (by rw [h1]; rfl)
  · exact (hW 128 (by decide)).trans (by rw [h2]; rfl)
  · exact (hW 136 (by decide)).trans (by rw [h3]; rfl)
  · exact (hW 144 (by decide)).trans (by rw [h4]; rfl)
  · exact (hW 152 (by decide)).trans (by rw [h5]; rfl)
  · exact (hW 160 (by decide)).trans (by rw [h6]; rfl)
  · refine (hW 168 (by decide)).trans ?_
    rw [h7]
    show (EA k m).load 0 168 8 = _
    rw [load_eq (r := 0) rfl hm0 (by decide), show G m + BitVec.ofNat 64 168 = rspOf m from below_add _ _]

omit [XHostV] in
/-- The frame from 8 to 168 lies in `Wr` and misses the header, the registry and the old table. -/
theorem frG {m : MachineData} (hpre : Pre m) {q : BitVec 64}
    (h : (G m).toNat + 8 ≤ q.toNat ∧ q.toNat < (G m).toNat + 168) :
    ¬InRange (selfOf m) 32 q ∧ ¬InRange base size q ∧ ¬InRange (ptrW m) (24 * nOf m) q ∧
      InRange (WR 160 m) (stack + 192) q := by
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hw := hpre.hW
  have kG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  have hnw := hpre.hNw
  unfold Apart at hw kG
  unfold NoWrap at b0 hnw
  refine ⟨fun hx => ?_, fun hx => ?_, notP hpre (.inl ⟨?_, ?_⟩),
    (inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨?_, ?_⟩⟩
  · rw [inRange_iff hpre.hNw] at hx; omega
  · rw [inRange_iff base_nw] at hx; omega
  all_goals omega

end

end

end X86.Pilot.GetOrInsert
