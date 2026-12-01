module

public import X86.Pilot.LogBelowEntry

/-!
# `GPow::log_below`: the entry

`w0`: the pushes, `bound`, `x` and `self` in callee-saved registers, then `index.get(x)`, to `At15`.
-/

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit X86.Cfg X86.Code.F.Log_below_bcb8c248
  X86.Pilot.LogBelowWalks

@[expose] public section

/-- The caller's words after the entry walk. -/
theorem ws_of [Labels] {m : MachineData} {E : Env} {d : DataMem}
    (hw : WordsAt d (FL m) (entryTbl.map fun p => (p.1, p.2.eval E)))
    (he : ∀ q, (Sym.reg q).eval E = reg m q)
    (hr : word d (FL m + BitVec.ofNat 64 112) = word m.dmem (rspOf m)) : WordsAt d (FL m) (wsL m) := by
  intro p hp
  simp only [wsL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hw _ (.head _)).trans (he _)
  · exact (hw _ (.tail _ (.head _))).trans (he _)
  · exact (hw _ (.tail _ (.tail _ (.head _)))).trans (he _)
  · exact (hw _ (.tail _ (.tail _ (.tail _ (.head _))))).trans (he _)
  · exact (hw _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).trans (he _)
  · exact (hw _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).trans (he _)
  · exact hr

section
variable [AllocModel] [XHostV]

/-- **The entry**: `w0`, then `index.get(x)`. -/
theorem entry {k : Nat} (hp : Placed code k) (hget : Spec (Labels.label getL) WordMapGet.Pre WordMapGet.Post)
    {m : MachineData} (hpre : Pre m) : Eventually (stepX) (At15 k m) ⟨m, Host.addrOf k⟩ := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨fM, fN⟩ := hpre.frame (d := m.dmem) fun _ h => h
  have fN' := fN
  unfold NoWrap at fN'
  have sM := hpre.sMap
  have sN := hpre.sNw
  have sW := hpre.sW
  unfold NoWrap at sN
  unfold Apart at sW
  let E := Env.ofMachine m [(FL m, 120), (selfOf m, 96)] (fun _ => 0) (Host.addrOf (k + 15)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E S0 m := by match_auto using [S0] [FL_add, selfOf]
  ok_split w0_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  walk_leaves hp w0 hwf rfl hm []
  have hk1 : Kept m.dmem st'.data.dmem := hm'.kept hwf
  have hf1 : SameOutside m.dmem st'.data.dmem (InRange (FL m) 112) := by
    have h := hm'.sameOutside_range hwf a11 (r := 0) (lo := 0) (hi := 112) rfl (fN.mono (by decide)) (by decide)
    rw [BitVec.add_zero] at h
    exact h
  have wn : NoWrap (WL m) (stack + 424) := hpre.wNw.mono (by omega)
  have fn112 : NoWrap (FL m) 112 := fN.mono (by decide)
  have hfW : SameOutside m.dmem st'.data.dmem (InRange (WL m) (stack + 424)) := hf1.mono fun q hq => by
    rw [inRange_iff fn112] at hq
    rw [inRange_iff wn]
    omega
  have hr : word st'.data.dmem (FL m + BitVec.ofNat 64 112) = word m.dmem (rspOf m) := by
    rw [hf1.word fun i hi hx => by
      rw [inRange_iff fn112, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at hx
      omega, FL_add]
  have hcf : CallFrame m (FL m) (wsL m) st'.data :=
    ⟨ws_of (words_walk hm' hwf (r := 0) (sz := 120) (by rw [a12]; rfl) rfl a10) (fun _ => rfl) hr, hm'.df, hk1⟩
  have hsp1 : rspOf st'.data = FL m := by rauto []
  have h32 : selfOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 8 = selfOf m + BitVec.ofNat 64 32 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h40 : selfOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 16 = selfOf m + BitVec.ofNat 64 40 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hl32 : E.load 1 32 8 = word m.dmem (selfOf m + BitVec.ofNat 64 32) := load_eq (r := 1) rfl sM (by decide)
  have hl40 : E.load 1 40 8 = word m.dmem (selfOf m + BitVec.ofNat 64 40) := load_eq (r := 1) rfl sM (by decide)
  have hsl : WordMapSlot.slotsOf st'.data = mP m.dmem (selfOf m + BitVec.ofNat 64 24) := by
    unfold WordMapSlot.slotsOf mP
    rw [reg_of hm' a1, h32]
    exact hl32
  have hln : WordMapSlot.lenOf st'.data = mN m.dmem (selfOf m + BitVec.ofNat 64 24) := by
    unfold WordMapSlot.lenOf mN
    rw [reg_of hm' a2, h40]
    show (E.load 1 40 8).toNat = _
    rw [hl40]
  have hky : WordMapSlot.keyOf st'.data = xL m := by
    unfold WordMapSlot.keyOf
    rw [reg_of hm' a3]
    rfl
  obtain ⟨hPre, hPost⟩ := getStep hpre (.inl rfl) hsp1 hfW hk1 hsl hln
  have hFk : (WordMapGet.F st'.data).toNat = (rspOf m).toNat - 144 := by
    unfold WordMapGet.F
    rw [hsp1, toNat_below (by omega), gf]
    omega
  have hX : ∀ p ∈ wsL m, ∀ i < 8,
      ¬InRange (WordMapGet.F st'.data) 32 (FL m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi hx
    have ho : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [wsL, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega), hFk] at hx
    omega
  refine CallFrame.step (env := E) hcf hpc' hget hPre (X := InRange (WordMapGet.F st'.data) 32)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) hX fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx⟩ := hPost _ hq
  rw [hky] at hax hdx
  have hf2 : SameOutside m.dmem st2.data.dmem (InRange (WL m) (stack + 424)) :=
    (hfW.trans hq.2.2.1).mono fun q hq' => by
      rcases hq' with hq' | hq'
      · exact hq'
      · rw [inRange_iff (by omega), hFk] at hq'
        rw [inRange_iff wn]
        omega
  refine ⟨hpc2, by rw [hsp2, hsp1], ?_, ?_, ?_, hax, hdx, hcf2, hf2⟩
  · rw [show reg st2.data .rbx = _ from hcs2 .rbx rfl]
    rw [reg_of hm' a5]
    rfl
  · rw [show reg st2.data .r12 = _ from hcs2 .r12 rfl]
    rw [reg_of hm' a6]
    rfl
  · rw [show reg st2.data .r14 = _ from hcs2 .r14 rfl]
    rw [reg_of hm' a7]
    rfl

end

end

end X86.Pilot.LogBelow
