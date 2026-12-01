module

public import X86.Pilot.DigHRet

/-!
# Pilot: `aggregation::hints::digit_hints`

`entry`: the pushes and the empty vector on the frame (no block, the dangling pointer 8), to the groups' head
(`OH 0`). A group (`group`): `outer`, the digits by `Sym.loop` (`inner`, the digits left as measure), `turnG`,
`turnS`. `spec`: the groups by `Sym.loop`, the groups left as measure.
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.DigHWalks X86.Code.F.Hints_digit_hints_05ea7afd

@[expose] public section

variable [AllocModel] [XHostV]

/-- The entry's environment: the frame. -/
abbrev E0 (m : MachineData) : Env := Env.ofMachine m [(B m, 104)] (fun _ => 0) 0

/-- **The entry**: to the groups' head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually stepX (OH k m 0) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre (Kept.refl _)
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hwf : (E0 m).WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (E0 m) SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 96).trans (r_add 96 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with sbx ssp s12 s13 s15 w24 w16 w8 w32 w40 spu sww srg
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hf : SameOutside m.dmem st'.data.dmem (InRange (B m + BitVec.ofNat 64 8) (96 - 8)) :=
    hm'.sameOutside_range hwf sww (r := 0) (sz := 104) (lo := 8) (hi := 96) rfl (hBn.mono (by decide)) (by decide)
  have hfW : ∀ q, InRange (B m + BitVec.ofNat 64 8) (96 - 8) q → InRange (W m) (stack + 312) q :=
    fun q h => B_in hpre (lo := 8) (n := 96 - 8) (by decide) h
  have hk := hm'.kept hwf
  have hwd : ∀ o, o + 8 ≤ 104 → word st'.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wE.S0.mem 0 o 8).eval (E0 m) := fun o ho => hm'.word hwf (r := 0) (sz := 104) (by rw [srg]; rfl) rfl ho
  have hv0 : word st'.data.dmem (hv m) = 0 := by unfold hv; rw [hwd 8 (by decide), w8]; rfl
  have hv8 : ptrAt st'.data.dmem (hv m) = 8 := by
    unfold ptrAt hv; rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwd 16 (by decide), w16]; rfl
  have hv16 : lenAt st'.data.dmem (hv m) = 0 := by
    unfold lenAt hv; rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwd 24 (by decide), w24]; rfl
  have hc0 : capAt st'.data.dmem (hv m) = 0 := by unfold capAt; rw [hv0]; rfl
  have hlv : ∀ q, live st'.data.dmem q = live m.dmem q := MallocKit.live_eq hf fun i hi hq =>
    nin0' (n := size) base_nw (wNw hpre) (wG hpre).symm (by omega_only []) hi (hfW _ hq)
  have hpw : ∀ p ∈ pushes, word st'.data.dmem (B m + BitVec.ofNat 64 p.2) = reg m p.1 := fun p hp => by
    have h := List.all_eq_true.mp spu p hp
    simp only [beq_iff_eq] at h
    have hle : p.2 + 8 ≤ 104 := by
      simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hwd _ hle, h]
    rfl
  have hl1 := hpre.l1
  refine ⟨hpc', ⟨(ng_iff hpre.s1 0).mpr (by rw [Nat.zero_mul]; omega), (reg_of hm' sbx).trans rfl,
    (reg_of hm' s12).trans (by rw [hv8]; rfl), ?_, (reg_of hm' ssp).trans (eval_ptr rfl 8), fun p hp => ?_, hm'.df,
    ⟨⟨⟨by rw [hv16, hc0]; exact Nat.le_refl _, by rw [hc0]; decide, fun h => absurd hc0 h⟩, Nat.zero_le _,
      fun i hi => by rw [hc0] at hi; omega, fun h => absurd rfl h, fun q _ _ => .inl (hlv q),
      fun q _ h => hk q h⟩, by rw [hv16]; rfl, hf.mono fun q h => .inr (.inl (hfW q h))⟩⟩, ?_⟩
  · rw [show reg st'.data .r15 = _ from reg_of hm' s15, Nat.zero_mul, Nat.sub_zero]
    show reg m .rdx = _
    unfold lenOf
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hwd 32 (by decide), w32]; rfl
    · rw [hwd 40 (by decide), w40]; rfl
    · exact hpw (.rbx, 48) (by simp [pushes])
    · exact hpw (.r12, 56) (by simp [pushes])
    · exact hpw (.r13, 64) (by simp [pushes])
    · exact hpw (.r14, 72) (by simp [pushes])
    · exact hpw (.r15, 80) (by simp [pushes])
    · exact hpw (.rbp, 88) (by simp [pushes])
    · show word st'.data.dmem (B m + BitVec.ofNat 64 96) = word m.dmem (rspOf m)
      rw [hf.word fun j hj => ?_]
      · unfold B; rw [r_add]
      have e8 : (B m + BitVec.ofNat 64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [hBn'])
      have e96 : (B m + BitVec.ofNat 64 (96 + j)).toNat = (B m).toNat + (96 + j) :=
        toNat_add_ofNat _ _ (by omega_only [hBn', hj])
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [e8]; omega_only [hBn']), e8, e96]
      omega_only [hj]
  · rw [show reg st'.data .r13 = _ from reg_of hm' s13]
    unfold gs
    rw [Nat.zero_mul, BitVec.add_zero]
    rfl

/-- **The digits of group `g`**: to `g_pow`'s return. -/
theorem digits {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label gpL) GPow.Pre GPow.Post) {m : MachineData}
    (hpre : Pre m) {g : Nat} {st : MachineState} (hI : IH k m g 0 st) : Eventually stepX (P32 k m g) st :=
  Sym.loop (Q := P32 k m g) (fun n st => ∃ j, n = gl m g - j ∧ IH k m g j st)
    (fun _ st ⟨j, hn, hI⟩ => Eventually.mono (inner hp hg hpre hI) fun st' h =>
      h.elim (fun hI' => .inr ⟨gl m g - (j + 1), by have := hI.lt; omega, j + 1, rfl, hI'⟩) .inl)
    ⟨0, rfl, hI⟩

/-- **A group**: to the next group's head or the return. -/
theorem group {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hgr : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) {m : MachineData} (hpre : Pre m)
    {g : Nat} {st : MachineState} (hO : OH k m g st) :
    Eventually stepX (fun st' => Ret m st' ∨ OH k m (g + 1) st') st :=
  Eventually.bind (outer hp hpre hO) fun _ hI => Eventually.bind (digits hp hg hpre hI) fun _ hA =>
    Eventually.bind (turnG hp hgr hpre hA) fun _ hS => turnS hp hpre hS

/-- **The contract of `hints::digit_hints`**: placed anywhere, given `g_pow`'s and `grow_one`'s (16-byte elements)
contracts, `out` the vector of the groups' `count(index)`. -/
theorem spec {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hgr : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st hO => ?_
  exact Sym.loop (Q := Ret m) (fun n st => ∃ g, n = nG m - g ∧ OH k m g st)
    (fun _ st ⟨g, hn, hO⟩ => Eventually.mono (group hp hg hgr hpre hO) fun st' h =>
      h.elim .inl fun hO' => .inr ⟨nG m - (g + 1), by have := hO.pt.lt; omega, g + 1, rfl, hO'⟩)
    ⟨0, rfl, hO⟩

end

end X86.Pilot.DigH
