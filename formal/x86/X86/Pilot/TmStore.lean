module

public import X86.Pilot.TmTail
public meta import X86.Code.F.Try_map_cffc5a46
public meta import X86.Sym

/-!
# `Try_map`: the stores

Turn `i`'s layout stored at its slot: turns 0 and 1 go to the next head (`store0`, `store1`); turn 2 copies the three
layouts to `out` and returns (`storeRet`).
-/

namespace X86.Pilot.TryMap

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Try_map_cffc5a46 X86.Pilot.TmWalks

@[expose] public section

variable [AllocModel]

/-- A layout's four words copied to `b`. -/
theorem LayAt.copy {m : MachineData} {d : DataMem} {a b : BitVec 64} {t : Nat} (h : LayAt m d a t)
    (h0 : word d b = word d a) (h8 : word d (b + BitVec.ofNat 64 8) = word d (a + BitVec.ofNat 64 8))
    (h16 : word d (b + BitVec.ofNat 64 16) = word d (a + BitVec.ofNat 64 16))
    (h24 : word d (b + BitVec.ofNat 64 24) = word d (a + BitVec.ofNat 64 24)) : LayAt m d b t := by
  unfold LayAt
  rw [h0, h8, h16, h24]
  exact h

/-- Through a walk writing the frame's `[lo, hi)` only, a layout outside it is kept. -/
theorem LayAt.walkFr {m : MachineData} (hpre : Pre m) {d d' : DataMem} {a : BitVec 64} {t : Nat}
    (h : LayAt m d a t) {lo hi : Nat} (hhi : hi ≤ 216)
    (hf : SameOutside d d' (fun q => ∃ p ∈ [(0, lo, hi)], (B m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (B m).toNat + p.2.2))
    (hA : ∀ j < 32, ¬((B m).toNat + lo ≤ (a + BitVec.ofNat 64 j).toNat ∧
      (a + BitVec.ofNat 64 j).toNat < (B m).toNat + hi)) (hk : Kept d d') : LayAt m d' a t := by
  have hBW := B_W hpre
  refine h.keepB hf (fun j hj ⟨p, hp, h1, h2⟩ => ?_) (fun hn u hu ⟨p, hp, h1, h2⟩ => ?_) hk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact hA j hj ⟨h1, h2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact h.blk_notW hpre hn hu (Nat.le_refl _) ((inW hpre (by omega_only [])).mpr (by omega_only [h1, h2, hBW, hhi]))

variable [XHostV]

/-- **Turn 0's stores**: turn 1's head. -/
theorem store0 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hT : ST k m 0 st) : Eventually (stepX) (H k m 1) st := by
  have hk := hT.inv.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(B m, 216)] (fun _ => 0) (Host.addrOf (k + 66)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E SS0 st.data := by match_with using [SS0] [hT.rsp, hT.rbp] []
  ok_split wS0_ok with hkp hbx hcx hbp hsp h14 hw64 hw72 hw80 hw88 hww hr
  walk_open hp wS0 hwf hT.pc hm [] [] as st1 hm1 hc1 hpc1
  obtain ⟨hI1, -⟩ := Inv.walk hpre (by omega) hT.inv hm1 hwf hww rfl (by decide) (by simp [wordsAvoid, ws])
    (by simp)
  have hf0 := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hW : ∀ o, o + 8 ≤ 216 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wS0.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 216) (by rw [hr]; rfl) rfl ho
  have hout : LayAt m st1.data.dmem (B m + BitVec.ofNat 64 32) 0 := hT.out.walkFr hpre (by decide) hf0
    (fun j hj => by rw [ws_nat hpre (by omega)]; omega) hk1
  have hfw : ∀ o, 32 ≤ o → o + 8 ≤ 64 →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    word_off hf0 (by omega_only [hBn', h2]) (by simp; omega)
  have hslot : LayAt m st1.data.dmem (slot m 0) 0 := by
    refine hout.copy ?_ ?_ ?_ ?_
    · refine (hW 64 (by decide)).trans ?_
      rw [hw64, hfw 32 (by decide) (by decide)]
      exact hT.r15
    · rw [slot, ← add_ofNat_add, ← add_ofNat_add, hW 72 (by decide), hw72, hfw 40 (by decide) (by decide)]
      exact hT.r12
    · rw [slot, ← add_ofNat_add, ← add_ofNat_add, hW 80 (by decide), hw80, hfw 48 (by decide) (by decide)]
      exact hT.rbx
    · rw [slot, ← add_ofNat_add, ← add_ofNat_add, hW 88 (by decide), hw88, hfw 56 (by decide) (by decide)]
      exact hT.rcx
  refine .done _ ⟨hpc1, by decide, ⟨hI1.cf, hI1.fr, fun t ht => ?_⟩, (reg_of hm1 hsp).trans (eval_ptr rfl 8),
    reg_of hm1 hbp, ?_, (reg_of hm1 hbx).trans (eval_ptr rfl 32), reg_of hm1 hcx⟩
  · rw [show t = 0 by omega]
    exact hslot
  · rw [reg_of hm1 h14]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r14) = _
    rw [hT.r14, add_lit]

/-- **Turn 1's stores**: turn 2's head. -/
theorem store1 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hT : ST k m 1 st) : Eventually (stepX) (H k m 2) st := by
  have hk := hT.inv.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(B m, 216)] (fun _ => 0) (Host.addrOf (k + 66)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E SS1 st.data := by match_with using [SS1] [hT.rsp, hT.rbp] []
  ok_split wS1_ok with hkp hbx hcx hbp hsp h14 hw96 hw104 hw112 hw120 hww hr
  walk_open hp wS1 hwf hT.pc hm [] [] as st1 hm1 hc1 hpc1
  obtain ⟨hI1, -⟩ := Inv.walk hpre (by omega) hT.inv hm1 hwf hww rfl (by decide) (by simp [wordsAvoid, ws])
    (by simp)
  have hf0 := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hW : ∀ o, o + 8 ≤ 216 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wS1.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 216) (by rw [hr]; rfl) rfl ho
  have hout : LayAt m st1.data.dmem (B m + BitVec.ofNat 64 32) 1 := hT.out.walkFr hpre (by decide) hf0
    (fun j hj => by rw [ws_nat hpre (by omega)]; omega) hk1
  have hfw : ∀ o, 32 ≤ o → o + 8 ≤ 64 →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    word_off hf0 (by omega_only [hBn', h2]) (by simp; omega)
  have hslot : LayAt m st1.data.dmem (slot m 1) 1 := by
    refine hout.copy ?_ ?_ ?_ ?_
    · refine (hW 96 (by decide)).trans ?_
      rw [hw96, hfw 32 (by decide) (by decide)]
      exact hT.r15
    · rw [slot, ← add_ofNat_add, ← add_ofNat_add, hW 104 (by decide), hw104, hfw 40 (by decide) (by decide)]
      exact hT.r12
    · rw [slot, ← add_ofNat_add, ← add_ofNat_add, hW 112 (by decide), hw112, hfw 48 (by decide) (by decide)]
      exact hT.rbx
    · rw [slot, ← add_ofNat_add, ← add_ofNat_add, hW 120 (by decide), hw120, hfw 56 (by decide) (by decide)]
      exact hT.rcx
  refine .done _ ⟨hpc1, by decide, ⟨hI1.cf, hI1.fr, fun t ht => ?_⟩, (reg_of hm1 hsp).trans (eval_ptr rfl 8),
    reg_of hm1 hbp, ?_, (reg_of hm1 hbx).trans (eval_ptr rfl 32), reg_of hm1 hcx⟩
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact hI1.lay 0 (by decide)
    · exact hslot
  · rw [reg_of hm1 h14]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r14) = _
    rw [hT.r14, add_lit]

end

end X86.Pilot.TryMap
