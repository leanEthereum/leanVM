module

public import X86.Pilot.TmPoints
public meta import X86.Code.F.Try_map_cffc5a46
public meta import X86.Sym

/-!
# `Try_map`: the entry

The pushes, `out` saved, turn 0's head (`entry`).
-/

namespace X86.Pilot.TryMap

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Try_map_cffc5a46 X86.Pilot.TmWalks

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The entry**: turn 0's head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (H k m 0) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (Kept.refl _)
  have hrsp : rspOf m = B m + BitVec.ofNat 64 208 := (below_add _ _).symm
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine m [(B m, 216)] (fun _ => 0) (Host.addrOf (k + 13)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S0 m := by match_with using [S0] [hrsp] []
  ok_split w0_ok with hk hbx hcx hbp hsp h14 hw16 hw160 hw168 hw176 hw184 hw192 hw200 hw208 hww hr
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  have hW8 : ∀ o, o + 8 ≤ 216 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 216) (by rw [hr]; rfl) rfl ho
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (fun q => ∃ p ∈ [(0, 16, 24), (0, 160, 208)],
      (B m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B m).toNat + p.2.2) := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hcf1 : CallFrame m (B m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW8 16 (by decide)).trans (by rw [hw16]; rfl)
    · exact (hW8 160 (by decide)).trans (by rw [hw160]; rfl)
    · exact (hW8 168 (by decide)).trans (by rw [hw168]; rfl)
    · exact (hW8 176 (by decide)).trans (by rw [hw176]; rfl)
    · exact (hW8 184 (by decide)).trans (by rw [hw184]; rfl)
    · exact (hW8 192 (by decide)).trans (by rw [hw192]; rfl)
    · exact (hW8 200 (by decide)).trans (by rw [hw200]; rfl)
    · refine (hW8 208 (by decide)).trans ?_
      rw [hw208]
      show E.load 0 208 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hBm (by decide), ← hrsp]
  refine .done _ ⟨hpc1, by decide, ⟨hcf1, hf1.mono fun q ⟨p, hp, h1, h2⟩ => ?_, fun t ht => absurd ht (by omega)⟩,
    by reg_fast [] [], by reg_fast [] [],
    (reg_of hm1 h14).trans (by rw [Nat.mul_zero, BitVec.add_zero]; rfl), by reg_fast [] [], by reg_fast [] []⟩
  left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [inW hpre (by omega)]
  rcases hp with rfl | rfl
  all_goals dsimp only at h1 h2; omega_only [h1, h2, hB, hW, h0]

end

end X86.Pilot.TryMap
