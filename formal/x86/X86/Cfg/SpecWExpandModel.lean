module

public import X86.Pilot.ExpandGeo
public import X86.Cfg.SpecWPartial

/-!
# The expansion's pool task (`New_call_23`), every step's writes confined: the window and the walks' writes

`Wt m`, what `Post` frames: the range's items and the stack below the return address. The prologue writes the saves'
area (`covSA`), the other walks the frame (`covF`), the stores also item `v` (`covFO`); a callee's window is a part
of the frame (`fbWin`, `partWin`).
-/

namespace X86.Pilot.ExpandWalks

open X86.Sym X86.Code.F.New_call_50580ca7

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [25, 224] 10 SP) [(0, 0, 896)] = true := by decide +kernel
theorem wH_w : allWithin (run code jumps [33] 25 SH) [(0, 0, 896)] = true := by decide +kernel
theorem wD_w : allWithin (run code jumps [138, 49] 34 SD) [(0, 0, 896)] = true := by decide +kernel
theorem wJ_w : allWithin (run code jumps [66] 49 SJ) [(0, 0, 896)] = true := by decide +kernel
theorem wT_w : allWithin (run code jumps [94] 66 ST) [(0, 0, 896)] = true := by decide +kernel
theorem wV_w : allWithin (run code jumps [] 94 SV) [(0, 0, 896)] = true := by decide +kernel
theorem wQ_w : allWithin (run code jumps [] 103 SQ) [(0, 0, 896)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [66] 109 SM) [(0, 0, 896)] = true := by decide +kernel
theorem wR_w : allWithin (run code jumps [25, 224] 208 SR) [(1, 0, 128)] = true := by decide +kernel
theorem wO_w : allWithin (run code jumps [160] 138 SO) [(0, 0, 896)] = true := by decide +kernel
theorem wO2_w : allWithin (run code jumps [25, 224] 160 SO2) [(0, 0, 896), (2, 0, 128)] = true := by decide +kernel
theorem wO3_w : allWithin (run code jumps [25, 224] 170 SO3) [(0, 0, 896), (1, 0, 128)] = true := by decide +kernel
theorem wX_nil : allWithin (run code jumps [] 224 SX) [] = true := by decide +kernel

end

end X86.Pilot.ExpandWalks

namespace X86.Pilot.ExpandModel

open X86.Sym X86.Pilot.ExpandInv X86.Pilot.ExpandGeo

@[expose] public section

section
variable [XHostV]

/-- What every step may write: the range's items, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (outV m (sOf m)) (128 * (eOf m - sOf m)) p ∨ InRange (T m) 976 p

theorem covF {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (FB m).toNat + 0 ≤ q.toNat → q.toNat < (FB m).toNat + 896 → Wt m q := by
  obtain ⟨hsa, ht, -, h1, h2, h3⟩ := geo hpre
  exact fun q g1 g2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → Wt m q := by
  obtain ⟨hsa, ht, -, h1, h2, h3⟩ := geo hpre
  have hl := hpre.kLo
  exact fun q g1 g2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- Frame bytes `[o, o + n)` are in the window. -/
theorem fbWin {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 896) :
    ∀ p, InRange (FB m + BitVec.ofNat 64 o) n p → Wt m p := by
  obtain ⟨hsa, ht, -, h1, h2, h3⟩ := geo hpre
  intro p hp
  have e : (FB m + BitVec.ofNat 64 o).toNat = (FB m).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), e] at hp
  exact covF hpre p (by omega) (by omega)

/-- `partial`'s window: its output at frame byte `o`, its red zone below RSP (88 into the frame). -/
theorem partWin {m : MachineData} (hpre : Pre m) {d : MachineData} {o : Nat} (ho : o + 64 ≤ 896)
    (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 o) (hsp : rspOf d = FB m + BitVec.ofNat 64 88) :
    ∀ p, Partial.Wt d p → Wt m p := by
  obtain ⟨hsa, ht, -, h1, h2, h3⟩ := geo hpre
  intro p hp
  rcases hp with h | h
  · exact fbWin hpre ho p (by rw [← hdi]; exact h)
  · have hz : Partial.zoneOf d = FB m + BitVec.ofNat 64 24 := by
      unfold Partial.zoneOf
      rw [hsp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), BitVec.toNat_ofNat]
      omega
    exact fbWin hpre (o := 24) (n := 64) (by decide) p (by rw [← hz]; exact h)

/-- The stores' writes: the frame (region 0) and item `v` (region `r`). -/
theorem covFO {m : MachineData} (hpre : Pre m) {v : Nat} (g1 : sOf m ≤ v) (g2 : v < eOf m) {env : Env}
    (h0 : env.regions[0]? = some (FB m, 896)) {r : Nat} (hr : env.regions[r]? = some (outV m v, 128))
    {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => (p.1 == 0 && decide (p.2.2 ≤ 896)) || (p.1 == r && decide (p.2.2 ≤ 128))) = true) :
    ∀ p ∈ lim, ∀ b sz, env.regions[p.1]? = some (b, sz) → ∀ a : BitVec 64, b.toNat + p.2.1 ≤ a.toNat →
      a.toNat < b.toNat + p.2.2 → Wt m a := by
  intro p hp b sz hb a ha1 ha2
  have h := List.all_eq_true.mp hl p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨he, hle⟩ | ⟨he, hle⟩
  · rw [he, h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact covF hpre a (by omega) (by omega)
  · rw [he, hr, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have o0 := hpre.oNw
    unfold NoWrap at o0
    have e : outV m v = outV m (sOf m) + BitVec.ofNat 64 (128 * (v - sOf m)) := by
      unfold outV
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    have hl2 : 128 * (v - sOf m) + 128 ≤ 128 * (eOf m - sOf m) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have hn : (outV m v).toNat = (outV m (sOf m)).toNat + 128 * (v - sOf m) := by
      rw [e, toNat_add_ofNat _ _ (by omega)]
    exact .inl (inRange_of_nat o0 (by omega) (by omega))

end

end

end X86.Pilot.ExpandModel
