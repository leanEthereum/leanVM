module

public import X86.Pilot.NC5Spec
public import X86.Cfg.SpecWKit
public import X86.Cfg.Tac2

/-!
# `keccak_gkr::open::slices`' pool task: the confined steps' covers

What every step may write, `Wt m := Wr m (eOf m)`: the range's output and the stack below the return address. Each
walk writes the frame below the return address (fresh `allWithin` decisions, `covF`), a row also its output's row
(`covRow`); `memcpy` and `transpose64` their windows in the stack (`wrT`).
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_a0181791 X86.Pilot.NC5Walks

@[expose] public section

theorem wE_w : allWithin (run code jumps [37, 175] 0 SE) [(0, 0, 1248)] = true := by decide +kernel
theorem wX_w : allWithin (run code jumps [] 175 SF) [(0, 0, 1248)] = true := by decide +kernel
theorem w30_w : allWithin (run code jumps [37, 175] 30 SF) [(0, 0, 1248)] = true := by decide +kernel
theorem w37_w : allWithin (run code jumps [30, 83] 37 S37) [(0, 0, 1248)] = true := by decide +kernel
theorem w83_w : allWithin (run code jumps [96] 83 SF) [(0, 0, 1248)] = true := by decide +kernel
theorem w96_w : allWithin (run code jumps [111] 96 SF) [(0, 0, 1248)] = true := by decide +kernel
theorem w90_w : allWithin (run code jumps [96, 83, 30] 90 SF) [(0, 0, 1248)] = true := by decide +kernel
theorem w123_w : allWithin (run code jumps [] 123 SM) [(0, 0, 1248)] = true := by decide +kernel
theorem w125_w : allWithin (run code jumps [] 125 SM) [(0, 0, 1248)] = true := by decide +kernel
theorem w130_w : allWithin (run code jumps [143, 168] 130 S130) [(0, 0, 1248)] = true := by decide +kernel
theorem wA_w : ∀ t < 64, allWithin (wA t) [(0, 0, 1248)] = true := by decide +kernel
theorem wB_w : ∀ t < 64, allWithin (wB t) [(0, 0, 1248)] = true := by decide +kernel
theorem wR_w : ∀ r < 64, allWithin (wR r) [(0, 0, 1248), (1, 0, 1024)] = true := by decide +kernel

section
variable [XHostV]

/-- What every step may write: the range's output, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := Wr m (eOf m)

/-- The frame below the return address. -/
theorem covF {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (Fb m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (Fb m).toNat + 1248) : Wt m a := by
  obtain ⟨g1, g2, g3, -⟩ := gp hpre
  have k1 := hpre.kNw
  unfold NoWrap at k1
  exact .inr (inRange_of_nat (show (T m).toNat + 1344 ≤ 2 ^ 64 by omega) (by omega) (by omega))

/-- Bytes `[lo, lo + n)` of the stack window. -/
theorem wrT {m : MachineData} (hpre : Pre m) {x q : BitVec 64} {n : Nat} (h : InRange x n q) {lo : Nat}
    (hx : x.toNat = (T m).toNat + lo) (hle : lo + n ≤ 1344) : Wt m q := by
  have k1 := hpre.kNw
  unfold NoWrap at k1
  rw [inRange_iff (by omega)] at h
  exact .inr (inRange_of_nat (show (T m).toNat + 1344 ≤ 2 ^ 64 by omega) (by omega) (by omega))

/-- A row's walk: the frame below the return address, and the row of instance `i`'s output. -/
theorem covRow {m : MachineData} (hpre : Pre m) {j i : Nat} (hge : sOf m ≤ j) (hlt : j < eOf m) (hi : i < 16)
    {env : Env} (r0 : env.regions[0]? = some (Fb m, 1256))
    (r1 : env.regions[1]? = some (oS m j + BitVec.ofNat 64 (1024 * i), 1024)) :
    ∀ p ∈ [(0, 0, 1248), (1, 0, 1024)], ∀ b sz, env.regions[p.1]? = some (b, sz) → ∀ a : BitVec 64,
      b.toNat + p.2.1 ≤ a.toNat → a.toNat < b.toNat + p.2.2 → Wt m a := by
  intro p hp b sz hb a h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [r0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact covF hpre a h1 h2
  · simp only [r1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have e := oS_nat hpre hge hlt (o := 1024 * i) (by omega)
    have hn := hpre.oNw
    unfold NoWrap at hn
    have hm16 : 16384 * (j - sOf m) + 16384 ≤ 16384 * (eOf m - sOf m) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    simp only at h1 h2
    exact .inl (inRange_of_nat hn (by omega) (by omega))

end

end

end X86.Pilot.NC5Model
