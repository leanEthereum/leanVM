module

public import X86.Pilot.CovPassKit

/-!
# `coverage::sorted_firsts`: a pass's head

`step46`: from 46 the walk starts block 0 (`c64`, `lo = 0`) with `(n - 1 + 2 w) / (2 w)` blocks (`blocks`), at least
one, so the leaves that skip the pass are refuted.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

/-- The block count as the binary computes it, `w = 2 ^ kk`. -/
theorem blocks_val {n31 w : BitVec 64} {n kk : Nat} (h31 : n31.toNat + 1 = n) (hw : w.toNat = 2 ^ kk)
    (hlt : 2 ^ kk < n) (hn : n < 2 ^ 57) :
    (BinOp.apply .shr .W64 (BinOp.apply .add .W64 n31 (BinOp.apply .mul .W64 w (BitVec.ofNat 64 2)))
      (UnOp.apply .tzcnt .W64 (BinOp.apply .add .W64 w w))).toNat = blocks n w.toNat := by
  have hk : kk < 57 := by
    rcases Nat.lt_or_ge kk 57 with h | h
    · exact h
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
      omega
  have h2 : (BitVec.ofNat 64 2).toNat = 2 := rfl
  have hm : (BinOp.apply .mul .W64 w (BitVec.ofNat 64 2)).toNat = w.toNat * 2 :=
    mul_toNat (by rw [h2]; omega)
  have ha : (BinOp.apply .add .W64 n31 (BinOp.apply .mul .W64 w (BitVec.ofNat 64 2))).toNat =
      n31.toNat + w.toNat * 2 := by
    rw [add_toNat (by rw [hm]; omega), hm]
  have ht := tz_toNat hw (by omega)
  rw [shr_toNat (by rw [ht]; omega), ha, ht, Nat.pow_succ, ← hw]
  unfold blocks
  rw [show n - 1 + 2 * w.toNat = n31.toNat + w.toNat * 2 by omega, Nat.mul_comm 2]

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **A pass's head**: block 0 of the pass at width `w`. -/
theorem step46 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c46 (P46 m0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c64 (P64 m0) g' st' ∧ g' 32 = g 32) st := by
  obtain ⟨hpb, ord, hst, hws⟩ := hA.p
  obtain ⟨kk, hkk0, -⟩ := hst.pw
  have hkk : (g 32).toNat = 2 ^ kk := hkk0
  have hwlt : (g 32).toNat < nOf m0 := hst.lt
  have hnlt := hpb.nlt
  have hv := blocks_val (n31 := g 31) (w := g 32) hpb.e31 hkk (by rw [← hkk]; exact hwlt) (by omega)
  have hpos : 0 < blocks (nOf m0) (wOf g) := by
    unfold blocks
    have h2 := Nat.two_pow_pos kk
    have : 0 < 2 * (g 32).toNat := by rw [hkk]; omega
    exact Nat.div_pos (by have := hpb.n2; omega) this
  have hz : ∀ {E : Env}, E.vars = g → ∀ (h : (Sym.bin .shr .W64 (.bin .add .W64 (.var 31)
      (.bin .mul .W64 (.var 32) (.lit 2))) (.un .tzcnt .W64 (.bin .add .W64 (.var 32) (.var 32)))).eval E = 0),
      False := by
    intro E hE h
    have h' : BinOp.apply .shr .W64 (BinOp.apply .add .W64 (g 31) (BinOp.apply .mul .W64 (g 32) (BitVec.ofNat 64 2)))
        (UnOp.apply .tzcnt .W64 (BinOp.apply .add .W64 (g 32) (g 32))) = 0 := by
      rw [← hE]
      exact h
    rw [h'] at hv
    exact absurd hv (Nat.ne_of_lt hpos)
  refine hA.walk hp w46 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => (hz rfl (nz_cond hc.2.1)).elim,
    fun st' ⟨_, hc, _⟩ => (hz rfl (nz_cond hc.2.2.2.1)).elim, fun st' ⟨_, hc, _⟩ => (hz rfl (nz_cond hc.2.2.2.1)).elim,
    fun st' ⟨_, hc, _⟩ => (hz rfl (nz_cond hc.2.2.1)).elim, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let E := c46.envAt k g st.data
  have e33 : At2H.g' [] c46 c64 w46.S4 E 33 = BinOp.apply .shr .W64 (BinOp.apply .add .W64 (g 31)
      (BinOp.apply .mul .W64 (g 32) (BitVec.ofNat 64 2)))
      (UnOp.apply .tzcnt .W64 (BinOp.apply .add .W64 (g 32) (g 32))) :=
    g'_lit (v := .bin .shr .W64 (.bin .add .W64 (.var 31) (.bin .mul .W64 (.var 32) (.lit 2)))
      (.un .tzcnt .W64 (.bin .add .W64 (.var 32) (.var 32)))) i46 rfl
  have e34 : At2H.g' [] c46 c64 w46.S4 E 34 = BitVec.ofNat 64 0 := g'_lit (v := .lit 0) i46 rfl
  have e35 : At2H.g' [] c46 c64 w46.S4 E 35 = BinOp.apply .add .W64 (g 32) (g 32) :=
    g'_lit (v := .bin .add .W64 (.var 32) (.var 32)) i46 rfl
  have he : ∀ j, 25 ≤ j → j ≤ 32 → At2H.g' [] c46 c64 w46.S4 E j = g j := by
    intro j h1 h2
    have : j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact g'_lit (v := .var 25) i46 rfl
    · exact g'_lit (v := .var 26) i46 rfl
    · exact g'_lit (v := .var 27) i46 rfl
    · exact g'_lit (v := .var 28) i46 rfl
    · exact g'_lit (v := .var 29) i46 rfl
    · exact g'_lit (v := .var 30) i46 rfl
    · exact g'_lit (v := .var 31) i46 rfl
    · exact g'_lit (v := .var 32) i46 rfl
  have hw' : wOf (At2H.g' [] c46 c64 w46.S4 E) = wOf g := by rw [wOf, wOf, he 32 (by decide) (by decide)]
  obtain ⟨hpb', hwk⟩ := pb_frame hA rfl rfl rfl hm lim46 fit46 (fun q hq => by
    obtain rfl := List.mem_singleton.mp hq; rfl) hpb (fun j h1 h2 => he j h1 (by omega))
  have hw2 : (BinOp.apply .add .W64 (g 32) (g 32)).toNat = 2 * wOf g := by
    rw [add_toNat (by omega)]
    show (g 32).toNat + (g 32).toNat = 2 * (g 32).toNat
    omega
  refine .done _ ⟨_, hA.next (B := c64) (P' := P64 m0) (σ0 := []) (p := 1) hm hpc ok46 (fun q hq => by cases hq)
    (pw_one (by decide)) (fun q hq => by cases hq) ⟨hpb', ord, 0, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
    he 32 (by decide) (by decide)⟩
  · rw [hw']
    exact hst
  · rw [he 25 (by decide) (by decide)]
    exact hwk _ _ _ (.inl rfl) (Nat.le_refl _) hws
  · rw [e35, hw', hw2]
  · rw [e34, hw']
    rfl
  · rw [e33, hw', hv]
    rfl
  · rw [e33, hv]
    exact hpos
  · rw [e34]
    intro s hs
    exact absurd hs (Nat.not_lt_zero _)
  · rw [e34, hw']
    rfl

end

end

end X86.Pilot.CovPass
