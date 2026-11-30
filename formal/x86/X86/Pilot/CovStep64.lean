module

public import X86.Pilot.CovPassKit

/-!
# `coverage::sorted_firsts`: a block's head

`step64`: block `t` at `lo < n` (`Blk`, `blocks_iff`): `mid = min (lo + w) n`, `hi = min (lo + 2 w) n`, the merge
starts at `i = lo`, `j = mid` (`passAux_step`); the bounds checks and the empty block refuted.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

/-- `lo + 2 w`. -/
def s2wS : Sym := .bin .add .W64 (.bin .add .W64 (.var 32) (.var 32)) (.var 34)

/-- `hi`. -/
def hiS : Sym := .ite (.cmp .ult .W64 s2wS (.var Reg64.rdx.idx)) s2wS (.var Reg64.rdx.idx)

/-- `mid`. -/
def midS : Sym := .ite (.not (.cmp .ult .W64 (.bin .add .W64 (.var 34) (.var 32)) (.var Reg64.rdx.idx)))
  (.var Reg64.rdx.idx) (.bin .add .W64 (.var 34) (.var 32))

/-- A block's start below `n`. -/
theorem lo_lt {n w t : Nat} (hw : 0 < w) (hn : 0 < n) (h : t < blocks n w) : 2 * w * t < n :=
  (CovModel.blocks_iff hn (by omega)).mpr h

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **A block's head**: the merge of block `t` from its first slot. -/
theorem step64 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c64 (P64 m0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c84 (P84 m0) g' st' ∧ g' 32 = g 32 ∧
      g' 33 = g 33) st := by
  obtain ⟨hpb, ord, t, ⟨hst, hws⟩, hblk, hwd, hrest⟩ := hA.p
  have hG := geo hA rfl rfl rfl (by have := hpb.n2; omega) hpb.nlt
  obtain ⟨kk, hkk0, -⟩ := hst.pw
  have hkk : (g 32).toNat = 2 ^ kk := hkk0
  have hwlt : (g 32).toNat < nOf m0 := hst.lt
  have hw0 : 0 < (g 32).toNat := by rw [hkk]; exact Nat.two_pow_pos kk
  have hnlt := hpb.nlt
  have hn2 := hpb.n2
  have hN : (g Reg64.rdx.idx).toNat = nOf m0 := by rw [hA.fixed.regs .rdx]; rfl
  have h30 : (g 30).toNat = nOf m0 := by rw [hpb.e30]; rfl
  have hlo : (g 34).toNat < nOf m0 := by
    rw [hblk.lo]
    exact lo_lt hw0 (by omega) (by have := hblk.rsi; have := hblk.pos; unfold wOf at *; omega)
  let E := c64.envAt k g st.data
  have h2w : (s2wS.eval E).toNat = (g 34).toNat + 2 * (g 32).toNat := by
    show (BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 32) (g 32)) (g 34)).toNat = _
    rw [add_toNat (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]
    omega
  have hhi : (hiS.eval E).toNat = min ((g 34).toNat + 2 * (g 32).toNat) (nOf m0) := by
    show (if CmpOp.apply .ult .W64 (s2wS.eval E) (g Reg64.rdx.idx) then s2wS.eval E else g Reg64.rdx.idx).toNat = _
    rw [ite_ult, h2w, hN]
  have hmid : (midS.eval E).toNat = min ((g 34).toNat + (g 32).toNat) (nOf m0) := by
    show (if !CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 34) (g 32)) (g Reg64.rdx.idx) then g Reg64.rdx.idx
      else BinOp.apply .add .W64 (g 34) (g 32)).toNat = _
    rw [ite_nult, add_toNat (by omega), hN]
  refine hA.walk hp w64 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h := ult_of (x := hiS.eval E) (y := g 34) hc.1
    simp only [decide_eq_true_eq, hhi] at h
    omega
  · have h := hc.1
    change ((!CmpOp.apply .ult .W64 (hiS.eval E) (g 30)) && !CmpOp.apply .eq .W64 (hiS.eval E) (g 30)) = true at h
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h
    have h1 := ult_of h.1
    have h2 := eq_of h.2
    simp only [decide_eq_false_iff_not, hhi, h30] at h1 h2
    exfalso
    apply h2
    apply BitVec.eq_of_toNat_eq
    rw [hhi, h30]
    omega
  · have h := eq_of (x := g 34) (y := hiS.eval E) hc.1
    simp only [decide_eq_true_eq] at h
    have h' := congrArg BitVec.toNat h
    rw [hhi] at h'
    omega
  · have he : ∀ j, 25 ≤ j → j ≤ 33 → At2H.g' [] c64 c84 w64.S3 E j = g j ∨ j = 34 := by
      intro j h1 h2
      have : j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl (g'_lit (v := .var 25) i64 rfl)
      · exact .inl (g'_lit (v := .var 26) i64 rfl)
      · exact .inl (g'_lit (v := .var 27) i64 rfl)
      · exact .inl (g'_lit (v := .var 28) i64 rfl)
      · exact .inl (g'_lit (v := .var 29) i64 rfl)
      · exact .inl (g'_lit (v := .var 30) i64 rfl)
      · exact .inl (g'_lit (v := .var 31) i64 rfl)
      · exact .inl (g'_lit (v := .var 32) i64 rfl)
      · exact .inl (g'_lit (v := .var 33) i64 rfl)
    have he' : ∀ j, 25 ≤ j → j ≤ 33 → At2H.g' [] c64 c84 w64.S3 E j = g j := fun j h1 h2 =>
      (he j h1 h2).resolve_right (by omega)
    have e35 : At2H.g' [] c64 c84 w64.S3 E 35 = g 35 := g'_lit (v := .var 35) i64 rfl
    have e34 : At2H.g' [] c64 c84 w64.S3 E 34 = s2wS.eval E := g'_lit (v := s2wS) i64 rfl
    have e39 : At2H.g' [] c64 c84 w64.S3 E 39 = BinOp.apply .add .W64 (g 26) (BinOp.apply .mul .W64 (g 34)
        (BitVec.ofNat 64 8)) := g'_lit (v := .bin .add .W64 (.var 26) (.bin .mul .W64 (.var 34) (.lit 8))) i64 rfl
    have e40 : At2H.g' [] c64 c84 w64.S3 E 40 = BinOp.apply .add .W64 (g 26) (BinOp.apply .mul .W64 (hiS.eval E)
        (BitVec.ofNat 64 8)) := g'_lit (v := .bin .add .W64 (.var 26) (.bin .mul .W64 hiS (.lit 8))) i64 rfl
    have e41 : At2H.g' [] c64 c84 w64.S3 E 41 = midS.eval E := g'_lit (v := midS) i64 rfl
    have e42 : At2H.g' [] c64 c84 w64.S3 E 42 = hiS.eval E := g'_lit (v := hiS) i64 rfl
    have e43 : At2H.g' [] c64 c84 w64.S3 E 43 = g 34 := g'_lit (v := .var 34) i64 rfl
    have e44 : At2H.g' [] c64 c84 w64.S3 E 44 = midS.eval E := g'_lit (v := midS) i64 rfl
    obtain ⟨hpb', hwk⟩ := pb_frame hA rfl rfl rfl hm lim64 fit64 (fun q hq => by cases hq) hpb
      (fun j h1 h2 => he' j h1 (by omega))
    have hw' : wOf (At2H.g' [] c64 c84 w64.S3 E) = wOf g := by
      show (At2H.g' [] c64 c84 w64.S3 E 32).toNat = _
      rw [he' 32 (by decide) (by decide)]
    have h39 : (At2H.g' [] c64 c84 w64.S3 E 39).toNat = (g 26).toNat + 8 * (g 34).toNat := by
      rw [e39, add_toNat (by rw [mul8_toNat (by omega)]; have := hG.nt; omega), mul8_toNat (by omega)]
      omega
    have h40 : At2H.g' [] c64 c84 w64.S3 E 40 =
        g 26 + BitVec.ofNat 64 (8 * min ((g 34).toNat + 2 * (g 32).toNat) (nOf m0)) := by
      have hm8 : BinOp.apply .mul .W64 (hiS.eval E) (BitVec.ofNat 64 8) =
          BitVec.ofNat 64 (8 * min ((g 34).toNat + 2 * (g 32).toNat) (nOf m0)) := by
        apply BitVec.eq_of_toNat_eq
        rw [mul8_toNat (by rw [hhi]; omega), hhi, lit_toNat (by omega)]
        omega
      rw [e40, hm8]
      simp only [BinOp.apply, low_W64, ext_W64]
    have hstep : restOf m0 ord (wOf g) (g 34).toNat = CovModel.block (leK m0) ord (nOf m0) (wOf g) (g 34).toNat ++
        restOf m0 ord (wOf g) ((g 34).toNat + 2 * wOf g) := CovModel.passAux_step (leK m0) ord (nOf m0) _ hw0 hlo
    have hR : (passOf m0 ord (wOf g)).drop (g 34).toNat = CovModel.merge (leK m0) ord
        (min ((g 34).toNat + wOf g) (nOf m0)) (min ((g 34).toNat + 2 * wOf g) (nOf m0))
        (min ((g 34).toNat + wOf g) (nOf m0) - (g 34).toNat +
          (min ((g 34).toNat + 2 * wOf g) (nOf m0) - min ((g 34).toNat + wOf g) (nOf m0)))
        (g 34).toNat (min ((g 34).toNat + wOf g) (nOf m0)) ++ restOf m0 ord (wOf g) ((g 34).toNat + 2 * wOf g) := by
      rw [hrest, hstep, show min ((g 34).toNat + wOf g) (nOf m0) - (g 34).toNat +
        (min ((g 34).toNat + 2 * wOf g) (nOf m0) - min ((g 34).toNat + wOf g) (nOf m0)) =
        min ((g 34).toNat + 2 * wOf g) (nOf m0) - (g 34).toNat by omega]
    refine .done _ ⟨_, hA.next (B := c84) (P' := P84 m0) (σ0 := []) (p := 1) hm hpc ok64 (fun q hq => by cases hq)
      (pw_one (by decide)) (fun q hq => by cases hq) ⟨hpb', ord, t, (g 34).toNat, ⟨by rw [hw']; exact hst, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
      he' 32 (by decide) (by decide), he' 33 (by decide) (by decide)⟩
    · rw [he' 25 (by decide) (by decide)]
      exact hwk _ _ _ (.inl rfl) (Nat.le_refl _) hws
    · rw [e35, hw']
      exact hblk.e35
    · rw [hw']
      exact hblk.lo
    · rw [hw', he' 33 (by decide) (by decide)]
      exact hblk.rsi
    · rw [he' 33 (by decide) (by decide)]
      exact hblk.pos
    · rw [e34, hw', h2w]
    · rw [e41, hw', hmid]
    · rw [e42, hw', hhi]
    · rw [e43]
      exact Nat.le_refl _
    · rw [e43, e41, hmid]
      omega
    · rw [e41, e44]
      exact Nat.le_refl _
    · rw [e44, e42, hmid, hhi]
      omega
    · show (At2H.g' [] c64 c84 w64.S3 E 43).toNat + (At2H.g' [] c64 c84 w64.S3 E 44).toNat -
        (At2H.g' [] c64 c84 w64.S3 E 41).toNat < (At2H.g' [] c64 c84 w64.S3 E 42).toNat
      rw [e43, e44, e41, e42, hmid, hhi]
      omega
    · show _ = _ + 8 * ((At2H.g' [] c64 c84 w64.S3 E 43).toNat + (At2H.g' [] c64 c84 w64.S3 E 44).toNat -
        (At2H.g' [] c64 c84 w64.S3 E 41).toNat)
      rw [h39, e43, e44, e41, he' 26 (by decide) (by decide)]
      omega
    · rw [h40, e42, hhi, he' 26 (by decide) (by decide)]
    · show Words _ _ _ ((At2H.g' [] c64 c84 w64.S3 E 43).toNat + (At2H.g' [] c64 c84 w64.S3 E 44).toNat -
        (At2H.g' [] c64 c84 w64.S3 E 41).toNat)
      rw [e43, e44, e41, Nat.add_sub_cancel, he' 26 (by decide) (by decide), hw']
      exact hwk _ _ _ (.inr rfl) (by omega) hwd
    · show List.drop ((At2H.g' [] c64 c84 w64.S3 E 43).toNat + (At2H.g' [] c64 c84 w64.S3 E 44).toNat -
        (At2H.g' [] c64 c84 w64.S3 E 41).toNat) _ = _
      rw [e43, e44, e41, e42, Nat.add_sub_cancel, hw', hmid, hhi]
      exact hR

end

end

end X86.Pilot.CovPass
