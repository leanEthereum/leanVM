module

public import X86.Pilot.LeafBalanceSpFin
public import X86.Pilot.LeafBalanceSW
public import X86.Pilot.LeafBalanceDrop

/-!
# `prove_balance`: the spare buffers' loop, what the turns' walks share

`jbe_sym`, `ult_sym`: the length test as numbers. `grp_next`: R12's groups after a turn. `hdrF`: the header's walk
(`wT t` or `wU t` at its first leaf) ends the turn from `M938`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- `jbe` after `cmp b, a` on two values holding numbers: `a ≤ b`. -/
theorem jbe_sym [Labels] {E : Env} {a b : Sym} {x y : Nat} (hx : a.eval E = BitVec.ofNat 64 x)
    (hy : b.eval E = BitVec.ofNat 64 y) (hx' : x < 2 ^ 64) (hy' : y < 2 ^ 64) :
    ((SBool.cmp .ult .W64 a b).or (SBool.cmp .eq .W64 a b)).eval E = decide (x ≤ y) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hx, hy]
  by_cases h : x ≤ y
  · simp only [h, decide_true, Bool.or_eq_true, beq_iff_eq]
    rcases Nat.lt_or_eq_of_le h with h | h
    · left; simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy']
      exact decide_eq_true h
    · right; rw [h]
  · simp only [h, decide_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨?_, fun he => h ?_⟩
    · simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy']
      exact decide_eq_false (by omega)
    · have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at this
      omega

/-- `jb`'s test as numbers. -/
theorem ult_sym [Labels] {E : Env} {a b : Sym} {x y : Nat} (hx : a.eval E = BitVec.ofNat 64 x)
    (hy : b.eval E = BitVec.ofNat 64 y) (hx' : x < 2 ^ 64) (hy' : y < 2 ^ 64) :
    (SBool.not (SBool.cmp .ult .W64 a b)).eval E = !decide (x < y) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hx, hy, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx',
    Nat.mod_eq_of_lt hy']

/-- **R12's groups after tree `t`'s turn.** -/
theorem grp_next {L : LSt} {t : Nat} (ht : t < 3) (hrows : ∀ t' < 3, (L.rows.getD t' []).length < 2 ^ 59)
    {g x : BitVec 64} (hx : x = BitVec.ofNat 64 (spLen L t)) (hg : g = BitVec.ofNat 64 (grps L t)) :
    BinOp.apply .add .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 6)) g = BitVec.ofNat 64 (grps L (t + 1)) := by
  subst hx hg
  have h1 := spLen_le L t
  have h2 := hrows t ht
  have h3 := grps_le L (t := t) fun t' ht' => hrows t' (by omega)
  have h4 : t * 2 ^ 53 ≤ 2 * 2 ^ 53 := Nat.mul_le_mul_right _ (by omega)
  rw [grp_eq (by omega) (by omega), grps_succ]

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

omit [XHost] in
/-- The rows' lengths below `2^59`. -/
theorem rows_lt {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat}
    {r : Option V} {L : LSt} {chi : List V} {st : MachineState} (hrc : RC C I K m al be point ls lam j r L chi st) :
    ∀ t' < 3, (L.rows.getD t' []).length < 2 ^ 59 := fun t' ht' => by
  have := rows_len hrc ht'
  omega

/-- **The header's walk** from `M938`: the turn done. -/
theorem hdrF (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {t : Nat}
    {p : BitVec 64} {st st1 : MachineState} (h : M938 C I K m al be point ls lam j r L chi t p st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 576 + 24 * t, 600 + 24 * t)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hrsp1 : rspOf st1.data = B m)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hdf1 : st1.data.df = st.data.df)
    (h13 : reg st1.data .r13 = BitVec.ofNat 64 (184 + 24 * t))
    (h12 : reg st1.data .r12 = BinOp.apply .add .W64 (BinOp.apply .shr .W64 (reg st.data .rbx) (BitVec.ofNat 64 6))
      (reg st.data .r12)) (h14 : reg st1.data .r14 = reg st.data .r14)
    (w0 : word st1.data.dmem (fa m (544 + 24 * t)) = reg st.data .rbx)
    (w8 : word st1.data.dmem (fa m (552 + 24 * t)) = reg st.data .r15)
    (w16 : word st1.data.dmem (fa m (560 + 24 * t)) = reg st.data .rbx) :
    SpF C I K m al be point ls lam j r L chi t st1 := by
  have hbig := h.big
  refine finC hK hpre h hf1 hk1 hrsp1 hrbp1 hdf1 h13 (h12.trans (grp_next h.lt (rows_lt h.rc) h.rbx h.r12)) h14
    (w0.trans h.rbx) ?_ ?_
  · unfold ptrAt; rw [fa_add, show 544 + 24 * t + 8 = 552 + 24 * t by omega, w8, h.r15]
  · unfold lenAt; rw [fa_add, show 544 + 24 * t + 16 = 560 + 24 * t by omega, w16, h.rbx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

end

end

end X86.Pilot.LeafBalanceRound
