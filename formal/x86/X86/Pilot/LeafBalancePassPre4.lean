module

public import X86.Pilot.LeafBalancePassPre3

/-!
# `prove_balance`: the pass's tasks' precondition, `eq`

While a round is left, `eq` is the frame's `SplitEq` (1816): its low table `eq_table` of `min(len, 10)` coordinates
(`2^loBits` values, at least one), its high table, `loBits` at 1864 (`pp_eqK`: `SplitEq::lanes`' reads mapped at every
`k`); its tables are inputs, so no byte the task writes (`pp_eqT`); a high value is in an owned block, apart from
the frame's 56 bytes (`pp_eqPre`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem eqSerial_len (r : List V) : (eqSerial r).length = 2 ^ r.length := by
  have key : ∀ (r t : List V), (r.foldl eqStep t).length = t.length * 2 ^ r.length := by
    intro r
    induction r with
    | nil => intro t; simp
    | cons x r ih =>
      intro t
      rw [List.foldl_cons, ih, show (eqStep t x).length = 2 * t.length by simp [eqStep]; omega, List.length_cons,
        Nat.pow_succ, Nat.mul_comm 2 t.length, Nat.mul_assoc, Nat.mul_comm 2]
  unfold eqSerial
  rw [key]
  simp

/-- `SplitEq`'s low table: `2^loBits` values. -/
theorem lo_len (q : List V) : (eqTable (q.take (min q.length 10))).length = 2 ^ min q.length 10 := by
  have hl : (q.take (min q.length 10)).length = min q.length 10 := by simp [List.length_take]
  unfold eqTable
  rw [dite_eq_left_of_eq_true (eq_true (show (q.take (min q.length 10)).length < 16 by rw [hl]; omega)),
    eqSerial_len, hl]

theorem and_pred (x y : BitVec 64) (hx : 1 ≤ x.toNat) :
    ((x + BitVec.ofNat 64 (2 ^ 64 - 1)) &&& y).toNat ≤ x.toNat - 1 := by
  rw [BitVec.toNat_and]
  refine Nat.le_trans Nat.and_le_left ?_
  rw [BitVec.toNat_add, lt64 (by decide)]
  have := x.isLt
  omega

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}
  {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
  {L : LSt} {chi : List V} {p : BitVec 64} {st0 : MachineState} {d1 m1 : MachineData} {s e : Nat}

/-- A frame byte the call's push misses. -/
theorem fr_call (hpre : Pre C I K m) (hK : 32 ≤ K) (hcl : Call1095 m st0.data d1) {o : Nat} (ho : o ≤ 2368) :
    d1.dmem.get? (fa m o) = st0.data.dmem.get? (fa m o) := by
  refine hcl.fr _ fun hx => ?_
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  obtain ⟨-, eB⟩ := b0_toNat hpre hK
  have hB8 : (B m - 8#64).toNat = (B m).toNat - 8 := toNat_below (by omega)
  rw [X86.Sym.inRange_iff (by rw [hB8]; omega), hB8, fa_toNat hpre (by omega)] at hx
  omega

variable (hpre : Pre C I K m) (hK : 32 ≤ K) (h : P1095 C I k K m al be point ls lam j r L chi p st0)
  (hcl : Call1095 m st0.data d1) (hin : DispatchKit.TaskIn famP d1 s e m1)
include hpre hK h hcl hin

/-- **`SplitEq::lanes`' reads at `k`.** -/
theorem pp_eqK (hne1 : eqS m1 ≠ 0) (kk : BitVec 64) : eqLb m1 < 64 ∧
    (eqBlk m1 kk < (eqW m1 40).toNat → 1 ≤ (eqW m1 16).toNat ∧
      Mapped m1.dmem (eqW m1 32 + BitVec.ofNat 64 (16 * eqBlk m1 kk)) 16 ∧
      NoWrap (eqW m1 32 + BitVec.ofNat 64 (16 * eqBlk m1 kk)) 16 ∧
      Mapped m1.dmem (eqW m1 8 + BitVec.ofNat 64 (16 * eqAt m1 kk)) (16 * min 8 ((eqW m1 16).toNat - eqAt m1 kk)) ∧
      NoWrap (eqW m1 8 + BitVec.ofNat 64 (16 * eqAt m1 kk)) (16 * min 8 ((eqW m1 16).toNat - eqAt m1 kk))) := by
  have hv := dvOf hK hpre h hcl
  have cg := cgOf hin
  have hne : eqS (dv d1) ≠ 0 := cg.es ▸ hne1
  have hj : j < point.length := by
    have hne' := hne
    rw [hv.es] at hne'; unfold eqRef at hne'
    by_cases hj : j < point.length
    · exact hj
    · simp [hj] at hne'
  have hs : eqS (dv d1) = fa m 1816 := by rw [hv.es]; unfold eqRef; simp [hj]
  have heo : eqOf point j = some (splitEq (point.drop (j + 1))) := by simp [eqOf, hj]
  have heq := h.eq
  rw [heo] at heq
  obtain ⟨l1, lv, h1, -, hb⟩ := heq
  have W : ∀ o, o + 8 ≤ 56 → eqW m1 o = word st0.data.dmem (fa m (1816 + o)) := fun o ho =>
    (cg.eqw hne o ho).trans (hv.eqw hne o ho)
  have w8 : eqW m1 8 = ptrAt st0.data.dmem (fa m 1816) := by
    rw [W 8 (by decide)]; unfold ptrAt; rw [fa_add]
  have w16 : (eqW m1 16).toNat = lenAt st0.data.dmem (fa m 1816) := by
    rw [W 16 (by decide)]; unfold lenAt; rw [fa_add]
  have w32 : eqW m1 32 = ptrAt st0.data.dmem (fa m 1840) := by
    rw [W 32 (by decide)]; unfold ptrAt; rw [fa_add]
  have w40 : (eqW m1 40).toNat = lenAt st0.data.dmem (fa m 1840) := by
    rw [W 40 (by decide)]; unfold lenAt; rw [fa_add]
  have Wd : ∀ o, o + 8 ≤ 56 → eqW (dv d1) o = eqW m1 o := fun o ho => (cg.eqw hne o ho).symm
  -- `loBits` at 1864, at most 10
  have hlb : eqLb m1 ≤ 10 := by
    rw [cg.eqb hne]
    unfold eqLb
    rw [hs, show (dv d1).dmem = d1.dmem from rfl, fa_add, fr_call hpre hK hcl (by decide)]
    have hb0 := byteOf_word (frm hpre h.rn.bd (o := 1864) (n := 8) (by decide)).1 hb (i := 0) (by decide)
    rw [show fa m 1864 + BitVec.ofNat 64 0 = fa m 1864 from BitVec.add_zero _] at hb0
    have h10 : (splitEq (point.drop (j + 1))).loBits ≤ 10 := by
      show min (point.drop (j + 1)).length 10 ≤ 10; omega
    rw [hb0, lt64 (by omega), Nat.pow_zero, Nat.div_one]
    have e8 : (UInt8.ofNat (splitEq (point.drop (j + 1))).loBits).toNat =
        (splitEq (point.drop (j + 1))).loBits % 256 := by simp
    omega
  -- the low table: `2^loBits` values
  have hlo : lenAt st0.data.dmem (fa m 1816) = 2 ^ min (point.drop (j + 1)).length 10 := by
    have e1 : (vecE st0.data.dmem (fa m 1816)).length = lenAt st0.data.dmem (fa m 1816) := by simp [vecE, esAt]
    rw [← e1, lv]
    exact lo_len _
  have hl1 : 1 ≤ lenAt st0.data.dmem (fa m 1816) := by rw [hlo]; exact Nat.one_le_two_pow
  have hA : eqAt m1 kk ≤ lenAt st0.data.dmem (fa m 1816) - 1 := by
    unfold eqAt; rw [← w16]; exact and_pred _ _ (by rw [w16]; exact hl1)
  refine ⟨by omega, fun hbk => ⟨by rw [w16]; exact hl1, ?_⟩⟩
  rw [w40] at hbk
  have toHi : ∀ q, InRange (ptrAt st0.data.dmem (fa m 1840)) (16 * lenAt st0.data.dmem (fa m 1840)) q →
      roP d1 q := fun q hq => ro_hi hne (by rw [Wd 32 (by decide), Wd 40 (by decide), w32, w40]; exact hq)
  have toLo : ∀ q, InRange (ptrAt st0.data.dmem (fa m 1816)) (16 * lenAt st0.data.dmem (fa m 1816)) q →
      roP d1 q := fun q hq => ro_lo hne (by rw [Wd 8 (by decide), Wd 16 (by decide), w8, w16]; exact hq)
  have hle1 := h1.le
  have hle0 := l1.le
  obtain ⟨hM, hW⟩ := vec_part h1 (c := 16 * eqBlk m1 kk) (n := 16) (by omega_only [hbk, hle1]) (by decide)
  obtain ⟨hM', hW'⟩ := vec_part l1 (c := 16 * eqAt m1 kk)
    (n := 16 * min 8 (lenAt st0.data.dmem (fa m 1816) - eqAt m1 kk)) (by omega_only [hA, hl1, hle0])
    (by omega_only [hA, hl1])
  rw [w32, w8, w16]
  exact ⟨(ag_m1 hin fun q hq => .inl (toHi q (StackOpenPs.inR_shift hq (by omega_only [hbk])))).mapped
      (hM.of_kept hcl.kept), hW,
    (ag_m1 hin fun q hq => .inl (toLo q (StackOpenPs.inR_shift hq (by omega_only [hA, hl1])))).mapped
      (hM'.of_kept hcl.kept), hW'⟩

/-- **`eq`'s tables are no byte the task writes.** -/
theorem pp_eqT (hse : s < e) (he : e ≤ DispatchKit.nOf d1) : eqS m1 ≠ 0 → ∀ q, Wr m1 q →
    ¬ InRange (eqW m1 8) (16 * (eqW m1 16).toNat) q ∧ ¬ InRange (eqW m1 32) (16 * (eqW m1 40).toNat) q := by
  intro hne1 q hw
  have hv := dvOf hK hpre h hcl
  have cg := cgOf hin
  have hne : eqS (dv d1) ≠ 0 := cg.es ▸ hne1
  have he' : e ≤ blkN L := hv.n ▸ he
  have no : roP d1 q → False := by
    by_cases hz : InRange (Z m1) 8200 q
    · exact fun hro => z_not hin hz (.inl hro)
    · exact fun hro => ro_out hpre h hv he' hro (wr_out hse he hin hw hz)
  rw [cg.eqw hne 8 (by decide), cg.eqw hne 16 (by decide), cg.eqw hne 32 (by decide), cg.eqw hne 40 (by decide)]
  exact ⟨fun hq => no (ro_lo hne hq), fun hq => no (ro_hi hne hq)⟩

/-- **What `SplitEq::lanes` needs of `eq`** besides `PreX`. -/
theorem pp_eqPre : NC13BodyInv.EqPre m1 := by
  have hv := dvOf hK hpre h hcl
  have cg := cgOf hin
  have ctx : eqS m1 ≠ 0 → eqS (dv d1) ≠ 0 ∧ eqS (dv d1) = fa m 1816 ∧ eqOf point j =
      some (splitEq (point.drop (j + 1))) := fun hne1 => by
    have hne : eqS (dv d1) ≠ 0 := cg.es ▸ hne1
    have hj : j < point.length := by
      have hne' := hne
      rw [hv.es] at hne'; unfold eqRef at hne'
      by_cases hj : j < point.length
      · exact hj
      · simp [hj] at hne'
    exact ⟨hne, by rw [hv.es]; unfold eqRef; simp [hj], by simp [eqOf, hj]⟩
  have hF : eqS m1 ≠ 0 → Mapped m1.dmem (eqS m1) 56 ∧ NoWrap (eqS m1) 56 := fun hne1 => by
    obtain ⟨hne, hs, -⟩ := ctx hne1
    have hM : Mapped st0.data.dmem (eqS (dv d1)) 56 ∧ NoWrap (eqS (dv d1)) 56 := by
      rw [hs]; exact frm hpre h.rn.bd (by decide)
    rw [cg.es]
    exact ⟨(ag_m1 hin fun q hq => .inl (ro_e56 hne hq)).mapped (hM.1.of_kept hcl.kept), hM.2⟩
  refine ⟨fun hne1 => (hF hne1).1, fun hne1 => (hF hne1).2, fun hne1 b task t j' hg kk _ hbk => ?_⟩
  obtain ⟨hne, hs, heo⟩ := ctx hne1
  have heq := h.eq
  rw [heo] at heq
  obtain ⟨-, -, h1, -, -⟩ := heq
  have W : ∀ o, o + 8 ≤ 56 → eqW m1 o = word st0.data.dmem (fa m (1816 + o)) := fun o ho =>
    (cg.eqw hne o ho).trans (hv.eqw hne o ho)
  have w32 : eqW m1 32 = ptrAt st0.data.dmem (fa m 1840) := by
    rw [W 32 (by decide)]; unfold ptrAt; rw [fa_add]
  have w40 : (eqW m1 40).toNat = lenAt st0.data.dmem (fa m 1840) := by
    rw [W 40 (by decide)]; unfold lenAt; rw [fa_add]
  rw [w40] at hbk
  rw [w32, cg.es, hs]
  refine DispatchKit.apart_of_notIn (by decide) (by decide) fun q hq1 hq2 => ?_
  have hq1' : InRange (ptrAt st0.data.dmem (fa m 1840)) (16 * lenAt st0.data.dmem (fa m 1840)) q :=
    StackOpenPs.inR_shift hq1 (by omega)
  obtain ⟨hb, -⟩ := inBlk h1 (Nat.le_refl _) hq1'
  rw [inF_iff hpre (by decide)] at hq2
  exact own_stack hpre h.own (mem_rc (.inr (by rw [heo]; simp [eqBlks]))) hb (fr_stack hpre (by omega) (by omega))

end

end

end X86.Pilot.LeafBalanceRound
