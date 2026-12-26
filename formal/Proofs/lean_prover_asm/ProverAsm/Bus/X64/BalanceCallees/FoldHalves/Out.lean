module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Loop

/-!
# `from_iter<F192>`: the output stored

Before the reduction (`rq_step`): the output `lo + r·(lo + hi)` of pair `i` stored at slot `i` (`out_limbs`), then
the next pair, or after the last the `Vec` `(n, p, n)` returned.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Bus.Closure7Closure0FromIter (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat toNat_off)
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.LayoutTables (usize_leaf esAt_of_limbs exitOk_within eq64)

set_option Elab.async false

public section

/-- The model's outputs: `n` of them. -/
theorem outOf_length' (v : List E) (r : E) :
    (ProverAsm.Model.Bus.Balance.foldHalves r v.toArray).toList.length = nOf v :=
  outOf_length v r

/-- **The model's output `i`.** -/
theorem outOf_get {v : List E} {r : E} {i : Nat} (hi : i < nOf v) :
    (outOf v r)[i]? = some (loOf v i + r * (loOf v i + hiOf v i)) := by
  have hl : i < (outOf v r).length := by rw [outOf_length]; exact hi
  rw [List.getElem?_eq_getElem hl, outOf_getElem hi]
  unfold nOf at hi
  rw [show loOf v i = v[2 * i] from getD_of_lt (by omega),
    show hiOf v i = v[2 * i + 1] from getD_of_lt (by omega)]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {v : List E} {r : E} {ptr rp : BitVec 64}
  {m0 : MachineData}

/-- **The output stored**: the next pair, or the `Vec` returned. -/
theorem rq_step (hp : Placed code k) (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) rq (PRq rt σ0 m0 v r ptr) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 v r m0 st' ∨
      ∃ g', At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) hd (PHd rt σ0 m0 v r ptr) g' st' (rtRel σ0.own) ∧
        (g' 28).toNat + 1 = (g 28).toNat) st := by
  obtain ⟨i, ⟨hdf, h20, h22, h30, h31, h34, hi, h27, h28, h40, h41, hblk⟩, h50, h51, h52, c0, c1, c2⟩ := hA.p
  have hstd : Std0 rq = true := by decide +kernel
  obtain ⟨h17, h5, h4, h18, h19⟩ := base0 hA hstd
  obtain ⟨-, -, -, -, -, -, -, -, hlt, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
  have hnwR : NoWrap (reg m0 .rdi) 24 := (hall _ (List.mem_cons_self ..)).1.1
  obtain ⟨σ, hrt, hlive, hnb, h0, h8, -⟩ := id hblk
  have hmem : (g 25, 24 * nOf v) ∈ σ.live := by rw [hlive]; exact List.mem_cons_self ..
  have hnwb := hnb.2.1
  unfold NoWrap at hnwb
  have hN : 24 * i + 24 ≤ 24 * nOf v := by omega
  have hb6 : (rq.envAt k g st.data).regions[6]? = some (g 41, 24) := rfl
  have hb1 : (rq.envAt k g st.data).regions[1]? = some (g 5, 24) := rfl
  have hnw41 : NoWrap (g 41) 24 := by
    unfold NoWrap; rw [h41, toNat_add_ofNat _ _ (by omega)]; omega
  have hout := outOf_get (r := r) hi
  obtain ⟨o0, o1, o2⟩ := out_limbs (env := rq.envAt k g st.data) h50 h51 h52 c0 c1 c2
  -- the output's words
  have hstore : ∀ {st' : MachineState} {Sy : SState}, Match (rq.envAt k g st.data) Sy st'.data →
      outOk Sy = true → EsAt st'.data.dmem (g 41) [loOf v i + r * (loOf v i + hiOf v i)] := by
    intro st' Sy hm ho
    obtain ⟨w0, w8, w16⟩ := outOk_words ho
    have u0 := usize_leaf (off := 0) hm hb6 (by decide) (wordIn_find w0)
    have u8 := usize_leaf (off := 8) hm hb6 (by decide) (wordIn_find w8)
    have u16 := usize_leaf (off := 16) hm hb6 (by decide) (wordIn_find w16)
    rw [o0] at u0
    rw [o1] at u8
    rw [o2] at u16
    refine esAt_of_limbs hnw41 fun j => ?_
    match j with
    | 0 => exact u0
    | 1 => exact u8
    | 2 => exact u16
  -- the test of the last pair
  have h1 : 1 ≤ (g 28).toNat := by rw [h28]; omega
  have hsub : (g 28 - BitVec.ofNat 64 1).toNat = nOf v - i - 1 := by rw [rsp_sub h1, h28]
  have hz : ∀ b : Bool, ((SBool.cmp .eq .W64 (.bin .sub .W64 (.var 28) (.lit 1)) (.lit 0)).not).eval
      (rq.envAt k g st.data) = b → (b = false ↔ i + 1 = nOf v) := by
    intro b hb
    rw [← hb]
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 28) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) =
      false ↔ _
    rw [eq64, sub64]
    cases hq : (g 28 - BitVec.ofNat 64 1 == BitVec.ofNat 64 0) with
    | false =>
      refine ⟨fun h => absurd h (by decide), fun h => absurd (BitVec.eq_of_toNat_eq ?_) (beq_eq_false_iff_ne.mp hq)⟩
      rw [hsub, BitVec.toNat_ofNat, Nat.zero_mod]
      omega
    | true =>
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      have := congrArg BitVec.toNat (beq_iff_eq.mp hq)
      rw [hsub, BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega
  have hslot : ∀ a, InLim (rq.envAt k g st.data) [(6, 0, 24)] a →
      ∃ j, 24 * i ≤ j ∧ j < 24 * nOf v ∧ a = g 25 + BitVec.ofNat 64 j := fun a ha => by
    obtain ⟨t, ht, rfl⟩ := inLim_one hb6 ha
    exact ⟨24 * i + t, by omega, by omega, by rw [h41, BitVec.add_assoc, ← BitVec.ofNat_add]⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wRq ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next pair
    have hne : i + 1 ≠ nOf v := fun h => absurd ((hz true hc.1).mpr h) (by decide)
    have hi1 : i + 1 < nOf v := by omega
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hblk' := BlkInv.snoc hpre hS hblk hi (hm.sameOutside_within hA.wf wwBack) hk
      (fun a ha => .inr (.inr (hslot a ha))) (by rw [← h41]; exact hstore hm outBack) hout
    obtain ⟨σ', -, -, hnb', -⟩ := id hblk'
    have e27 : gOf σBack (rq.envAt k g st.data) 27 = BitVec.ofNat 64 (24 * (i + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 27) = _
      rw [add64, h27, ← BitVec.ofNat_add, show 24 + 24 * i = 24 * (i + 1) by ring]
    have e28 : (gOf σBack (rq.envAt k g st.data) 28).toNat = nOf v - (i + 1) := by
      show (BinOp.apply .sub .W64 (g 28) (BitVec.ofNat 64 1)).toNat = _
      rw [sub64, hsub]
      omega
    have e40 : gOf σBack (rq.envAt k g st.data) 40 = ptr + BitVec.ofNat 64 (48 * (i + 1)) := by
      show BinOp.apply .add .W64 (g 20) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 27))
        (BitVec.ofNat 64 2)) = _
      simp only [add64, mul64]
      rw [h20, h27, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, show (24 + 24 * i) * 2 = 48 * (i + 1) by ring]
    have e41 : gOf σBack (rq.envAt k g st.data) 41 = g 25 + BitVec.ofNat 64 (24 * (i + 1)) := by
      show BinOp.apply .add .W64 (g 25) (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 27)) = _
      simp only [add64]
      rw [h27, ← BitVec.ofNat_add, show 24 + 24 * i = 24 * (i + 1) by ring]
    have hblk6 : ∀ j < 24, Hp σ0 m0 (gOf σBack (rq.envAt k g st.data)) (g 41 + BitVec.ofNat 64 j) :=
      fun j hj => by
        rw [h41, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (hnb.2.2 _ (by omega)).1
    refine .done _ (.inr ⟨_, hA.next (B := hd) hm hpc (σ := σBack) (p := 5) (lim := [(6, 0, 24)]) okBack
      (fresh_hd hpre hS (hA.kept.trans hk) h17 h5 h4 h18 h19 hi1 hnb' e40 e41)
      (loop_aliases rfl rfl rfl rfl) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => ProverAsm.Bus.X64.Coarsen.cov_blk (σ := σBack) (ex := []) (B := hd) (r := 6)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb6 hblk6 h) .inr)
      ⟨i + 1, hm.df.trans hdf, h20, h22, h30, h31, h34, hi1, e27, e28, e40, e41, hblk'⟩,
      by rw [e28, h28]; omega⟩)
  · -- the last: the `Vec` returned
    have hlast : i + 1 = v.length / 2 := (hz false hc.1).mp rfl
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    obtain ⟨e1, e2, e3, -, hpost⟩ := exit_post hpre hS hA hstd hm hpc okRqRet (by decide +kernel) hrt hdf
      (fun q hq hb a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · simp [rq] at hb
        · obtain ⟨t, ht, rfl⟩ := inLim_one hb6 ha
          rw [h41, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact blk_safe hrt hmem hnb (by omega))
    have hR : ∀ a, InLim (rq.envAt k g st.data) [(1, 0, 24), (6, 0, 24)] a → Frm m0 a ∨
        InRange (reg m0 .rdi) 24 a ∨ ∃ j, 24 * i ≤ j ∧ j < 24 * nOf v ∧ a = g 25 + BitVec.ofNat 64 j :=
      fun a ha => by
        rcases inLim_append.mp (show InLim _ ([(1, 0, 24)] ++ [(6, 0, 24)]) a from ha) with h | h
        · obtain ⟨t, ht, rfl⟩ := inLim_one hb1 h
          refine .inr (.inl ?_)
          rw [h5, inRange_nat hnwR, toNat_off hnwR ht]
          omega
        · exact .inr (.inr (hslot a h))
    obtain ⟨-, -, -, -, -, -, hes⟩ := BlkInv.snoc hpre hS hblk hi
      (hm.sameOutside_within hA.wf (exitOk_within okRqRet)) hk hR (by rw [← h41]; exact hstore hm outRet) hout
    rw [List.take_of_length_le (by rw [outOf_length]; omega)] at hes
    obtain ⟨w0, w8, w16⟩ := resOk_words resRet
    have u0 := usize_leaf (off := 0) hm hb1 (by decide) (wordIn_find w0)
    have u8 := usize_leaf (off := 8) hm hb1 (by decide) (wordIn_find w8)
    have u16 := usize_leaf (off := 16) hm hb1 (by decide) (wordIn_find w16)
    change UsizeAt _ _ (g 22).toNat at u0 u16
    change UsizeAt _ _ (g 25).toNat at u8
    rw [h22, h5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at u0
    rw [h22, h5] at u16
    rw [h5] at u8
    have hnb2 := hnb.kept hk
    refine .done _ (.inl (.inl ⟨e1, e2, σ, g 25, hpost,
      ⟨⟨nOf v, u0, u8, by rw [outOf_length']; exact u16, by rw [outOf_length'], by omega, h0, h8⟩, hes⟩, u0,
      .inr ⟨by omega, ⟨⟨hnb2.1, hnb2.2.1, fun j hj => ⟨(hnb2.2.2 j hj).1.elim .inl fun h => .inr (.inl h),
        (hnb2.2.2 j hj).2, fun hs => ?_⟩⟩, hmem, fun hm0 => ?_⟩, hlive⟩, e3⟩))
    · obtain ⟨hm', ho⟩ := stack_ok hpre hs
      rcases (hnb2.2.2 j hj).1 with h | h
      · exact ho h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
    · have hd := hpost.apart.2.1
      unfold LiveDisjoint at hd
      rw [hlive, List.pairwise_cons] at hd
      have := hd.1 _ hm0
      unfold Apart at this
      dsimp only at this
      omega

end

end

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
