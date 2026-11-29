module

public import X86.Pilot.MapSumsTurn

/-!
# `kernels::map_sums`: the inner loop

A turn (`turn`): the traps refuted, the next turn's head from the accumulators after the turn; the last turn's stores
(`stored_bit`) and the next quarter's head (`exitQ`); the loop over the maps (`quarter`).
-/

namespace X86.Pilot.MapSums

open X86 X86.Sym X86.Cfg X86.Code.F.Kernels_map_sums X86.Pilot.MapSumsWalks X86.Pilot.Gf2Affine X86.Pilot.VecBytes

@[expose] public section

section
variable [Host] {k : Nat} {m : MachineData}

omit [Host] in
theorem fb17 {g : Nat → BitVec 64} (hfx : @Fixed m 6472 g) : g 17 = Fb m := hfx.base_eq

omit [Host] in
theorem out9 {g : Nat → BitVec 64} (hfx : @Fixed m 6472 g) : g 9 = outA m := hfx.regs .r9

omit [Host] in
theorem xm_nil {g g' : Nat → BitVec 64} {E : Env} : ∀ a, XM m g a ∨ InLim E [] a → XM m g' a :=
  fun _ h => h.elim id fun h => absurd h not_inLim_nil

/-- The next turn's ghosts. -/
theorem nextG (hpre : Pre m) {o : Nat} {g : Nat → BitVec 64} {d : MachineData} (hfx : @Fixed m 6472 g)
    (hP : PI m o g d) (hi1 : iOf g + 1 < nOf m) {E : Env} (hE : ∀ j, (Sym.var j).eval E = g j) :
    iOf (gOf σC E) = iOf g + 1 ∧
    (gOf σC E 22).toNat = 128 * (iOf g + 1) ∧
    gOf σC E 20 = BitVec.ofNat 64 (lenOf m + sOf m - sOf m * (iOf g + 1)) ∧
    gOf σC E 23 = wordsA m + BitVec.ofNat 64 (32 + 8 * sOf m * (iOf g + 1)) ∧
    gOf σC E 24 = wordsA m + BitVec.ofNat 64 (8 * sOf m * (iOf g + 1)) ∧
    gOf σC E 25 = mapsA m + BitVec.ofNat 64 (128 * (iOf g + 1) + 32 * o) := by
  have hn := hpre.nums
  have hrun := run_in hpre hi1
  have h1 := hn.M
  have h2 := hn.W
  have s32 := hn.s32
  have l32 := hn.l32
  have hs8 := g8 hfx
  have e22 : gOf σC E 22 = BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 128) := by
    show BinOp.apply .add .W64 ((Sym.var 22).eval E) _ = _
    rw [hE]
    rfl
  have t22 : (gOf σC E 22).toNat = 128 * (iOf g + 1) := by
    rw [e22, add_toNat, hP.r8, BitVec.toNat_ofNat]
    omega
  have hmul : sOf m * (iOf g + 1) = sOf m * iOf g + sOf m := Nat.mul_succ _ _
  have hm8 : 8 * sOf m * (iOf g + 1) = 8 * (sOf m * iOf g) + 8 * sOf m := by
    rw [Nat.mul_assoc, hmul, Nat.mul_add]
  have hm8' : 8 * sOf m * iOf g = 8 * (sOf m * iOf g) := Nat.mul_assoc _ _ _
  refine ⟨by show (gOf σC E 22).toNat / 128 = iOf g + 1; rw [t22]; omega, t22, ?_, ?_, ?_, ?_⟩
  · show BinOp.apply .sub .W64 ((Sym.var 20).eval E) ((Sym.var 8).eval E) = _
    rw [hE, hE]
    apply BitVec.eq_of_toNat_eq
    rw [sub_toNat, hs8, hP.rdi, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hmul]
    generalize sOf m * iOf g = si at *
    omega
  · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.var 8).eval E) (BitVec.ofNat 64 8))
      ((Sym.var 23).eval E) = _
    rw [hE, hE]
    apply BitVec.eq_of_toNat_eq
    rw [add_toNat, mul_toNat, hs8, hP.r9, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, hm8, hm8']
    generalize sOf m * iOf g = si at *
    omega
  · show BinOp.apply .add .W64 ((Sym.var 24).eval E)
      (BinOp.apply .mul .W64 ((Sym.var 8).eval E) (BitVec.ofNat 64 8)) = _
    rw [hE, hE]
    apply BitVec.eq_of_toNat_eq
    rw [add_toNat, mul_toNat, hs8, hP.b2, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, hm8, hm8']
    generalize sOf m * iOf g = si at *
    omega
  · show BinOp.apply .add .W64 ((Sym.var 25).eval E) (BitVec.ofNat 64 128) = _
    rw [hE]
    apply BitVec.eq_of_toNat_eq
    rw [add_toNat, hP.b3, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega

/-- **A turn**: a trap is refuted; the next turn's head, or the last turn's exit (`h3`). -/
theorem turn (hp : Placed code k) (hpre : Pre m) {o : Nat} (ho : o < 4) {S0 S1 S2 S3 : SState} {s3 : Stop}
    (hw : run code jumps [22, 46] 46 (cI o).S = some (lvI S0 S1 S2 S3 s3)) (hv : vregsOk S2 = true)
    (hmem : S2.mem = []) (hok : edgeOk σC (cI o) (cI o) 2 S2 [] = true)
    (hret3 : ∀ (g : Nat → BitVec 64) (d : MachineData), Stop.RetOk ((cI o).envAt k g d) k s3) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At k m 6472 (cI o) (XM m) (PI m o) g st) {R : MachineState → Prop}
    (h3 : ∀ st', Leaf.Holds ((cI o).envAt k g st.data) k ⟨[(cC, false), (cB, false), (cA, false)], S3, s3⟩ st' →
      iOf g + 1 = nOf m → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe)
      (fun st' => R st' ∨ ∃ g', At k m 6472 (cI o) (XM m) (PI m o) g' st' ∧ iOf g' = iOf g + 1) st := by
  have hP := hA.p
  have hn := hpre.nums
  have hfx := hA.fixed
  refine hA.walk hp hw ⟨trivial, trivial, trivial, hret3 g st.data, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' hh => ?_, trivial⟩
  · have := cA_false hpre hP (ret := (Host.addrOf (k + (cI o).ret)).toBitVec)
    exact absurd (hc.1.symm.trans this) (by decide)
  · have := cB_false hpre hfx hP (ret := (Host.addrOf (k + (cI o).ret)).toBitVec)
    exact absurd (hc.1.symm.trans this) (by decide)
  · have hne : iOf g + 1 ≠ nOf m := fun h => by
      have := (cC_eq hfx hP hn hc.1).mpr h
      cases this
    have hi1 : iOf g + 1 < nOf m := by have := hP.lt; omega
    obtain ⟨hiq, t22, e20, e23, e24, e25⟩ := nextG hpre hfx hP hi1 (E := (cI o).envAt k g st.data) fun _ => rfl
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hA.wf hmem
    have e17 : gOf σC ((cI o).envAt k g st.data) 17 = Fb m :=
      (show gOf σC ((cI o).envAt k g st.data) 17 = g 17 from rfl).trans (fb17 hfx)
    have e9 : gOf σC ((cI o).envAt k g st.data) 9 = outA m :=
      (show gOf σC ((cI o).envAt k g st.data) 9 = g 9 from rfl).trans (out9 hfx)
    have e18 : gOf σC ((cI o).envAt k g st.data) 18 = g 18 := rfl
    have e21 : gOf σC ((cI o).envAt k g st.data) 21 = g 21 := rfl
    have hm8 : 8 * sOf m * (iOf g + 1) = 8 * (sOf m * (iOf g + 1)) := Nat.mul_assoc _ _ _
    have hPn : PI m o (gOf σC ((cI o).envAt k g st.data)) st'.data := by
      refine ⟨by rw [e18]; exact hP.q, by rw [hiq]; exact t22, by rw [hiq]; exact hi1, by rw [hiq]; exact e20,
        by rw [e21]; exact hP.rbp, by rw [hiq]; exact e23, by rw [hiq]; exact e24, by rw [hiq]; exact e25,
        fun f hf h hh p hp => ?_, fun r hr b hb t ht => by rw [hd]; exact hP.sums r hr b hb t ht⟩
      rw [hm'.vregs _ _ (vregsOk_at hv hf hh), hiq]
      exact accV_bit hpre ho hP hA.frame hf hh hp
    have hfr := fresh_head hpre ho hi1 e17 e9 (by rw [e24, hm8]) e25 o
    have h23 : gOf σC ((cI o).envAt k g st.data) 23 = gOf σC ((cI o).envAt k g st.data) 24 + BitVec.ofNat 64 32 := by
      rw [e23, e24, addr_add, show 32 + 8 * sOf m * (iOf g + 1) = 8 * sOf m * (iOf g + 1) + 32 by omega]
    have h21 : gOf σC ((cI o).envAt k g st.data) 21 + gOf σC ((cI o).envAt k g st.data) 22 =
        gOf σC ((cI o).envAt k g st.data) 25 + BitVec.ofNat 64 24 := by
      rw [e21, hP.rbp, e25]
      have e22 : gOf σC ((cI o).envAt k g st.data) 22 = BitVec.ofNat 64 (128 * (iOf g + 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [t22, BitVec.toNat_ofNat]
        have := hn.M
        omega
      rw [e22, addr_add, addr_add, show 24 + 32 * o + 128 * (iOf g + 1) = 128 * (iOf g + 1) + 32 * o + 24 by omega]
    have hpc2 : st'.pc = Host.addrOf (k + (cI o).i) := hpc'
    have hal : ∀ q ∈ (cI o).aliases, q.1.eval ((cI o).envAt k (gOf σC ((cI o).envAt k g st.data)) st'.data) =
        ((cI o).envAt k (gOf σC ((cI o).envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
      aliases_head h23 h21
    have hX : ∀ a, XM m g a ∨ InLim ((cI o).envAt k g st.data) [] a → XM m (gOf σC ((cI o).envAt k g st.data)) a :=
      xm_nil
    have hnext : At k m 6472 (cI o) (XM m) (PI m o) (gOf σC ((cI o).envAt k g st.data)) st' :=
      hA.next hm' hpc2 hok hfr hal hX hPn
    exact .done _ (.inr ⟨_, hnext, hiq⟩)
  · have hl : iOf g + 1 = nOf m := (cC_eq hfx hP hn hh.2.1.1).mp rfl
    exact (h3 st' hh hl).mono fun _ h => .inl h

/-- **A stored accumulator byte**: the last turn leaves the sum over every map. -/
theorem stored_bit (hpre : Pre m) {o : Nat} (ho : o < 4) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k m 6472 (cI o) (XM m) (PI m o) g st) {S : SState} {d' : MachineData}
    (hm' : Match ((cI o).envAt k g st.data) S d') (hst : storesOk S o = true) (hreg : S.regions = [6480, 1024, 64, 32])
    {f h t q : Nat} (hf : f < 4) (hh : h < 2) (ht : t < 32) (hq : q < 8) :
    (memByte d'.dmem (Fb m + BitVec.ofNat 64 (4320 + 64 * (4 * o + f) + (32 * h + t)))).getLsbD q =
      sumBit m (iOf g + 1) (4 * o + f) (32 * h + t) q := by
  have hn := hpre.nums
  have hF := hn.F
  have hfx := hA.fixed
  have hs : loadSym S.mem 0 (4320 + 256 * o + 64 * f + 32 * h + 8 * (t / 8)) 8 =
      .vlane (.un .low .W256 (accV f h)) (t / 8) := by
    simp only [storesOk, List.all_eq_true, List.mem_range, beq_iff_eq] at hst
    exact hst f hf h hh (t / 8) (by omega)
  have hw := Sym.Match.word hm' hA.wf (r := 0) (o := 4320 + 256 * o + 64 * f + 32 * h + 8 * (t / 8))
    (by rw [hreg]; rfl) (show ((cI o).envAt k g st.data).regions[0]? = some (g 17, 6480) from rfl) (by omega)
  rw [hs, fb17 hfx] at hw
  have hmap : Mapped d'.dmem (Fb m + BitVec.ofNat 64 (4320 + 256 * o + 64 * f + 32 * h + 8 * (t / 8))) 8 :=
    (hpre.fMap.shift (by omega)).of_kept (hA.kept.trans (hm'.kept hA.wf))
  have hb := word_bit hmap (p := 8 * (t % 8) + q) (by omega)
  rw [hw, addr_add] at hb
  have e1 : (8 * (t % 8) + q) / 8 = t % 8 := by omega
  have e2 : (8 * (t % 8) + q) % 8 = q := by omega
  have e3 : 4320 + 256 * o + 64 * f + 32 * h + 8 * (t / 8) + t % 8 = 4320 + 64 * (4 * o + f) + (32 * h + t) := by
    omega
  rw [e1, e2, e3] at hb
  rw [← hb]
  show ((VUn.apply .low .W256 ((accV f h).eval _)).extractLsb' (64 * (t / 8)) 64).getLsbD _ = _
  rw [BitVec.getLsbD_extractLsb', low_bit]
  have e4 : 64 * (t / 8) + (8 * (t % 8) + q) = 8 * t + q := by omega
  simp only [show 8 * (t % 8) + q < 64 by omega, decide_true, Bool.true_and, e4, AvxWidth.bits,
    show 8 * t + q < 256 by omega]
  have := accV_bit hpre ho hA.p hA.frame hf hh (show 8 * t + q < 256 by omega)
    (ret := (Host.addrOf (k + (cI o).ret)).toBitVec)
  have e5 : (8 * t + q) / 8 = t := by omega
  have e6 : (8 * t + q) % 8 = q := by omega
  rw [e5, e6] at this
  exact this

end

end

end X86.Pilot.MapSums
