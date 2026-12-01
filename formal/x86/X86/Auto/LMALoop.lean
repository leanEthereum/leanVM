module

public import X86.Auto.LMAEntry
public meta import X86.Auto.LMAWalks
public meta import X86.Sym

/-!
# `Layer_mul_add_db2c0601`: the loops' steps

`outer`: `a[i]` carved, the inner head at `t = 0`. `turn`: `b[t]` carved, `mul` called. `store`: `acc[i + t]`
carved, the product added; the inner head at `t + 1`, the outer head at `i + 1`, or the return.
-/

namespace X86.Auto.LMA

open X86 X86.Sym X86.Cfg X86.Code.F.Layer_mul_add_db2c0601 X86.Pilot
open X86.Model (pair)
open X86.Pilot.LayerMulAdd (AOf nAOf BOf nBOf COf nCOf aW bW cW mulP accAfter AccAt nOf)

@[expose] public section

section
variable [XHostV] {k : Nat} {m : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- The heap ranges at a cut: the three slices. -/
theorem heapAt (hpre : Pre m) {c : Cut2H} (hc : c.heap = heapN) (hK : Keep m g) (d : MachineData) :
    c.H k g d = [(AOf m, 16 * nAOf m), (BOf m, 16 * nBOf m), (COf m, 16 * nCOf m)] := by
  obtain ⟨h18, h19, h20, h21, h22, h23, -⟩ := hK
  have e1 : (g 23 - g 18).toNat = 16 * nAOf m := by
    have := hpre.aLt
    rw [h23, h18, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  simp only [Cut2H.H, hc, heapN, heapOf, List.map_cons, List.map_nil, ev_var, vars_envAt, ev_bin, BinOp.apply,
    low_W64, ext_W64, h18, h20, h19]
  rw [← h18, e1, ev_x16 _ 21 (n := nBOf m) (by rw [vars_envAt, h21]; rfl) hpre.bLt,
    ev_x16 _ 22 (n := nCOf m) (by rw [vars_envAt, h22]; rfl) hpre.cLt, h18]

/-- A word of a slice apart from `acc` and the stack is as at the entry. -/
theorem keptWord (hpre : Pre m) {d : DataMem} (hW : Wr m d) {X : BitVec 64} {N : Nat} (hnw : NoWrap X N)
    (hc : Apart X N (COf m) (16 * nCOf m)) (hk : Apart X N (F m) 104) {o : Nat} (ho : o + 8 ≤ N) :
    word d (X + BitVec.ofNat 64 o) = word m.dmem (X + BitVec.ofNat 64 o) := hW.word fun i hi hx => by
  unfold NoWrap at hnw
  unfold Apart at hc hk
  have h1 := hpre.cNw
  have h2 := hpre.kNw
  unfold NoWrap at h1 h2
  have e : (X + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = X.toNat + (o + i) := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  rcases hx with hx | hx <;> rw [inRange_iff (by omega)] at hx <;> omega

theorem nOf_pos (hpre : Pre m) {i : Nat} (hi : i < nAOf m) : 0 < nOf m i := by
  have := hpre.b1
  have := hpre.ac
  unfold nOf
  omega

omit [XHostV] in
theorem elemMapped {st : MachineState} (hk : Kept m.dmem st.data.dmem) {X : BitVec 64} {N j : Nat}
    (hm : Mapped m.dmem X (16 * N))
    (hj : j < N) : Mapped st.data.dmem (X + BitVec.ofNat 64 (16 * j)) 16 :=
  (hm.shift (by omega)).of_kept hk

/-- **The outer head**: `a[i]` carved, its words read; the inner head at `t = 0`. -/
theorem outer (hp : Placed code k) (hpre : Pre m) (hO : At2H k m 96 [] cO (InvO m) g st) :
    Eventually (stepX) (fun st' => ∃ g', At2H k m 96 [] cI (InvI m) g' st' ∧ iN g' = iN g ∧ tN g' = 0) st := by
  obtain ⟨hi, hK, hW, hacc⟩ := id hO.p
  have hnA := hpre.aLt
  have hnw := hpre.aNw
  unfold NoWrap at hnw
  have hG : carveG cO cA 25 aiX (cO.envAt k g st.data) 25 = AOf m + BitVec.ofNat 64 (16 * iN g) := by
    auto_ghosts
    rw [hK.1]
    simp only [iN] at hi ⊢
    auto_bv
  have hA := At2H.carveH hO 25 16 0 aiX (B := cA) (P' := InvA m) aiOk (by rw [heapAt hpre rfl hK]; rfl)
    (by rw [hG]; unfold Within; dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by auto_vc [InvA, InvO, Keep, iN])
  have hb : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval (cA.envAt k (carveG cO cA 25 aiX (cO.envAt k g st.data))
      st.data) = word st.data.dmem (AOf m + BitVec.ofNat 64 (16 * iN g + o)) := fun o ho => by
    rw [ev_load (b := AOf m + BitVec.ofNat 64 (16 * iN g)) (by rw [Cut.regions_get, ← hG]; rfl)
      (elemMapped hA.kept hpre.aMap hi) ho, BitVec.add_assoc, BitVec.ofNat_add]
  have hmin := hK.2.2.2.1
  refine hA.walk hp wA (by walk_ret) ?_
  auto_leaves (fail "no return") (auto_to hA cI (InvI m) [InvI, InvA, InvO, Keep, iN, tN] with σI) (fail "no call")
  · rw [BitVec.toNat_zero]
    exact nOf_pos hpre hi
  · exact wr_leaf hA rfl hW hm (r := 9) (by decide +kernel) fun _ _ hb => by
      rw [Cut.regions_get] at hb
      cases hb
  · rw [BitVec.toNat_zero]
    exact acc_keep hpre hA rfl hm (r := 9) (by decide +kernel) rfl hacc
  · rw [hb 0 (by decide), keptWord hpre hW hpre.aNw hpre.aC hpre.aK (by omega)]
    rfl
  · rw [hb 8 (by decide), keptWord hpre hW hpre.aNw hpre.aC hpre.aK (by omega)]
    rfl
  · rw [ev_ite, sev_cmp, ev_var, ev_var, vars_envAt]
    auto_ghosts
    have h34 := hK.2.2.2.2.2.2
    have := hpre.bLt
    have := hpre.cLt
    simp only [hK.2.2.2.1]
    apply BitVec.eq_of_toNat_eq
    unfold nOf nBOf at *
    split <;> simp only [BitVec.toNat_mul, BitVec.toNat_ofNat] <;> omega

/-- `mul`'s table is `G_SPILL` while only `acc` and the stack are written. -/
theorem tKept (hpre : Pre m) {d : DataMem} (hW : Wr m d) : word128 d T = EqTableSerial.gSpill := by
  rw [← hpre.tV]
  refine word128_congr fun i hi => hW _ fun hx => ?_
  have h1 := hpre.tNw
  have h2 := hpre.kNw
  have h3 := hpre.cNw
  have hc := hpre.tC
  have hk := hpre.tK
  unfold NoWrap at h1 h2 h3
  unfold Apart at hc hk
  have e : (T + BitVec.ofNat 64 i).toNat = T.toNat + i := toNat_add_ofNat _ _ (by omega)
  rcases hx with hx | hx <;> rw [inRange_iff (by omega), e] at hx <;> omega

omit [XHostV] in
/-- `lanes::mul` of two elements, its words: `mulP`'s. -/
theorem prodEq (a0 a1 b0 b1 : BitVec 64) :
    (X86.Model.mulF128 EqTableSerial.gSpill (pair a1 a0) (pair b1 b0)).extractLsb' 0 64 = (mulP a0 a1 b0 b1).1 ∧
    (X86.Model.mulF128 EqTableSerial.gSpill (pair a1 a0) (pair b1 b0)).extractLsb' 64 64 = (mulP a0 a1 b0 b1).2 := by
  have e := EqTableSerial.mulF128_toV _ EqTableSerial.gSpill_ok (a0, a1) (b0, b1)
  simp only [EqTableSerial.toV, EqTableSerial.mulEl] at e
  rw [e]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp [hi]

/-- `mul` writes only its return address. -/
theorem mulS (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post) :
    StackSpec X86.Code.F.X86_mul_b93ad682.sym FieldMul.Pre FieldMul.Post 0 :=
  ⟨hmul, fun _ _ h => ⟨fun _ _ => by rw [h.2.2.1], h.2.2.2⟩⟩

/-- **A turn**: `b[t]` carved, `mul(a[i], b[t])` called; back with the product. -/
theorem turn (hp : Placed code k)
    (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post) (hpre : Pre m)
    (hI : At2H k m 96 [] cI (InvI m) g st) :
    Eventually (stepX) (fun st' => ∃ g', At2H k m 96 [] cK (InvK m) g' st' ∧ iN g' = iN g ∧ tN g' = tN g) st := by
  obtain ⟨hi, ht, hK, hW, hacc, h26, h27, h28⟩ := id hI.p
  have hnB := hpre.bLt
  have hnw := hpre.bNw
  unfold NoWrap at hnw
  have htb : tN g < nBOf m := Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  have hG : carveG cI cB 30 btX (cI.envAt k g st.data) 30 = BOf m + BitVec.ofNat 64 (16 * tN g) := by
    auto_ghosts
    rw [hK.2.2.1]
    simp only [tN] at htb ⊢
    auto_bv
  have hB := At2H.carveH hI 30 16 1 btX (B := cB) (P' := InvB m) btOk (by rw [heapAt hpre rfl hK]; rfl)
    (by rw [hG]; unfold Within; dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by auto_vc [InvB, InvI, Keep, iN, tN])
  have hb : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval (cB.envAt k (carveG cI cB 30 btX (cI.envAt k g st.data))
      st.data) = word st.data.dmem (BOf m + BitVec.ofNat 64 (16 * tN g + o)) := fun o ho => by
    rw [ev_load (b := BOf m + BitVec.ofNat 64 (16 * tN g)) (by rw [Cut.regions_get, ← hG]; rfl)
      (elemMapped hB.kept hpre.bMap htb) ho, BitVec.add_assoc, BitVec.ofNat_add]
  refine hB.walk hp wB (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callStack hB (mulS hmul) (res := [(.rax, 31), (.rdx, 32)]) (B := cK) (P' := InvK m)
       mulOk rfl (fun st1 hm hk hf hdf _ hw _ => ?_) (fun st1 st2 hm hf hq hkh => ?_) st1 hl).mono
       fun st2 h => ⟨_, h, ?_, ?_⟩)
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, Nat.zero_add] at hw
    exact ⟨hpre.tMap.of_kept hk, hpre.tNw, hpre.tAl, mapped_within hw hpre.kNw (hpre.kMap.of_kept hk),
      nowrap_within hw hpre.kNw, (apart_within hw hpre.tK.symm).symm⟩
  · have hW1 := wr_leaf hB rfl hW hm (r := 9) (by decide +kernel) fun _ _ hb => by
      rw [Cut.regions_get] at hb
      cases hb
    have hacc1 := acc_keep hpre hB rfl hm (r := 9) (by decide +kernel) rfl hacc
    obtain ⟨hax, hdx, hd, -⟩ := hq
    have f26 : (Sym.var 26).eval (cB.envAt k (carveG cI cB 30 btX (cI.envAt k g st.data)) st.data) =
        aW m (iN g) 0 := by
      auto_ghosts
      exact h26
    have f27 : (Sym.var 27).eval (cB.envAt k (carveG cI cB 30 btX (cI.envAt k g st.data)) st.data) =
        aW m (iN g) 1 := by
      auto_ghosts
      exact h27
    have e26 := (hm.regs .rdi (.var 26) (by decide +kernel)).trans f26
    have e27 := (hm.regs .rsi (.var 27) (by decide +kernel)).trans f27
    have e0 : st1.data.regs.get64 .rdx = bW m (tN g) 0 := (hm.regs .rdx (.load 1 0 8) (by decide +kernel)).trans
      ((hb 0 (by decide)).trans (keptWord hpre hW hpre.bNw hpre.bC hpre.bK (by omega)))
    have e8 : st1.data.regs.get64 .rcx = bW m (tN g) 1 := (hm.regs .rcx (.load 1 8 8) (by decide +kernel)).trans
      ((hb 8 (by decide)).trans (keptWord hpre hW hpre.bNw hpre.bC hpre.bK (by omega)))
    have hP := prodEq (aW m (iN g) 0) (aW m (iN g) 1) (bW m (tN g) 0) (bW m (tN g) 1)
    unfold FieldMul.prod FieldMul.a FieldMul.b reg at hax hdx
    rw [show FieldMul.tableAddr = T from rfl, tKept hpre hW1, e26, e27, e0, e8, hP.1] at hax
    rw [show FieldMul.tableAddr = T from rfl, tKept hpre hW1, e26, e27, e0, e8, hP.2] at hdx
    have hW2 : Wr m st2.data.dmem := by rw [hd]; exact hW1
    have hacc2 : AccAt m st2.data.dmem (iN g) (tN g) := by rw [hd]; exact hacc1
    auto_vc [InvK, InvI, Keep, iN, tN]
  · auto_vc [iN]
  · auto_vc [tN]

end

end

end X86.Auto.LMA
