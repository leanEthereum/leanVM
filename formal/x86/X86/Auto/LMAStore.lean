module

public import X86.Auto.LMALoop
public meta import X86.Auto.LMAWalks
public meta import X86.Sym

/-!
# `Layer_mul_add_db2c0601`: the store

`acc[i + t]` carved (its alias at a displacement, `At2H.carveO`), the product added to it; then the inner head at
`t + 1`, the outer head at `i + 1`, or the return.
-/

namespace X86.Auto.LMA

open X86 X86.Sym X86.Cfg X86.Code.F.Layer_mul_add_db2c0601 X86.Pilot
open X86.Pilot.LayerMulAdd (AOf nAOf BOf nBOf COf nCOf aW bW cW mulP pxor accP accAfter AccAt nOf)

@[expose] public section

/-- The turn's stores: the element's words with the product's XORed in. -/
def stOk (S : SState) : Bool :=
  loadSym S.mem 1 0 8 == .bin .xor .W64 (.load 1 0 8) (.var 31) &&
    loadSym S.mem 1 8 8 == .bin .xor .W64 (.load 1 8 8) (.var 32) && S.regions[1]? == some 16

theorem st0 : stOk wC.S0 = true := by decide +kernel
theorem st1 : stOk wC.S1 = true := by decide +kernel
theorem st2 : stOk wC.S2 = true := by decide +kernel

section
variable [XHost] {k : Nat} {m : MachineData} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
  {P : (Nat → BitVec 64) → MachineData → Prop}

/-- **The product added** to `acc[i + t]`, every other element kept. -/
theorem acc_store (hpre : Pre m) (hA : At2H k m 96 [] cC P g st) (hm : Match (cC.envAt k g st.data) S st'.data)
    (hok : wrIn 1 S = true) (hs : stOk S = true) {i t : Nat} (ht : t < nOf m i) (hit : i + t < nCOf m)
    (h33 : g 33 = COf m + BitVec.ofNat 64 (16 * (i + t)))
    (h31 : g 31 = (mulP (aW m i 0) (aW m i 1) (bW m t 0) (bW m t 1)).1)
    (h32 : g 32 = (mulP (aW m i 0) (aW m i 1) (bW m t 0) (bW m t 1)).2) (hacc : AccAt m st.data.dmem i t) :
    AccAt m st'.data.dmem i (t + 1) := by
  simp only [stOk, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨hl0, hl8⟩, hr1⟩ := hs
  have hcn := hpre.cNw
  have hkn := hpre.kNw
  have hck := hpre.cK
  unfold NoWrap at hcn hkn
  unfold Apart at hck
  have hb1 : (cC.envAt k g st.data).regions[1]? = some (COf m + BitVec.ofNat 64 (16 * (i + t)), 16) := by
    show (cC.regions g)[1]? = _
    rw [Cut.regions_get, ← h33]
    rfl
  have hmap := elemMapped hA.kept hpre.cMap hit
  have hw : ∀ q < 2, cW st'.data.dmem m (i + t) q = cW st.data.dmem m (i + t) q ^^^
      (if q = 0 then g 31 else g 32) := by
    intro q hq
    have e := hm.word hA.wf hr1 hb1 (o := 8 * q) (by omega)
    have el := ev_load (c := cC.toCut) (k := k) (g := g) (d := st.data) (r := 1) (o := 8 * q) hb1 hmap (by omega)
    unfold cW
    rw [show COf m + BitVec.ofNat 64 (16 * (i + t) + 8 * q) =
      COf m + BitVec.ofNat 64 (16 * (i + t)) + BitVec.ofNat 64 (8 * q) by rw [BitVec.add_assoc, BitVec.ofNat_add], e]
    obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · rw [hl0]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ↓reduceIte]
      exact congrArg (· ^^^ g 31) el
    · rw [hl8]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact congrArg (· ^^^ g 32) el
  have hs := leaf_out hA rfl hm (r := 1) hok
  intro j hj
  by_cases hji : j = i + t
  · subst hji
    rw [hw 0 (by decide), hw 1 (by decide), LayerMulAdd.accP_succ_eq m ht, (hacc _ hj).1, (hacc _ hj).2, h31, h32]
    exact ⟨rfl, rfl⟩
  · have hu : ∀ q < 2, cW st'.data.dmem m j q = cW st.data.dmem m j q := fun q hq => hs.word fun x hx h => by
      have e := cByte hpre hj hq hx
      rcases h with h | ⟨b, n, hb, h1, h2⟩
      · exact cNotF hpre (by omega) (by omega) h
      · rw [show (cC.regions g)[1]? = some (COf m + BitVec.ofNat 64 (16 * (i + t)), 16) from hb1] at hb
        rw [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        rw [e] at h1 h2
        rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
        omega
    rw [hu 0 (by decide), hu 1 (by decide), LayerMulAdd.accP_succ_ne m (by omega)]
    exact hacc j hj

omit [XHost] in
/-- The row's last turn: `16 (t + 1)` is the row's length in bytes. -/
theorem tEnd {x y : BitVec 64} {n : Nat} (h28 : x = BitVec.ofNat 64 (16 * n)) (h : x = 16#64 + y * 16#64)
    (hn : n < 2 ^ 59) (ht : y.toNat < n) : y.toNat + 1 = n := by
  have e := congrArg BitVec.toNat (h28.symm.trans h)
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at e
  omega

omit [XHost] in
/-- The last row: `a + 16 (i + 1)` is `a`'s end. -/
theorem iEnd {a y : BitVec 64} {n : Nat} (h : 16#64 + (a + y * 16#64) = a + BitVec.ofNat 64 (16 * n))
    (hn : n < 2 ^ 59) (hi : y.toNat < n) : y.toNat + 1 = n := by
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at e
  omega

/-- `acc[i + t]`'s bytes are `acc`'s. -/
theorem elemIn (hpre : Pre m) {i t : Nat} (hit : i + t < nCOf m) {G : Nat → BitVec 64}
    (hG : G 33 = COf m + BitVec.ofNat 64 (16 * (i + t))) :
    ∀ b n, (cC.regions G)[1]? = some (b, n) → ∀ a : BitVec 64, b.toNat ≤ a.toNat → a.toNat < b.toNat + 16 →
      InRange (COf m) (16 * nCOf m) a := by
  intro b n hb a h1 h2
  rw [Cut.regions_get] at hb
  simp only [show cC.rs[1]? = some (33, 16) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  have hnw := hpre.cNw
  unfold NoWrap at hnw
  rw [hG, toNat_add_ofNat _ _ (by omega)] at h1 h2
  rw [inRange_iff hnw]
  omega

/-- Where a turn goes: the inner head at `t + 1`, the outer head at `i + 1`, the return. -/
def Next (k : Nat) (m : MachineData) (i t : Nat) (st : MachineState) : Prop :=
  Ret m st ∨ ∃ g', (At2H k m 96 [] cI (InvI m) g' st ∧ iN g' = i ∧ tN g' = t + 1) ∨
    (At2H k m 96 [] cO (InvO m) g' st ∧ iN g' = i + 1)

/-- **The store**: `acc[i + t]` carved, the product added; the next turn, row, or the return. -/
theorem store (hp : Placed code k) (hpre : Pre m) (hK0 : At2H k m 96 [] cK (InvK m) g st) :
    Eventually (stepX) (Next k m (iN g) (tN g)) st := by
  obtain ⟨⟨hi, ht, hK, hW, hacc, h26, h27, h28⟩, h31, h32⟩ := id hK0.p
  have hit : iN g + tN g < nCOf m := by unfold nOf at ht; omega
  have hcL := hpre.cLt
  have hnw := hpre.cNw
  unfold NoWrap at hnw
  have hG : carveG cK cC 33 ctX (cK.envAt k g st.data) 33 = COf m + BitVec.ofNat 64 (16 * (iN g + tN g)) := by
    auto_ghosts
    rw [hK.2.1]
    simp only [iN, tN] at hit ⊢
    auto_bv
  have hC := At2H.carveO hK0 33 16 2 ctX (B := cC) (P' := InvC m) ctOk (by rw [heapAt hpre rfl hK]; rfl)
    (by rw [hG]; unfold Within; dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by auto_vc [InvC, InvK, InvI, Keep, iN, tN])
  refine hC.walk hp wC (by walk_ret) ?_
  auto_leaves
    (auto_ret hC
     have hW' := wr_leaf hC rfl hW hm (r := 1) (by decide +kernel) (elemIn hpre hit hG)
     have hs := acc_store hpre hC hm (by decide +kernel) st2 ht hit hG (by auto_ghosts; exact h31)
       (by auto_ghosts; exact h32) hacc
     refine .inl ⟨h1, h2, ?_, hW', h3⟩
     have hnA := hpre.aLt
     have hnC := hpre.cLt
     auto_vc []
     have et := tEnd h28 hc.2 (by unfold nOf at *; omega) ht
     have ei := iEnd (hc.1.trans (hK.2.2.2.2.2.1.trans (by rw [hK.1]))) hnA hi
     intro j hj
     rw [← ei, ← LayerMulAdd.accP_t0, ← LayerMulAdd.acc_next m hj, ← et]
     exact hs j hj)
    (first
      | auto_to hC cI (InvI m) [InvI, InvC, InvK, Keep, iN, tN] with (keepσ 28)
      | auto_to hC cO (InvO m) [InvO, InvC, InvK, InvI, Keep, iN, tN] with (keepσ 17))
    (fail "no call")
  · exact wr_leaf hC rfl hW hm (r := 1) (by decide +kernel) (elemIn hpre hit hG)
  · rw [show (g 29 + 1#64).toNat = tN g + 1 by unfold nOf at ht; simp only [tN] at ht ⊢; auto_bv]
    exact acc_store hpre hC hm (by decide +kernel) st0 ht hit hG (by auto_ghosts; exact h31)
      (by auto_ghosts; exact h32) hacc
  · exact .inr ⟨_, .inl ⟨hB, by auto_vc [iN], by unfold nOf at ht; simp only [tN] at ht ⊢; auto_vc []⟩⟩
  · exact wr_leaf hC rfl hW hm (r := 1) (by decide +kernel) (elemIn hpre hit hG)
  · have hnA := hpre.aLt
    have hs := acc_store hpre hC hm (by decide +kernel) st1 ht hit hG (by auto_ghosts; exact h31)
      (by auto_ghosts; exact h32) hacc
    have et := tEnd h28 hc.2 (by unfold nOf at *; omega) ht
    rw [show (g 24 + 1#64).toNat = iN g + 1 by simp only [iN] at hi ⊢; auto_bv]
    intro j hj
    rw [← LayerMulAdd.acc_next m hj, ← et]
    exact hs j hj
  · refine .inr ⟨_, .inr ⟨hB, ?_⟩⟩
    have hnA := hpre.aLt
    auto_vc [iN]

end

end

end X86.Auto.LMA
