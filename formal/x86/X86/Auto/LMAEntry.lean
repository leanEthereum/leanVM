module

public import X86.Auto.LMADefs
public meta import X86.Auto.LMAWalks
public meta import X86.Sym

/-!
# `Layer_mul_add_db2c0601`: the contract's facts and the entry

`wr_leaf`: a leaf writing only the stack and an element region of `acc` keeps `Wr`. `entryA`: the entry with the
three slices as heap ranges. `entry`: the outer head at `i = 0`.
-/

namespace X86.Auto.LMA

open X86 X86.Sym X86.Cfg X86.Code.F.Layer_mul_add_db2c0601 X86.Pilot
open X86.Pilot.LayerMulAdd (AOf nAOf BOf nBOf COf nCOf aW bW cW mulP accAfter AccAt nOf accP_zero)

@[expose] public section

/-- A leaf's writes: the frame below the return address, or the first 16 bytes of region `r`. -/
def wrIn (r : Nat) (S : SState) : Bool :=
  (limOf S).all fun q => (q.1 == 0 && decide (q.2.2 ≤ 96)) || (q.1 == r && decide (q.2.2 ≤ 16))

section
variable [XHostV] {k : Nat} {m : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

theorem g17 (hA : At2H k m 96 O A P g st) : g 17 = F m := by
  rw [F, ← hA.fixed.base, BitVec.add_sub_cancel]

/-- A leaf writing the frame below the return address and the first 16 bytes of region `r` keeps every other
byte. -/
theorem leaf_out (hA : At2H k m 96 O A P g st) (hr0 : A.rs[0]? = some (17, 104))
    (hm : Match (A.envAt k g st.data) S st'.data) {r : Nat} (hok : wrIn r S = true) :
    SameOutside st.data.dmem st'.data.dmem (fun a => InRange (F m) 96 a ∨
      ∃ b n, (A.regions g)[r]? = some (b, n) ∧ b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + 16) := by
  intro a ha
  refine (hm.sameOutside_within hA.wf (writesWithin_limOf S)) a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  have hq' := List.all_eq_true.mp hok q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with ⟨h0, h96⟩ | ⟨hr, h16⟩
  · have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, 104) := by
      show (A.regions g)[0]? = _
      rw [Cut.regions_get, hr0]
      rfl
    rw [h0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw := hA.wf.noWrap 0 _ _ hb0
    refine ha (.inl ?_)
    rw [← g17 hA, inRange_iff (by omega)]
    omega
  · rw [hr] at hb
    exact ha (.inr ⟨b, sz, hb, by omega, by omega⟩)

theorem cByte (hpre : Pre m) {j h i : Nat} (hj : j < nCOf m) (hh : h < 2) (hi : i < 8) :
    (COf m + BitVec.ofNat 64 (16 * j + 8 * h) + BitVec.ofNat 64 i).toNat = (COf m).toNat + (16 * j + 8 * h + i) := by
  have := hpre.cNw
  unfold NoWrap at this
  have e1 : (COf m + BitVec.ofNat 64 (16 * j + 8 * h)).toNat = (COf m).toNat + (16 * j + 8 * h) :=
    toNat_add_ofNat _ _ (by omega)
  rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
  omega

theorem fNat (hpre : Pre m) : (F m).toNat + 96 = (rspOf m).toNat := by
  have := hpre.sp
  unfold F
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A byte of `acc` is not a byte of the stack. -/
theorem cNotF (hpre : Pre m) {a : BitVec 64} (h1 : (COf m).toNat ≤ a.toNat)
    (h2 : a.toNat < (COf m).toNat + 16 * nCOf m) :
    ¬InRange (F m) 96 a := by
  have hk := hpre.kNw
  have hc := hpre.cK
  unfold NoWrap at hk
  unfold Apart at hc
  rw [inRange_iff (by omega)]
  omega

/-- **`acc` kept** by a leaf writing only the stack. -/
theorem acc_keep (hpre : Pre m) (hA : At2H k m 96 O A P g st) (hr0 : A.rs[0]? = some (17, 104))
    (hm : Match (A.envAt k g st.data) S st'.data) {r : Nat} (hok : wrIn r S = true)
    (hr : (A.regions g)[r]? = none) {i t : Nat} (h : AccAt m st.data.dmem i t) : AccAt m st'.data.dmem i t := by
  have hs := leaf_out hA hr0 hm hok
  have hw : ∀ j < nCOf m, ∀ q < 2, cW st'.data.dmem m j q = cW st.data.dmem m j q := fun j hj q hq => hs.word
    fun i hi hx => by
      have e := cByte hpre hj hq hi
      rcases hx with hx | ⟨b, n, hb, -⟩
      · exact cNotF hpre (by omega) (by omega) hx
      · rw [hr] at hb
        cases hb
  intro j hj
  rw [hw j hj 0 (by decide), hw j hj 1 (by decide)]
  exact h j hj

/-- **`Wr` kept** by a leaf writing the stack and the first 16 bytes of region `r`, inside `acc`. -/
theorem wr_leaf (hA : At2H k m 96 O A P g st) (hr0 : A.rs[0]? = some (17, 104)) (hW : Wr m st.data.dmem)
    (hm : Match (A.envAt k g st.data) S st'.data) {r : Nat} (hok : wrIn r S = true)
    (hrc : ∀ b n, (A.regions g)[r]? = some (b, n) → ∀ a : BitVec 64, b.toNat ≤ a.toNat →
      a.toNat < b.toNat + 16 → InRange (COf m) (16 * nCOf m) a) :
    Wr m st'.data.dmem := fun a ha => ((leaf_out hA hr0 hm hok) a fun h => h.elim (fun h => ha (.inr h))
  fun ⟨b, n, hb, h1, h2⟩ => ha (.inl (hrc b n hb a h1 h2))).trans (hW a ha)

omit [XHostV] in
theorem sepA {a b : BitVec 64} {n l : Nat} (h : Apart a n b l) : SepH a n b l := .inr (.inr h)

omit [XHostV] in
theorem ev_x16 [Labels] (env : Env) (j : Nat) {n : Nat} (hx : (env.vars j).toNat = n) (hn : n < 2 ^ 59) :
    ((x16 (.var j)).eval env).toNat = 16 * n := by
  rw [x16, ev_bin, ev_var, ev_lit, EqTableSerial.shlB _ (by decide), BitVec.toNat_ofNat, hx]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The three slices at the entry. -/
def lenA : Sym := .bin .sub .W64 (.bin .add .W64 (.var 3) (x16 (.var 2))) (.var 3)

theorem evA (env : Env) (hv : env.vars = entryG m 96 []) (hpre : Pre m) :
    ((Sym.var 3).eval env, (lenA.eval env).toNat) = (AOf m, 16 * nAOf m) := by
  have h := ev_x16 env 2 (n := nAOf m) (by rw [hv]; rfl) hpre.aLt
  refine Prod.ext (by rw [ev_var, hv]; rfl) ?_
  simp only [lenA, ev_bin, BinOp.apply, low_W64, ext_W64] at h ⊢
  rw [BitVec.add_comm, BitVec.add_sub_cancel, h]

theorem evB (env : Env) (hv : env.vars = entryG m 96 []) (hpre : Pre m) :
    ((Sym.var 8).eval env, ((x16 (.var 9)).eval env).toNat) = (BOf m, 16 * nBOf m) :=
  Prod.ext (by rw [ev_var, hv]; rfl) (ev_x16 env 9 (by rw [hv]; rfl) hpre.bLt)

theorem evC (env : Env) (hv : env.vars = entryG m 96 []) (hpre : Pre m) :
    ((Sym.var 5).eval env, ((x16 (.var 4)).eval env).toNat) = (COf m, 16 * nCOf m) :=
  Prod.ext (by rw [ev_var, hv]; rfl) (ev_x16 env 4 (by rw [hv]; rfl) hpre.cLt)

omit [XHostV] in
/-- The frame is entry region 0, the only one. -/
theorem frame0 {c : Cut2H} (hc : c.rs = [(17, 104)]) {g : Nat → BitVec 64} (hg : g 17 = F m) {X : BitVec 64} {l : Nat}
    (h : Apart X l (F m) 104) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → SepH b n X l := by
  intro r b n hb
  rw [Cut.regions_get, hc] at hb
  rcases r with _ | r
  · simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hg]
    exact sepA h.symm
  · simp at hb

/-- **The entry** with the slices `a`, `b`, `acc` as heap ranges. -/
theorem entryA (hpre : Pre m) : At2H k m 96 [] cE (fun _ _ => True) (entryG m 96 []) ⟨m, Host.addrOf k⟩ := by
  have h0 := entryH (k := k) (m0 := m) (fsz := 96) (rest := [])
    (Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _))
  have hg : entryG m 96 [] 17 = F m := rfl
  have h1 := At2H.addHeap h0 rfl (P' := fun _ _ => True) (e := (.var 3, lenA)) (evA _ rfl hpre) hpre.aNw hpre.aMap
    (fun _ _ h => nomatch h) (fun _ h => nomatch h) (frame0 rfl hg hpre.aK) trivial
  have h2 := At2H.addHeap h1 rfl (P' := fun _ _ => True) (e := (.var 8, x16 (.var 9))) (evB _ rfl hpre) hpre.bNw
    hpre.bMap (fun _ _ h => nomatch h) ?_ (frame0 rfl hg hpre.bK) trivial
  have h3 := At2H.addHeap h2 rfl (P' := fun _ _ => True) (e := (.var 5, x16 (.var 4))) (evC _ rfl hpre) hpre.cNw
    hpre.cMap (fun _ _ h => nomatch h) ?_ (frame0 rfl hg hpre.cK) trivial
  · exact at2H_cut rfl h3
  · intro y hy
    simp only [Cut2H.H, heapOf] at hy
    simp at hy
    rcases hy with rfl | rfl
    · rw [evA _ rfl hpre]; exact sepA hpre.aC
    · rw [evB _ rfl hpre]; exact sepA hpre.bC
  · intro y hy
    simp only [Cut2H.H, heapOf] at hy
    simp at hy
    subst hy
    rw [evA _ rfl hpre]; exact sepA hpre.ab

/-- **The entry step**: the outer head at `i = 0`. -/
theorem entry (hp : Placed code k) (hpre : Pre m) :
    Eventually (stepX) (fun st => ∃ g, At2H k m 96 [] cO (InvO m) g st ∧ iN g = 0) ⟨m, Host.addrOf k⟩ := by
  have hE := entryA (k := k) hpre
  refine hE.walk hp wE (by walk_ret) ?_
  have ha1 := hpre.a1
  auto_leaves (fail "no return") (auto_to hE cO (InvO m) [InvO, Keep, iN] with σO) (fail "no call")
  · apply BitVec.eq_of_toNat_eq
    have := hpre.aLt
    unfold nAOf at this
    simp only [nAOf, AOf, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  · exact wr_leaf hE rfl (fun _ _ => rfl) hm (r := 9) (by decide +kernel) fun _ _ hb => by
      rw [Cut.regions_get] at hb
      cases hb
  · rw [BitVec.toNat_zero]
    exact acc_keep hpre hE rfl hm (r := 9) (by decide +kernel) rfl fun j _ => by
      rw [LayerMulAdd.accP_zero]
      exact ⟨rfl, rfl⟩

end

end

end X86.Auto.LMA
