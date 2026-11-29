module

public import X86.Pilot.MapSumsLoop

/-!
# `kernels::map_sums`: the quarters

The loop over the maps (`quarter`), a quarter's stores and the next quarter's head (`exitQ`), the sums of every row
at the last quarter's stores (`allSums`).
-/

namespace X86.Pilot.MapSums

open X86 X86.Sym X86.Cfg X86.Code.F.Kernels_map_sums X86.Pilot.MapSumsWalks X86.Pilot.Gf2Affine X86.Pilot.VecBytes

@[expose] public section

/-- A turn's last leaf. -/
def lf3 (S3 : SState) (s3 : Stop) : Leaf := ⟨[(cC, false), (cB, false), (cA, false)], S3, s3⟩

section
variable [Host] {k : Nat} {m : MachineData}

/-- **The loop over the maps**: from any turn's head, the last turn's exit. -/
theorem quarter (hp : Placed code k) (hpre : Pre m) {o : Nat} (ho : o < 4) {S0 S1 S2 S3 : SState} {s3 : Stop}
    (hw : run code jumps [22, 46] 46 (cI o).S = some (lvI S0 S1 S2 S3 s3)) (hv : vregsOk S2 = true)
    (hmem : S2.mem = []) (hok : edgeOk σC (cI o) (cI o) 2 S2 [] = true)
    (hret3 : ∀ (g : Nat → BitVec 64) (d : MachineData), Stop.RetOk ((cI o).envAt k g d) k s3)
    {R : MachineState → Prop}
    (hexit : ∀ g st, At k m 6472 (cI o) (XM m) (PI m o) g st → ∀ st',
      Leaf.Holds ((cI o).envAt k g st.data) k (lf3 S3 s3) st' → iOf g + 1 = nOf m → Eventually (step1 Host.exe) R st')
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k m 6472 (cI o) (XM m) (PI m o) g st) :
    Eventually (step1 Host.exe) R st :=
  Sym.loop (Q := R) (fun nn st => ∃ g, nn = nOf m - iOf g ∧ At k m 6472 (cI o) (XM m) (PI m o) g st)
    (fun _ st ⟨g, hnn, hA⟩ => (turn hp hpre ho hw hv hmem hok hret3 hA (hexit g st hA)).mono fun _ h =>
      h.elim .inl fun ⟨g', hA', hi'⟩ => .inr ⟨_, by have := hA'.p.lt; omega, g', rfl, hA'⟩) ⟨g, rfl, hA⟩

omit [Host] in
/-- Writes in the frame's first 6472 bytes are in `XM`. -/
theorem xm_frame {g g' : Nat → BitVec 64} {E : Env} (hb : E.regions[0]? = some (Fb m, 6480)) (hn : Nums m)
    {lim : List (Nat × Nat × Nat)} (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 6472)) = true) :
    ∀ a, XM m g a ∨ InLim E lim a → XM m g' a := by
  rintro a (h | ⟨q, hq, b, sz, hbq, h1, h2⟩)
  · exact h
  · have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rw [this.1, hb, Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    have := hn.F
    left
    rw [inRange_iff (by omega)]
    omega

omit [Host] in
/-- An address below a range of region 0 is outside it. -/
theorem not_inLim0 {E : Env} {B : BitVec 64} {sz lo hi : Nat} (hb : E.regions[0]? = some (B, sz)) {a : BitVec 64}
    (ha : a.toNat < B.toNat + lo) : ¬InLim E [(0, lo, hi)] a := by
  rintro ⟨q, hq, b, sz', hbq, h1, -⟩
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨rfl, -⟩ := hbq
  simp only at h1
  omega

omit [Host] in
theorem zeros_at {S : SState} (hz : zerosOk S = true) {f h : Nat} (hf : f < 4) (hh : h < 2) :
    S.vreg (accReg f h) = some (.lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)) := by
  simp only [zerosOk, List.all_eq_true, List.mem_range, beq_iff_eq] at hz
  exact hz f hf h hh

theorem zero_bit {E : Env} {p : Nat} :
    (VSym.eval E (.lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0))).getLsbD p = false := by
  rw [VSym.eval, show ∀ x : BitVec 256, x.zeroExtend 512 = x.setWidth 512 from fun _ => rfl, lanes4_bit]
  have h0 : Sym.eval E (.lit 0) = 0#64 := rfl
  have hg : ∀ i, [0#64, 0#64, 0#64, 0#64].getD i 0#64 = 0#64 := by
    intro i
    rcases i with _ | _ | _ | _ | i <;> simp
  rw [h0, hg, BitVec.getLsbD_zero, Bool.and_false]

/-- The rows of the quarters before `o` at the last turn's leaf, and the four of quarter `o`. -/
theorem sums_after (hpre : Pre m) {o : Nat} (ho : o < 4) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k m 6472 (cI o) (XM m) (PI m o) g st) {S : SState} {st' : MachineState}
    (hm' : Match ((cI o).envAt k g st.data) S st'.data) (hst : storesOk S o = true)
    (hreg : S.regions = [6480, 1024, 64, 32]) {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true)
    (hlo : ∀ a, InLim ((cI o).envAt k g st.data) lim a →
      a.toNat < (Fb m).toNat + 4320 ∨ (Fb m).toNat + 4320 + 256 * o ≤ a.toNat)
    (hl : iOf g + 1 = nOf m) :
    ∀ r < 4 * (o + 1), ∀ b < 64, ∀ t < 8,
      (memByte st'.data.dmem (Fb m + BitVec.ofNat 64 (4320 + 64 * r + b))).getLsbD t = sumBit m (nOf m) r b t := by
  have hn := hpre.nums
  have hF := hn.F
  intro r hr b hb t ht
  by_cases hro : r < 4 * o
  · have hso := (hA.leaf hm' hww).2
    rw [memByte_same hso fun h => by
      have := hlo _ h
      rw [toN (by omega)] at this
      omega]
    exact hA.p.sums r hro b hb t ht
  · obtain ⟨f, rfl⟩ : ∃ f, r = 4 * o + f := ⟨r - 4 * o, by omega⟩
    have := stored_bit hpre ho hA hm' hst hreg (f := f) (h := b / 32) (t := b % 32) (q := t) (by omega) (by omega)
      (by omega) ht
    rw [show 32 * (b / 32) + b % 32 = b by omega, hl] at this
    exact this

/-- **A quarter's exit**: its rows stored, the next quarter's first head. -/
theorem exitQ (hpre : Pre m) {o : Nat} (ho : o < 3) {S3 : SState} (hst : storesOk S3 o = true)
    (hz : zerosOk S3 = true) (hreg : S3.regions = [6480, 1024, 64, 32])
    (hok : edgeOk σX (cI o) (cI (o + 1)) 2 S3 [(0, 4320 + 256 * o, 4576 + 256 * o)] = true) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At k m 6472 (cI o) (XM m) (PI m o) g st) {st' : MachineState}
    (hh : Leaf.Holds ((cI o).envAt k g st.data) k (lf3 S3 (.at 46)) st') (hl : iOf g + 1 = nOf m) :
    At k m 6472 (cI (o + 1)) (XM m) (PI m (o + 1)) (gOf σX ((cI o).envAt k g st.data)) st' := by
  obtain ⟨hm', -, hpc'⟩ := hh
  have hn := hpre.nums
  have hP := hA.p
  have hfx := hA.fixed
  have hF := hn.F
  have hM := hn.M
  have hW := hn.W
  have hlt := hP.lt
  have hrun := run_in hpre (show 0 < nOf m by omega)
  have hww : writesWithin S3 [(0, 4320 + 256 * o, 4576 + 256 * o)] = true := by
    simp only [edgeOk, Bool.and_eq_true] at hok
    exact hok.2
  have hb0 : ((cI o).envAt k g st.data).regions[0]? = some (Fb m, 6480) := by
    rw [← fb17 hfx]
    rfl
  have h3 : g 3 = wordsA m := hfx.regs .rdx
  have h2 : (g 2).toNat = lenOf m := by rw [show g 2 = m.regs.get64 .rcx from hfx.regs .rcx]; rfl
  have hs8 := g8 hfx
  let E := (cI o).envAt k g st.data
  have e17 : gOf σX E 17 = Fb m := (show gOf σX E 17 = g 17 from rfl).trans (fb17 hfx)
  have e9 : gOf σX E 9 = outA m := (show gOf σX E 9 = g 9 from rfl).trans (out9 hfx)
  have e18 : gOf σX E 18 = g 18 := rfl
  have e22 : gOf σX E 22 = BitVec.ofNat 64 0 := rfl
  have hi0 : iOf (gOf σX E) = 0 := by
    show (gOf σX E 22).toNat / 128 = 0
    rw [e22]
    rfl
  have e20 : gOf σX E 20 = BitVec.ofNat 64 (lenOf m + sOf m - sOf m * 0) := by
    show BinOp.apply .add .W64 (g 8) (g 2) = _
    apply BitVec.eq_of_toNat_eq
    rw [add_toNat, hs8, h2, BitVec.toNat_ofNat]
    have := hn.s32
    have := hn.l32
    omega
  have e21 : gOf σX E 21 = mapsA m + BitVec.ofNat 64 (24 + 32 * (o + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 21) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hP.rbp, BitVec.add_comm, addr_add, show 24 + 32 * o + 32 = 24 + 32 * (o + 1) by omega]
  have e23 : gOf σX E 23 = wordsA m + BitVec.ofNat 64 (32 + 8 * sOf m * 0) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 3) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h3, BitVec.add_comm, Nat.mul_zero, Nat.add_zero]
  have e24 : gOf σX E 24 = wordsA m + BitVec.ofNat 64 (8 * sOf m * 0) := by
    show g 3 = _
    rw [h3, Nat.mul_zero, BitVec.add_zero]
  have e25 : gOf σX E 25 = mapsA m + BitVec.ofNat 64 (128 * 0 + 32 * (o + 1)) := by
    show BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 8) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hP.rbp, addr_add, show 24 + 32 * o + 8 = 128 * 0 + 32 * (o + 1) by omega]
  have hPn : PI m (o + 1) (gOf σX E) st'.data := by
    refine ⟨by rw [e18]; exact hP.q, by rw [hi0, e22]; rfl, by rw [hi0]; omega, by rw [hi0]; exact e20, e21,
      by rw [hi0]; exact e23, by rw [hi0]; exact e24, by rw [hi0]; exact e25, fun f hf h hh p hp => ?_,
      sums_after hpre (by omega) hA hm' hst hreg hww (fun a ha => ?_) hl⟩
    · rw [hm'.vregs _ _ (zeros_at hz hf hh), zero_bit, hi0]
      rfl
    · obtain ⟨q, hq, b, sz, hbq, h1, -⟩ := ha
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb0, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, -⟩ := hbq
      simp only at h1
      right
      omega
  have hfr := fresh_head hpre (show o + 1 < 4 by omega) (show 0 < nOf m by omega) e17 e9
    (by rw [e24, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]) e25 (o + 1)
  have h23 : gOf σX E 23 = gOf σX E 24 + BitVec.ofNat 64 32 := by
    rw [e23, e24, addr_add]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  have h21 : gOf σX E 21 + gOf σX E 22 = gOf σX E 25 + BitVec.ofNat 64 24 := by
    rw [e21, e22, e25, BitVec.add_zero, addr_add, show 128 * 0 + 32 * (o + 1) + 24 = 24 + 32 * (o + 1) by omega]
  have hpc2 : st'.pc = Host.addrOf (k + (cI (o + 1)).i) := hpc'
  have hal : ∀ q ∈ (cI (o + 1)).aliases, q.1.eval ((cI (o + 1)).envAt k (gOf σX E) st'.data) =
      ((cI (o + 1)).envAt k (gOf σX E) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    aliases_head h23 h21
  have hX : ∀ a, XM m g a ∨ InLim E [(0, 4320 + 256 * o, 4576 + 256 * o)] a → XM m (gOf σX E) a :=
    xm_frame hb0 hn (by simp only [List.all_cons, List.all_nil, Bool.and_true, beq_self_eq_true, Bool.true_and,
      decide_eq_true_eq]; omega)
  exact hA.next hm' hpc2 hok hfr hal hX hPn

end

end

end X86.Pilot.MapSums
