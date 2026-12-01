module

public import X86.Auto.ETSWalks
public import X86.Auto.ETSDefs
public import X86.Pilot.EqTableSerialLanes
public meta import X86.Auto.ETSWalks
public meta import X86.Sym

/-!
# `Multilinear_eq_table_serial_5b3c2f89`: the invariants and the leaves' common facts

`Blk`: after `calloc`, the block `q` (ghost 23) fresh, in the registry, `r` as at the entry. `Hdr`: the output's
header written. The cuts: back from `calloc` (`InvA`, zero table), `eq[0]` carved (`InvZ`), the outer head at level
`i` (`InvO`, the table `eqT r i`), `r[i]` carved (`InvR`), the inner head at turn `t` (`InvI`, `midT r i t`), `eq[t]`
carved (`InvS`), back from `mul` (`InvK`, the product), `eq[2^i + t]` carved (`InvH`), after its store (`InvX`),
`eq[t]` carved again (`InvL`).
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Multilinear_eq_table_serial_5b3c2f89 X86.Pilot
open X86.Pilot.MallocKit (Stk)
open X86.Pilot.EqTableSerial (outOf rP nOf rV lenOf szOf blk eqT midT TblAt El mulEl)

@[expose] public section

abbrev iN (g : Nat → BitVec 64) : Nat := (g 25).toNat
abbrev tN (g : Nat → BitVec 64) : Nat := (g 31).toNat

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- `r`'s range. -/
abbrev rR (m : MachineData) : List (BitVec 64 × Nat) := [(rP m, 16 * nOf m)]

/-- The entry's named values. -/
def Nm (m : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = outOf m ∧ g 19 = rP m ∧ g 20 = reg m .rdx ∧ g 21 = BitVec.ofNat 64 (szOf m) ∧
    g 22 = BitVec.ofNat 64 (lenOf m)

/-- After `calloc`: the block `q`, nonnull, aligned, fresh, in the registry; `r` as at the entry. -/
def Blk (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Nm m g ∧ g 23 ≠ 0 ∧ (g 23).toNat % 16 = 0 ∧ Fresh m.dmem d.dmem (g 23) (szOf m) ∧
    Adds m.dmem d.dmem (g 23) (szOf m) ∧ KeepH (rR m) m.dmem d.dmem

/-- The output's header written. -/
def Hdr (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  word d.dmem (outOf m) = BitVec.ofNat 64 (lenOf m) ∧ word d.dmem (outOf m + BitVec.ofNat 64 8) = g 23 ∧
    word d.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m)

/-- What the loops keep: the block, the header, the frame words `q + 8` and `r + 16 n`. -/
def Lp (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Blk m g d ∧ Hdr m g d ∧ g 37 = g 23 + BitVec.ofNat 64 8 ∧ g 38 = rP m + BitVec.ofNat 64 (16 * nOf m)

/-- Back from `calloc`: the table zero. -/
def InvA (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Blk m g d ∧ TblAt d.dmem (g 23) (fun _ => (0, 0)) (lenOf m)

def InvZ (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := InvA m g d ∧ g 24 = g 23

/-- **The outer head**: levels `0..i` done. -/
def InvO (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Lp m g d ∧ iN g < nOf m ∧ TblAt d.dmem (g 23) (eqT (rV m) (iN g)) (lenOf m)

def InvR (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvO m g d ∧ g 26 = rP m + BitVec.ofNat 64 (16 * iN g)

/-- **The inner head**: turns `0..t` of level `i` done, `r_i`'s words, `2^i`. -/
def InvI (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Lp m g d ∧ iN g < nOf m ∧ tN g < 2 ^ iN g ∧ g 27 = (rV m (iN g)).1 ∧ g 28 = (rV m (iN g)).2 ∧
    g 29 = BitVec.ofNat 64 (2 ^ iN g) ∧ TblAt d.dmem (g 23) (midT (rV m) (iN g) (tN g)) (lenOf m)

def InvS (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvI m g d ∧ g 32 = g 23 + BitVec.ofNat 64 (16 * tN g)

/-- The turn's product `eq[t] · r_i`. -/
def prod (m : MachineData) (g : Nat → BitVec 64) : El := mulEl (midT (rV m) (iN g) (tN g) (tN g)) (rV m (iN g))

def InvK (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvI m g d ∧ g 33 = (prod m g).1 ∧ g 34 = (prod m g).2

def InvH (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvK m g d ∧ g 35 = g 23 + BitVec.ofNat 64 (16 * (2 ^ iN g + tN g))

/-- The turn's table after the store into `eq[2^i + t]`. -/
def midH (m : MachineData) (g : Nat → BitVec 64) (j : Nat) : El :=
  if j = 2 ^ iN g + tN g then prod m g else midT (rV m) (iN g) (tN g) j

def InvX (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Lp m g d ∧ iN g < nOf m ∧ tN g < 2 ^ iN g ∧ g 27 = (rV m (iN g)).1 ∧ g 28 = (rV m (iN g)).2 ∧
    g 29 = BitVec.ofNat 64 (2 ^ iN g) ∧ g 33 = (prod m g).1 ∧ g 34 = (prod m g).2 ∧
    TblAt d.dmem (g 23) (midH m g) (lenOf m)

def InvL (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvX m g d ∧ g 36 = g 23 + BitVec.ofNat 64 (16 * tN g)

/-! ## A leaf's writes -/

variable {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {S : SState} {m0 : MachineData}

omit [AllocModel] in
/-- A leaf writing inside its regions keeps every byte apart from each region it writes. -/
theorem leafApart (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hs : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true) {x : BitVec 64} {l : Nat}
    (hxn : NoWrap x l) (hx : ∀ q ∈ limOf S, ∀ b n, (A.regions g)[q.1]? = some (b, n) → SepH b n x l) :
    ∀ a, InRange x l a → st'.data.dmem.get? a = st.data.dmem.get? a := by
  intro a ha
  refine (hm.sameOutside_within hA.wf (writesWithin_limOf S)) a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  have hs1 := List.all_eq_true.mp hs q hq
  have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
  rw [decide_eq_true_eq, sizeAt_of hb'] at hs1
  have hap := hx q hq b sz hb'
  rw [inRange_iff hxn] at ha
  unfold SepH Apart at hap
  omega

/-- **The registry kept** by a leaf writing inside its regions. -/
theorem leafLive (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hs : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true) (hO : (base, size) ∈ O) :
    live st'.data.dmem = live st.data.dmem :=
  live_congr fun i hi => leafApart hA hm hs base_nw (fun q _ b n hb => .inr (.inr (hA.outer q.1 b n hb _ hO))) _ (by
    have := base_nw (self := ‹AllocModel›)
    unfold NoWrap at this
    rw [inRange_iff base_nw, toNat_add_ofNat _ _ (by omega)]
    omega)

omit [AllocModel] in
/-- Every region of a cut whose heap ranges are `[x, y]`, its element regions in `y`, misses `x`. -/
theorem regSep (hA : At2H k m0 fsz O A P g st) {x y : BitVec 64 × Nat} (hH : A.H k g st.data = [x, y])
    (hh : ∀ q ∈ A.hregs, q.2 = 1) {r : Nat} {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    SepH b n x.1 x.2 := by
  cases hr : isH A r with
  | false => exact hA.hout r b n hb hr x (by rw [hH]; simp)
  | true =>
    simp only [isH, List.any_eq_true, beq_iff_eq] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    obtain ⟨z, hz, hw⟩ := hA.hin q hq b n hb
    rw [hH, hh q hq] at hz
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hz
    subst hz
    have hp := hA.hpair
    rw [hH, List.pairwise_pair] at hp
    unfold SepH at hp ⊢
    unfold Within at hw
    unfold Apart at hp ⊢
    omega

/-- `Blk` through a leaf writing inside its regions, none of them `r`'s element. -/
theorem blk_leaf (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hs : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true) (hO : (base, size) ∈ O)
    (hr : ∀ q ∈ limOf S, ∀ b n, (A.regions g)[q.1]? = some (b, n) → SepH b n (rP m) (16 * nOf m))
    (hrn : NoWrap (rP m) (16 * nOf m)) {g' : Nat → BitVec 64} (hB : Blk m g st.data)
    (h23 : g' 23 = g 23) (hN : Nm m g') : Blk m g' st'.data := by
  obtain ⟨-, h0, hal, hF, hAd, hK⟩ := hB
  have hl := leafLive hA hm hs hO
  have hk := hm.kept hA.wf
  unfold Blk
  rw [h23]
  refine ⟨hN, h0, hal, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, ⟨by rw [hl]; exact hAd.1,
    fun q hq => by rw [hl]; exact hAd.2 q hq, hAd.3⟩, fun x hx a ha => ?_⟩
  rw [List.mem_singleton] at hx
  subst hx
  exact (leafApart hA hm hs hrn hr a ha).trans (hK _ (List.mem_singleton_self _) a ha)

end

end

end X86.Auto.ETS
