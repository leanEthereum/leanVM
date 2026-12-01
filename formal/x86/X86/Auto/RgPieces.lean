module

public import X86.Auto.KeepFr
public import X86.Auto.CalleesV

/-!
# Region pieces: a callee's effect on the caller's regions

A callee that writes a caller region as well as its stack window (`absorb` into `self`, `keccak_f` on `self`'s lanes)
states its effect as `InLim env L` (pieces `(r, lo, hi)` of the cut's regions, the form a leaf's writes and a call's
dirty ranges `W` already take), plus its window: `absorbEffL`, `permuteEffL`. Then: `InLim.mono` (pieces inside `W`,
`limIn` decided) gives `callStackW`'s footprint; `At2H.effL` turns the window into a frame piece (region 0) so the
whole effect is one `InLim`; `At2H.keepL` keeps the bytes of a region the pieces avoid (`avoid` decided), as
`At2H.leafKeep` does for a leaf.
-/

namespace X86.Auto.V

open X86.Sym X86.Cfg

@[expose] public section

/-- Each piece of `L` inside an entry of `W` of the same region. -/
def limIn (L W : List (Nat × Nat × Nat)) : Bool :=
  L.all fun p => W.any fun w => w.1 == p.1 && decide (w.2.1 ≤ p.2.1) && decide (p.2.2 ≤ w.2.2)

/-- **Pieces inside larger ones** (`limIn`, decided). -/
theorem InLim.mono {env : Env} {L W : List (Nat × Nat × Nat)} (h : limIn L W = true) {a : BitVec 64} :
    InLim env L a → InLim env W a := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨w, hw, hw'⟩ := List.any_eq_true.mp (List.all_eq_true.mp h q hq)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  obtain ⟨⟨e, hlo⟩, hhi⟩ := hw'
  exact ⟨w, hw, b, sz, by rw [e]; exact hb, by omega, by omega⟩

/-- A callee's footprint with its pieces inside the call's ranges `W` (`limIn`, decided). -/
theorem limFoot {env : Env} {X : BitVec 64 → Prop} {L W : List (Nat × Nat × Nat)} {d d' : DataMem}
    (hF : SameOutside d d' fun a => X a ∨ InLim env L a) (h : limIn L W = true) :
    SameOutside d d' fun a => X a ∨ InLim env W a :=
  hF.mono fun _ => Or.imp_right (InLim.mono h)

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A callee's window as a frame piece** (RSP at frame offset `o`, the window `K` bytes below it). -/
theorem At2H.effL (hA : At2H k m0 fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8)) {L : List (Nat × Nat × Nat)}
    {d d' : DataMem} {x : BitVec 64} {o K : Nat} (hx : x = fb m0 fsz + BitVec.ofNat 64 o) (hK : K ≤ o)
    (ho : o ≤ fsz + 8)
    (hF : SameOutside d d' fun a => InRange (x - BitVec.ofNat 64 K) K a ∨ InLim (A.envAt k g st.data) L a) :
    SameOutside d d' (InLim (A.envAt k g st.data) ((0, o - K, o) :: L)) :=
  hF.mono fun a h => h.elim (fun h => At2H.inLim0 hA hr0 List.mem_cons_self ho (by
    rw [hx, sub_off _ hK] at h; rwa [Nat.sub_sub_self hK])) fun ⟨q, hq, h⟩ => ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- **Bytes `[lo, hi)` of region `r` that an effect's pieces avoid** (`avoid`, decided) are kept. -/
theorem At2H.keepL (hA : At2H k m0 fsz O A P g st) {L : List (Nat × Nat × Nat)} {d d' : DataMem}
    (hF : SameOutside d d' (InLim (A.envAt k g st.data) L)) {r j sz lo hi : Nat} (hr : A.rs[r]? = some (j, sz))
    (hhi : hi ≤ sz) (hav : avoid A.toCut r lo hi L = true) :
    ∀ a, InRange (g j + BitVec.ofNat 64 lo) (hi - lo) a → d'.get? a = d.get? a := by
  have hb : (A.envAt k g st.data).regions[r]? = some (g j, sz) := by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hr]
    rfl
  intro a ha
  refine hF a fun ⟨q, hq, b, n, hb', h1, h2⟩ => ?_
  have hq' := List.all_eq_true.mp hav q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hq'
  have hnw := hA.wf.noWrap r _ _ hb
  have hlt : lo < hi := by
    rcases Nat.lt_or_ge lo hi with h | h
    · exact h
    · unfold InRange at ha; omega
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at ha
  have hs := sizeAt_of (show (A.regions g)[q.1]? = some (b, n) from hb')
  by_cases hqr : q.1 = r
  · rw [hqr, hb, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rcases hq'.1 with (h | h) | h
    · exact h hqr
    · omega
    · omega
  · have hd := hA.wf.disjoint q.1 r b (g j) n sz hqr hb' hb
    omega

/-- Each piece of `L` inside a cell of `C` (`(r, j, n)`: the first `n` bytes of region `r`, whose base ghost is `j`). -/
def limCells (A : Cut) (C L : List (Nat × Nat × Nat)) : Bool :=
  L.all fun q => C.any fun c => c.1 == q.1 && decide (q.2.2 ≤ c.2.2) &&
    (A.rs[q.1]?).any fun p => p.1 == c.2.1 && decide (c.2.2 ≤ p.2)

/-- **A byte of an effect's pieces lies in one of the cells `C`** (`limCells`, decided). -/
theorem At2H.inCells (hA : At2H k m0 fsz O A P g st) {C L : List (Nat × Nat × Nat)}
    (hok : limCells A.toCut C L = true) {a : BitVec 64} (h : InLim (A.envAt k g st.data) L a) :
    ∃ c ∈ C, InRange (g c.2.1) c.2.2 a := by
  obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
  obtain ⟨c, hc, hc'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hok q hq)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc'
  obtain ⟨⟨hr, hhi⟩, hp⟩ := hc'
  have hb' : (A.regions g)[q.1]? = some (b, n) := hb
  rw [Cut.regions_get] at hb'
  have hnw := hA.wf.noWrap q.1 b n hb
  unfold NoWrap at hnw
  cases hq1 : A.rs[q.1]? with
  | none => rw [hq1] at hb'; cases hb'
  | some p =>
    rw [hq1] at hb' hp
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Option.any_some, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hb' hp
    obtain ⟨rfl, rfl⟩ := hb'
    obtain ⟨hj, hn⟩ := hp
    refine ⟨c, hc, ?_⟩
    rw [← hj, inRange_iff (by omega)]
    omega

/-- **`absorb` with `self` the base of region `r`**: its window and `self`'s bytes `[24, 232)` written. -/
theorem absorbEffL (hA : At2H k m0 fsz O A P g st) {r j sz : Nat} (hr : A.rs[r]? = some (j, sz)) (hsz : 232 ≤ sz)
    {d d' : MachineData} (hs : Pilot.FsAbsorb.selfOf d = g j) (hq : Pilot.FsAbsorb.Post d d') :
    SameOutside d.dmem d'.dmem fun a => InRange (rspOf d - BitVec.ofNat 64 336) 336 a ∨
      InLim (A.envAt k g st.data) [(r, 24, 232)] a :=
  hq.2.2.1.mono fun _ h => h.elim (fun h => .inr (At2H.inLimR hA hr (List.mem_singleton_self _) hsz
    (by rw [← hs]; exact h))) .inl

/-- **`keccak_f` on lanes at offset `o` of region `r`**: its window and the 200 bytes of lanes written. -/
theorem permuteEffL (hA : At2H k m0 fsz O A P g st) {r j sz o : Nat} (hr : A.rs[r]? = some (j, sz))
    (hsz : o + 200 ≤ sz) {d d' : MachineData} (ha : Pilot.KeccakF.a d = g j + BitVec.ofNat 64 o)
    (hq : Pilot.Permute.Post d d') :
    SameOutside d.dmem d'.dmem fun a => InRange (rspOf d - BitVec.ofNat 64 288) 288 a ∨
      InLim (A.envAt k g st.data) [(r, o, o + 200)] a :=
  hq.2.1.mono fun _ h => h.elim (fun h => .inr (At2H.inLimR hA hr (List.mem_singleton_self _) hsz
    (by rw [Nat.add_sub_cancel_left, ← ha]; exact h))) .inl

end

end

end X86.Auto.V
