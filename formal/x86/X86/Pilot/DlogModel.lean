module

public import X86.Pilot.GPowMap
public import X86.Pilot.F64Inv
public import X86.Pilot.F128Inv
public import X86.Pilot.DlogWalks

/-!
# `cpu::hints::GPow::dlog`: the model

`dlog(&mut self, x, nbits)` (`crates/stable_prover/lean_vm_core/src/cpu/hints.rs`), baby-step giant-step. The baby
map (`babyM`) is `get_or_insert(g^j, j)` for `j < 2^17` on the empty map (`GPowMap.stepM`), `g^j` by `mul_by_g`
(`babyPow`); the giant step `giantM` is `(g^(2^17)).inv()`. The giant steps (`gsM`) look `y` up (`getM`, `WordMap::get`)
and multiply by the giant step, `2^shOf nbits` times: `1u64 << nbits.saturating_sub(17)`, the shift wrapping mod 64 as
the release build's `<<` does. `dlogM` is the first hit `(a, j)`; the Rust returns `a << 17 | j`.
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Pilot.GetOrInsert X86.Pilot.GPowX
open X86.Pilot.WordMapSlot (hashOf)

@[expose] public section

/-- `g^j`, by `mul_by_g` from 1. -/
def babyPow : Nat → BitVec 64
  | 0 => 1
  | j + 1 => F128Inv.mulByG (babyPow j)

/-- The baby map after the insertions `get_or_insert(g^i, i)` for `i < j`, from the empty map. -/
def babyIt : Nat → St
  | 0 => (fun _ => none, 0, 0)
  | j + 1 => stepM (babyIt j) (babyPow j) (BitVec.ofNat 64 j)

/-- The baby steps' count, `2^LOG_BABY`. -/
abbrev nBaby : Nat := 2 ^ 17

/-- The baby map. -/
def babyM : St := babyIt nBaby

/-- The giant step `g^(-2^17)`. -/
def giantM : BitVec 64 := F64Inv.invM (babyPow nBaby)

/-- `WordMap::get` on a state: the value at the key's slot, if full. -/
def getM (s : St) (key : BitVec 64) : Option (BitVec 64) :=
  match s.1 (slotT s.1 s.2.1 key) with
  | some (_, v) => some v
  | none => none

/-- The giant steps over the map `s` with the giant step `gi`, from step `a` at `y`, `f` more: the first step whose
`y` the map holds, and its value. -/
def gsAt (s : St) (gi : BitVec 64) : Nat → Nat → BitVec 64 → Option (Nat × BitVec 64)
  | 0, _, _ => none
  | f + 1, a, y =>
    match getM s y with
    | some j => some (a, j)
    | none => gsAt s gi f (a + 1) (XmulXAt.mulF64 y gi)

/-- The giant steps over the baby map. -/
def gsM : Nat → Nat → BitVec 64 → Option (Nat × BitVec 64) := gsAt babyM giantM

/-- The giant steps' shift: `nbits.saturating_sub(17)`, mod 64. -/
def shOf (nbits : Nat) : Nat := (nbits - 17) % 64

/-- `dlog(x, nbits)`: the first giant step `a` and baby step `j` with `x g^(-2^17 a) = g^j`. -/
def dlogM (x : BitVec 64) (nbits : Nat) : Option (Nat × BitVec 64) := gsM (2 ^ shOf nbits) 0 x

/-- `getM`'s tag, at the abstract level (the kernel never evaluates a concrete state). -/
theorem getM_isSome (s : St) (key : BitVec 64) : (getM s key).isSome = (s.1 (slotT s.1 s.2.1 key)).isSome := by
  unfold getM
  cases s.1 (slotT s.1 s.2.1 key) with
  | none => rfl
  | some p => rfl

theorem getM_some {s : St} {key v : BitVec 64} (h : getM s key = some v) :
    ∃ k, s.1 (slotT s.1 s.2.1 key) = some (k, v) := by
  unfold getM at h
  split at h
  · rename_i k' v' hs
    cases h
    exact ⟨k', hs⟩
  · cases h

theorem getM_none {s : St} {key : BitVec 64} (h : (s.1 (slotT s.1 s.2.1 key)).isSome = false) : getM s key = none := by
  unfold getM
  cases hs : s.1 (slotT s.1 s.2.1 key) with
  | none => rfl
  | some p => rw [hs] at h; cases h

theorem gsAt_hit {s : St} {gi : BitVec 64} {f a : Nat} {y j : BitVec 64} (h : getM s y = some j) :
    gsAt s gi (f + 1) a y = some (a, j) := by
  simp only [gsAt, h]

theorem gsAt_miss {s : St} {gi : BitVec 64} {f a : Nat} {y : BitVec 64} (h : getM s y = none) :
    gsAt s gi (f + 1) a y = gsAt s gi f (a + 1) (XmulXAt.mulF64 y gi) := by
  simp only [gsAt, h]

theorem gsM_hit {f a : Nat} {y j : BitVec 64} (h : getM babyM y = some j) : gsM (f + 1) a y = some (a, j) :=
  gsAt_hit h

theorem gsM_miss {f a : Nat} {y : BitVec 64} (h : getM babyM y = none) :
    gsM (f + 1) a y = gsM f (a + 1) (XmulXAt.mulF64 y giantM) :=
  gsAt_miss h

theorem gsM_zero (a : Nat) (y : BitVec 64) : gsM 0 a y = none := rfl

/-! ## The baby map's sizes -/

theorem n1_ge (n len : Nat) : n ≤ n1 n len := by
  unfold n1 newSize
  split <;> omega

/-- After an insertion, fewer entries than slots. -/
theorem step_ok {n len : Nat} (h : len < n ∨ (n = 0 ∧ len = 0)) (t : Tbl) (key : BitVec 64) :
    lenOut t n len key < n1 n len := by
  have hl := lenOut_le t n len key
  unfold n1
  by_cases hg : grows n len
  · simp only [hg, ↓reduceIte]
    unfold newSize
    omega
  · simp only [hg, ↓reduceIte]
    unfold grows at hg
    omega

theorem babyIt_n (j : Nat) : (babyIt (j + 1)).2.1 = n1 (babyIt j).2.1 (babyIt j).2.2 := rfl
theorem babyIt_l (j : Nat) :
    (babyIt (j + 1)).2.2 = lenOut (babyIt j).1 (babyIt j).2.1 (babyIt j).2.2 (babyPow j) := rfl

theorem babyIt_len : ∀ j, (babyIt j).2.2 ≤ j
  | 0 => Nat.le_refl _
  | j + 1 => by
    have := babyIt_len j
    have := lenOut_le (babyIt j).1 (babyIt j).2.1 (babyIt j).2.2 (babyPow j)
    rw [babyIt_l]
    omega

/-- **The baby map's sizes**: after an insertion, at least 16 slots and fewer entries than slots. -/
theorem babyIt_ok : ∀ j, 1 ≤ j → 16 ≤ (babyIt j).2.1 ∧ (babyIt j).2.2 < (babyIt j).2.1
  | 0, h => absurd h (by decide)
  | j + 1, _ => by
    rw [babyIt_n, babyIt_l]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨by decide, step_ok (.inr ⟨rfl, rfl⟩) _ _⟩
    · obtain ⟨h16, hlt⟩ := babyIt_ok j hj
      have hge := n1_ge (babyIt j).2.1 (babyIt j).2.2
      exact ⟨by omega, step_ok (.inl hlt) _ _⟩

theorem babyM_ok : 16 ≤ babyM.2.1 ∧ babyM.2.2 < babyM.2.1 := babyIt_ok _ (by decide)

/-! ## The binary's values -/

theorem mul2_shl (v : BitVec 64) : v * BitVec.ofNat 64 2 = v <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

theorem mulGS_eval [Labels] (E : Env) (p : Sym) : (DlogWalks.mulGS p).eval E = F128Inv.mulByG (p.eval E) := by
  show BinOp.apply .xor .W64 (BinOp.apply .and .W32 (BinOp.apply .sar .W64 (p.eval E) (BitVec.ofNat 64 63))
    (BitVec.ofNat 64 27)) (BinOp.apply .mul .W64 (p.eval E) (BitVec.ofNat 64 2)) = _
  rw [F128Inv.gmask]
  simp only [BinOp.apply, low_W64, ext_W64, F128Inv.mulByG, mul2_shl]
  exact BitVec.xor_comm _ _

/-! ## `get` over memory against the model -/

/-- A narrow load of four bytes is below `2^32`. -/
theorem wordN4_bound {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) : (wordN d a 4).toNat < 2 ^ 32 := by
  have h := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 4 = [0, 1, 2, 3] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have l1 := ((d.get? (a + BitVec.ofNat 64 1)).getD 0).toNat_lt
  have l2 := ((d.get? (a + BitVec.ofNat 64 2)).getD 0).toNat_lt
  have l3 := ((d.get? (a + BitVec.ofNat 64 3)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

theorem addr24 (P : BitVec 64) (i o : Nat) :
    P + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o = P + BitVec.ofNat 64 (24 * i + o) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A map's table in memory that is a state's. -/
structure TblIs (d : DataMem) (P : BitVec 64) (s : St) : Prop where
  pow : s.2.1 = 2 ^ s.2.1.log2
  pos : 0 < s.2.1
  lt : s.2.1 < 2 ^ 64
  map : Mapped d P (24 * s.2.1)
  nw : NoWrap P (24 * s.2.1)
  tags : TagsOk d P s.2.1
  view : ∀ j < s.2.1, view d P j = s.1 j

theorem TblIs.tagMap {d : DataMem} {P : BitVec 64} {s : St} (h : TblIs d P s) {i : Nat} (hi : i < s.2.1) :
    Mapped d (P + BitVec.ofNat 64 (24 * i)) 8 := fun b hb => by
  rw [addr24]
  exact h.map _ (by omega)

theorem TblIs.stops_eq {d : DataMem} {P : BitVec 64} {s : St} (h : TblIs d P s) (key : BitVec 64) :
    ∀ i < s.2.1, WordMapSlot.stops d P key i = stopsT s.1 key i := fun i hi => by
  rw [stops_view (h.tagMap hi) (h.tags i hi)]
  unfold stopsT
  rw [h.view i hi]

/-- `slot`'s probe over memory is the state's. -/
theorem TblIs.probe {d : DataMem} {P : BitVec 64} {s : St} (h : TblIs d P s) (key : BitVec 64) :
    WordMapSlot.probe d P key s.2.1 s.2.1 (hashOf key s.2.1) = slotT s.1 s.2.1 key := by
  rw [probe_view h.pos (fun i hi => (h.tagMap hi |> fun hm => stops_view hm (h.tags i hi)))
    s.2.1 _ (WordMapSlot.hash_lt h.pow h.pos h.lt)]
  exact slotT_congr h.pow h.pos h.lt h.view

/-- A state with an empty slot: every probe stops. -/
theorem TblIs.found {d : DataMem} {P : BitVec 64} {s : St} (h : TblIs d P s) (hc : cntT s.1 s.2.1 < s.2.1)
    (key : BitVec 64) : ∃ j < s.2.1, WordMapSlot.stops d P key ((hashOf key s.2.1 + j) % s.2.1) = true := by
  obtain ⟨e, he, hz⟩ := exists_empty hc
  obtain ⟨j, hj, hs⟩ := found_of_empty (key := key) (WordMapSlot.hash_lt h.pow h.pos h.lt) he hz
  exact ⟨j, hj, by rw [h.stops_eq key _ (Nat.mod_lt _ h.pos)]; exact hs⟩

/-- The slot's tag word: 1 if full, else 0. -/
theorem TblIs.tag {d : DataMem} {P : BitVec 64} {s : St} (h : TblIs d P s) {i : Nat} (hi : i < s.2.1) :
    wordN d (P + BitVec.ofNat 64 (24 * i)) 4 = if (s.1 i).isSome then 1 else 0 := by
  have hw := wordN_tag (h.tagMap hi) (h.tags i hi)
  have hv := h.view i hi
  unfold GetOrInsert.view at hv
  unfold tagAt at hv
  rw [hw]
  rcases h.tags i hi with ht | ht <;> unfold tagAt at ht <;> rw [ht] at hv ⊢
  · simp only [↓reduceIte] at hv
    rw [← hv]
    rfl
  · have h1 : ((1 : BitVec 64) = 0) = False := by simp
    simp only [h1, ↓reduceIte] at hv
    rw [← hv]
    rfl

/-- A full slot's value word. -/
theorem TblIs.val {d : DataMem} {P : BitVec 64} {s : St} (h : TblIs d P s) {i : Nat} (hi : i < s.2.1)
    {k v : BitVec 64} (hs : s.1 i = some (k, v)) :
    wordN d (P + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16) 4 = v ∧ v.toNat < 2 ^ 32 := by
  have hv := h.view i hi
  rw [hs] at hv
  unfold GetOrInsert.view at hv
  split at hv
  · cases hv
  · rw [addr24]
    refine ⟨(Prod.mk.inj (Option.some.inj hv)).2, ?_⟩
    rw [← (Prod.mk.inj (Option.some.inj hv)).2]
    exact wordN4_bound fun b hb => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.map _ (by omega)

end

end X86.Pilot.Dlog
