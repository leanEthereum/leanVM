module

public import X86.Pilot.NC15Model

/-!
# `combine_rows`' fold block task: the kit

The frame's places (`gp`, `mapG`), a walk's frame writes as ranges of offsets (`FrL`, `frL_walk`) and what they keep
(`words_keepL`); the bytes a step may write (`WOk`) and what every point keeps through them (`done_keep`,
`acc_keep`, `vals_keep`); the read-only inputs (`ro_word`).
-/

namespace X86.Pilot.NC15Steps1

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Alloc X86.AllocModel

@[expose] public section

/-- A byte of a mapped range is data memory. -/
theorem some_of_mapped {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hn : NoWrap a n)
    (h1 : a.toNat ≤ q.toNat) (h2 : q.toNat < a.toNat + n) : (d.get? q).isSome := by
  unfold NoWrap at hn
  have e : q = a + BitVec.ofNat 64 (q.toNat - a.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [e]
  exact h _ (by omega)

/-- `omega` after reassociating sums to the left (`a + (b + c)` with a large literal trips `omega`). -/
macro "aomega" : tactic => `(tactic| (simp -failIfUnchanged only [← Nat.add_assoc] at *; omega))

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Bytes of the frame in the ranges `lim`, offsets from `G`. -/
def FrL [AllocModel] (m : MachineData) (lim : List (Nat × Nat)) (p : BitVec 64) : Prop :=
  ∃ q ∈ lim, (G m).toNat + q.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2

/-- The words at the offsets miss the ranges. -/
def avoidL (offs : List Nat) (lim : List (Nat × Nat)) : Bool :=
  offs.all fun o => lim.all fun q => decide (o + 8 ≤ q.1) || decide (q.2 ≤ o)

/-- The ranges lie below the return address. -/
def inFr (lim : List (Nat × Nat)) : Bool := lim.all fun q => decide (q.2 ≤ 232)

/-- The frame words' offsets. -/
def wsO : List Nat := [16, 24, 32, 40, 48, 56, 184, 192, 200, 208, 216, 224, 232]

section
variable [AllocModel]

theorem inFr_mem {m : MachineData} {lim : List (Nat × Nat)} (hin : inFr lim = true) {p : BitVec 64}
    (h : FrL m lim p) : (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 232 := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := of_decide_eq_true (List.all_eq_true.mp hin q hq)
  omega

/-- A walk's writes, all in the frame (region 0 at `G`), as ranges. -/
theorem frL_walk [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hr : R[0]? = some (G m, 240)) (hl : lim.all (fun p => p.1 == 0) = true) :
    SameOutside d.dmem st'.data.dmem (FrL m (lim.map fun p => (p.2.1, p.2.2))) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => by
    have h0 : p.1 = 0 := beq_iff_eq.mp (List.all_eq_true.mp hl p hp)
    simp only [Env.ofMachine_regions] at hbq
    rw [h0, hr] at hbq
    cases hbq
    exact ⟨(p.2.1, p.2.2), List.mem_map.mpr ⟨p, hp, rfl⟩, h1, h2⟩

/-- **Frame words a write misses**, decided by `avoidL`. -/
theorem words_keepL {m : MachineData} (hg : (G m).toNat + 240 ≤ 2 ^ 64) {d d' : DataMem}
    {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) ws) {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) (hav : avoidL (ws.map Prod.fst) lim = true)
    (hws : (ws.map Prod.fst).all (fun o => decide (o + 8 ≤ 240)) = true) :
    WordsAt d' (G m) ws :=
  h.keep hf fun p hp i hi ⟨q, hq, h1, h2⟩ => by
    have hpm : p.1 ∈ ws.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h8 := of_decide_eq_true (List.all_eq_true.mp hws p.1 hpm)
    have hq' := List.all_eq_true.mp (List.all_eq_true.mp hav p.1 hpm) q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hq'
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

/-- A frame word a write misses. -/
theorem word_keepL {m : MachineData} (hg : (G m).toNat + 240 ≤ 2 ^ 64) {d d' : DataMem} {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) {o : Nat} (hav : avoidL [o] lim = true) (ho : o + 8 ≤ 240) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) := by
  have h := words_keepL hg (ws := [(o, word d (G m + BitVec.ofNat 64 o))]) (d' := d')
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; rfl) hf hav
    (by simp only [List.map, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]; omega)
  exact h _ (List.mem_singleton_self _)

end

section
variable [AllocModel]

/-! ## The places -/

theorem gp {m : MachineData} (hpre : Pre m) :
    (G m).toNat + 232 = (rspOf m).toNat ∧ (T m).toNat + stack + 72 = (G m).toNat ∧ (G m).toNat % 16 = 0 ∧
      (G m).toNat + 240 ≤ 2 ^ 64 := by
  have hs := hpre.sp
  have ha := hpre.al
  have hk := hpre.kNw
  unfold NoWrap at hk
  simp only [← Nat.add_assoc] at hk
  have h1 : (G m).toNat = (rspOf m).toNat - 232 := toNat_below (show 232 ≤ (rspOf m).toNat by omega)
  have h2 : (T m).toNat = (rspOf m).toNat - (stack + 304) := toNat_below hs
  omega

omit [AllocModel] in
theorem g_add (m : MachineData) : G m + BitVec.ofNat 64 232 = rspOf m := BitVec.sub_add_cancel _ _

theorem gk {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 240) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨-, -, -, h⟩ := gp hpre
  exact toNat_add_ofNat _ _ (by omega)

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 240 ∧ NoWrap (G m) 240 := by
  obtain ⟨_, h1, h2, h3⟩ := gp hpre
  have hn := hpre.kNw
  unfold NoWrap at hn
  simp only [← Nat.add_assoc] at hn
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (b := G m) (n' := 240) (by aomega) (by aomega)).of_kept hk,
    by unfold NoWrap; omega⟩

/-- A read-only input and the frame are apart. -/
theorem ro_apartG {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hr : Ro m a n) : Apart (G m) 240 a n := by
  obtain ⟨_, h1, h2, h3⟩ := gp hpre
  have hk := hr.k
  unfold Apart at hk ⊢
  omega

/-- Frame bytes below the return address are in the stack window. -/
theorem frL_T {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat)} (hin : inFr lim = true) {p : BitVec 64}
    (h : FrL m lim p) : InRange (T m) (stack + 304) p := by
  have hs := hpre.sp
  have hk := hpre.kNw
  unfold NoWrap at hk
  simp only [← Nat.add_assoc] at hk
  have h1 : (G m).toNat = (rspOf m).toNat - 232 := toNat_below (show 232 ≤ (rspOf m).toNat by omega)
  have h2 : (T m).toNat = (rspOf m).toNat - (stack + 304) := toNat_below hs
  have := inFr_mem hin h
  rw [inRange_iff (show (T m).toNat + (stack + 304) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega)]
  omega

/-- Output slot `b`'s byte `o`, as a number. -/
theorem out_nat {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) {o : Nat} (ho : o < 24) :
    (outE m b + BitVec.ofNat 64 o).toNat = (outE m (sOf m)).toNat + 24 * (b - sOf m) + o := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have e : outE m b + BitVec.ofNat 64 o = outE m (sOf m) + BitVec.ofNat 64 (24 * (b - sOf m) + o) := by
    unfold outE
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [e, toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## What a step may write -/

/-- A block of the vector of block `b`: allocated since the entry, apart from the done slots' blocks. -/
def AccB (m : MachineData) (d : DataMem) (b : Nat) (q : BitVec 64) : Prop :=
  ∃ p, wA m ≠ 0 ∧ InRange p (32 * wA m) q ∧ Blk m d p (32 * wA m) ∧
    ∀ b', sOf m ≤ b' → b' < b → Apart (slotP m d b') (32 * wA m) p (32 * wA m)

/-- The bytes a step of block `b` may write: the stack, the registry, bytes not data memory, output slot `b`, the
vector's block. -/
def WOk (m : MachineData) (d : DataMem) (b : Nat) (q : BitVec 64) : Prop :=
  InRange (T m) (stack + 304) q ∨ InRange base size q ∨ d.get? q = none ∨ InRange (outE m b) 24 q ∨ AccB m d b q

/-- An output byte of a slot before `b` is not one a step of block `b` may write. -/
theorem out_notW {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {b b' : Nat} (h1 : sOf m ≤ b')
    (h2 : b' < b) (hb : b < eOf m) {o : Nat} (ho : o < 24) : ¬WOk m d b (outE m b' + BitVec.ofNat 64 o) := by
  have oK := hpre.oK
  have oG := hpre.oG
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at oK oG
  unfold NoWrap at o0 k0 b0
  simp only [← Nat.add_assoc] at k0
  have hq := out_nat hpre h1 (by omega) ho
  have hsm : (m.dmem.get? (outE m b' + BitVec.ofNat 64 o)).isSome :=
    some_of_mapped hpre.oMap hpre.oNw (by omega) (by omega)
  rintro (h | h | h | h | ⟨p, hw, hin, hB, -⟩)
  · rw [inRange_iff (show (T m).toNat + (stack + 304) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega)] at h; omega
  · rw [inRange_iff b0] at h; omega
  · have := hk _ hsm; rw [h] at this; exact absurd this (by decide)
  · have hq' := out_nat hpre (by omega) hb (o := 0) (by decide)
    rw [BitVec.add_zero] at hq'
    have : 24 * (b' - sOf m) + 24 ≤ 24 * (b - sOf m) := by omega
    rw [inRange_iff (show (outE m b).toNat + 24 ≤ 2 ^ 64 by omega), hq'] at h
    omega
  · have hn := hB.nw
    unfold NoWrap at hn
    rw [inRange_iff hn] at hin
    have := hB.fresh (_ - p.toNat) (show (outE m b' + BitVec.ofNat 64 o).toNat - p.toNat < 32 * wA m by omega)
    rw [show p + BitVec.ofNat 64 ((outE m b' + BitVec.ofNat 64 o).toNat - p.toNat) = outE m b' + BitVec.ofNat 64 o from
      by apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega, ] at this
    rw [this] at hsm
    exact absurd hsm (by decide)

/-- A byte of a block allocated since the entry, apart from the vector's, is not one a step may write. -/
theorem blk_notW {m : MachineData} (hpre : Pre m) {d : DataMem} {b : Nat} (hs : sOf m ≤ b) (hb : b < eOf m)
    {p' : BitVec 64}
    (hB : Blk m d p' (32 * wA m)) (hap : ∀ p, AccB m d b p → ¬InRange p' (32 * wA m) p) {i : Nat}
    (hi : i < 32 * wA m) : ¬WOk m d b (p' + BitVec.ofNat 64 i) := by
  have hn := hB.nw
  have rg := hB.rg
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hn k0 o0 b0
  simp only [← Nat.add_assoc] at k0
  unfold Apart at rg
  have hq : (p' + BitVec.ofNat 64 i).toNat = p'.toNat + i := toNat_add_ofNat _ _ (by omega)
  have hf := hB.fresh i hi
  rintro (h | h | h | h | h)
  · rw [inRange_iff (show (T m).toNat + (stack + 304) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega)] at h
    have := some_of_mapped hpre.kMap hpre.kNw (q := p' + BitVec.ofNat 64 i) (by omega) (by omega)
    rw [hf] at this; exact absurd this (by decide)
  · rw [inRange_iff b0] at h; omega
  · have := hB.map i hi; rw [h] at this; exact absurd this (by decide)
  · have hq' := out_nat hpre hs hb (o := 0) (by decide)
    rw [BitVec.add_zero] at hq'
    have : 24 * (b - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
    rw [inRange_iff (show (outE m b).toNat + 24 ≤ 2 ^ 64 by omega), hq'] at h
    have := some_of_mapped hpre.oMap hpre.oNw (q := p' + BitVec.ofNat 64 i) (by omega) (by omega)
    rw [hf] at this; exact absurd this (by decide)
  · exact hap _ h (by rw [inRange_iff hn]; omega)

end

end

end X86.Pilot.NC15Steps1
