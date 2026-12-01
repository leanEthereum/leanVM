module

public import X86.Model.Sponge
public import X86.Pilot.SpongeAbsorb
public import X86.Pilot.SpongeSample
public import X86.Sym.ByteChain

/-!
# The verifier's sponge in memory, and its contracts as the model's steps

`spongeOf d self` reads a `Sponge` at `self` (the layout `Duplex`, `SpongeAbsorb` and `SpongeSample` use: the ground
challenge held when the low bit of the byte at 0 is set, as `sample` tests it, its limbs at 8 and 16, the state's lanes from 24, pending entry `i` at `224 + 24 i`, the count
at 320). `absorb_spec` and `sample_spec` turn `SpongeAbsorb`'s and `SpongeSample`'s contracts into the model's steps, so a
caller composes the sponge as a value.
-/

namespace X86.Pilot.SpongeModel

open X86.Model.Keccak X86.Model.Sponge
open X86.Pilot.Duplex (selfOf nOf pend inW inp)
open X86.Pilot.SpongeAbsorb (c0Of c1Of tagOf)

@[expose] public section

/-- The sponge at `self`. -/
def spongeOf (d : DataMem) (self : BitVec 64) : Sponge where
  state := Vector.ofFn fun j => UInt64.ofBitVec (word d (self + BitVec.ofNat 64 (24 + 8 * j.val)))
  pending := (List.range (word d (self + BitVec.ofNat 64 320)).toNat).map fun i =>
    (word d (self + BitVec.ofNat 64 (224 + 24 * i + 0)), word d (self + BitVec.ofNat 64 (224 + 24 * i + 8)),
      word d (self + BitVec.ofNat 64 (224 + 24 * i + 16)))
  ground := if ((d.get? self).getD 0).toNat % 2 = 1 then
    some (word d (self + BitVec.ofNat 64 8), word d (self + BitVec.ofNat 64 16)) else none

theorem lane_ofFn (f : Fin 25 → UInt64) {j : Nat} (hj : j < 25) : lane (Vector.ofFn f) j = f ⟨j, hj⟩ := by
  simp [lane, hj]

/-- `duplex`'s input over the machine is the model's. -/
theorem inp_eq (m : MachineData) : inp m = duplexIn (spongeOf m.dmem (selfOf m)) := by
  unfold inp duplexIn
  refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
  have hj := j.isLt
  unfold inW inLane
  by_cases h16 : j.val < 16
  · simp only [h16, ↓reduceIte, spongeOf, List.getElem?_map]
    unfold nOf pend
    by_cases hlt : j.val / 4 < (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat
    · simp only [hlt, ↓reduceIte, List.getElem?_range hlt, Option.map_some]
    · rw [List.getElem?_eq_none (l := List.range (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat)
        (by rw [List.length_range]; omega)]
      simp only [hlt, ↓reduceIte, Option.map_none]
  · simp only [h16, ↓reduceIte, spongeOf, lane_ofFn _ hj, UInt64.toBitVec_ofBitVec]

theorem len_pending (d : DataMem) (self : BitVec 64) :
    (spongeOf d self).pending.length = (word d (self + BitVec.ofNat 64 320)).toNat := by
  simp [spongeOf]

/-- The sponge reads only `self`'s 328 bytes, its count at most four. -/
theorem spongeOf_congr {d d' : DataMem} {self : BitVec 64} (hn : (word d (self + BitVec.ofNat 64 320)).toNat ≤ 4)
    (h : ∀ i < 328, d'.get? (self + BitVec.ofNat 64 i) = d.get? (self + BitVec.ofNat 64 i)) :
    spongeOf d' self = spongeOf d self := by
  have hw : ∀ o, o + 8 ≤ 328 → word d' (self + BitVec.ofNat 64 o) = word d (self + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h (o + i) (by omega)
  have hb : d'.get? self = d.get? self := by
    have := h 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hc := hw 320 (by decide)
  refine Sponge.ext ?_ ?_ ?_
  · exact congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (hw _ (by have := j.isLt; omega)))
  · simp only [spongeOf]
    rw [hc]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    rw [hw _ (by omega), hw _ (by omega), hw _ (by omega)]
  · simp only [spongeOf]
    rw [hb, hw 8 (by decide), hw 16 (by decide)]

/-- A pending entry's three words, from their addresses. -/
theorem pend_words (d : DataMem) (self : BitVec 64) (i : Nat) :
    (word d (self + BitVec.ofNat 64 (224 + 24 * i + 0)), word d (self + BitVec.ofNat 64 (224 + 24 * i + 8)),
      word d (self + BitVec.ofNat 64 (224 + 24 * i + 16))) =
    (word d (self + BitVec.ofNat 64 (224 + 24 * i)), word d (self + BitVec.ofNat 64 (232 + 24 * i)),
      word d (self + BitVec.ofNat 64 (240 + 24 * i))) := by
  rw [Nat.add_zero, show 224 + 24 * i + 8 = 232 + 24 * i by omega, show 224 + 24 * i + 16 = 240 + 24 * i by omega]

section
variable [XHostV]

/-- Below four pending, `absorb` keeps every word of `self` below the new entry. -/
theorem keep_lt {m m' : MachineData} (hpre : SpongeAbsorb.Pre m) (hn : nOf m < 4)
    (hf : SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 (224 + 24 * nOf m)) 24 p ∨
      InRange (selfOf m + BitVec.ofNat 64 320) 8 p ∨ InRange (SpongeAbsorb.F m) 968 p))
    {o : Nat} (ho : o + 8 ≤ 224 + 24 * nOf m) :
    word m'.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) := by
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  unfold NoWrap at s0 f0
  unfold Apart at sF
  exact hf.word fun i hi => by
    rintro (h | h | h) <;> revert h <;> range_omega

/-- At four pending, `absorb` keeps the challenge's words and the pending entries past the first. -/
theorem keep_eq {m m' : MachineData} (hpre : SpongeAbsorb.Pre m)
    (hf : SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 24) 200 p ∨
      InRange (selfOf m + BitVec.ofNat 64 224) 24 p ∨ InRange (selfOf m + BitVec.ofNat 64 320) 8 p ∨
      InRange (SpongeAbsorb.F m) 968 p)) {o : Nat} (ho : o + 8 ≤ 24) :
    word m'.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) := by
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  unfold NoWrap at s0 f0
  unfold Apart at sF
  exact hf.word fun i hi => by
    rintro (h | h | h | h) <;> revert h <;> range_omega

/-- Below four pending, `absorb` keeps the ground byte. -/
theorem keepb_lt {m m' : MachineData} (hpre : SpongeAbsorb.Pre m)
    (hf : SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 (224 + 24 * nOf m)) 24 p ∨
      InRange (selfOf m + BitVec.ofNat 64 320) 8 p ∨ InRange (SpongeAbsorb.F m) 968 p)) (hn : nOf m < 4) :
    m'.dmem.get? (selfOf m) = m.dmem.get? (selfOf m) := by
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  unfold NoWrap at s0 f0
  unfold Apart at sF
  exact hf _ fun h => by rcases h with h | h | h <;> revert h <;> range_omega

/-- At four pending, `absorb` keeps the ground byte. -/
theorem keepb_eq {m m' : MachineData} (hpre : SpongeAbsorb.Pre m)
    (hf : SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 24) 200 p ∨
      InRange (selfOf m + BitVec.ofNat 64 224) 24 p ∨ InRange (selfOf m + BitVec.ofNat 64 320) 8 p ∨
      InRange (SpongeAbsorb.F m) 968 p)) : m'.dmem.get? (selfOf m) = m.dmem.get? (selfOf m) := by
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  unfold NoWrap at s0 f0
  unfold Apart at sF
  exact hf _ fun h => by rcases h with h | h | h | h <;> revert h <;> range_omega

/-- **`absorb`'s contract is the model's step.** -/
theorem absorb_spec {m m' : MachineData} (hpre : SpongeAbsorb.Pre m) (hq : SpongeAbsorb.Post m m') :
    spongeOf m'.dmem (selfOf m) = absorb (spongeOf m.dmem (selfOf m)) (c0Of m) (c1Of m) (tagOf m) := by
  have hn4 := hpre.n4
  have hlen : (spongeOf m.dmem (selfOf m)).pending.length = nOf m := len_pending _ _
  rcases Nat.lt_or_ge (nOf m) 4 with hn | hn
  · obtain ⟨w0, w1, w2, wc, hf⟩ := hq.1 hn
    have hR : absorb (spongeOf m.dmem (selfOf m)) (c0Of m) (c1Of m) (tagOf m) =
        { spongeOf m.dmem (selfOf m) with
          pending := (spongeOf m.dmem (selfOf m)).pending ++ [(c0Of m, c1Of m, tagOf m)] } := by
      simp only [absorb, hlen, show ¬nOf m = 4 by omega, ↓reduceIte]
    rw [hR]
    refine Sponge.ext ?_ ?_ ?_
    · refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
      exact keep_lt hpre hn hf (by have := j.isLt; omega)
    · show List.map _ (List.range (word m'.dmem (selfOf m + BitVec.ofNat 64 320)).toNat) = _
      rw [wc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.range_succ, List.map_append]
      simp only [spongeOf, List.map_cons, List.map_nil]
      refine congr (congrArg (· ++ ·) (List.map_congr_left fun i hi => ?_)) ?_
      · have hi' := List.mem_range.mp hi
        unfold nOf at hi'
        rw [pend_words, pend_words, keep_lt hpre hn hf (by unfold nOf; omega),
          keep_lt hpre hn hf (by unfold nOf; omega), keep_lt hpre hn hf (by unfold nOf; omega)]
      · rw [pend_words]
        rw [w0, w1, w2]
    · simp only [spongeOf]
      rw [keepb_lt hpre hf hn, keep_lt hpre hn hf (o := 8) (by omega), keep_lt hpre hn hf (o := 16) (by omega)]
  · have hn' : nOf m = 4 := by omega
    obtain ⟨hl, w0, w1, w2, wc, hf⟩ := hq.2.1 hn'
    have hR : absorb (spongeOf m.dmem (selfOf m)) (c0Of m) (c1Of m) (tagOf m) =
        ⟨keccakF1600 (duplexIn (spongeOf m.dmem (selfOf m))), [(c0Of m, c1Of m, tagOf m)],
          (spongeOf m.dmem (selfOf m)).ground⟩ := by
      simp only [absorb, duplex, hlen, hn', ↓reduceIte, List.nil_append]
    rw [hR]
    refine Sponge.ext ?_ ?_ ?_
    · rw [inp_eq] at hl
      generalize keccakF1600 (duplexIn (spongeOf m.dmem (selfOf m))) = K at hl ⊢
      refine Vector.ext fun j hj => ?_
      simp only [spongeOf, Vector.getElem_ofFn]
      rw [hl j hj]
      simp [lane, hj]
    · show List.map _ (List.range (word m'.dmem (selfOf m + BitVec.ofNat 64 320)).toNat) = _
      rw [wc]
      simp only [show (1 : BitVec 64).toNat = 1 from rfl, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero,
        Nat.add_zero]
      rw [w0, show 224 + 8 = 232 from rfl, w1, show 224 + 16 = 240 from rfl, w2]
    · simp only [spongeOf]
      rw [keepb_eq hpre hf, keep_eq hpre hf (o := 8) (by omega), keep_eq hpre hf (o := 16) (by omega)]

end

/-- A mapped zero word's first byte is even. -/
theorem byte_even_of_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) (h : word d a = 0) :
    ((d.get? a).getD 0).toNat % 2 = 0 := by
  rw [word_eq hm] at h
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.add_zero] at h'
  rw [show (0 : BitVec 64).toNat = 0 from rfl] at h'
  omega

section
variable [XHostV]

/-- **`sample`'s contract is the model's step.** -/
theorem sample_spec {m m' : MachineData} (hpre : SpongeSample.Pre m) (hq : SpongeSample.Post m m') :
    spongeOf m'.dmem (selfOf m) = (sample (spongeOf m.dmem (selfOf m))).1 ∧
      (m'.regs.get64 .rax, m'.regs.get64 .rdx) = (sample (spongeOf m.dmem (selfOf m))).2 := by
  have s0 := hpre.sNw
  have hn4 := hpre.n4
  unfold NoWrap at s0
  obtain ⟨hz, hodd, heven, hsv⟩ := hq
  have hk8 : Mapped m'.dmem (selfOf m) 8 := (hpre.sMap.mono (n' := 8) (by decide)).of_kept hsv.2.1
  have hz' := byte_even_of_word hk8 hz
  have hg' : (spongeOf m'.dmem (selfOf m)).ground = none := by
    dsimp only [spongeOf]
    rw [hz']
    rfl
  rcases Nat.mod_two_eq_zero_or_one (SpongeSample.tagOf m) with ht | ht
  · have hg : (spongeOf m.dmem (selfOf m)).ground = none := by
      unfold SpongeSample.tagOf at ht
      dsimp only [spongeOf]
      rw [ht]
      rfl
    obtain ⟨hax, hdx, hl, h320, -⟩ := heven ht
    unfold SpongeSample.L at hax hdx hl
    rw [inp_eq] at hax hdx hl
    have hS : sample (spongeOf m.dmem (selfOf m)) = (duplex (spongeOf m.dmem (selfOf m)),
        ((lane (duplex (spongeOf m.dmem (selfOf m))).state 0).toBitVec,
          (lane (duplex (spongeOf m.dmem (selfOf m))).state 1).toBitVec)) := by
      unfold sample
      rw [hg]
    rw [hS]
    refine ⟨Sponge.ext ?_ ?_ ?_, ?_⟩
    · show _ = keccakF1600 (duplexIn (spongeOf m.dmem (selfOf m)))
      generalize keccakF1600 (duplexIn (spongeOf m.dmem (selfOf m))) = K at hl ⊢
      refine Vector.ext fun j hj => ?_
      simp only [spongeOf, Vector.getElem_ofFn]
      rw [hl j hj]
      simp [lane, hj]
    · show List.map _ (List.range (word m'.dmem (selfOf m + BitVec.ofNat 64 320)).toNat) = []
      rw [h320]
      rfl
    · rw [hg']
      exact hg.symm
    · rw [hax, hdx]
      rfl
  · have hg : (spongeOf m.dmem (selfOf m)).ground =
        some (word m.dmem (selfOf m + BitVec.ofNat 64 8), word m.dmem (selfOf m + BitVec.ofNat 64 16)) := by
      unfold SpongeSample.tagOf at ht
      dsimp only [spongeOf]
      rw [ht]
      rfl
    obtain ⟨hax, hdx, hf⟩ := hodd ht
    have hw : ∀ o, 8 ≤ o → o + 8 ≤ 328 →
        word m'.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
      fun o h1 h2 => hf.word fun i hi => by range_omega
    have hS : sample (spongeOf m.dmem (selfOf m)) = ({ spongeOf m.dmem (selfOf m) with ground := none },
        (word m.dmem (selfOf m + BitVec.ofNat 64 8), word m.dmem (selfOf m + BitVec.ofNat 64 16))) := by
      unfold sample
      rw [hg]
    rw [hS]
    refine ⟨Sponge.ext ?_ ?_ ?_, by rw [hax, hdx]⟩
    · exact congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (hw _ (by omega) (by have := j.isLt; omega)))
    · have hc := hw 320 (by decide) (by decide)
      simp only [spongeOf]
      rw [hc]
      refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.mp hi
      unfold nOf at hn4
      rw [hw _ (by omega) (by omega), hw _ (by omega) (by omega), hw _ (by omega) (by omega)]
    · exact hg'

end

end

end X86.Pilot.SpongeModel
