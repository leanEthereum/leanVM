module

public import X86.Pilot.HashMany
public import X86.Spec.Kit

/-!
# Calling `hash_many_from_state_uninit`

`HashMany.Pre` from a caller's description (`Desc`): the read-only tables as one fact (`Tabs`, carried by
`Tabs.keep`), their apartness from a range as another (`TabsAp`), the callee's stack a part of a region `(K, nK)` the
caller maps, every apartness from that region instead of from the callee's own. `pre_of` gives the precondition.
-/

namespace X86.Pilot.HashManyCall

open X86.Sym X86.Pilot.HashMany
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

variable [XHostV]

/-- The tables `hash_many` reads, in `d`: their bytes, no wrap, the index vectors 32-byte aligned, pairwise apart. -/
structure Tabs (d : DataMem) : Prop where
  rcAt : BytesAt d (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  m0At : BytesAt d (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt d (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  eAt : BytesAt d (tbl endL) endBytes
  eNw : NoWrap (tbl endL) 8
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32

/-- The tables apart from the `n` bytes at `a`. -/
structure TabsAp (a : BitVec 64) (n : Nat) : Prop where
  rc : Apart (tbl rcL) 192 a n
  m0 : Apart (tbl m0L) 32 a n
  m1 : Apart (tbl m1L) 32 a n
  e : Apart (tbl endL) 8 a n

omit [XHostV] in
theorem BytesAt.keep {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ i < bs.length, ¬X (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs :=
  fun i hi => (hf _ (hX i hi)).trans (h i hi)

omit [XHostV] in
theorem rc_len : rcBytes.length = 192 := X86.Pilot.KeccakF.rcBytes_length
omit [XHostV] in
theorem m0_len : (maskBytes 1).length = 32 := by decide
omit [XHostV] in
theorem m1_len : (maskBytes 7).length = 32 := by decide
omit [XHostV] in
theorem e_len : endBytes.length = 8 := by decide

/-- **The tables kept** by a frame that misses them. -/
theorem Tabs.keep {d d' : DataMem} (h : Tabs d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (h1 : ∀ i < 192, ¬X (tbl rcL + BitVec.ofNat 64 i)) (h2 : ∀ i < 32, ¬X (tbl m0L + BitVec.ofNat 64 i))
    (h3 : ∀ i < 32, ¬X (tbl m1L + BitVec.ofNat 64 i)) (h4 : ∀ i < 8, ¬X (tbl endL + BitVec.ofNat 64 i)) : Tabs d' :=
  ⟨BytesAt.keep h.rcAt hf fun i hi => h1 i (rc_len ▸ hi), h.rcNw,
    BytesAt.keep h.m0At hf fun i hi => h2 i (m0_len ▸ hi), h.m0Nw, h.m0Al,
    BytesAt.keep h.m1At hf fun i hi => h3 i (m1_len ▸ hi), h.m1Nw, h.m1Al,
    BytesAt.keep h.eAt hf fun i hi => h4 i (e_len ▸ hi), h.eNw, h.rcM0, h.rcM1, h.m0M1⟩

/-- The tables miss a range they are apart from. -/
theorem TabsAp.notIn {a : BitVec 64} {n : Nat} {d : DataMem} (h : TabsAp a n) (ht : Tabs d) (hn : NoWrap a n) :
    (∀ i < 192, ¬InRange a n (tbl rcL + BitVec.ofNat 64 i)) ∧ (∀ i < 32, ¬InRange a n (tbl m0L + BitVec.ofNat 64 i)) ∧
      (∀ i < 32, ¬InRange a n (tbl m1L + BitVec.ofNat 64 i)) ∧ (∀ i < 8, ¬InRange a n (tbl endL + BitVec.ofNat 64 i)) :=
  ⟨fun _ hi => not_inRange_of_apart h.rc ht.rcNw hn hi, fun _ hi => not_inRange_of_apart h.m0 ht.m0Nw hn hi,
    fun _ hi => not_inRange_of_apart h.m1 ht.m1Nw hn hi, fun _ hi => not_inRange_of_apart h.e ht.eNw hn hi⟩

theorem TabsAp.mono {a : BitVec 64} {n : Nat} (h : TabsAp a n) {b : BitVec 64} {n' : Nat}
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + n' ≤ a.toNat + n) : TabsAp b n' := by
  have e1 := h.rc
  have e2 := h.m0
  have e3 := h.m1
  have e4 := h.e
  unfold Apart at e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Apart <;> omega

/-- A caller's description of the call: the arguments' ranges and their apartness; `hash_many`'s stack (`T`, `3024`
bytes below the return address, and it) inside a region `(K, nK)` the caller maps, every range apart from it; the
tables, apart from that region and from `out`. -/
structure Desc (m : MachineData) (K : BitVec 64) (nK : Nat) : Prop where
  oAl : olenOf m % 32 = 0
  oLt : olenOf m < 2 ^ 63
  dEq : dlenOf m = nOf m * lenOf m
  dMap : Mapped m.dmem (datOf m) (dlenOf m)
  dNw : NoWrap (datOf m) (dlenOf m)
  dLt : (datOf m).toNat + dlenOf m < 2 ^ 64
  sMap : Mapped m.dmem (stOf m) 200
  sNw : NoWrap (stOf m) 200
  oMap : Mapped m.dmem (outOf m) (olenOf m)
  oNw : NoWrap (outOf m) (olenOf m)
  kLo : K.toNat + 3024 ≤ (rspOf m).toNat
  kHi : (rspOf m).toNat + 8 ≤ K.toNat + nK
  kMap : Mapped m.dmem K nK
  kNw : NoWrap K nK
  df : m.df = false
  dK : Apart (datOf m) (dlenOf m) K nK
  sK : Apart (stOf m) 200 K nK
  oK : Apart (outOf m) (olenOf m) K nK
  dO : Apart (datOf m) (dlenOf m) (outOf m) (olenOf m)
  sO : Apart (stOf m) 200 (outOf m) (olenOf m)
  tabs : Tabs m.dmem
  tK : TabsAp K nK
  tO : TabsAp (outOf m) (olenOf m)

omit [XHostV] in
/-- `hash_many`'s stack as a number. -/
theorem t_nat {m : MachineData} (h : 3024 ≤ (rspOf m).toNat) : (T m).toNat = (rspOf m).toNat - 3024 :=
  toNat_below h

/-- **`hash_many`'s precondition** from the caller's description. -/
theorem pre_of {m : MachineData} {K : BitVec 64} {nK : Nat} (h : Desc m K nK) : Pre m := by
  have k1 := h.kLo
  have k2 := h.kHi
  have kn := h.kNw
  unfold NoWrap at kn
  have ht : (T m).toNat = (rspOf m).toNat - 3024 := t_nat (by omega)
  have ap : ∀ {a : BitVec 64} {n : Nat}, Apart a n K nK → Apart a n (T m) 3032 := fun {a n} hA => by
    unfold Apart at hA ⊢
    rw [ht]
    omega
  have hk := h.tK
  have ho := h.tO
  have ht' := h.tabs
  exact ⟨h.oAl, h.oLt, h.dEq, h.dMap, h.dNw, h.dLt, h.sMap, h.sNw, h.oMap, h.oNw, by omega,
    mapped_sub h.kMap h.kNw (by omega) (by omega), by unfold NoWrap; omega, h.df, ap h.dK, ap h.sK, ap h.oK, h.dO,
    h.sO, ht'.rcAt, ht'.rcNw, ht'.m0At, ht'.m0Nw, ht'.m0Al, ht'.m1At, ht'.m1Nw, ht'.m1Al, ht'.eAt, ht'.eNw, ap hk.rc,
    ap hk.m0, ap hk.m1, ap hk.e, ho.rc, ho.m0, ho.m1, ht'.rcM0, ht'.rcM1, ht'.m0M1⟩

end

end X86.Pilot.HashManyCall
