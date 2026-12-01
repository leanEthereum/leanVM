module

public import X86.Pilot.AddScalarsDefs
public import X86.Pilot.AddScalarCall

/-!
# `ProverState::add_scalars`: the transcript through a turn

`trKeep`: `Tr` through the call's return slot. `callPre`: `add_scalar`'s precondition at the call. `trStep`: `Tr` one
scalar further from `add_scalar`'s postcondition. `wordsStep`: the frame's words through it.
-/

namespace X86.Pilot.AddScalars

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem word_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64} {o : Nat}
    (h : ∀ i < 8, ¬X (a + BitVec.ofNat 64 (o + i))) :
    word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h i hi

omit [AllocModel] [XHostV] in
theorem add_nat {a : BitVec 64} {o : Nat} (h : a.toNat + o < 2 ^ 64) :
    (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ h

/-- A byte in a range data memory at the entry and apart from the entry's block. -/
theorem inMapped {m : MachineData} (hpre : Pre m) {a q : BitVec 64} {n : Nat} (hM : Mapped m.dmem a n)
    (hN : NoWrap a n) (hp : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) a n) (h1 : a.toNat ≤ q.toNat)
    (h2 : q.toNat < a.toNat + n) : (m.dmem.get? q).isSome ∧ ¬InRange (ptrM m) (blkM m) q := by
  have e : a + BitVec.ofNat 64 (q.toNat - a.toNat) = q := by
    apply BitVec.eq_of_toNat_eq
    unfold NoWrap at hN
    rw [add_nat (by omega)]
    omega
  rw [← e]
  exact ⟨hM _ (by omega), p0Out hpre hN hp _ (by omega)⟩

/-- A stack byte. -/
theorem inW {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h1 : (W 416 m).toNat ≤ q.toNat)
    (h2 : q.toNat < (W 416 m).toNat + (stack + 424)) :
    (m.dmem.get? q).isSome ∧ ¬InRange (ptrM m) (blkM m) q :=
  inMapped hpre hpre.stk.wMap hpre.stk.wNw hpre.bW h1 h2

omit [XHostV] in
/-- **The current block apart** from a range data memory at the entry and apart from the entry's block. -/
theorem curApart {m : MachineData} {d : DataMem} (hO : Old m d) (hV : VecAt d (vOf m) 16)
    (hc : capAt d (vOf m) ≠ 0) {a : BitVec 64} {n : Nat} (hN : NoWrap a n) (hn : 0 < n)
    (h : ∀ q, a.toNat ≤ q.toNat → q.toNat < a.toNat + n → (m.dmem.get? q).isSome ∧ ¬InRange (ptrM m) (blkM m) q) :
    Apart (ptrAt d (vOf m)) (capAt d (vOf m) * 16) a n := by
  obtain ⟨-, -, -, o4, -, -⟩ := hV.own hc
  refine (apart_of_out hN hn (by omega) fun j hj hin => ?_).symm
  unfold NoWrap at hN o4
  rw [inRange_iff hN] at hin
  obtain ⟨hs, hp⟩ := h _ hin.1 hin.2
  exact curOut hO hs hp (by rw [inRange_iff o4, add_nat (by omega)]; omega)

theorem w384 {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = R 32 m) : W 384 d = W 416 m := by
  have g := geo hpre
  apply BitVec.eq_of_toNat_eq
  have hR : (R 32 m).toNat = (rspOf m).toNat - 32 := toNat_below (by have := g.h0; omega)
  unfold W
  rw [hsp, toNat_below (by rw [hR]; have := g.h0; omega), hR, toNat_below g.h0]
  omega

/-- **`Tr` through writes to a stack range** below the return address. -/
theorem trKeep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {i : Nat} (h : Tr m d i) {a : BitVec 64}
    {len : Nat} (ha1 : (W 416 m).toNat ≤ a.toNat) (ha2 : a.toNat + len ≤ (rspOf m).toNat)
    (hf : SameOutside d d' (InRange a len)) (hk : Kept d d') : Tr m d' i := by
  have g := geo hpre
  obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, -, -, -, -, -, -, -, -, hv, -⟩ := g
  have hRn : a.toNat + len ≤ 2 ^ 64 := by omega
  have slotOut : ∀ q : BitVec 64, (a.toNat + len ≤ q.toNat ∨ q.toNat < a.toNat) →
      ¬InRange a len q := fun q hq hin => by rw [inRange_iff hRn] at hin; omega
  have hS : ∀ o, o + 8 ≤ 256 → word d' (selfOf m + BitVec.ofNat 64 o) = word d (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_keep hf fun j hj => slotOut _ (by rw [add_nat (by omega)]; omega)
  have hlive : ∀ q, live d' q = live d q := fun q => by
    rw [live_congr fun j hj => hf _ (slotOut _ (by rw [add_nat (by omega)]; omega))]
  have hvw : ∀ o, o + 8 ≤ 24 → word d' (vOf m + BitVec.ofNat 64 o) = word d (vOf m + BitVec.ofNat 64 o) :=
    fun o ho => by
      unfold vOf
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hS _ (by omega)
  have h0' := hvw 0 (by decide)
  rw [BitVec.add_zero] at h0'
  have hp : ptrAt d' (vOf m) = ptrAt d (vOf m) := hvw 8 (by decide)
  have hc : capAt d' (vOf m) = capAt d (vOf m) := by unfold capAt; rw [h0']
  have hl : lenAt d' (vOf m) = lenAt d (vOf m) := by unfold lenAt; rw [hvw 16 (by decide)]
  refine ⟨⟨fun j hj => ?_, ?_⟩, h.vec.keep h0' hp hl hlive hk, hl.trans h.len, ?_, ?_,
    fun q a b => (hlive q).trans (h.live q a b), ?_, h.ko.trans hk⟩
  · rw [hS _ (by omega)]; exact h.tr.1 j hj
  · rw [hS _ (by decide)]; exact h.tr.2
  · rw [hp, ← h.el]
    refine elems_keep hf fun j hj hin => ?_
    rw [inRange_iff hRn] at hin
    obtain ⟨hs, hp0⟩ := inW hpre (q := ptrAt d (vOf m) + BitVec.ofNat 64 j) (by omega) (by omega)
    have hle := h.vec.le
    rw [h.len] at hle
    have hc0 : capAt d (vOf m) ≠ 0 := by intro h'; rw [h'] at hle; omega
    obtain ⟨-, -, -, o4, -, -⟩ := h.vec.own hc0
    unfold NoWrap at o4
    refine curOut h.old hs hp0 ?_
    rw [inRange_iff o4, add_nat (by omega)]
    omega
  · intro j hj
    rw [hp]
    rw [hc] at hj
    exact h.old j hj
  · refine (h.fr.trans hf).mono fun q hq => ?_
    rcases hq with hq | hq
    · exact hq
    · right; right; right; left
      rw [inRange_iff hRn] at hq
      have wn : NoWrap (W 416 m) (stack + 416) := hpre.stk.wNw.mono (Nat.le_add_right _ _)
      rw [inRange_iff wn]
      omega

/-- `self`'s first 24 bytes, the round constants and `xs` keep through `Tr`. -/
theorem keepIn {m : MachineData} (hpre : Pre m) {d : DataMem} (hfr : SameOutside m.dmem d (Fr m)) {a : BitVec 64}
    {n : Nat} (hM : Mapped m.dmem a n) (hN : NoWrap a n) (hp : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) a n)
    (hS : a.toNat + n ≤ (selfOf m).toNat + 24 ∨ (selfOf m).toNat + 256 ≤ a.toNat)
    (hG : a.toNat + n ≤ base.toNat ∨ base.toNat + size ≤ a.toNat)
    (hW : a.toNat + n ≤ (W 416 m).toNat ∨ (W 416 m).toNat + (stack + 424) ≤ a.toNat) :
    ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) := by
  have g := geo hpre
  have w0 := g.w0
  have b0 := g.b0
  have s0 := g.s0
  unfold NoWrap at hN
  refine keepR hfr hM fun i hi => ⟨fun h => ?_, p0Out hpre hN hp i hi, fun h => ?_, fun h => ?_⟩
  · rw [inRange_iff (by rw [add_nat (by omega)]; omega), add_nat (by omega), add_nat (by omega)] at h
    omega
  · rw [inRange_iff (x := base) (n := size) (by omega), add_nat (by omega)] at h
    omega
  · have wn : NoWrap (W 416 m) (stack + 416) := hpre.stk.wNw.mono (Nat.le_add_right _ _)
    rw [inRange_iff wn, add_nat (by omega)] at h
    omega

end

end

end X86.Pilot.AddScalars
