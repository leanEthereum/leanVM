module

public import ProverAsm.Commit.X64.Merkle.Lvl

/-!
# The levels' counters across `MerkleBuilder::new`'s later edges

The counters written so far (`Slots`) are bytes of blocks the run allocated. A runtime call keeps such
bytes (`blk_call`), and a walk keeps them outside its ranges (`blk_notFrame`: the frame is none of them).
`Slots.frame`: memory that changed only outside the slots' bytes keeps them.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle

public section

variable [Host] {k : Nat} {rt : Runtime} {S Srt : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

omit [Host] in
/-- **The slots, where memory did not change.** -/
theorem Slots.frame {σ σ' : RtState} {d d' : MachineData} {box np : BitVec 64} {j : Nat}
    (h : Slots σ0 m0 nl σ d box np j) (hk : KeepsLive σ σ') {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ i < j, ∀ u, SlotOk σ0 m0 nl σ d box np i u →
      (∀ t < 16, ¬W (box + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 t)) ∧
      ∀ t < 8 * unitsOf nl i, ¬W (u + BitVec.ofNat 64 t)) :
    Slots σ0 m0 nl σ' d' box np j := by
  obtain ⟨u, hu, hpw⟩ := h
  refine ⟨u, fun i hi => ?_, hpw⟩
  obtain ⟨hw1, hw2⟩ := hW i hi (u i) (hu i hi)
  obtain ⟨hp, hun, hb, hz, hap, hnp⟩ := hu i hi
  refine ⟨usizeAt_congr hp fun t ht => hs _ (hw1 t (by omega)), usizeAt_congr hun fun t ht => ?_, hb.keep hk,
    bytesAt_congr hz fun t ht => hs _ (hw2 t (by simpa using ht)), hap, hnp⟩
  have := hs _ (hw1 (8 + t) (by omega))
  rwa [addr_add, ← Nat.add_assoc, ← addr_add] at this

/-- **A runtime call keeps a byte of a block the run allocated.** -/
theorem blk_notW (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {σ : RtState}
    {d1 : MachineData} (hf : RtF rt σ0 m0 σ d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 608)
    {b : BitVec 64} {n : Nat} (hb : Blk σ0 m0 σ b n) {i : Nat} (hi : i < n) :
    ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 Srt (b + BitVec.ofNat 64 i) ∨
      (fun _ ↦ False) (b + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (b + BitVec.ofNat 64 i)).isNone) := by
  rintro (h | h | h | h)
  · exact hf.apart.1 _ hb.live i hi h
  · have hs := stack_m0 hpre hS (scratch_sub hpre hS hrsp (Nat.le_max_left _ _) h)
    exact hb.not_mem hs.2 hs.1 hi rfl
  · exact h
  · have := hf.mapped _ hb.live i hi
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **No byte of a block the run allocated is in the frame.** -/
theorem blk_notFrame (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {env : Env}
    (hwf : env.WFRo) {g17 : BitVec 64} (h0 : env.regions[0]? = some (g17, 616))
    (hb17 : g17 = rspOf m0 - BitVec.ofNat 64 608) {σ : RtState} {b : BitVec 64} {n : Nat}
    (hb : Blk σ0 m0 σ b n) {i : Nat} (hi : i < n) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 616) : ¬InLim env lim (b + BitVec.ofNat 64 i) := by
  rintro ⟨q, hq, b', sz, hbq, h1, h2⟩
  obtain ⟨hq0, hq6⟩ := hl q hq
  rw [hq0, h0] at hbq
  simp only [Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨hbe, hsz⟩ := hbq
  subst hbe hsz
  have hx := Env.addr_in_ro hwf h0 (a := b + BitVec.ofNat 64 i) (by omega)
  have he := frame_ent (Srt := Srt) hpre hS (i := (b + BitVec.ofNat 64 i).toNat - g17.toNat) (by omega)
  rw [← hb17, ← hx] at he
  exact ent_not_blk hb hi he

/-- **The slots across a runtime call.** -/
theorem Slots.call (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {σ σ' : RtState}
    {d1 d2 : MachineData} (hf : RtF rt σ0 m0 σ d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 608)
    (hpost : RtPost rt Srt σ σ' (fun _ ↦ False) d1 d2) (hk : KeepsLive σ σ') {box np : BitVec 64} {j : Nat}
    (hbox : Blk σ0 m0 σ box (16 * (kOf nl + 1))) (hj : j ≤ kOf nl + 1)
    (h : Slots σ0 m0 nl σ d1 box np j) : Slots σ0 m0 nl σ' d2 box np j :=
  h.frame hk hpost.2.2.2.1 fun i hi u hu => ⟨fun t ht => by
      rw [addr_add]
      exact blk_notW hpre hS hf hrsp hbox (by omega),
    fun t ht => blk_notW hpre hS hf hrsp hu.blk ht⟩

/-- **The slots across a walk that writes only the frame.** -/
theorem Slots.walk (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {env : Env}
    {S1 : SState} {d1 : MachineData} (hm : Match env S1 d1) (hwf : env.WFRo) {g17 : BitVec 64}
    (h0 : env.regions[0]? = some (g17, 616)) (hb17 : g17 = rspOf m0 - BitVec.ofNat 64 608)
    (hlim : writesWithin S1 [(0, 0, 608)] = true) {σ : RtState} {box np : BitVec 64} {j : Nat}
    (hbox : Blk σ0 m0 σ box (16 * (kOf nl + 1))) (hj : j ≤ kOf nl + 1) {d : MachineData}
    (hd : d.dmem = env.mem0) (h : Slots σ0 m0 nl σ d box np j) : Slots σ0 m0 nl σ d1 box np j := by
  have hl : ∀ q ∈ [((0 : Nat), (0 : Nat), (608 : Nat))], q.1 = 0 ∧ q.2.2 ≤ 616 := by simp
  refine h.frame (fun _ h => h) (hd ▸ hm.sameOutside_within hwf hlim) fun i hi u hu => ⟨fun t ht => ?_,
    fun t ht => blk_notFrame hpre hS hwf h0 hb17 hu.blk ht hl⟩
  rw [addr_add]
  exact blk_notFrame hpre hS hwf h0 hb17 hbox (by omega) hl

/-- The levels' ranges: the frame's `[0, 608)` and level `j`'s slot. -/
@[expose] def limL : List (Nat × Nat × Nat) := [(0, 0, 608), (6, 0, 16)]

omit [Host] in
/-- **A byte of an allocated block outside region `6` is in none of a walk's ranges** whose regions other than
`6` are `Ent`. -/
theorem notInLimG {env : Env} (hwf : env.WFRo) {lim : List (Nat × Nat × Nat)}
    (hent : ∀ q ∈ lim, (q.1 = 6 ∧ q.2.2 ≤ 16) ∨ ∀ (b : BitVec 64) (sz : Nat), env.regions[q.1]? = some (b, sz) →
      q.2.2 ≤ sz ∧ ∀ i < sz, Ent Srt σ0 m0 (b + BitVec.ofNat 64 i))
    {b6 : BitVec 64} (h6 : env.regions[6]? = some (b6, 16)) {σ : RtState} {b : BitVec 64} {n : Nat}
    (hb : Blk σ0 m0 σ b n) {i : Nat} (hi : i < n)
    (h6n : ¬(b6.toNat ≤ (b + BitVec.ofNat 64 i).toNat ∧ (b + BitVec.ofNat 64 i).toNat < b6.toNat + 16)) :
    ¬InLim env lim (b + BitVec.ofNat 64 i) := by
  rintro ⟨q, hq, b', sz, hbq, h1, h2⟩
  rcases hent q hq with h | h
  · rw [h.1, h6] at hbq
    simp only [Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    exact h6n ⟨by omega, by have := h.2; omega⟩
  · obtain ⟨hfit, he⟩ := h b' sz hbq
    have hx := Env.addr_in_ro hwf hbq (a := b + BitVec.ofNat 64 i) (by omega)
    have := he ((b + BitVec.ofNat 64 i).toNat - b'.toNat) (by omega)
    rw [← hx] at this
    exact ent_not_blk hb hi this

/-- **The slots across a walk** whose ranges are `Ent` or within level `j`'s slot. -/
theorem Slots.walkG {env : Env} {S1 : SState} {d1 : MachineData} (hm : Match env S1 d1) (hwf : env.WFRo)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S1 lim = true)
    (hent : ∀ q ∈ lim, (q.1 = 6 ∧ q.2.2 ≤ 16) ∨ ∀ (b : BitVec 64) (sz : Nat), env.regions[q.1]? = some (b, sz) →
      q.2.2 ≤ sz ∧ ∀ i < sz, Ent Srt σ0 m0 (b + BitVec.ofNat 64 i))
    {σ : RtState} {box np : BitVec 64} {j : Nat}
    (h6 : env.regions[6]? = some (box + BitVec.ofNat 64 (16 * j), 16))
    (hbox : Blk σ0 m0 σ box (16 * (kOf nl + 1))) (hj : j < kOf nl + 1) {d : MachineData}
    (hd : d.dmem = env.mem0) (h : Slots σ0 m0 nl σ d box np j) : Slots σ0 m0 nl σ d1 box np j := by
  have hw := hbox.noWrap
  unfold NoWrap at hw
  have h6v : (box + BitVec.ofNat 64 (16 * j)).toNat = box.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  refine h.frame (fun _ h => h) (hd ▸ hm.sameOutside_within hwf hlim) fun i hi u hu => ⟨fun t ht => ?_,
    fun t ht => notInLimG (Srt := Srt) hwf hent h6 hu.blk ht ?_⟩
  · rw [addr_add]
    refine notInLimG (Srt := Srt) hwf hent h6 hbox (by omega) ?_
    rw [h6v, toNat_add_ofNat _ _ (by omega)]
    omega
  · have hap := hu.apart
    have hw2 := hu.blk.noWrap
    unfold Apart at hap
    unfold NoWrap at hw2
    rw [h6v, toNat_add_ofNat _ _ (by omega)]
    omega

/-- The levels' ranges: the frame's are `Ent`. -/
theorem entL (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {env : Env} {g17 : BitVec 64}
    (h0 : env.regions[0]? = some (g17, 616)) (hb17 : g17 = rspOf m0 - BitVec.ofNat 64 608) :
    ∀ q ∈ limL, (q.1 = 6 ∧ q.2.2 ≤ 16) ∨ ∀ (b : BitVec 64) (sz : Nat), env.regions[q.1]? = some (b, sz) →
      q.2.2 ≤ sz ∧ ∀ i < sz, Ent Srt σ0 m0 (b + BitVec.ofNat 64 i) := by
  intro q hq
  simp only [limL, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · refine .inr fun b sz hb => ?_
    rw [h0] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨by decide, fun i hi => hb17 ▸ frame_ent hpre hS hi⟩
  · exact .inl ⟨rfl, Nat.le_refl _⟩

/-- **A byte of an allocated block outside level `j`'s slot is in none of the levels' ranges.** -/
theorem notInLimL (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {env : Env}
    (hwf : env.WFRo) {g17 : BitVec 64} (h0 : env.regions[0]? = some (g17, 616))
    (hb17 : g17 = rspOf m0 - BitVec.ofNat 64 608) {b6 : BitVec 64} (h6 : env.regions[6]? = some (b6, 16))
    {σ : RtState} {b : BitVec 64} {n : Nat} (hb : Blk σ0 m0 σ b n) {i : Nat} (hi : i < n)
    (h6n : ¬(b6.toNat ≤ (b + BitVec.ofNat 64 i).toNat ∧ (b + BitVec.ofNat 64 i).toNat < b6.toNat + 16)) :
    ¬InLim env limL (b + BitVec.ofNat 64 i) :=
  notInLimG hwf (entL hpre hS h0 hb17) h6 hb hi h6n

/-- **The slots across a walk of the levels' ranges**, level `j`'s slot past them. -/
theorem Slots.walkL (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {env : Env}
    {S1 : SState} {d1 : MachineData} (hm : Match env S1 d1) (hwf : env.WFRo) {g17 : BitVec 64}
    (h0 : env.regions[0]? = some (g17, 616)) (hb17 : g17 = rspOf m0 - BitVec.ofNat 64 608)
    (hlim : writesWithin S1 limL = true) {σ : RtState} {box np : BitVec 64} {j : Nat}
    (h6 : env.regions[6]? = some (box + BitVec.ofNat 64 (16 * j), 16))
    (hbox : Blk σ0 m0 σ box (16 * (kOf nl + 1))) (hj : j < kOf nl + 1) {d : MachineData}
    (hd : d.dmem = env.mem0) (h : Slots σ0 m0 nl σ d box np j) : Slots σ0 m0 nl σ d1 box np j :=
  Slots.walkG hm hwf hlim (entL hpre hS h0 hb17) h6 hbox hj hd h

omit [Host] in
/-- **The slots, and level `j`'s**, its counters' block apart from the levels' below. -/
theorem Slots.snoc {σ : RtState} {d : MachineData} {box np : BitVec 64} {j : Nat} {v : Nat → BitVec 64}
    (hv : ∀ i < j, SlotOk σ0 m0 nl σ d box np i (v i))
    (hpw : ∀ i < j, ∀ i' < i, Apart (v i) (8 * unitsOf nl i) (v i') (8 * unitsOf nl i')) {u : BitVec 64}
    (hu : SlotOk σ0 m0 nl σ d box np j u) (hap : ∀ i < j, Apart u (8 * unitsOf nl j) (v i) (8 * unitsOf nl i)) :
    Slots σ0 m0 nl σ d box np (j + 1) := by
  refine ⟨fun i => if i < j then v i else u, fun i hi => ?_, fun i hi i' hi' => ?_⟩
  · by_cases h : i < j
    · simp only [h, ↓reduceIte]
      exact hv i h
    · have : i = j := by omega
      subst this
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact hu
  · have h' : i' < j := by omega
    by_cases h : i < j
    · simp only [h, h', ↓reduceIte]
      exact hpw i h i' hi'
    · have : i = j := by omega
      subst this
      simp only [Nat.lt_irrefl, h', ↓reduceIte]
      exact hap i' h'


/-- **Level `j`'s slot written** by a walk whose ranges are `Ent` or within the slot: the slots up to
`j + 1`, `calloc`'s block in slot `j`. -/
theorem Slots.step {env : Env} {S1 : SState} {d1 : MachineData} (hm : Match env S1 d1) (hwf : env.WFRo)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S1 lim = true)
    (hent : ∀ q ∈ lim, (q.1 = 6 ∧ q.2.2 ≤ 16) ∨ ∀ (b : BitVec 64) (sz : Nat), env.regions[q.1]? = some (b, sz) →
      q.2.2 ≤ sz ∧ ∀ i < sz, Ent Srt σ0 m0 (b + BitVec.ofNat 64 i))
    {σ : RtState} {box np : BitVec 64} {j : Nat}
    (h6 : env.regions[6]? = some (box + BitVec.ofNat 64 (16 * j), 16))
    (hbox : Blk σ0 m0 σ box (16 * (kOf nl + 1))) (hj : j < kOf nl + 1) {d : MachineData}
    (hd : d.dmem = env.mem0) (h : Slots σ0 m0 nl σ d box np j)
    (hw0 : wordOk S1 6 0 (.var 43) = true) (hw8 : wordOk S1 6 8 (.var 44) = true)
    (hun : (env.vars 44).toNat = unitsOf nl j) (hblk : Blk σ0 m0 σ (env.vars 43) (8 * unitsOf nl j))
    (hz : BytesAt d.dmem (env.vars 43) (List.replicate (8 * unitsOf nl j) 0))
    (hap : Apart (env.vars 43) (8 * unitsOf nl j) box (16 * (kOf nl + 1)))
    (hnp : Apart (env.vars 43) (8 * unitsOf nl j) np (32 * lenOf nl))
    (hpr : ∀ i < j, Apart (env.vars 43) (8 * unitsOf nl j) (NativeRustcX64.word d.dmem (box + BitVec.ofNat 64 (16 * i)))
      (8 * unitsOf nl i)) :
    Slots σ0 m0 nl σ d1 box np (j + 1) := by
  have hw := hblk.noWrap
  have hwb := hbox.noWrap
  unfold NoWrap at hw hwb
  unfold Apart at hap
  have hb6 : (box + BitVec.ofNat 64 (16 * j)).toNat = box.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  obtain ⟨v, hv, hpw⟩ := h
  -- the levels' words below `j`, which the walk keeps
  have hkw : ∀ i < j, ∀ t < 8, d1.dmem.get? (box + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 t) =
      d.dmem.get? (box + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 t) := fun i hi t ht => by
    rw [hd, addr_add]
    refine hm.sameOutside_within hwf hlim _ (notInLimG (Srt := Srt) hwf hent h6 hbox (by omega) ?_)
    rw [hb6, toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨v', hv', hpw'⟩ := Slots.walkG hm hwf hlim hent h6 hbox hj hd ⟨v, hv, hpw⟩
  have hvv : ∀ i < j, v' i = v i := fun i hi => by
    have h1 := ProverAsm.Bus.X64.Coarsen.word_of_usizeAt
      (usizeAt_congr (hv' i hi).ptr fun t ht => (hkw i hi t ht).symm)
    have h2 := ProverAsm.Bus.X64.Coarsen.word_of_usizeAt (hv i hi).ptr
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1 h2
    exact h1.symm.trans h2
  refine Slots.snoc hv' hpw' ⟨?_, ?_, hblk, fun t ht => ?_, by unfold Apart; omega, hnp⟩ fun i hi => ?_
  · have := usize_write hm h6 (by decide) hw0 (n := (env.vars 43).toNat) rfl
    rwa [BitVec.add_zero] at this
  · have := usize_write hm h6 (by decide) hw8 (n := unitsOf nl j) hun
    rwa [addr_add] at this
  · rw [List.length_replicate] at ht
    rw [hm.sameOutside_within hwf hlim _ (notInLimG hwf hent h6 hblk ht (by
      rw [hb6, toNat_add_ofNat _ _ (by omega)]
      omega)), ← hd]
    exact hz t (by simpa using ht)
  · rw [hvv i hi]
    have := hpr i hi
    rwa [ProverAsm.Bus.X64.Coarsen.word_of_usizeAt (hv i hi).ptr, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

omit [Host] in
/-- **The levels' ranges are covered** by a cut's frame and the heap: the frame's bytes are the frame's
of `B`, level `j`'s slot is a block the run allocated. -/
theorem coverL {envA envB : Env} {g17 : BitVec 64}
    (hA0 : envA.regions[0]? = some (g17, 616)) (hB0 : envB.regions[0]? = some (g17, 616))
    {dB : List (Nat × Nat × Nat)} (hdB : (0, 0, 608) ∈ dB) {σ : RtState} {box : BitVec 64} {j : Nat}
    (h6 : envA.regions[6]? = some (box + BitVec.ofNat 64 (16 * j), 16))
    (hbox : Blk σ0 m0 σ box (16 * (kOf nl + 1))) (hj : j < kOf nl + 1) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 608) ∨ (q.1 = 6 ∧ q.2.2 ≤ 16)) {g' : Nat → BitVec 64} {a : BitVec 64}
    (h : InLim envA lim a) : InLim envB dB a ∨ Hp Srt σ0 m0 g' a := by
  obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := h
  rcases hl q hq with ⟨hq0, hq6⟩ | ⟨hq0, hq6⟩
  · rw [hq0, hA0] at hbq
    simp only [Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨hbe, rfl⟩ := hbq
    subst hbe
    exact .inl ⟨_, hdB, g17, 616, hB0, by simp only; omega, by simp only; omega⟩
  · rw [hq0, h6] at hbq
    simp only [Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨hbe, rfl⟩ := hbq
    have hw := hbox.noWrap
    unfold NoWrap at hw
    have h6v : (box + BitVec.ofNat 64 (16 * j)).toNat = box.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
    rw [← hbe, h6v] at h1 h2
    have ha : a = box + BitVec.ofNat 64 (a.toNat - box.toNat) :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    refine .inr ?_
    rcases hbox.bytes (a.toNat - box.toNat) (by omega) with h | h
    · exact .inl (.inl (ha ▸ h))
    · exact .inr (ha ▸ h)

end

end ProverAsm.Commit.X64.Merkle
