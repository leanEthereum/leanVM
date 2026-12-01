module

public import X86.Pilot.NC7Steps16

/-!
# `New_call_7`: the task's facts through writes in blocks, and the output's `calloc`

`TF.stepB`: `TF` through a change at `Out` bytes (the frame and windows, the registry, bytes not data memory) or in
blocks fresh since the entry and apart from the done slots' blocks (`Done.keepB`, `slot_wordB`). `keep`'s test
(`keep_c`), the segments' count (`seg_val`), and the output's `calloc` from a call leaf at 284 to 285 (`aft`).
-/

namespace X86.Pilot.NC7Steps17

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5
  X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps16

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
/-- A one-byte load of a known byte. -/
theorem wordN1_of {d : DataMem} {a : BitVec 64} {b : UInt8} (h : d.get? a = some b) :
    wordN d a 1 = BitVec.ofNat 64 b.toNat := by
  have hl := loadInt_of_get? d a 1 (fun _ => b) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, h]
  unfold wordN
  rw [hl]
  simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul,
    Int.zero_add, Option.getD_some, BitVec.ofInt_natCast]

omit [XHostV] [AllocModel] in
/-- `keep`'s test (`cmpb $0`): taken exactly when `keep` is false. -/
theorem keep_c [Labels] {E : Env} {m : MachineData} (hl : E.load 0 23 1 = BitVec.ofNat 64 (keepB m).toNat)
    {c : Bool} (h : (SBool.cmp .eq .W8 (.load 0 23 1) (.lit 0)).eval E = c) : keepOf m = !c := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval] at h
  rw [hl] at h
  subst h
  unfold keepOf
  generalize keepB m = b
  have hb := b.toNat_lt
  by_cases h0 : b = 0
  · subst h0
    decide
  · have h1 : b.toNat ≠ 0 := fun h => h0 (UInt8.toNat_inj.mp h)
    have h2 : (low .W8 (BitVec.ofNat 64 b.toNat) == low .W8 (BitVec.ofNat 64 0)) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this
      omega
    rw [h2]
    simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, Bool.not_false]

omit [XHostV] [AllocModel] in
/-- The segments' count times `c`, as the binary computes it. -/
theorem seg_val : ∀ d < 25, 1 ≤ d →
    BitVec.ofNat 64 24 / BitVec.ofNat 64 d * BitVec.ofNat 64 12800 = BitVec.ofNat 64 (12800 * (24 / d)) ∧
    BitVec.ofNat 64 24 / BitVec.ofNat 64 d * BitVec.ofNat 64 102400 = BitVec.ofNat 64 (8 * (12800 * (24 / d))) := by
  decide +kernel

/-! ## Done slots and the task's facts through writes in fresh blocks -/

/-- A done slot's words through a change at `Out` bytes or bytes `B` not data memory at the entry. -/
theorem slot_wordB {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hkm : Kept m.dmem d) {g' : Nat}
    (h1 : sOf m ≤ g') (h2 : g' < eOf m) {X B : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → Out m d q ∨ B q) (hBm : ∀ q, B q → m.dmem.get? q = none) {o : Nat} (ho : o + 8 ≤ 24) :
    word d' (slot m g' + BitVec.ofNat 64 o) = word d (slot m g' + BitVec.ofNat 64 o) :=
  hf.word fun i hi h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, slot_add h1] at h
    rcases hX _ h with h | h
    · exact slot_out hpre hkm (slot_lt h1 h2 (by omega)) h
    · have := hpre.oMap _ (slot_lt h1 h2 (o := o + i) (by omega))
      rw [hBm _ h] at this
      exact absurd this (by decide)

/-- **A slot done stays done** through a change at `Out` bytes or bytes `B` not data memory at the entry and apart
from the slot's block. -/
theorem Done.keepB {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hkm : Kept m.dmem d) {g' : Nat}
    (hD : Done m g' d) (h1 : sOf m ≤ g') (h2 : g' < eOf m) {X B : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → Out m d q ∨ B q) (hBm : ∀ q, B q → m.dmem.get? q = none)
    (hBd : ∀ i < 8 * lenOf m, ¬B (word d (slot m g' + BitVec.ofNat 64 8) + BitVec.ofNat 64 i)) (hk : Kept d d')
    (hl : live d' (word d (slot m g' + BitVec.ofNat 64 8)) = live d (word d (slot m g' + BitVec.ofNat 64 8))) :
    Done m g' d' := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (slot m g' + BitVec.ofNat 64 o) = word d (slot m g' + BitVec.ofNat 64 o) :=
    fun o ho => slot_wordB hpre hkm h1 h2 hf hX hBm ho
  have hc := hw 0 (by decide)
  rw [BitVec.add_zero] at hc
  have hp := hw 8 (by decide)
  have hB := hD.blk
  refine ⟨hc.trans hD.cap, (hw 16 (by decide)).trans hD.len, ?_, fun j hj => ?_⟩
  · rw [hp]
    exact ⟨hB.ne, hB.nw, hB.map.of_kept hk, hB.rg, hB.fresh, hl.trans hB.lv⟩
  · rw [hp, ← hD.val j hj]
    refine hf.word fun i hi h => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases hX _ h with h | h
    · exact blk_out hpre hB (i := 8 * j + i) (by omega) h
    · exact hBd _ (by omega) h

/-- **The task's facts** through a change at `Out` bytes but `keep`'s byte, or bytes `B` not data memory at the
entry and apart from the done slots' blocks, the registry's entries of the task's blocks kept. -/
theorem TF.stepB {m : MachineData} (hpre : Pre m) {g : Nat} {sP uP : BitVec 64} {ws ws' : List (Nat × BitVec 64)}
    {d d' : MachineData} (h : TF m g sP uP ws d) (hcf : CallFrame m (G m) ws' d')
    (hsp : rspOf d' = G m + BitVec.ofNat 64 8) {X B : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → Out m d.dmem q ∨ B q) (hk : Kept d.dmem d'.dmem) (h23 : ¬X (G m + BitVec.ofNat 64 23))
    (hBm : ∀ q, B q → m.dmem.get? q = none)
    (hBd : ∀ g', sOf m ≤ g' → g' < g → ∀ i < 8 * lenOf m,
      ¬B (word d.dmem (slot m g' + BitVec.ofNat 64 8) + BitVec.ofNat 64 i))
    (hls : live d'.dmem sP = live d.dmem sP) (hlu : live d'.dmem uP = live d.dmem uP)
    (hld : ∀ g', sOf m ≤ g' → g' < g → live d'.dmem (word d.dmem (slot m g' + BitVec.ofNat 64 8)) =
      live d.dmem (word d.dmem (slot m g' + BitVec.ofNat 64 8))) :
    TF m g sP uP ws' d' := by
  have hkm := h.cf.kept
  have hgi := h.hi
  refine ⟨h.lo, h.hi, hcf, hsp, fun g' h1 h2 => ?_, ?_,
    ⟨h.sB.ne, h.sB.nw, h.sB.map.of_kept hk, h.sB.rg, h.sB.fresh, hls.trans h.sB.lv⟩,
    ⟨h.uB.ne, h.uB.nw, h.uB.map.of_kept hk, h.uB.rg, h.uB.fresh, hlu.trans h.uB.lv⟩, h.su,
    fun g' h1 h2 => ?_, fun g' h1 h2 => ?_, ?_⟩
  · exact Done.keepB hpre hkm (h.done g' h1 h2) h1 (by omega) hf hX hBm (hBd g' h1 h2) hk (hld g' h1 h2)
  · refine (h.frame.trans hf).mono fun q hq => ?_
    rcases hq with hq | hq
    · exact hq
    rcases hX q hq with (h' | h' | h') | h'
    · exact .inl h'
    · exact .inr (.inr (.inl h'))
    · refine .inr (.inr (.inr ?_))
      rcases hm : m.dmem.get? q with _ | x
      · rfl
      · have := hkm q (by rw [hm]; rfl)
        rw [h'] at this
        exact absurd this (by decide)
    · exact .inr (.inr (.inr (hBm q h')))
  · rw [slot_wordB hpre hkm h1 (by omega) hf hX hBm (by decide)]
    exact h.sD g' h1 h2
  · rw [slot_wordB hpre hkm h1 (by omega) hf hX hBm (by decide)]
    exact h.uD g' h1 h2
  · rw [hf _ h23]
    exact h.keep

omit [XHostV] in
/-- `Out` bytes of a later memory are `Out` bytes of an earlier one it keeps. -/
theorem out_back {m : MachineData} {d d1 : DataMem} (hk : Kept d d1) {q : BitVec 64} (h : Out m d1 q) : Out m d q := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ?_)
    rcases hm : d.get? q with _ | x
    · rfl
    · have := hk q (by rw [hm]; rfl)
      rw [h] at this
      exact absurd this (by decide)

omit [XHostV] [AllocModel] in
/-- The frame's words at 285 from those at 238 and the two the walk wrote. -/
theorem cf285 {m d : MachineData} {g : Nat} {sP uP : BitVec 64} (hcf : CallFrame m (G m) (wsB m g sP uP) d)
    (h32 : word d.dmem (G m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (lenOf m))
    (h64 : word d.dmem (G m + BitVec.ofNat 64 64) = BitVec.ofNat 64 (if keepOf m then 24 else 24 - depthOf m)) :
    CallFrame m (G m) (ws285 m g sP uP) d := by
  refine ⟨fun p hp => ?_, hcf.df, hcf.kept⟩
  simp only [ws285, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | rfl | rfl
  · exact hcf.words p hp
  · exact h32
  · exact h64

/-- **The output's `calloc`** (284, back at 285) of `8 lenOf` bytes, after writes in the frame but `keep`'s byte
since 238. -/
theorem aft {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {sP uP : BitVec 64} {st st1 : MachineState}
    {env : Env} (hA : A238 k m g sP uP st) (hcf1 : CallFrame m (G m) (ws285 m g sP uP) st1.data)
    (hsp1 : rspOf st1.data = G m) {X1 : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem st1.data.dmem X1)
    (hX1 : ∀ q, X1 q → InRange (WB m) (WIN + 41712) q) (h23 : ¬X1 (G m + BitVec.ofNat 64 23))
    (hk1 : Kept st.data.dmem st1.data.dmem)
    (hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = 8 * lenOf m)
    (hbx : reg st1.data .rbx = 0) (h12 : reg st1.data .r12 = sP) (h15 : reg st1.data .r15 = BitVec.ofNat 64 mag5)
    (hbp : reg st1.data .rbp = G m + BitVec.ofNat 64 21216) (hpc : Stop.Ok env k st1 (.call "calloc" 285))
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost)) :
    Eventually (stepX) (fun st' => ∃ oP, A285 k m g sP uP oP st') st1 := by
  have htf := hA.tf
  have hkm := htf.cf.kept
  have hkm1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hws : InFrame (ws285 m g sP uP) := inFrame_of (by simp [ws285, wsB, wsG, wsE, wsX])
  have hreg : ∀ i < size, ¬X1 (base + BitVec.ofNat 64 i) := fun i hi h =>
    not_inRange_of_apart hpre.fR.symm base_nw hpre.fNw hi ((hX1 _ h).mono (by omega))
  have hl1 := MallocKit.live_eq hf1 hreg
  have hlp := len_pos hpre
  refine calloc_step (env := env) hpre hcf1 hws hpc hca hsp1 fun st2 hpc2 hsp2 hq hcf2 hf2 hcs =>
    .done _ ⟨reg st2.data .rax, ?_⟩
  obtain ⟨hB, hZ, hF, hL⟩ := calloc_blk hkm1 hq hn
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.1.2.2.2.1
  have hne : ∀ p, (st1.data.dmem.get? (p + BitVec.ofNat 64 0)).isSome → p ≠ reg st2.data .rax := fun p hp he => by
    rw [he, hF.2.1 0 (by omega)] at hp
    exact absurd hp (by decide)
  have hf : SameOutside st.data.dmem st2.data.dmem fun q => X1 q ∨ AX st1.data q := hf1.trans hf2
  have hX : ∀ q, (X1 q ∨ AX st1.data q) → Out m st.data.dmem q ∨ False := fun q h => by
    rcases h with h | h
    · exact .inl (.inl (hX1 q h))
    · exact .inl (out_back hk1 (ax_out hpre hsp1 h))
  have hw2 : ∀ g', sOf m ≤ g' → g' < g → word st2.data.dmem (slot m g' + BitVec.ofNat 64 8) =
      word st.data.dmem (slot m g' + BitVec.ofNat 64 8) := fun g' h1 h2 =>
    slot_wordB hpre hkm h1 (by have := htf.hi; omega) hf hX (fun _ h => h.elim) (by decide)
  have hD1 : ∀ g', sOf m ≤ g' → g' < g →
      Mapped st1.data.dmem (word st.data.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m) :=
    fun g' h1 h2 => (htf.done g' h1 h2).blk.map.of_kept hk1
  have hl : ∀ p, (st1.data.dmem.get? (p + BitVec.ofNat 64 0)).isSome → live st2.data.dmem p = live st.data.dmem p :=
    fun p hp => (hL p (hne p hp)).trans (hl1 p)
  have hsm := htf.sB.map.of_kept hk1
  have hum := htf.uB.map.of_kept hk1
  have htf2 : TF m g sP uP (ws285 m g sP uP) st2.data :=
    TF.stepB hpre htf hcf2 hsp2 hf hX (hk1.trans hk2)
      (fun h => h.elim (fun h => h23 h) fun h => frame_notAX hpre hkm1 hsp1 (by decide) h) (fun _ h => h.elim)
      (fun _ _ _ _ _ h => h.elim) (hl sP (hsm 0 (by decide))) (hl uP (hum 0 (by decide)))
      fun g' h1 h2 => hl _ (hD1 g' h1 h2 0 (by omega))
  refine ⟨hpc2, htf2, hB, hZ, AllocZeroed.fresh_apart hF (by omega) hsm (by decide) htf.sB.nw,
    AllocZeroed.fresh_apart hF (by omega) hum (by decide) htf.uB.nw, fun g' h1 h2 => ?_, rfl, ?_, ?_, ?_, ?_,
    fun j hj => ?_⟩
  · rw [hw2 g' h1 h2]
    exact AllocZeroed.fresh_apart hF (by omega) (hD1 g' h1 h2) (by omega) (htf.done g' h1 h2).blk.nw
  · rw [show reg st2.data .rbx = reg st1.data .rbx from hcs .rbx rfl]
    exact hbx
  · rw [show reg st2.data .r12 = reg st1.data .r12 from hcs .r12 rfl]
    exact h12
  · rw [show reg st2.data .r15 = reg st1.data .r15 from hcs .r15 rfl]
    exact h15
  · rw [show reg st2.data .rbp = reg st1.data .rbp from hcs .rbp rfl]
    exact hbp
  · rw [← hA.st0 j hj]
    refine hf.word fun i hi hq => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    rcases hX _ hq with h | h
    · exact blk_out hpre htf.sB (i := 8 * j + i) (by omega) h
    · exact h

end

end X86.Pilot.NC7Steps17
