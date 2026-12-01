module

public import X86.Pilot.PWitDefs

/-!
# `put_witness`: the frame, the places read, effects

`geo`, `fr_win`, `fr_map`: the frame in the window. `rd_sub`, `rd_fr`: a place read, narrowed, apart from the frame.
`rd_get`, `rd_word`, `rd_wordN`: during the search a place read holds the entry's bytes. `eff_get`: a byte outside
the `Mem` and the extra writes keeps its entry value through any effect; `put_get`: through a callee's.
`monoX`, `walkX`: effects widened and through writes outside the `Mem`. `exitR`: a return.
-/

namespace X86.Pilot.PWit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWitWalks

@[expose] public section

variable [AllocModel] {m : MachineData}

omit [AllocModel] in
theorem nN : N = 4216 := rfl

/-- The stack as numbers. -/
theorem geo (h : MemAt N m (MOf m)) :
    (W N m).toNat = (rspOf m).toNat - (stack + N) ∧ (B m).toNat = (rspOf m).toNat - 128 ∧
      stack + N ≤ (rspOf m).toNat ∧ (W N m).toNat + (stack + N + 8) ≤ 2 ^ 64 := by
  have hs := h.stk
  have hsp := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  obtain ⟨h1, -⟩ := hs.nat
  exact ⟨h1, toNat_below (by omega_only [hsp, nN]), hsp, w⟩

/-- A frame byte is a window byte. -/
theorem fr_win (h : MemAt N m (MOf m)) {t : Nat} (ht : t < 136) : WinN N m (B m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo h
  have e : (B m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 128 + t :=
    by rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht, nN]), g2]
  unfold WinN
  rw [X86.Sym.inRange_iff g4, e]
  omega_only [g1, g3, ht, nN]

/-- The frame, data memory at an effect from the entry. -/
theorem fr_map (h : MemAt N m (MOf m)) {d : DataMem} (hk : KeptOut m.dmem d (InMem m.dmem (MOf m))) :
    Mapped d (B m) 136 ∧ NoWrap (B m) 136 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo h
  exact ⟨mapped_sub (h.winMap hk) h.stk.wNw (by rw [g1, g2]; omega_only [g3, nN])
    (by rw [g1, g2]; omega_only [g3, nN]), by unfold NoWrap; rw [g2]; omega_only [g3, g4, g1, nN]⟩

omit [AllocModel] in
/-- The frame's end. -/
theorem b136 (m : MachineData) : B m + BitVec.ofNat 64 136 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 136 = BitVec.ofNat 64 128 + 8#64 from rfl, ← BitVec.add_assoc]
  unfold B
  rw [r_add 128 m]

/-- **A place read, narrowed.** -/
theorem rd_sub {x y : BitVec 64} {n n' : Nat} (h : Rd m x n) (h1 : x.toNat ≤ y.toNat)
    (h2 : y.toNat + n' ≤ x.toNat + n) : Rd m y n' := by
  have hw := h.2.1
  unfold NoWrap at hw
  exact ⟨mapped_sub h.1 h.2.1 h1 h2, by unfold NoWrap; omega_only [hw, h1, h2],
    apart_symm (LogBelow.apart_in (apart_symm h.2.2) h1 h2)⟩

/-- **A place read misses the frame.** -/
theorem rd_fr (hM : MemAt N m (MOf m)) {x : BitVec 64} {n : Nat} (h : Rd m x n) : Apart (B m) 136 x n := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hM
  have hc : N = 4216 := rfl
  exact apart_symm (LogBelow.apart_in h.2.2 (by omega_only [g1, g2, g3, hc]) (by omega_only [g1, g2, g3, hc]))

/-- During the search a place read holds the entry's bytes. -/
theorem rd_get (hM : MemAt N m (MOf m)) {x : BitVec 64} {n : Nat} (h : Rd m x n) {d : DataMem}
    (hf : SameOutside m.dmem d (WinN N m)) {i : Nat} (hi : i < n) :
    d.get? (x + BitVec.ofNat 64 i) = m.dmem.get? (x + BitVec.ofNat 64 i) :=
  hf _ (not_inRange_of_apart h.2.2 h.2.1 hM.stk.wNw hi)

theorem rd_map (hM : MemAt N m (MOf m)) {x : BitVec 64} {n : Nat} (h : Rd m x n) {d : DataMem}
    (hf : SameOutside m.dmem d (WinN N m)) : Mapped d x n := fun i hi => by rw [rd_get hM h hf hi]; exact h.1 i hi

theorem rd_word (hM : MemAt N m (MOf m)) {x : BitVec 64} {n o : Nat} (h : Rd m x n) {d : DataMem}
    (hf : SameOutside m.dmem d (WinN N m)) (ho : o + 8 ≤ n) :
    word d (x + BitVec.ofNat 64 o) = word m.dmem (x + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by rw [← add_ofNat_add]; exact rd_get hM h hf (by omega)

theorem rd_wordN (hM : MemAt N m (MOf m)) {x : BitVec 64} {n o w : Nat} (h : Rd m x n) {d : DataMem}
    (hf : SameOutside m.dmem d (WinN N m)) (ho : o + w ≤ n) :
    wordN d (x + BitVec.ofNat 64 o) w = wordN m.dmem (x + BitVec.ofNat 64 o) w := by
  have hg : ∀ i < w, d.get? (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      m.dmem.get? (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by
    rw [← add_ofNat_add]; exact rd_get hM h hf (by omega)
  unfold wordN
  rw [loadInt_congr hg]

/-- **A byte outside the `Mem` and the extra writes** keeps its entry value through an effect from the entry. -/
theorem eff_get {d : DataMem} {M : BitVec 64} {Y : BitVec 64 → Prop} {mw : MemW} (he : MemEff m.dmem d M Y mw)
    {q : BitVec 64} (h1 : ¬InRange M 144 q) (h2 : ¬InMem m.dmem M q) (h3 : ¬Y q) (h4 : (m.dmem.get? q).isSome)
    (h5 : ¬InRange base size q) : d.get? q = m.dmem.get? q :=
  he.same q fun h => by
    rcases h with h | h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · rw [h] at h4; exact absurd h4 (by decide)
    · exact h5 h

/-- **Such a byte through a callee's effect.** -/
theorem put_get {d1 d2 : DataMem} {M : BitVec 64} {X Y : BitVec 64 → Prop} {mw1 mw2 : MemW}
    (he1 : MemEff m.dmem d1 M X mw1) (he2 : MemEff d1 d2 M Y mw2) {q : BitVec 64} (h1 : ¬InRange M 144 q)
    (h2 : ¬InMem m.dmem M q) (h3 : ¬Y q) (h4 : (m.dmem.get? q).isSome) (h5 : ¬InRange base size q)
    (hX : ¬X q) : d2.get? q = d1.get? q := by
  have e1 := eff_get he1 h1 h2 hX h4 h5
  refine he2.same q fun h => ?_
  rcases h with h | h | h | h | h
  · exact h1 h
  · rcases (effOf he1).inMem h with h | h
    · exact h2 h
    · rw [h] at h4; exact absurd h4 (by decide)
  · exact h3 h
  · rw [e1] at h; rw [h] at h4; exact absurd h4 (by decide)
  · exact h5 h

/-- A byte of a place the `put`s keep. -/
theorem kp_q (hM : MemAt N m (MOf m)) {x : BitVec 64} {n : Nat} (h : Kp m x n) {q : BitVec 64}
    (hq : InRange x n q) : ¬InRange (MOf m) 144 q ∧ ¬InMem m.dmem (MOf m) q ∧ (m.dmem.get? q).isSome ∧
      ¬InRange base size q ∧ ¬WinN N m q := by
  have hin := h.2.2.2 q hq
  obtain ⟨hk, he⟩ := inRange_eq hq
  rw [← he] at hin ⊢
  exact ⟨not_inRange_of_apart h.2.1 h.1.2.1 hM.hNw hk, hin, h.1.1 _ hk,
    not_inRange_of_apart h.2.2.1 h.1.2.1 base_nw hk, not_inRange_of_apart h.1.2.2 h.1.2.1 hM.stk.wNw hk⟩

/-- **An effect from the entry, widened** (through `memEff_trans`, so the effect's facts transfer by that lemma). -/
theorem monoX (hM : MemAt N m (MOf m)) {d : DataMem} {Y Y' : BitVec 64 → Prop} {mw : MemW}
    (h : MemEff m.dmem d (MOf m) Y mw) (hY : ∀ q, Y q → Y' q) : MemEff m.dmem d (MOf m) Y' mw :=
  memEff_trans (hM.refl (X := Y')) h hY

/-- **An effect through writes `Y` outside the `Mem`**, data memory kept (`MemAt.walk`'s proof, any `Z`: the one
place here building an effect from `Eff`). -/
theorem walkX (hM : MemAt N m (MOf m)) {d d' : DataMem} {Z : BitVec 64 → Prop} {mw : MemW}
    (he : MemEff m.dmem d (MOf m) Z mw) {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) (hY : ∀ q, Y q → Z q)
    (hYN : ∀ q, Y q → ¬Near d (MOf m) q) (hk : Kept d d') : MemEff m.dmem d' (MOf m) Z mw := by
  obtain ⟨hi', -, eD⟩ := inv_keep he.inv hf hYN hM.hNw hk
  have h2 := ((effOf he).trans (eff_keep he.inv hf hYN hY hM.hNw hk)).mem hi' (X' := Z)
    fun q h => .inr (.inr (.inl h))
  rwa [eD, he.dec] at h2

omit [AllocModel] in
/-- `(b + 2 b) << 4`. -/
theorem sh48 (b : BitVec 64) : BinOp.apply .shl .W64 (BinOp.apply .add .W64 b (BinOp.apply .mul .W64 b
    (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (48 * b.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Width.bits, Nat.reducePow, Nat.reduceMod]
  omega

omit [AllocModel] in
/-- `(b + 2 b) << 3`. -/
theorem sh24 (b : BitVec 64) : BinOp.apply .shl .W64 (BinOp.apply .add .W64 b (BinOp.apply .mul .W64 b
    (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (24 * b.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Width.bits, Nat.reducePow, Nat.reduceMod]
  omega

omit [AllocModel] in
variable [XHostV] in
/-- **A return restores the caller's registers.** -/
theorem exitR {st st' : MachineState} {S : SState} {R' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hR : R'[0]? = some (B m, 136)) (hw : WordsAt st.data.dmem (B m) (ws m))
    (hdf : st.data.df = m.df) (hFm : Mapped st.data.dmem (B m) 136)
    (hm : Match (Env.ofMachine st.data R' vars ret) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 136))
    (hpops : popsOk S 0 pops = true)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 128 8).eval (Env.ofMachine st.data R' vars ret))) :
    st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Regs m st'.data := by
  refine ⟨exit_ret (r := 0) (sz := 136) (o := 128) hR hFm (by decide)
      (hw (128, word m.dmem (rspOf m)) (by simp [ws])) hpc,
    exit_rsp hm (r := 0) hR hrsp (b136 m),
    exit_saved hm (r := 0) hR hFm hpops (fun p hp => ?_) (fun q hq hn => ?_), hm.df.trans hdf⟩
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw (80, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hw (88, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hw (96, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hw (104, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hw (112, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hw (120, reg m .rbp) (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

end

end X86.Pilot.PWit
