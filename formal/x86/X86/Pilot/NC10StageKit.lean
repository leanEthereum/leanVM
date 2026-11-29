module

public import X86.Pilot.NC10StageModel
public import X86.Pilot.NC10Entry
public import X86.Pilot.MallocKit

/-!
# `New_call_10`'s stage: what a write keeps

A step writes the frame `G` (below the return address) or a column's word. `staged`'s words keep through any bytes the
entry had (its block was fresh), a column's word through anything apart from it, the registry and `Stg` likewise.
-/

namespace X86.Pilot.NC10StageKit

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10Entry

@[expose] public section

theorem inR8 (a : BitVec 64) {b : Nat} (hb : b < 8) : InRange a 8 (a + BitVec.ofNat 64 b) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

theorem not_in {a b x : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n') (h : Apart a n b n')
    (hx : InRange a n x) : ¬InRange b n' x := by
  unfold NoWrap at ha hb
  unfold Apart at h
  rw [inRange_iff ha] at hx
  rw [inRange_iff hb]
  omega

/-- A word through a frame that misses it. -/
theorem word_keep {d d' : DataMem} {R : BitVec 64 → Prop} (hf : SameOutside d d' R) {a : BitVec 64}
    (hR : ∀ x, R x → ¬InRange a 8 x) : word d' a = word d a :=
  hf.word fun _ hb h => hR _ h (inR8 a hb)

/-- The stage's rows lie in the task's. -/
theorem sl_le {m : MachineData} {t j : Nat} (hj : j < nst m t) : 64 * j + sl m t j ≤ lenOf m t ∧ 0 < sl m t j ∧
    sl m t j ≤ 64 := by
  unfold sl
  unfold nst at hj
  omega

section
variable [AllocModel]


omit [AllocModel] in
theorem in_sub {a x : BitVec 64} {n o : Nat} (hN : NoWrap a n) (ho : o + 8 ≤ n)
    (hx : InRange (a + BitVec.ofNat 64 o) 8 x) : InRange a n x := by
  unfold NoWrap at hN
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hx
  rw [inRange_iff hN]
  omega

omit [AllocModel] in
theorem mapped_in {d : DataMem} {a x : BitVec 64} {n : Nat} (hM : Mapped d a n) (hx : InRange a n x) :
    (d.get? x).isSome := by
  have h := hM _ hx
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h

/-- A range apart from the window, the registry and every column, the entry's data memory, misses `XT`. -/
theorem xt_out {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hN : NoWrap a n)
    (hW : Apart (WB m) (WIN + 392) a n)
    (hR : Apart base size a n) (hM : Mapped m.dmem a n)
    (hC : ∀ t', InT m t' → ∀ k < nch m t', Apart (colP m t' k) (8 * colN m t' k) a n) {u : Nat} (hu : u ≤ eOf m)
    {x : BitVec 64} (hx : InRange a n x) : ¬XT m u x := by
  have b0 := base_nw (self := ‹AllocModel›)
  rintro (h | h | h | ⟨t', h1, h2, k, hk, h⟩)
  · have hw : NoWrap (WB m) (WIN + 392) := hpre.fNw
    unfold NoWrap at hw
    exact not_in hw hN hW (by unfold InRange at h ⊢; omega) hx
  · exact not_in b0 hN hR h hx
  · have h' := mapped_in hM hx
    rw [h] at h'
    exact absurd h' (by simp)
  · exact not_in (hpre.colNw t' ⟨h1, by omega⟩ k hk) hN (hC t' ⟨h1, by omega⟩ k hk) h hx


/-- Task `t`'s chunk entries keep their words. -/
theorem ch_keep {m : MachineData} (hpre : Pre m) {d : DataMem} {u : Nat} (h : SameOutside m.dmem d (XT m u))
    (hu : u ≤ eOf m) {t : Nat} (ht : InT m t) {o : Nat} (ho : o + 8 ≤ 16 * nch m t) :
    word d (chP m t + BitVec.ofNat 64 o) = word m.dmem (chP m t + BitVec.ofNat 64 o) :=
  word_keep h fun _ hx hin => xt_out hpre (hpre.chNw t ht) (hpre.fCh t ht) (hpre.rCh t ht) (hpre.chMap t ht)
    (fun t' h' k hk => hpre.colCh t' h' k hk t ht) hu (in_sub (hpre.chNw t ht) ho hin) hx

/-- The width keeps its word. -/
theorem w_keep {m : MachineData} (hpre : Pre m) {d : DataMem} {u : Nat} (h : SameOutside m.dmem d (XT m u))
    (hu : u ≤ eOf m) : word d (widthP m) = word m.dmem (widthP m) :=
  word_keep h fun _ hx hin => xt_out hpre hpre.wNw hpre.fW hpre.rW hpre.wMap (fun t' h' k hk => hpre.colW t' h' k hk)
    hu (by rw [← BitVec.add_zero (widthP m)] at hin; exact in_sub hpre.wNw (o := 0) (by decide) hin) hx

/-- The registry through a frame that misses it. -/
theorem live_keep {d d' : DataMem} {R : BitVec 64 → Prop} (hf : SameOutside d d' R)
    (hR : ∀ x, R x → ¬InRange base size x) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun i hi h => hR _ h (by
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi)

theorem _root_.X86.Pilot.NC10Model.Stg.keep {m : MachineData} {d d' : DataMem} {c p : BitVec 64} (h : Stg m d c p)
    (hk : Kept d d')
    (hl : ∀ q, live d' q = live d q) : Stg m d' c p :=
  ⟨h.ge, h.lt, fun hc => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.blk hc
    exact ⟨h1, h2, h3.of_kept hk, h4, h5, by rw [hl]; exact h6⟩⟩

theorem stg_ne {m : MachineData} {d : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0) {x : Nat}
    (hx : x < 8 * c.toNat) {q : BitVec 64} (hq : (m.dmem.get? q).isSome) : p + BitVec.ofNat 64 x ≠ q := by
  rintro rfl
  rw [(hS.blk hc).2.2.2.2.1 x hx] at hq
  exact absurd hq (by simp)

theorem stg_c {m : MachineData} {d : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hw : 0 < widthOf m) : c ≠ 0 :=
  fun h => by have := hS.ge; rw [h] at this; simp at this; omega

/-- `staged`'s word `n` through a frame of bytes the entry had. -/
theorem stg_word {m : MachineData} {d d' : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0)
    {R : BitVec 64 → Prop} (hR : ∀ q, R q → (m.dmem.get? q).isSome) (hf : SameOutside d d' R) {n : Nat}
    (hn : 8 * n + 8 ≤ 8 * c.toNat) : word d' (p + BitVec.ofNat 64 (8 * n)) = word d (p + BitVec.ofNat 64 (8 * n)) :=
  hf.word fun i hi h => stg_ne hS hc (x := 8 * n + i) (by omega) (hR _ h) (by rw [BitVec.ofNat_add, BitVec.add_assoc])

theorem Staged.keep {cv : Cv} {m : MachineData} {d d' : DataMem} {c p : BitVec 64} {t j i : Nat} (hb : BPc m)
    (ht : InT m t) (hS : Stg m d c p) (hi : i ≤ 64) {R : BitVec 64 → Prop} (hR : ∀ q, R q → (m.dmem.get? q).isSome)
    (hf : SameOutside d d' R) (h : Staged cv m t j p i d) : Staged cv m t j p i d' := fun i' hi' k hk => by
  have hw := hb.wPos
  have hn := hb.nchW t ht
  have hg := hS.ge
  have h1 : widthOf m * (i' + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h1
  exact (stg_word hS (stg_c hS hw) hR hf (n := widthOf m * i' + k) (by omega)).trans (h i' hi' k hk)

omit [AllocModel] in
theorem mem_app {α : Type} {l a b : List α} (h : ∀ x ∈ a, x ∈ b) : ∀ x ∈ l ++ a, x ∈ l ++ b := fun x hx =>
  (List.mem_append.mp hx).elim (List.mem_append_left _) fun h' => List.mem_append_right _ (h x h')

/-- The places as numbers: the window `WB`, the frame `G`, the return address. -/
theorem geoN {m : MachineData} (hpre : Pre m) :
    (WB m).toNat + WIN = (G m).toNat ∧ (G m).toNat + 392 ≤ 2 ^ 64 ∧ (WB m).toNat + (WIN + 392) ≤ 2 ^ 64 := by
  obtain ⟨-, g1, g2⟩ := geo hpre
  have h := hpre.fNw
  unfold NoWrap at h
  exact ⟨g1, g2, h⟩

/-- A range apart from the window is apart from the frame. -/
theorem g_apart {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : Apart (WB m) (WIN + 392) a n) :
    (G m).toNat + 392 ≤ a.toNat ∨ a.toNat + n ≤ (G m).toNat := by
  obtain ⟨g1, -, -⟩ := geoN hpre
  unfold Apart at h
  omega_only [h, g1]

/-- The frame below the return address: bytes the entry had. -/
theorem g_some {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (G m) 384 q) :
    (m.dmem.get? q).isSome := by
  obtain ⟨g1, g2, -⟩ := geoN hpre
  have h' := (inRange_iff (by omega_only [g2])).mp h
  have e : q = G m + BitVec.ofNat 64 (q.toNat - (G m).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega_only [h', g2])]
    omega_only [h']
  rw [e]
  exact (frame_ok hpre).1 _ (by omega_only [h'])

/-- The frame misses the registry. -/
theorem g_reg {m : MachineData} (hpre : Pre m) {x : BitVec 64} (h : InRange (G m) 384 x) : ¬InRange base size x := by
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have b0 := base_nw (self := ‹AllocModel›)
  have a := hpre.fR
  unfold NoWrap at b0
  unfold Apart at a
  rw [inRange_iff (by omega_only [g2])] at h
  rw [inRange_iff b0]
  omega_only [h, a, g1]

/-- The frame misses task `t`'s column `k`. -/
theorem g_col {m : MachineData} (hpre : Pre m) {t k : Nat} (ht : InT m t) (hk : k < nch m t) {i : Nat}
    (hi : i < colN m t k) {x : BitVec 64} (h : InRange (G m) 384 x) :
    ¬InRange (colP m t k + BitVec.ofNat 64 (8 * i)) 8 x := by
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have a := hpre.fCol t ht k hk
  have n := hpre.colNw t ht k hk
  unfold NoWrap at n
  unfold Apart at a
  rw [inRange_iff (by omega_only [g2])] at h
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [n, hi])]; omega_only [n, hi]),
    toNat_add_ofNat _ _ (by omega_only [n, hi])]
  omega_only [h, a, g1, n, hi]

/-- A step that writes the frame below the return address: `XT`, the registry, `Stg`, the columns, `staged`. -/
theorem frame_G {m : MachineData} (hpre : Pre m) {d d' : DataMem} {u : Nat} (h : SameOutside m.dmem d (XT m u))
    (hf : SameOutside d d' (InRange (G m) 384)) : SameOutside m.dmem d' (XT m u) :=
  (h.trans hf).mono fun _ h => h.elim id (g_xt hpre)

theorem done_G {cv : Cv} {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hf : SameOutside d d' (InRange (G m) 384))
    {t r : Nat} (ht : InT m t) (h : DoneR cv m t r d) : DoneR cv m t r d' := fun k hk i hi hl =>
  (word_keep hf fun _ hx => g_col hpre ht hk (by have := hpre.colLen t ht k hk; omega) hx).trans (h k hk i hi hl)

theorem cols_G {cv : Cv} {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hf : SameOutside d d' (InRange (G m) 384))
    {t j q : Nat} (ht : InT m t) (hj : 64 * j + sl m t j ≤ lenOf m t) (hq : q ≤ nch m t)
    (h : ColsW cv m t j q d) : ColsW cv m t j q d' := fun k hk i hi =>
  (word_keep hf fun _ hx => g_col hpre ht (by omega) (by have := hpre.colLen t ht k (by omega); omega) hx).trans
    (h k hk i hi)

theorem coli_G {cv : Cv} {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hf : SameOutside d d' (InRange (G m) 384))
    {t j q i : Nat} (ht : InT m t) (hj : 64 * j + sl m t j ≤ lenOf m t) (hq : q < nch m t) (hi : i ≤ sl m t j)
    (h : ColI cv m t j q i d) : ColI cv m t j q i d' := fun i' hi' =>
  (word_keep hf fun _ hx => g_col hpre ht hq (by have := hpre.colLen t ht q hq; omega) hx).trans (h i' hi')

/-- `Base` through a frame write, given the new RSP and RBP. -/
theorem _root_.X86.Pilot.NC10StageModel.Base.step {cv : Cv} {m : MachineData} (hpre : Pre m) {t j : Nat}
    {c p : BitVec 64} {st st' : MachineState}
    (h : Base cv m t j c p st) (hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 384))
    (hk : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = G m + BitVec.ofNat 64 8)
    (hbp : reg st'.data .rbp = chE m t) : Base cv m t j c p st' :=
  ⟨h.lo, h.hi, h.jlt, hsp, hbp, h.stg.keep hk (live_keep hf fun _ => g_reg hpre), frame_G hpre h.frame hf,
    fun t' h1 h2 => done_G hpre hf ⟨h1, by have := h.hi; omega⟩ (h.done t' h1 h2),
    done_G hpre hf ⟨h.lo, h.hi⟩ h.cur⟩

end

end

end X86.Pilot.NC10StageKit
