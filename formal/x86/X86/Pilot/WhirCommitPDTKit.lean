module

public import X86.Pilot.WhirCommitPDTDefs
public import X86.Pilot.WhirCommitPDMTDefs

/-!
# `commit_words`: `TQ` and `TB` through a change

`NotTQ`: a byte off what `TQ` reads (its frame words, the leaves, the rows). `TQ.keep`, `TB.keep`: through a change
in `Xf` and off them, the caller's words and the live blocks kept. Where such bytes come from: a walk's region-0
ranges (`notTQ_lim`, decided by `limW`), a callee's `LoW` bytes (`notTQ_lo`), a block allocated in this run apart from
the leaves and the rows (`notTQ_blk`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- `MFix2`'s frame words. -/
def mfO2 (o : Nat) : Prop :=
  o = 1064 ∨ o = 1072 ∨ o = 176 ∨ o = 184 ∨ o = 272 ∨ o = 288 ∨ o = 112 ∨ o = 120 ∨ o = 128 ∨ o = 136 ∨
    (864 ≤ o ∧ o < 1064)

/-- The frame words `TQ0` reads below the hasher's state. -/
def tq0W : List Nat := [176, 184, 272, 288, 112, 120, 128, 136, 192, 280, 200]

/-- The frame words `TQ` reads below the hasher's state: `TQ0`'s and the constants. -/
def tqW : List Nat := tq0W ++ [56, 168, 264, 320, 48, 72, 208, 304, 312]

/-- The frame words `l`, `MFix2`'s two words above it and the hasher's state. -/
def wO (l : List Nat) (o : Nat) : Prop := o ∈ l ∨ o = 1064 ∨ o = 1072 ∨ (864 ≤ o ∧ o < 1064)

/-- `TQ`'s frame words. -/
abbrev tqO := wO tqW

theorem wO_le {l : List Nat} (hl : l.all (fun o => decide (o + 8 ≤ 864)) = true) {o : Nat} (h : wO l o) :
    o + 8 ≤ 1152 := by
  rcases h with h | h | h | h
  · have := List.all_eq_true.mp hl o h; simp only [decide_eq_true_eq] at this; omega
  · omega
  · omega
  · omega

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- A block through a change that keeps data memory and the registry's entries off the freed bytes `Rf`. -/
theorem Blk.keepR {d0 d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Blk d0 d p n) {Rf : BitVec 64 → Prop}
    (hk : ∀ x, ¬Rf x → (d.get? x).isSome → (d'.get? x).isSome)
    (hlv : ∀ x, ¬Rf x → (d.get? x).isSome → live d' x = live d x) (hR : ∀ i < n, ¬Rf (p + BitVec.ofNat 64 i))
    (hn : 0 < n) : Blk d0 d' p n := by
  have hm0 := h.map 0 hn
  have hr0 := hR 0 hn
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm0 hr0
  exact ⟨h.ne, h.nw, fun i hi => hk _ (hR i hi) (h.map i hi), h.rg, h.fresh, (hlv _ hr0 hm0).trans h.lv⟩

omit [XHostV] in
/-- **`MFix2` through a change** off its frame words, the leaves and the rows' block, data memory and the registry's
entries kept off the freed bytes `Rf`. -/
theorem MFix2.keepR {m : MachineData} {d d' : DataMem} (h : MFix2 m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) {Rf : BitVec 64 → Prop} (hk : ∀ x, ¬Rf x → (d.get? x).isSome → (d'.get? x).isSome)
    (hlv : ∀ x, ¬Rf x → (d.get? x).isSome → live d' x = live d x)
    (hw : ∀ o, mfO2 o → ∀ j < 8, ¬X (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hb : ∀ i < 32 * 2 ^ (argsOf m).ld, ¬X (fw m d 176 + BitVec.ofNat 64 i))
    (hr : (fw m d 112).toNat ≠ 0 → ∀ i < 8 * (fw m d 112).toNat, ¬X (fw m d 120 + BitVec.ofNat 64 i))
    (hbR : ∀ i < 32 * 2 ^ (argsOf m).ld, ¬Rf (fw m d 176 + BitVec.ofNat 64 i))
    (hrR : (fw m d 112).toNat ≠ 0 → ∀ i < 8 * (fw m d 112).toNat, ¬Rf (fw m d 120 + BitVec.ofNat 64 i)) :
    MFix2 m d' := by
  have e : ∀ o, mfO2 o → fw m d' o = fw m d o := fun o ho => fw_keep hf (hw o ho)
  have hbk := h.lb
  have e176 := e 176 (by unfold mfO2; omega)
  have e120 := e 120 (by unfold mfO2; omega)
  have e112 := e 112 (by unfold mfO2; omega)
  refine ⟨fun l hl => ?_, ?_, ?_, ?_, fun t ht j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h0 => ?_,
    fun h0 => ?_, fun i hi => ?_⟩
  · rw [e _ (by unfold mfO2; omega)]; exact h.hs l hl
  · rw [e _ (by unfold mfO2; omega)]; exact h.rb
  · rw [e _ (by unfold mfO2; omega)]; exact h.im
  · rw [e176]
    exact hbk.keepR hk hlv hbR (by have := Nat.two_pow_pos (argsOf m).ld; omega)
  · rw [e176, ← h.lz t ht j hj]
    refine hf.word fun i hi hx => hb (32 * t + 8 * j + i) ?_ ?_
    · have : 32 * t + 32 ≤ 32 * 2 ^ (argsOf m).ld := by omega
      omega
    · simpa only [add_ofNat_add] using hx
  · rw [e _ (by unfold mfO2; omega)]; exact h.ln
  · rw [e _ (by unfold mfO2; omega)]; exact h.lw
  · rw [e _ (by unfold mfO2; omega)]; exact h.ha
  · rw [e112]; exact h.rc
  · rw [e112]; exact h.cb
  · rw [e _ (by unfold mfO2; omega)]; exact h.rl
  · rw [e _ (by unfold mfO2; omega)]; exact h.dm
  · rw [e120, e112]
    have h0' : (fw m d 112).toNat ≠ 0 := by rwa [e112] at h0
    exact (h.rbk h0').keepR hk hlv (hrR h0') (by omega)
  · rw [e120, e176, e112]; exact h.ap (by rwa [e112] at h0)
  · rw [e120]
    intro j h1 h2
    rw [← h.rows i hi j h1 h2]
    have h0 : (fw m d 112).toNat ≠ 0 := by
      have := rowAt_succ (dim := (argsOf m).ld) (i := i) hi
      have := rowAt_mono (dim := (argsOf m).ld) (i := i + 1) (by omega)
      have := rowAt_dim (argsOf m).ld
      have := h.rc
      omega
    refine hf.word fun q hq hx => hr h0 (8 * (rowAt (argsOf m).ld i + (j - i - 1)) + q) ?_
      (by simpa only [add_ofNat_add] using hx)
    have := rowAt_succ (dim := (argsOf m).ld) (i := i) hi
    have := rowAt_mono (dim := (argsOf m).ld) (i := i + 1) (by omega)
    have := rowAt_dim (argsOf m).ld
    have := h.rc
    omega

omit [XHostV] in
theorem MFix2.keep {m : MachineData} {d d' : DataMem} (h : MFix2 m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hk : Kept d d') (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q)
    (hw : ∀ o, mfO2 o → ∀ j < 8, ¬X (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hb : ∀ i < 32 * 2 ^ (argsOf m).ld, ¬X (fw m d 176 + BitVec.ofNat 64 i))
    (hr : (fw m d 112).toNat ≠ 0 → ∀ i < 8 * (fw m d 112).toNat, ¬X (fw m d 120 + BitVec.ofNat 64 i)) :
    MFix2 m d' :=
  h.keepR hf (Rf := fun _ => False) (fun x _ hx => hk x hx) (fun x _ hx => hlv x hx) hw hb hr (fun _ _ h => h)
    fun _ _ _ h => h

/-- **A byte off frame words `l`**, the leaves, the rows' block. -/
structure NotW (l : List Nat) (m : MachineData) (d : DataMem) (x : BitVec 64) : Prop where
  fws : ∀ o, wO l o → ¬((B0 m).toNat + 16 + o ≤ x.toNat ∧ x.toNat < (B0 m).toNat + 16 + o + 8)
  lb : ¬InRange (fw m d 176) (32 * 2 ^ (argsOf m).ld) x
  rb : (fw m d 112).toNat ≠ 0 → ¬InRange (fw m d 120) (8 * (fw m d 112).toNat) x

/-- A byte off what `TQ` reads. -/
abbrev NotTQ := NotW tqW

omit [XHostV] [AllocModel] in
theorem NotW.sub {l l' : List Nat} {m : MachineData} {d : DataMem} {x : BitVec 64} (h : NotW l m d x)
    (hs : ∀ o ∈ l', o ∈ l) : NotW l' m d x :=
  ⟨fun o ho => h.fws o (ho.elim (fun h' => .inl (hs o h')) .inr), h.lb, h.rb⟩

omit [XHostV] [AllocModel] in
theorem NotTQ.tq0 {m : MachineData} {d : DataMem} {x : BitVec 64} (h : NotTQ m d x) : NotW tq0W m d x :=
  h.sub fun _ ho => List.mem_append_left _ ho

/-- **`TQ` through a change** in `Xf`, off what it reads, the caller's words and the live blocks kept. -/
theorem TQ0.keepR {SX : Nat} {m : MachineData} {p : BitVec 64} {d d' : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : TQ0 SX m p d) (hcf : CallFrame m (G m) (ws m) d') {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) {Rf : BitVec 64 → Prop}
    (hk : ∀ x, ¬Rf x → (d.dmem.get? x).isSome → (d'.dmem.get? x).isSome)
    (hlv : ∀ x, ¬Rf x → (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x)
    (hRm : ∀ x, Rf x → m.dmem.get? x = none) (hpR : ∀ i < 32768 * (argsOf m).items, ¬Rf (p + BitVec.ofNat 64 i))
    (hbR : ∀ i < 32 * 2 ^ (argsOf m).ld, ¬Rf (fw m d.dmem 176 + BitVec.ofNat 64 i))
    (hrR : (fw m d.dmem 112).toNat ≠ 0 → ∀ i < 8 * (fw m d.dmem 112).toNat, ¬Rf (fw m d.dmem 120 + BitVec.ofNat 64 i))
    (hX : ∀ x, X x → Xf SX m x ∧ NotW tq0W m d.dmem x) (hrg : RegInv d.dmem → RegInv d'.dmem) :
    TQ0 SX m p d' := by
  obtain ⟨-, hBn⟩ := frame_ok hpre hSX (Kept.refl _)
  have fK : ∀ o, wO tq0W o → fw m d'.dmem o = fw m d.dmem o := fun o ho => by
    have hol : o + 8 ≤ 1152 := wO_le (by decide) ho
    exact hf.word fun j hj hx => (hX _ hx).2.fws o ho (by rw [frame_word_nat hBn hol hj]; omega)
  have tq : ∀ o, o ∈ tq0W → wO tq0W o := fun o h => .inl h
  have e176 := fK 176 (tq _ (by simp [tq0W]))
  have e112 := fK 112 (tq _ (by simp [tq0W]))
  have e120 := fK 120 (tq _ (by simp [tq0W]))
  have hfx := h.fx
  have hcb := h.cb
  have cn := cwN hpre
  refine ⟨⟨hcf, (hfx.fr.trans hf).mono fun x hx => hx.elim id fun hx => (hX x hx).1,
    fun x hx => (hlv x (fun hr => by rw [hRm x hr] at hx; exact absurd hx (by decide))
      (hfx.cf.kept x hx)).trans (hfx.lv x hx), ?_, ?_, fun r => hrg (hfx.rg r)⟩, ?_, ?_, ⟨?_, ?_, fun h0 => ?_⟩⟩
  · rw [fK 192 (tq _ (by simp [tq0W]))]; exact hfx.w192
  · rw [fK 280 (tq _ (by simp [tq0W]))]; exact hfx.w280
  · refine h.mf.keepR hf hk hlv (fun o ho j hj hx => ?_) (fun i hi hx => (hX _ hx).2.lb ?_)
      (fun h0 i hi hx => (hX _ hx).2.rb h0 ?_) hbR hrR
    · have hq : wO tq0W o := by
        unfold wO; unfold mfO2 at ho
        rcases ho with h | h | h | h | h | h | h | h | h | h | h
        all_goals first | (subst h; simp [tq0W]) | exact .inr (.inr (.inr h))
      have hol : o + 8 ≤ 1152 := by unfold mfO2 at ho; omega
      exact (hX _ hx).2.fws o hq (by rw [frame_word_nat hBn hol hj]; omega)
    · exact inRange_add h.mf.lb.nw hi
    · exact inRange_add (h.mf.rbk h0).nw hi
  · rw [fK 200 (tq _ (by simp [tq0W]))]; exact h.nl
  · exact hcb.db.keepR hk hlv hpR (by have := cn.c0; have := cn.it; omega)
  · rw [e176]; exact hcb.aL
  · rw [e112] at h0; rw [e120, e112]; exact hcb.aR h0

/-- **`TQ0` through a change** in `Xf`, off what it reads, the caller's words and the live blocks kept. -/
theorem TQ0.keep {SX : Nat} {m : MachineData} {p : BitVec 64} {d d' : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX)
    (h : TQ0 SX m p d) (hcf : CallFrame m (G m) (ws m) d') {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hk : Kept d.dmem d'.dmem) (hlv : ∀ x, (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x)
    (hX : ∀ x, X x → Xf SX m x ∧ NotW tq0W m d.dmem x) (hrg : RegInv d.dmem → RegInv d'.dmem) : TQ0 SX m p d' :=
  h.keepR hpre hSX hcf hf (Rf := fun _ => False) (fun x _ hx => hk x hx) (fun x _ hx => hlv x hx) (fun _ h => h.elim)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ h => h) hX hrg

/-- `top_layers`' constants through a change off `TQ`'s frame words. -/
theorem tt_keep {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) {d d' : DataMem}
    (htt : WordsAt d (B0 m) (tT m)) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ x, X x → NotTQ m d x) :
    WordsAt d' (B0 m) (tT m) := by
  obtain ⟨-, hBn⟩ := frame_ok hpre hSX (Kept.refl _)
  have tq : ∀ o, o ∈ tqW → tqO o := fun o h => .inl h
  refine htt.keep hf fun e he j hj hx => ?_
  simp only [tT, tT0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  have key : ∀ o, tqO o → e.1 = o + 16 → False := fun o ho h1 => by
    have hol : o + 8 ≤ 1152 := wO_le (by decide) ho
    refine (hX _ hx).fws o ho ?_
    rw [← add_ofNat_add, frame_nat hBn (by omega), h1]
    omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 56 (tq _ (by simp [tqW, tq0W])) rfl
  · exact key 168 (tq _ (by simp [tqW, tq0W])) rfl
  · exact key 264 (tq _ (by simp [tqW, tq0W])) rfl
  · exact key 320 (tq _ (by simp [tqW, tq0W])) rfl
  · exact key 48 (tq _ (by simp [tqW, tq0W])) rfl
  · exact key 208 (tq _ (by simp [tqW, tq0W])) rfl
  · exact key 304 (tq _ (by simp [tqW, tq0W])) rfl
  · exact key 312 (tq _ (by simp [tqW, tq0W])) rfl
  · exact key 200 (tq _ (by simp [tqW, tq0W])) rfl
  · exact key 72 (tq _ (by simp [tqW, tq0W])) rfl


/-- **`TQ` through a change** in `Xf`, off what it reads, the caller's words and the live blocks kept. -/
theorem TQ.keep {SX : Nat} {m : MachineData} {p : BitVec 64} {d d' : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX)
    (h : TQ SX m p d) (hcf : CallFrame m (G m) (ws m) d') {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hk : Kept d.dmem d'.dmem) (hlv : ∀ x, (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x)
    (hX : ∀ x, X x → Xf SX m x ∧ NotTQ m d.dmem x) (hrg : RegInv d.dmem → RegInv d'.dmem) : TQ SX m p d' :=
  ⟨h.toTQ0.keep hpre hSX hcf hf hk hlv (fun x hx => ⟨(hX x hx).1, (hX x hx).2.tq0⟩) hrg,
    tt_keep hpre hSX h.tt hf fun x hx => (hX x hx).2, h.sl⟩

/-- The frame words `TQ` reads through a change off them. -/
theorem tq_fw {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) {l : List Nat}
    (hl : l.all (fun o => decide (o + 8 ≤ 864)) = true) {d d' : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ x, X x → NotW l m d x) {o : Nat} (ho : wO l o) : fw m d' o = fw m d o := by
  obtain ⟨-, hBn⟩ := frame_ok hpre hSX (Kept.refl _)
  have hol : o + 8 ≤ 1152 := wO_le hl ho
  exact hf.word fun j hj hx => (hX _ hx).fws o ho (by rw [frame_word_nat hBn hol hj]; omega)

/-- **`TB` through a change** in `Xf`, off what `TQ` reads, the caller's words and the live blocks kept. -/
theorem TB.keep {SX : Nat} {m : MachineData} {p q : BitVec 64} {d d' : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : TB SX m p q d) (hcf : CallFrame m (G m) (ws m) d') {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hk : Kept d.dmem d'.dmem)
    (hlv : ∀ x, (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x)
    (hX : ∀ x, X x → Xf SX m x ∧ NotTQ m d.dmem x) (hrg : RegInv d.dmem → RegInv d'.dmem) : TB SX m p q d' := by
  have e : ∀ o, o ∈ tqW → fw m d'.dmem o = fw m d.dmem o := fun o ho =>
    tq_fw hpre hSX (by decide) hf (fun x hx => (hX x hx).2) (.inl ho)
  have hqb := h.qb
  have hm0 := hqb.map 0 (by have := h.rc0; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm0
  refine ⟨h.toTQ.keep hpre hSX hcf hf hk hlv hX hrg, h.rc0, hqb.keep hk (hlv _ hm0), h.qp, ?_, fun h0 => ?_⟩
  · rw [e 176 (by simp [tqW, tq0W])]; exact h.qL
  · rw [e 112 (by simp [tqW, tq0W])] at h0; rw [e 120 (by simp [tqW, tq0W]), e 112 (by simp [tqW, tq0W])]; exact h.qR h0

/-- Region-0 ranges below the hasher's state, off frame words `l`. -/
def limW (l : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => decide (p.2.2 ≤ 880) && l.all fun o => decide (p.2.2 ≤ o + 16) || decide (o + 24 ≤ p.2.1)

/-- **A walk's region-0 byte** is in `Xf` and off what `TQ` reads. -/
theorem notTQ_lim {SX : Nat} {m : MachineData} {d : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX)
    (h : MFix2 m d.dmem) {l : List Nat} {lim : List (Nat × Nat × Nat)} (hl : limW l lim = true) {x : BitVec 64}
    (hx : ∃ r ∈ lim, (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) :
    Xf SX m x ∧ NotW l m d.dmem x := by
  have g := geo hpre hSX
  obtain ⟨r, hr, h1, h2⟩ := hx
  have hall := List.all_eq_true.mp hl r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hall
  have blkX : ∀ (a : BitVec 64) (n : Nat), Blk m.dmem d.dmem a n → 0 < n → ¬InRange a n x := fun a n hb hn hi => by
    have ho := blk_out hpre hb hn
    have hnw := hb.nw
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at hi
    omega_only [hi, ho, h1, h2, hall.1, g.hB, g.hW, g.sp, hSX]
  refine ⟨xf_of_fr hpre hSX (by omega) (by omega), fun o ho hx => ?_, blkX _ _ h.lb
    (by have := Nat.two_pow_pos (argsOf m).ld; omega), fun h0 => blkX _ _ (h.rbk h0) (by omega)⟩
  rcases ho with ho | ho | ho | ho
  · have := hall.2 o ho
    omega
  · omega
  · omega
  · omega

/-- **A callee's `LoW` byte** is in `Xf` and off what `TQ` reads. -/
theorem notTQ_lo {SX : Nat} {m : MachineData} {d : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX)
    (hk : Kept m.dmem d.dmem) (h : MFix2 m d.dmem) {l : List Nat} (hl8 : l.all (fun o => decide (o + 8 ≤ 864)) = true)
    {x : BitVec 64} (hx : LoW SX m d.dmem x) : Xf SX m x ∧ NotW l m d.dmem x := by
  obtain ⟨-, hBn⟩ := frame_ok hpre hSX hk
  refine ⟨lo_xf hpre hSX hk hx, fun o ho hx' => ?_, fun hi => ?_, fun h0 hi => ?_⟩
  · have hol : o + 8 ≤ 1152 := wO_le hl8 ho
    have hj : x.toNat - ((B0 m).toNat + 16 + o) < 8 := by omega
    have := lo_fw hpre hSX hk hol _ hj
    rw [show G m + BitVec.ofNat 64 o + BitVec.ofNat 64 (x.toNat - ((B0 m).toNat + 16 + o)) = x by
      apply BitVec.eq_of_toNat_eq; rw [frame_word_nat hBn hol hj]; omega] at this
    exact this hx
  · have hb := h.lb
    have hnw := hb.nw
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at hi
    have := lo_blk hpre hSX hb (by have := Nat.two_pow_pos (argsOf m).ld; omega) (x.toNat - (fw m d.dmem 176).toNat)
      (by omega)
    rw [show fw m d.dmem 176 + BitVec.ofNat 64 (x.toNat - (fw m d.dmem 176).toNat) = x by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
    exact this hx
  · have hb := h.rbk h0
    have hnw := hb.nw
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at hi
    have := lo_blk hpre hSX hb (by omega) (x.toNat - (fw m d.dmem 120).toNat) (by omega)
    rw [show fw m d.dmem 120 + BitVec.ofNat 64 (x.toNat - (fw m d.dmem 120).toNat) = x by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
    exact this hx

/-- **A byte of a block of this run** apart from the leaves and the rows is in `Xf` and off what `TQ` reads. -/
theorem notTQ_blk {SX : Nat} {m : MachineData} {d : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX)
    (h : MFix2 m d.dmem) {l : List Nat} (hl8 : l.all (fun o => decide (o + 8 ≤ 864)) = true) {a : BitVec 64} {n : Nat}
    (hb : Blk m.dmem d.dmem a n)
    (hL : Apart a n (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld))
    (hR : (fw m d.dmem 112).toNat ≠ 0 → Apart a n (fw m d.dmem 120) (8 * (fw m d.dmem 112).toNat))
    {x : BitVec 64} (hx : InRange a n x) : Xf SX m x ∧ NotW l m d.dmem x := by
  have g := geo hpre hSX
  have hnw := hb.nw
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hx
  have hn : 0 < n := by omega
  have ho := blk_out hpre hb hn
  have hfr : m.dmem.get? x = none := by
    have := hb.fresh (x.toNat - a.toNat) (by omega)
    rwa [show a + BitVec.ofNat 64 (x.toNat - a.toNat) = x by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  refine ⟨.inr (.inr hfr), fun o ho' hx' => ?_, fun hi => ?_, fun h0 hi => ?_⟩
  · have hol : o + 8 ≤ 1152 := wO_le hl8 ho'
    omega_only [hx', ho, hx, hol, g.hB, g.hW, g.sp, hSX]
  · have hl := h.lb
    have hlw := hl.nw
    unfold NoWrap at hlw
    unfold Apart at hL
    rw [inRange_iff hlw] at hi
    omega
  · have hl := h.rbk h0
    have hlw := hl.nw
    have hR' := hR h0
    unfold NoWrap at hlw
    unfold Apart at hR'
    rw [inRange_iff hlw] at hi
    omega

end

end

end X86.Pilot.WhirCommit
