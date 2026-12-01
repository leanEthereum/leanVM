module

public import X86.Pilot.WhirCommitPDMDefs
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Pilot.WhirCommitWalks
public import X86.Code.F.Whir_commit_words_41efdcb8
public import X86.Sym
public import X86.Pilot.WhirCommitPDSDefs
public import X86.Pilot.WhirCommitPDWalks
public import X86.Sym.Div
public import X86.Pilot.WhirCommitPDKit
public import X86.Pilot.WhirCommitPBKit
public import X86.Pilot.AllocZeroed

/-!
# `commit_words`: the cuts of a turn of the tree's loop

`LvAt n`: `M538`'s memory facts with `n` levels. `NotLv`: a byte off every word and block `LvAt` reads;
`LvAt.keep`: `LvAt` through a change in `Xf` and off them. The turn's cuts, with level `n`'s parents (`Par`: the
block of `from_elem` at `G + 112`, apart from the levels): `F549` (back from `from_elem`), `D564` (back from
`dispatch`, the parents written), `P569` (room for the push). `mturn_of`: `MTurnOk` from the four steps.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **`M538`'s memory facts** with `n` levels. -/
structure LvAt (SX : Nat) (m : MachineData) (n : Nat) (d : MachineData) : Prop where
  fx : Fx2 SX m d
  n1 : 1 ≤ n
  nle : n ≤ (argsOf m).ld + 1
  cap : n ≤ (fw m d.dmem 16).toNat
  cb : 24 * (fw m d.dmem 16).toNat < 2 ^ 63
  lb : Blk m.dmem d.dmem (fw m d.dmem 24) (24 * (fw m d.dmem 16).toNat)
  len : fw m d.dmem 32 = BitVec.ofNat 64 n
  lv : ∀ t < n, LevelAt (argsOf m) m.dmem d.dmem (fw m d.dmem 24) t
  apL : ∀ t < n, Apart (fw m d.dmem 24) (24 * (fw m d.dmem 16).toNat)
    (lvP d.dmem (fw m d.dmem 24) t) (32 * 2 ^ ((argsOf m).ld - t))
  apP : ∀ t u, t < u → u < n → Apart (lvP d.dmem (fw m d.dmem 24) t) (32 * 2 ^ ((argsOf m).ld - t))
    (lvP d.dmem (fw m d.dmem 24) u) (32 * 2 ^ ((argsOf m).ld - u))
  lt : ∀ t < n, (lvP d.dmem (fw m d.dmem 24) t).toNat + 32 * 2 ^ ((argsOf m).ld - t) < 2 ^ 64
  ci : fw m d.dmem 96 = BitVec.ofNat 64 (argsOf m).items
  cl : fw m d.dmem 88 = BitVec.ofNat 64 (argsOf m).cwLen
  cB : Blk m.dmem d.dmem (fw m d.dmem 40) (8 * (argsOf m).cwCap)
  cw : ∀ i < (argsOf m).cwLen, word d.dmem (fw m d.dmem 40 + BitVec.ofNat 64 (8 * i)) = (argsOf m).cwM i
  apC : Apart (fw m d.dmem 40) (8 * (argsOf m).cwCap) (fw m d.dmem 24) (24 * (fw m d.dmem 16).toNat)
  apCL : ∀ t < n, Apart (fw m d.dmem 40) (8 * (argsOf m).cwCap) (lvP d.dmem (fw m d.dmem 24) t)
    (32 * 2 ^ ((argsOf m).ld - t))
  lw : fw m d.dmem 272 = reg m .r8

theorem M538.lvAt {SX k n : Nat} {m : MachineData} {st : MachineState} (h : M538 SX k m n st) :
    LvAt SX m n st.data :=
  ⟨h.fx, h.n1, h.nle, h.cap, h.cb, h.lb, h.len, h.lv, h.apL, h.apP, h.lt, h.ci, h.cl, h.cB, h.cw, h.apC, h.apCL, h.lw⟩

/-- The frame words `LvAt` reads. -/
def lvW : List Nat := [16, 24, 32, 40, 88, 96, 192, 272, 280]

/-- **A byte off what `LvAt` reads**: the frame words, the levels' block, their blocks, the codeword's block. -/
structure NotLv (SX : Nat) (m : MachineData) (n : Nat) (d : DataMem) (q : BitVec 64) : Prop where
  fws : ∀ o ∈ lvW, ¬((B0 m).toNat + 16 + o ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 16 + o + 8)
  lb : ¬InRange (fw m d 24) (24 * (fw m d 16).toNat) q
  lvb : ∀ t < n, ¬InRange (lvP d (fw m d 24) t) (32 * 2 ^ ((argsOf m).ld - t)) q
  cb : ¬InRange (fw m d 40) (8 * (argsOf m).cwCap) q

omit [XHostV] in
/-- A block through a change that keeps it data memory and its registry entry. -/
theorem Blk.keep {d0 d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Blk d0 d p n) (hk : Kept d d')
    (hl : live d' p = live d p) : Blk d0 d' p n :=
  ⟨h.ne, h.nw, h.map.of_kept hk, h.rg, h.fresh, hl.trans h.lv⟩

omit [XHostV] in
/-- **A level through a change** off its header and block, its registry entry kept. -/
theorem LevelAt.keepL {a : Args} {d0 d d' : DataMem} {lp : BitVec 64} {k : Nat} (h : LevelAt a d0 d lp k)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : live d' (word d (lp + BitVec.ofNat 64 (24 * k + 8))) = live d (word d (lp + BitVec.ofNat 64 (24 * k + 8))))
    (h1 : ∀ i < 24, ¬X (lp + BitVec.ofNat 64 (24 * k + i)))
    (h2 : ∀ i < 32 * 2 ^ (a.ld - k), ¬X (word d (lp + BitVec.ofNat 64 (24 * k + 8)) + BitVec.ofNat 64 i)) :
    LevelAt a d0 d' lp k := by
  have hw : ∀ o, o + 8 ≤ 24 →
      word d' (lp + BitVec.ofNat 64 (24 * k + o)) = word d (lp + BitVec.ofNat 64 (24 * k + o)) :=
    fun o ho => hf.word fun j hj hx => h1 (o + j) (by omega) (by rwa [← add_ofNat_add, Nat.add_assoc] at hx)
  have hp : word d' (lp + BitVec.ofNat 64 (24 * k + 8)) = word d (lp + BitVec.ofNat 64 (24 * k + 8)) :=
    hw 8 (by omega)
  refine ⟨?_, ?_, ?_, fun t ht j hj => ?_⟩
  · rw [show 24 * k = 24 * k + 0 from rfl, hw 0 (by omega)]; exact h.cap
  · rw [hw 16 (by omega)]; exact h.len
  · rw [hp]; exact h.blk.keep hk hlv
  · rw [hp, ← h.nodes t ht j hj]
    refine hf.word fun i hi hx => h2 (32 * t + 8 * j + i) ?_ (by rwa [← add_ofNat_add] at hx)
    have : 32 * t + 32 ≤ 32 * 2 ^ (a.ld - k) := by omega
    omega

omit [XHostV] [AllocModel] in
/-- A word of a block through a change off it. -/
theorem blk_word {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {p : BitVec 64} {N o : Nat}
    (hn : NoWrap p N) (ho : o + 8 ≤ N) (hX : ∀ q, X q → ¬InRange p N q) :
    word d' (p + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => hX _ hx (by rw [← add_ofNat_add]; exact inRange_add hn (by omega))

/-- **`LvAt` through a change** in `Xf`, off what it reads, the caller's words and the live blocks kept. -/
theorem LvAt.keep {SX n : Nat} {m d d' : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LvAt SX m n d)
    (hcf : CallFrame m (G m) (ws m) d') {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hk : Kept d.dmem d'.dmem) (hlv : ∀ q, (d.dmem.get? q).isSome → live d'.dmem q = live d.dmem q)
    (hX : ∀ q, X q → Xf SX m q ∧ NotLv SX m n d.dmem q) (hrg : RegInv d.dmem → RegInv d'.dmem) : LvAt SX m n d' := by
  obtain ⟨-, hBn⟩ := frame_ok hpre hSX (Kept.refl _)
  have fK : ∀ o ∈ lvW, fw m d'.dmem o = fw m d.dmem o := fun o ho => by
    have hol : o + 8 ≤ 1152 := by simp only [lvW, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    exact hf.word fun j hj hx => (hX _ hx).2.fws o ho (by rw [frame_word_nat hBn hol hj]; omega)
  have h16 := fK 16 (by simp [lvW])
  have h24 := fK 24 (by simp [lvW])
  have h40 := fK 40 (by simp [lvW])
  have hlb := h.lb
  have hcB := h.cB
  have hc0 : 0 < 24 * (fw m d.dmem 16).toNat := by have := h.cap; have := h.n1; omega
  have lbW : ∀ o, o + 8 ≤ 24 * (fw m d.dmem 16).toNat →
      word d'.dmem (fw m d.dmem 24 + BitVec.ofNat 64 o) = word d.dmem (fw m d.dmem 24 + BitVec.ofNat 64 o) :=
    fun o ho => blk_word hf hlb.nw ho fun q hq => (hX q hq).2.lb
  have hP : ∀ t < n, lvP d'.dmem (fw m d.dmem 24) t = lvP d.dmem (fw m d.dmem 24) t := fun t ht => by
    unfold lvP; exact lbW _ (by have := h.cap; omega)
  have mapd : ∀ (p : BitVec 64) (N : Nat), Blk m.dmem d.dmem p N → 0 < N → (d.dmem.get? p).isSome := fun p N hb hN => by
    have := hb.map 0 hN; rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hfx := h.fx
  refine ⟨⟨hcf, (hfx.fr.trans hf).mono fun q hq => hq.elim id fun hx => (hX q hx).1,
    fun q hq => (hlv q (hfx.cf.kept q hq)).trans (hfx.lv q hq), ?_, ?_, fun r => hrg (hfx.rg r)⟩, h.n1, h.nle,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fK 192 (by simp [lvW])]; exact hfx.w192
  · rw [fK 280 (by simp [lvW])]; exact hfx.w280
  · rw [h16]; exact h.cap
  · rw [h16]; exact h.cb
  · rw [h16, h24]; exact hlb.keep hk (hlv _ (mapd _ _ hlb hc0))
  · rw [fK 32 (by simp [lvW])]; exact h.len
  · intro t ht
    have hl := h.lv t ht
    rw [h24]
    refine hl.keepL hf hk (hlv _ (mapd _ _ hl.blk (by have := Nat.two_pow_pos ((argsOf m).ld - t); omega)))
      (fun i hi hx => (hX _ hx).2.lb (inRange_add hlb.nw (by have := h.cap; omega)))
      fun i hi hx => (hX _ hx).2.lvb t ht (inRange_add hl.blk.nw hi)
  · intro t ht; rw [h24, h16, hP t ht]; exact h.apL t ht
  · intro t u htu hu; rw [h24, hP t (by omega), hP u hu]; exact h.apP t u htu hu
  · intro t ht; rw [h24, hP t ht]; exact h.lt t ht
  · rw [fK 96 (by simp [lvW])]; exact h.ci
  · rw [fK 88 (by simp [lvW])]; exact h.cl
  · rw [h40]
    exact hcB.keep hk (hlv _ (mapd _ _ hcB (by have := (cwN hpre).c0; unfold Args.cwCap; omega)))
  · intro i hi
    rw [h40, ← h.cw i hi]
    exact blk_word hf hcB.nw (by have := (cwN hpre).it; unfold Args.cwCap; unfold Args.items at *; omega)
      fun q hq => (hX q hq).2.cb
  · rw [h40, h24, h16]; exact h.apC
  · intro t ht; rw [h40, h24, hP t ht]; exact h.apCL t ht
  · rw [fK 272 (by simp [lvW])]; exact h.lw

omit [XHostV] [AllocModel] in
/-- The frame words `LvAt` reads through a change off them. -/
theorem fwK {m : MachineData} {d d' : DataMem} (hBn : NoWrap (B0 m) 1168) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X)
    (hX : ∀ q, X q → ∀ o ∈ lvW, ¬((B0 m).toNat + 16 + o ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 16 + o + 8)) :
    ∀ o ∈ lvW, fw m d' o = fw m d o := fun o ho => by
  have hol : o + 8 ≤ 1152 := by simp only [lvW, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  exact hf.word fun j hj hx => hX _ hx o ho (by rw [frame_word_nat hBn hol hj]; omega)

omit [XHostV] in
/-- The levels' block pointers through a change off the levels' block. -/
theorem lvPK {SX n : Nat} {m d : MachineData} (h : LvAt SX m n d) {d' : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d' X) (hX : ∀ q, X q → NotLv SX m n d.dmem q) :
    ∀ t < n, lvP d' (fw m d.dmem 24) t = lvP d.dmem (fw m d.dmem 24) t := fun t ht => by
  unfold lvP; exact blk_word hf h.lb.nw (by have := h.cap; omega) fun q hq => (hX q hq).lb

/-- Region-0 ranges of a walk inside the window below the caller's words, off `LvAt`'s frame words. -/
def limLv (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => p.1 == 0 && decide (8 ≤ p.2.1) && decide (p.2.2 ≤ 1096) &&
    lvW.all fun o => decide (p.2.2 ≤ o + 16) || decide (o + 24 ≤ p.2.1)

/-- **The registry through a walk's writes.** -/
theorem lim_live {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) {d d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hl : limLv lim = true)
    (hf : SameOutside d d' fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) :
    ∀ q, live d' q = live d q := by
  have g := geo hpre hSX
  refine MallocKit.live_eq hf fun i hi ⟨p, hp, h1, h2⟩ => ?_
  have := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
  rw [e] at h1 h2
  omega_only [h1, h2, this.1.1.2, this.1.2, hi, g.hB, g.hW, g.sp, g.w0, g.wG, hSX]

omit [XHostV] [AllocModel] in
/-- **The caller's words through a walk** writing region 0 (at `B0 m`) off them. -/
theorem cf_walk0 [Labels] {m d : MachineData} {wl : List (Nat × BitVec 64)} (hcf : CallFrame m (G m) wl d)
    {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st : MachineState}
    {lim : List (Nat × Nat × Nat)} (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) (hww : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 1168))
    (hl : lim.all (fun p => p.1 == 0) = true)
    (hav : wordsAvoid (wl.map fun p => (p.1 + 16, p.2)) 0 1168 lim = true) :
    CallFrame m (G m) wl st.data := by
  have hw' : WordsAt d.dmem (B0 m) (wl.map fun p => (p.1 + 16, p.2)) := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [← hcf.words q hq, G_off]
  have := CallFrame.walk1 (B := B0 m) (ws := wl.map fun p => (p.1 + 16, p.2)) (m0 := d)
    ⟨hw', rfl, Kept.refl _⟩ hm hwf hww hr hav hl
  refine ⟨fun q hq => ?_, hm.df.trans hcf.df, hcf.kept.trans (hm.kept hwf)⟩
  rw [G_off]
  exact this.words (q.1 + 16, q.2) (List.mem_map.mpr ⟨q, hq, rfl⟩)

/-! ## Bytes off what `LvAt` reads -/

/-- **A byte of the window below the caller's words**, off the frame words, is in `Xf` and off `LvAt`. -/
theorem notLv_win {SX n : Nat} {m d : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LvAt SX m n d)
    {q : BitVec 64} (h1 : (W SX m).toNat ≤ q.toNat) (h2 : q.toNat < (B0 m).toNat + 16 + 1080)
    (hw : ∀ o ∈ lvW, ¬((B0 m).toNat + 16 + o ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 16 + o + 8)) :
    Xf SX m q ∧ NotLv SX m n d.dmem q := by
  have g := geo hpre hSX
  have out : ∀ (p : BitVec 64) (N : Nat), Blk m.dmem d.dmem p N → 0 < N → ¬InRange p N q := fun p N hb hN hx => by
    have ho := blk_out hpre hb hN
    have hnw := hb.nw
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at hx
    omega_only [hx, ho, h1, h2, g.hB, g.hW, g.sp, hSX]
  have hc0 : 0 < 24 * (fw m d.dmem 16).toNat := by have := h.cap; have := h.n1; omega
  refine ⟨.inl ((inW hpre (by omega)).mpr ⟨h1, by omega_only [h2, g.hB, g.hW, g.sp, hSX]⟩),
    ⟨hw, out _ _ h.lb hc0, fun t ht => out _ _ (h.lv t ht).blk
      (by have := Nat.two_pow_pos ((argsOf m).ld - t); omega), out _ _ h.cB ?_⟩⟩
  have := (cwN hpre).c0; unfold Args.cwCap; omega

/-- **A byte of the registry** is in `Xf` and off `LvAt`. -/
theorem notLv_base {SX n : Nat} {m d : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LvAt SX m n d)
    {q : BitVec 64} (hq : InRange base size q) : Xf SX m q ∧ NotLv SX m n d.dmem q := by
  have g := geo hpre hSX
  have b0 := g.b0
  rw [inRange_iff b0] at hq
  have out : ∀ (p : BitVec 64) (N : Nat), Blk m.dmem d.dmem p N → ¬InRange p N q := fun p N hb hx => by
    have hr := hb.rg
    have hnw := hb.nw
    unfold NoWrap at hnw
    unfold Apart at hr
    rw [inRange_iff hnw] at hx
    omega
  refine ⟨.inr (.inl ((inRange_iff b0).mpr hq)), ⟨fun o ho hx => ?_, out _ _ h.lb, fun t ht => out _ _ (h.lv t ht).blk,
    out _ _ h.cB⟩⟩
  have hol : o ≤ 280 := by simp only [lvW, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  omega_only [hx, hq, hol, g.hB, g.hW, g.sp, g.w0, g.wG, hSX]

/-- **A byte not data memory** is in `Xf` and off `LvAt`. -/
theorem notLv_fresh {SX n : Nat} {m d : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LvAt SX m n d)
    {q : BitVec 64} (hq : d.dmem.get? q = none) : Xf SX m q ∧ NotLv SX m n d.dmem q := by
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hSX h.fx.cf.kept
  have hBn' := hBn
  unfold NoWrap at hBn'
  have inb : ∀ (p : BitVec 64) (N : Nat), Mapped d.dmem p N → NoWrap p N → ¬InRange p N q := fun p N hm hn hx => by
    have e : p + BitVec.ofNat 64 (q - p).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have := hm _ hx
    rw [e, hq] at this
    exact absurd this (by decide)
  have hm0 : m.dmem.get? q = none := by
    cases e : m.dmem.get? q with
    | none => rfl
    | some v => have := h.fx.cf.kept q (by rw [e]; rfl); rw [hq] at this; exact absurd this (by decide)
  refine ⟨.inr (.inr hm0), ⟨fun o ho hx => ?_, inb _ _ h.lb.map h.lb.nw, fun t ht => inb _ _ (h.lv t ht).blk.map
    (h.lv t ht).blk.nw, inb _ _ h.cB.map h.cB.nw⟩⟩
  have hol : o ≤ 280 := by simp only [lvW, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  refine inb (B0 m) 1168 hBm hBn ?_
  rw [inRange_iff hBn']
  omega

/-- **A walk's writes** in `Xf` and off `LvAt`. -/
theorem lim_notLv {SX n : Nat} {m d : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LvAt SX m n d)
    {lim : List (Nat × Nat × Nat)} (hl : limLv lim = true) {q : BitVec 64}
    (hq : ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) :
    Xf SX m q ∧ NotLv SX m n d.dmem q := by
  have g := geo hpre hSX
  obtain ⟨p, hp, h1, h2⟩ := hq
  have := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
  obtain ⟨⟨⟨-, a1⟩, a2⟩, a3⟩ := this
  refine notLv_win hpre hSX h (by omega_only [h1, a1, g.hB, g.hW, g.sp, hSX]) (by omega) fun o ho hx => ?_
  have := a3 o ho
  omega

/-! ## The turn's cuts -/

/-- **Level `n`'s parents' block** at `G + 112` with `LvAt n`. -/
structure Par (SX : Nat) (m : MachineData) (n : Nat) (d : MachineData) : Prop where
  lv : LvAt SX m n d
  nld : n ≤ (argsOf m).ld
  w112 : fw m d.dmem 112 = BitVec.ofNat 64 (2 ^ ((argsOf m).ld - n))
  w128 : fw m d.dmem 128 = BitVec.ofNat 64 (2 ^ ((argsOf m).ld - n))
  pb : Blk m.dmem d.dmem (fw m d.dmem 120) (32 * 2 ^ ((argsOf m).ld - n))
  pL : Apart (fw m d.dmem 24) (24 * (fw m d.dmem 16).toNat) (fw m d.dmem 120) (32 * 2 ^ ((argsOf m).ld - n))
  pP : ∀ t < n, Apart (lvP d.dmem (fw m d.dmem 24) t) (32 * 2 ^ ((argsOf m).ld - t)) (fw m d.dmem 120)
    (32 * 2 ^ ((argsOf m).ld - n))
  pC : Apart (fw m d.dmem 40) (8 * (argsOf m).cwCap) (fw m d.dmem 120) (32 * 2 ^ ((argsOf m).ld - n))
  plt : (fw m d.dmem 120).toNat + 32 * 2 ^ ((argsOf m).ld - n) < 2 ^ 64

/-- A byte off the parents' frame words. -/
def NotPar (m : MachineData) (q : BitVec 64) : Prop :=
  ∀ o ∈ ([112, 120, 128] : List Nat), ¬((B0 m).toNat + 16 + o ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 16 + o + 8)

/-- **`Par` through a change** in `Xf`, off what it reads. -/
theorem Par.keep {SX n : Nat} {m d d' : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : Par SX m n d)
    (hcf : CallFrame m (G m) (ws m) d') {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hk : Kept d.dmem d'.dmem) (hlv : ∀ q, (d.dmem.get? q).isSome → live d'.dmem q = live d.dmem q)
    (hX : ∀ q, X q → Xf SX m q ∧ NotLv SX m n d.dmem q ∧ NotPar m q) (hrg : RegInv d.dmem → RegInv d'.dmem) :
    Par SX m n d' := by
  obtain ⟨-, hBn⟩ := frame_ok hpre hSX (Kept.refl _)
  have hL := h.lv
  have fK := fwK hBn hf fun q hq => (hX q hq).2.1.fws
  have pK : ∀ o ∈ ([112, 120, 128] : List Nat), fw m d'.dmem o = fw m d.dmem o := fun o ho => by
    have hol : o + 8 ≤ 1152 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    exact hf.word fun j hj hx => (hX _ hx).2.2 o ho (by rw [frame_word_nat hBn hol hj]; omega)
  have hPK := lvPK hL hf fun q hq => (hX q hq).2.1
  have h16 := fK 16 (by simp [lvW])
  have h24 := fK 24 (by simp [lvW])
  have h40 := fK 40 (by simp [lvW])
  have h120 := pK 120 (by simp)
  have hpb := h.pb
  refine ⟨hL.keep hpre hSX hcf hf hk hlv (fun q hq => ⟨(hX q hq).1, (hX q hq).2.1⟩) hrg, h.nld, ?_, ?_, ?_, ?_,
    fun t ht => ?_, ?_, ?_⟩
  · rw [pK 112 (by simp)]; exact h.w112
  · rw [pK 128 (by simp)]; exact h.w128
  · rw [h120]
    refine hpb.keep hk (hlv _ ?_)
    have := hpb.map 0 (by have := Nat.two_pow_pos ((argsOf m).ld - n); omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · rw [h24, h16, h120]; exact h.pL
  · rw [h24, hPK t ht, h120]; exact h.pP t ht
  · rw [h40, h120]; exact h.pC
  · rw [h120]; exact h.plt

/-- The loop's registers in a turn. -/
structure TRegs (m : MachineData) (n : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = G m
  rbx : d.regs.get64 .rbx = fw m d.dmem 24 + BitVec.ofNat 64 (24 * (n - 1))
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (24 * n)
  rbp : d.regs.get64 .rbp = BitVec.ofNat 64 n
  r12 : d.regs.get64 .r12 = G m + BitVec.ofNat 64 112
  r13 : d.regs.get64 .r13 = G m + BitVec.ofNat 64 336
  r15 : d.regs.get64 .r15 = fw m d.dmem 24

/-- Level `n`'s parents written. -/
def Nodes (m : MachineData) (n : Nat) (d : DataMem) : Prop :=
  ∀ u < 2 ^ ((argsOf m).ld - n), ∀ j < 4,
    word d (fw m d 120 + BitVec.ofNat 64 (32 * u + 8 * j)) = (argsOf m).nodeW n u j

/-- Back from `from_elem`. -/
structure F549 (SX k : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 549)
  par : Par SX m n st.data
  rg : TRegs m n st.data

/-- Back from `dispatch`: the parents written. -/
structure D564 (SX k : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 564)
  par : Par SX m n st.data
  nodes : Nodes m n st.data.dmem
  rg : TRegs m n st.data

/-- Room for the push. -/
structure P569 (SX k : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 569)
  par : Par SX m n st.data
  nodes : Nodes m n st.data.dmem
  gt : n < (fw m st.data.dmem 16).toNat
  rsp : rspOf st.data = G m
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (24 * n)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 n
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 112
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 336
  r15 : st.data.regs.get64 .r15 = fw m st.data.dmem 24

def TAOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ n st, M538 SX k m n st → n ≤ (argsOf m).ld → Eventually stepX (F549 SX k m n) st
def TBOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ n st, F549 SX k m n st → Eventually stepX (D564 SX k m n) st
def TCOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ n st, D564 SX k m n st → Eventually stepX (P569 SX k m n) st
def TDOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ n st, P569 SX k m n st → Eventually stepX (M538 SX k m (n + 1)) st

/-- **A turn from its four steps.** -/
theorem mturn_of {SX k : Nat} (ha : TAOk SX k) (hb : TBOk SX k) (hc : TCOk SX k) (hd : TDOk SX k) :
    MTurnOk SX k := fun m hpre n st hM hn =>
  (ha m hpre n st hM hn).bind fun s1 h1 => (hb m hpre n s1 h1).bind fun s2 h2 =>
    (hc m hpre n s2 h2).bind fun s3 h3 => hd m hpre n s3 h3

end

end

end X86.Pilot.WhirCommit
