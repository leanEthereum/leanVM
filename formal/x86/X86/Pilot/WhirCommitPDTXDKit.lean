module

public import X86.Pilot.WhirCommitPDTXDefs
public import X86.Pilot.WhirCommitPDTKit9
public import X86.Pilot.DispatchView

/-!
# `commit_words`: the blocks' cuts through a walk and a `free`

`XB.keep`: `XB` through a change inside the blocks' block; `XB.walk1`: through a walk writing only region 1, inside the
blocks' block. `XR.free`, `XRr.free`: `XR` through a `free` of a block apart from what it reads. `xr_free`: a call of
`free` from a cut with the frame's `CallFrame` (`tq_free` without `TQ0`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel
open X86.Pilot.DispatchKit (inRange_self)

@[expose] public section

/-- The frame words `XB` reads below the hasher's state. -/
def xbW : List Nat := tq0W ++ [304, 208, 40, 96, 56, 8]

section
variable [XHostV] [AllocModel]

/-- **`XB` through a change** inside the blocks' block, the caller's words and the live blocks kept. -/
theorem XB.keep {SX : Nat} {m : MachineData} {p q : BitVec 64} {d d' : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : XB SX m p q d) (hcf : CallFrame m (G m) (ws m) d') {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hk : Kept d.dmem d'.dmem)
    (hlv : ∀ x, (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x)
    (hX : ∀ x, X x → InRange q (32 * (argsOf m).nbk) x) (hrg : RegInv d.dmem → RegInv d'.dmem) :
    XB SX m p q d' ∧ ∀ o, wO xbW o → fw m d'.dmem o = fw m d.dmem o := by
  have hX' : ∀ x, X x → Xf SX m x ∧ NotW xbW m d.dmem x := fun x hx =>
    notTQ_blk hpre hSX h.mf (by decide) h.qb h.qL h.qR (hX x hx)
  have fK : ∀ o, wO xbW o → fw m d'.dmem o = fw m d.dmem o := fun o ho =>
    tq_fw hpre hSX (l := xbW) (by decide) hf (fun x hx => (hX' x hx).2) ho
  have tq := h.toTQ0.keep hpre hSX hcf hf hk hlv (fun x hx =>
    ⟨(hX' x hx).1, (hX' x hx).2.sub fun o ho => List.mem_append_left _ ho⟩) hrg
  have w : ∀ o, o ∈ xbW → wO xbW o := fun o h => .inl h
  have qn := h.qb.nw
  have pn := h.cb.db.nw
  have aq := h.qp
  unfold NoWrap at qn pn
  unfold Apart at aq
  have hq0 : 0 < 32 * (argsOf m).nbk := by unfold Args.nbk; have := Nat.two_pow_pos (argsOf m).split; omega
  have hm0 := h.qb.map 0 hq0
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm0
  refine ⟨⟨⟨tq, ?_, ?_, ?_, ?_, h.cw.keep hpre h.cb.db.nw hf fun x hx hi => ?_⟩, ?_,
    ⟨h.qb.ne, h.qb.nw, h.qb.map.of_kept hk, h.qb.rg, h.qb.fresh, (hlv _ hm0).trans h.qb.lv⟩, h.qp, ?_, ?_⟩, fK⟩
  · rw [fK 304 (w _ (by simp [xbW]))]; exact h.n304
  · rw [fK 208 (w _ (by simp [xbW]))]; exact h.n208
  · rw [fK 40 (w _ (by simp [xbW]))]; exact h.w40
  · rw [fK 96 (w _ (by simp [xbW]))]; exact h.w96
  · have h1 := hX x hx
    rw [inRange_iff qn] at h1
    rw [inRange_iff pn] at hi
    omega
  · rw [fK 56 (w _ (by simp [xbW]))]; exact h.w56
  · rw [fK 176 (w _ (by simp [xbW, tq0W]))]; exact h.qL
  · intro h0
    rw [fK 112 (w _ (by simp [xbW, tq0W]))] at h0
    rw [fK 112 (w _ (by simp [xbW, tq0W])), fK 120 (w _ (by simp [xbW, tq0W]))]
    exact h.qR h0

/-- **`XB` through a walk** writing only region 1 (`n` bytes at `a` in the blocks' block). -/
theorem XB.walk1 [Labels] {SX : Nat} {m : MachineData} {p q : BitVec 64} {d : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : XB SX m p q d) {a : BitVec 64} {n : Nat}
    (hin : q.toNat ≤ a.toNat ∧ a.toNat + n ≤ q.toNat + 32 * (argsOf m).nbk) {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d [(B0 m, 1168), (a, n)] vars ret) S st.data)
    (hwf : (Env.ofMachine d [(B0 m, 1168), (a, n)] vars ret).WF) (hww : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 1 && decide (p.2.2 ≤ n)) = true)
    (hav : wordsAvoid ((ws m).map fun p => (p.1 + 16, p.2)) 0 1168 lim = true) :
    XB SX m p q st.data ∧ SameOutside d.dmem st.data.dmem (InRange a n) ∧
      (∀ o, wO xbW o → fw m st.data.dmem o = fw m d.dmem o) ∧ ∀ x, live st.data.dmem x = live d.dmem x := by
  have g := geo hpre hSX
  have hqn := h.qb.nw
  unfold NoWrap at hqn
  have hq0 : 0 < 32 * (argsOf m).nbk := by unfold Args.nbk; have := Nat.two_pow_pos (argsOf m).split; omega
  have hsf := blk_out hpre h.qb hq0
  have han : a.toNat + n ≤ 2 ^ 64 := by omega
  have hf : SameOutside d.dmem st.data.dmem (InRange a n) := by
    refine (hm.sameOutside_within hwf hww).mono fun x ⟨r, hr, bb, sz, hb, h1, h2⟩ => ?_
    have hr' := List.all_eq_true.mp hl r hr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr'
    simp only [Env.ofMachine_regions] at hb
    rw [hr'.1] at hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    rw [inRange_iff han]
    omega
  have hcf : CallFrame m (G m) (ws m) st.data := by
    have hw' : WordsAt d.dmem (B0 m) ((ws m).map fun p => (p.1 + 16, p.2)) := fun pp hp => by
      obtain ⟨qq, hq, rfl⟩ := List.mem_map.mp hp
      rw [← h.fx.cf.words qq hq, G_off]
    have hap : ∀ r ∈ lim, r.1 ≠ 0 → ∀ bb sz', [(B0 m, 1168), (a, n)][r.1]? = some (bb, sz') →
        Apart bb r.2.2 (B0 m) 1168 := fun r hr _ bb sz' hb => by
      have hr' := List.all_eq_true.mp hl r hr
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr'
      rw [hr'.1] at hb
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      unfold Apart
      omega_only [hin.1, hin.2, hr'.2, hsf, g.hB, g.hW, g.sp, hSX]
    have hc : CallFrame d (B0 m) ((ws m).map fun p => (p.1 + 16, p.2)) st.data :=
      CallFrame.walk ⟨hw', rfl, Kept.refl _⟩ hm hwf hww (r := 0) (sz := 1168) List.getElem?_cons_zero hav hap
    refine ⟨fun qq hq => ?_, hm.df.trans h.fx.cf.df, h.fx.cf.kept.trans (hm.kept hwf)⟩
    rw [G_off]
    exact hc.words (qq.1 + 16, qq.2) (List.mem_map.mpr ⟨qq, hq, rfl⟩)
  have hlv0 : ∀ x, live st.data.dmem x = live d.dmem x := MallocKit.live_eq hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
    have hrg := h.qb.rg
    unfold Apart at hrg
    rw [inRange_iff han, e] at hx
    omega
  obtain ⟨hxb, fK⟩ := h.keep hpre hSX hcf hf (hm.kept hwf) (fun x _ => hlv0 x) (fun x hx => by
    rw [inRange_iff han] at hx; rw [inRange_iff hqn]; omega) (rgOf hlv0 (hm.kept hwf))
  exact ⟨hxb, hf, fK, hlv0⟩

/-- A `LoW` byte misses a block of the run. -/
theorem blk_notLo {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) {d : DataMem} {a : BitVec 64}
    {n : Nat} (hb : Blk m.dmem d a n) {x : BitVec 64} (hx : LoW SX m d x) : ¬InRange a n x := fun hi => by
  have g := geo hpre hSX
  have hnw := hb.nw
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hi
  have ho := blk_out hpre hb (by omega)
  rcases hx with hx | hx | hx
  · have := hb.map (x.toNat - a.toNat) (by omega)
    rw [show a + BitVec.ofNat 64 (x.toNat - a.toNat) = x by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega, hx] at this
    exact absurd this (by decide)
  · have hrg := hb.rg
    unfold Apart at hrg
    rw [inRange_iff g.b0] at hx
    omega
  · omega_only [hx, hi, ho, g.hG, g.hW, g.sp, hSX]

omit [XHostV] in
theorem blk_none {m : MachineData} {d : DataMem} {a : BitVec 64} {n : Nat} (hb : Blk m.dmem d a n) {x : BitVec 64}
    (hx : InRange a n x) : m.dmem.get? x = none := by
  have hnw := hb.nw
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hx
  have := hb.fresh (x.toNat - a.toNat) (by omega)
  rwa [show a + BitVec.ofNat 64 (x.toNat - a.toNat) = x by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

omit [XHostV] [AllocModel] in
theorem apNot {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (hq : InRange a n q) : ¬InRange b k q := by
  rw [inRange_iff ha] at hq; rw [inRange_iff hb]; unfold Apart at h; unfold NoWrap at ha hb; omega

omit [XHostV] in
theorem blk_xf {SX : Nat} {m : MachineData} {d : DataMem} {a : BitVec 64} {n : Nat} (hb : Blk m.dmem d a n)
    {x : BitVec 64} (hx : InRange a n x) : Xf SX m x := by
  have hnw := hb.nw
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hx
  have := hb.fresh (x.toNat - a.toNat) (by omega)
  rw [show a + BitVec.ofNat 64 (x.toNat - a.toNat) = x by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  exact .inr (.inr this)

theorem blk_fw {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) {d : DataMem} {a : BitVec 64}
    {n : Nat} (hb : Blk m.dmem d a n) {o : Nat} (ho : o + 8 ≤ 1152) :
    ∀ j < 8, ¬InRange a n (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun j hj hi => by
  have g := geo hpre hSX
  obtain ⟨-, hBn⟩ := frame_ok hpre hSX (Kept.refl _)
  have hnw := hb.nw
  unfold NoWrap at hnw
  rw [inRange_iff hnw, frame_word_nat hBn ho hj] at hi
  have := blk_out hpre hb (by omega)
  omega_only [hi, this, g.hB, g.hW, g.sp, hSX, ho, hj]

/-- **`XR` through a change** in `Rf` (bytes not data memory at the entry, off the codeword's and the leaves' blocks)
and `LoW`, data memory and the registry's entries kept off `Rf`. -/
theorem XR.keepR {SX : Nat} {m : MachineData} {p : BitVec 64} {d d' : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : XR SX m p d) (hcf : CallFrame m (G m) (ws m) d') {Rf : BitVec 64 → Prop}
    (hRm : ∀ x, Rf x → m.dmem.get? x = none)
    (hRp : ∀ x, Rf x → ¬InRange p (32768 * (argsOf m).items) x)
    (hRl : ∀ x, Rf x → ¬InRange (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld) x)
    (hf : SameOutside d.dmem d'.dmem (fun x => Rf x ∨ LoW SX m d.dmem x))
    (hk : ∀ x, ¬Rf x → (d.dmem.get? x).isSome → (d'.dmem.get? x).isSome)
    (hlv : ∀ x, ¬Rf x → (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x)
    (hrg : RegInv d.dmem → RegInv d'.dmem) :
    XR SX m p d' ∧ ∀ o, o + 8 ≤ 1152 → fw m d'.dmem o = fw m d.dmem o := by
  have hk0 := h.fx.cf.kept
  obtain ⟨hBm, -⟩ := frame_ok hpre hSX (Kept.refl _)
  have nM : ∀ x, (m.dmem.get? x).isSome → ¬Rf x := fun x hx hr => by
    rw [hRm x hr] at hx; exact absurd hx (by decide)
  have fK : ∀ o, o + 8 ≤ 1152 → fw m d'.dmem o = fw m d.dmem o := fun o ho =>
    fw_keep hf fun j hj hx => hx.elim (fun hr => nM _ (by
      have := hBm (o + j + 16) (by omega)
      rwa [show B0 m + BitVec.ofNat 64 (o + j + 16) = G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j by
        rw [G_off, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at this) hr)
      (lo_fw hpre hSX hk0 ho j hj)
  have hlb := h.lb
  have hdb := h.db
  have cn := cwN hpre
  have hit := cn.it
  have hc0 := cn.c0
  have hl0 := Nat.two_pow_pos (argsOf m).ld
  have nL : ∀ i < 32 * 2 ^ (argsOf m).ld, ¬Rf (fw m d.dmem 176 + BitVec.ofNat 64 i) := fun i hi hx =>
    hRl _ hx (inRange_self hlb.nw hi)
  have nP : ∀ i < 32768 * (argsOf m).items, ¬Rf (p + BitVec.ofNat 64 i) := fun i hi hx =>
    hRp _ hx (inRange_self hdb.nw hi)
  have e176 := fK 176 (by omega)
  refine ⟨⟨⟨hcf, (h.fx.fr.trans hf).mono fun x hx => hx.elim id fun hx => hx.elim
    (fun hr => .inr (.inr (hRm x hr))) (lo_xf hpre hSX hk0),
    fun x hx => (hlv x (nM x hx) (hk0 x hx)).trans (h.fx.lv x hx), ?_, ?_, hrg ∘ h.fx.rg⟩,
    ?_, ?_, ?_, hdb.keepR hk hlv nP (by omega), ?_, h.cw.keep hpre hdb.nw hf fun x hx hi => ?_, fun t ht j hj => ?_,
    ?_, ?_⟩, fK⟩
  · rw [fK 192 (by omega)]; exact h.fx.w192
  · rw [fK 280 (by omega)]; exact h.fx.w280
  · rw [e176]; exact hlb.keepR hk hlv nL (by omega)
  · rw [fK 184 (by omega)]; exact h.ln
  · rw [fK 272 (by omega)]; exact h.lw
  · rw [e176]; exact h.aL
  · rcases hx with hx | hx
    · exact hRp x hx hi
    · exact blk_notLo hpre hSX hdb hx hi
  · rw [e176, ← h.lv t ht j hj]
    refine hf.word fun i hi hx => ?_
    rw [← add_ofNat_add] at hx
    have hti : 32 * t + 8 * j + i < 32 * 2 ^ (argsOf m).ld := by omega
    rcases hx with hx | hx
    · exact nL _ hti hx
    · exact blk_notLo hpre hSX hlb hx (inRange_self hlb.nw hti)
  · rw [fK 40 (by omega)]; exact h.w40
  · rw [fK 96 (by omega)]; exact h.w96

/-- **`XR` through a `free`** of a block of the run apart from the codeword's and the leaves' blocks. -/
theorem XR.free {SX : Nat} {m : MachineData} {p : BitVec 64} {d d' : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : XR SX m p d) (hcf : CallFrame m (G m) (ws m) d') {a : BitVec 64} {n : Nat}
    (hb : Blk m.dmem d.dmem a n) (hap : Apart a n p (32768 * (argsOf m).items))
    (hal : Apart a n (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld))
    (hf : SameOutside d.dmem d'.dmem (fun x => InRange a n x ∨ LoW SX m d.dmem x))
    (hk : ∀ x, ¬InRange a n x → (d.dmem.get? x).isSome → (d'.dmem.get? x).isSome)
    (hlv : ∀ x, ¬InRange a n x → (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x)
    (hrg : RegInv d.dmem → RegInv d'.dmem) :
    XR SX m p d' ∧ ∀ o, o + 8 ≤ 1152 → fw m d'.dmem o = fw m d.dmem o :=
  h.keepR hpre hSX hcf (fun _ hx => blk_none hb hx)
    (fun _ hx hi => apNot hap hb.nw h.db.nw hx hi) (fun _ hx hi => apNot hal hb.nw h.lb.nw hx hi) hf hk hlv hrg

end

end

end X86.Pilot.WhirCommit
