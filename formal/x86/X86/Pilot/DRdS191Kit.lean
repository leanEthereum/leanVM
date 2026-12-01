module

public import X86.Pilot.DRdCuts

/-!
# `round`: freeing the layout's first block (kit)

`free_step`: `free` of the layout's first block (an old block of the entry) from a call leaf 8 above the frame; the
block leaves the layout (`Lay.drop`). `h2_after`: the second phase's invariant `H2` past the call, the bytes the
call may change (`FX`: the block, the registry, the stack below the frame's 16) missing the state, the headers, the
other blocks and the frame's words from 16 on (`nX_self`, `nX_hdr`, `nX_ps`, `nX_B`). `vec_keep`: a vector whose
header and block are kept.
-/

namespace X86.Pilot.DRd.F4

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRd

@[expose] public section

/-- A byte of `r` (as a number) misses a range `a` separated from `r`. -/
theorem nin {a r : BitVec 64 × Nat} (h : SepR a r) (ha : NoWrap a.1 a.2) (_hr : NoWrap r.1 r.2) {q : BitVec 64}
    (hq : r.1.toNat ≤ q.toNat ∧ q.toNat < r.1.toNat + r.2) : ¬InRange a.1 a.2 q := by
  intro hin
  have ha0 : a.2 ≠ 0 := by intro h0; unfold InRange at hin; rw [h0] at hin; exact Nat.not_lt_zero _ hin
  have hA := h ha0 (by omega)
  unfold NoWrap at ha
  unfold Apart at hA
  rw [inRange_iff ha] at hin
  omega

theorem addN {b : BitVec 64} {n i : Nat} (hn : NoWrap b n) (hi : i < n) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
  unfold NoWrap at hn; exact toNat_add_ofNat _ _ (by omega)

section
variable [AllocModel] {K : Nat} {m : MachineData}

theorem lay_fxp {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) {a r : BitVec 64 × Nat}
    (ha : a ∈ Fx K m) (hr : r ∈ (base, size) :: ps) : SepR a r := by
  have hs := h.sep
  rw [ADCallees.Sep, List.pairwise_append] at hs
  exact hs.2.2 a ha r hr

theorem lay_bp {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) {r : BitVec 64 × Nat}
    (hr : r ∈ ps) : SepR (base, size) r := by
  have hs := h.sep
  rw [ADCallees.Sep, List.pairwise_append] at hs
  exact List.rel_of_pairwise_cons hs.2.1 hr

theorem lay_pp {d : DataMem} {x : BitVec 64 × Nat} {ps : List (BitVec 64 × Nat)} (h : Lay K m d (x :: ps))
    {r : BitVec 64 × Nat} (hr : r ∈ ps) : SepR x r := by
  have hs := h.sep
  rw [ADCallees.Sep, List.pairwise_append] at hs
  exact List.rel_of_pairwise_cons (List.Pairwise.of_cons hs.2.1) hr

theorem wFx : ((W K m, stack + K + 8) : BitVec 64 × Nat) ∈ Fx K m := by simp [Fx]

theorem hdrFx {v : BitVec 64} (hv : v ∈ hdrs m) : ((v, 24) : BitVec 64 × Nat) ∈ Fx K m := by
  simp only [hdrs, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> simp [Fx]

theorem hdr_W {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) {v : BitVec 64} (hv : v ∈ hdrs m) :
    SepR (v, 24) (W K m, stack + K + 8) := by
  simp only [hdrs, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · have a := Lay.ap h (i := 1) (j := 5) (by decide) (by omega)
    simp only [Fx, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at a
    exact a
  · have a := Lay.ap h (i := 2) (j := 5) (by decide) (by omega)
    simp only [Fx, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at a
    exact a
  · have a := Lay.ap h (i := 3) (j := 5) (by decide) (by omega)
    simp only [Fx, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at a
    exact a
  · have a := Lay.ap h (i := 4) (j := 5) (by decide) (by omega)
    simp only [Fx, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at a
    exact a

theorem self_W {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) :
    SepR (selfOf m, 232) (W K m, stack + K + 8) := by
  have a := Lay.ap h (i := 0) (j := 5) (by decide) (by omega)
  simp only [Fx, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at a
  exact a

/-- What `free` and the walk before it may change. -/
def FX (K : Nat) (m : MachineData) (x : BitVec 64 × Nat) (q : BitVec 64) : Prop :=
  InRange x.1 x.2 q ∨ InRange base size q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16)

variable [XHostV]

section
variable {d : DataMem} {x : BitVec 64 × Nat} {ps : List (BitVec 64 × Nat)}

theorem w_geo (hpre : Pre K m) (h : Lay K m d (x :: ps)) :
    (W K m).toNat + (stack + K + 8) ≤ 2 ^ 64 ∧ (B m).toNat + 152 = (W K m).toNat + stack + K := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hw := (h.fx _ wFx).2
  unfold NoWrap at hw
  exact ⟨hw, by omega⟩

/-- A range apart from the block, the registry and the stack window misses `FX`. -/
theorem nX_of {r : BitVec 64 × Nat} (hpre : Pre K m) (h : Lay K m d (x :: ps)) (hr : NoWrap r.1 r.2)
    (hx : SepR x r) (hb : SepR (base, size) r) (hw : SepR (W K m, stack + K + 8) r) {i : Nat} (hi : i < r.2) :
    ¬FX K m x (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hwn, hBW⟩ := w_geo hpre h
  have hq := addN hr hi
  have hrn := hr
  unfold NoWrap at hrn
  have hq' : r.1.toNat ≤ (r.1 + BitVec.ofNat 64 i).toNat ∧ (r.1 + BitVec.ofNat 64 i).toNat < r.1.toNat + r.2 := by
    omega
  rintro (h1 | h1 | h1)
  · exact nin hx (h.map x (List.mem_cons_self ..)).2 hr hq' h1
  · exact nin hb base_nw hr hq' h1
  · have hA := hw (by dsimp only; omega) (by omega)
    unfold Apart at hA
    dsimp only at hA
    omega

theorem nX_ps (hpre : Pre K m) (h : Lay K m d (x :: ps)) {r : BitVec 64 × Nat} (hr : r ∈ ps) {i : Nat}
    (hi : i < r.2) : ¬FX K m x (r.1 + BitVec.ofNat 64 i) :=
  nX_of hpre h (h.map r (List.mem_cons_of_mem _ hr)).2 (lay_pp h hr) (lay_bp h (List.mem_cons_of_mem _ hr))
    (lay_fxp h wFx (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) hi

theorem nX_hdr (hpre : Pre K m) (h : Lay K m d (x :: ps)) {v : BitVec 64} (hv : v ∈ hdrs m) {i : Nat}
    (hi : i < 24) : ¬FX K m x (v + BitVec.ofNat 64 i) :=
  nX_of (r := (v, 24)) hpre h (h.fx _ (hdrFx hv)).2 (sepR_symm (h.sepx (List.mem_append_left _ (hdrFx hv))))
    (sepR_symm (lay_fxp h (hdrFx hv) (List.mem_cons_self ..))) (sepR_symm (hdr_W h hv)) hi

theorem nX_self (hpre : Pre K m) (h : Lay K m d (x :: ps)) {i : Nat} (hi : i < 232) :
    ¬FX K m x (selfOf m + BitVec.ofNat 64 i) :=
  nX_of (r := (selfOf m, 232)) hpre h hpre.rd.sNw (sepR_symm (h.sepx (List.mem_append_left _ (by simp [Fx]))))
    (sepR_symm (lay_fxp h (by simp [Fx]) (List.mem_cons_self ..))) (sepR_symm (self_W h)) hi

/-- The frame's bytes from 16 on miss `FX`. -/
theorem nX_B (hpre : Pre K m) (h : Lay K m d (x :: ps)) {o : Nat} (ho : 16 ≤ o) (ho' : o < 160) :
    ¬FX K m x (B m + BitVec.ofNat 64 o) := by
  obtain ⟨hwn, hBW⟩ := w_geo hpre h
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hq : (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hxW := lay_fxp h wFx (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hbW := lay_fxp h wFx (List.mem_cons_self ..)
  have hq' : (W K m).toNat ≤ (B m + BitVec.ofNat 64 o).toNat ∧
      (B m + BitVec.ofNat 64 o).toNat < (W K m).toNat + (stack + K + 8) := by omega
  rintro (h1 | h1 | h1)
  · exact nin (sepR_symm hxW) (h.map x (List.mem_cons_self ..)).2 (h.fx _ wFx).2 hq' h1
  · exact nin (sepR_symm hbW) base_nw (h.fx _ wFx).2 hq' h1
  · omega

theorem nX_B8 (hpre : Pre K m) (h : Lay K m d (x :: ps)) {o j : Nat} (ho : 16 ≤ o) (ho' : o + 8 ≤ 160)
    (hj : j < 8) : ¬FX K m x (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact nX_B hpre h (by omega) (by omega)

end

/-- An old block: nonnull, apart from the registry. -/
theorem blk_own (hpre : Pre K m) {x : BitVec 64 × Nat} (hxb : x ∈ blks m) (hx0 : x.2 ≠ 0) :
    x.1 ≠ 0 ∧ Apart x.1 x.2 base size := by
  simp only [blks, List.mem_map] at hxb
  obtain ⟨v, hv, rfl⟩ := hxb
  have hV := hpre.rd.vec v hv
  by_cases h0 : capAt m.dmem v = 0
  · simp [blkR, blkAt, h0] at hx0
  · have e : blkR m.dmem v 16 = (ptrAt m.dmem v, capAt m.dmem v * 16) := by
      unfold blkR blkAt; rw [ite_eq_right h0]
    rw [e]
    exact ⟨(hV.own h0).1, (hV.own h0).2.2.2.2.1⟩

/-- **`free` of the layout's first block**, an old block, from a call leaf 8 above the frame. -/
theorem free_step {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} (hpre : Pre K m)
    (hcl : Calls) (hpc : Stop.Ok env k st (.call "free" i)) (hsp : rspOf st.data = B m + BitVec.ofNat 64 8)
    (hcf : CallFrameOut m (B m) (ws m) (InAny (blks m)) st.data) {x : BitVec 64 × Nat}
    {ps : List (BitVec 64 × Nat)} (hL : Lay K m st.data.dmem (x :: ps)) (hx0 : x.2 ≠ 0) (hxb : x ∈ blks m)
    (hdi : reg st.data .rdi = x.1)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) → rspOf st2.data = B m + BitVec.ofNat 64 16 →
      CallFrameOut m (B m) (ws m) (InAny (blks m)) st2.data → Lay K m st2.data.dmem ps →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r) →
      SameOutside st.data.dmem st2.data.dmem (FX K m x) → Eventually stepX R st2) :
    Eventually stepX R st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨hwn, hBW⟩ := w_geo hpre hL
  have hsp' : (rspOf st.data).toNat = (B m).toNat + 8 := by rw [hsp]; exact toNat_add_ofNat _ _ (by omega)
  have hwin : (win st.data).toNat = (B m).toNat + 8 - stack := by unfold win; rw [toNat_below (by omega), hsp']
  obtain ⟨hWm, hWn⟩ := hL.fx _ wFx
  dsimp only at hWm hWn
  have hxm := hL.map x (List.mem_cons_self ..)
  have hxn := hxm.2
  unfold NoWrap at hxn
  have hxW := lay_fxp hL wFx (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by omega) hx0
  have hbW := hpre.rd.stk.wG
  obtain ⟨hx1, hbx⟩ := blk_own hpre hxb hx0
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at hxW hbW hbx
  unfold NoWrap at b0
  dsimp only at hxW
  obtain ⟨hwm, hwnw⟩ := part_ok hWm hWn (Kept.refl _) (b := win st.data) (n := stack + 8) (by omega) (by omega)
  have hlv : live st.data.dmem (reg st.data .rdi) = some x.2 := by rw [hdi]; exact hL.lv x (List.mem_cons_self ..) hx0
  have hnz : reg st.data .rdi ≠ 0 := by rw [hdi]; exact hx1
  have hP : FreePre st.data := ⟨⟨by omega, hwm, hwnw, by unfold Apart; omega, hcf.df.trans hpre.rd.stk.df⟩,
    .inr ⟨x.2, by rw [hdi]; exact ⟨hL.lv x (List.mem_cons_self ..) hx0, hxm.1, hxm.2, by unfold Apart; omega,
      by unfold Apart; omega⟩⟩⟩
  refine CallFrame.free (CallFrame.rebase (m1 := st.data) hcf hcf.df (Kept.refl _)) hpc hcl.fr hP
    (X := fun q => InRange x.1 x.2 q ∨ InRange base size q ∨ InRange (win st.data) stack q) (Rf := InRange x.1 x.2)
    (fun d' hq => by have e := hq.2 x.2 hlv hnz; rw [hdi] at e; exact ⟨e.2.2.2.1, e.2.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
  · intro w hw j hj hx
    have ho : 32 ≤ w.1 ∧ w.1 ≤ 152 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have ha : (B m + BitVec.ofNat 64 w.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + w.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx | hx
    · rw [inRange_iff (by omega), ha] at hx; omega
    · rw [inRange_iff b0, ha] at hx; omega
    · rw [inRange_iff (by omega), hwin, ha] at hx; omega
  have e := hq.2 x.2 hlv hnz
  rw [hdi] at e
  obtain ⟨-, -, hlvo, hfr2, hso⟩ := e
  refine cont st2 hpc2 (rsp_back hsp hsp2) ⟨hcfo.words, hcfo.df.trans hcf.df, fun q hq hmq => hcfo.kept q
    (fun hx => hq ⟨x, hxb, hx⟩) (hcf.kept q hq hmq)⟩ (hL.drop hso.2.1 hlvo hx0) hcs2 (hfr2.mono fun q hq => ?_)
  rcases hq with hq | hq | hq
  · exact .inl hq
  · exact .inr (.inl hq)
  · refine .inr (.inr ?_)
    rw [inRange_iff (by omega), hwin] at hq
    omega

/-- **`H2` past the free**: the block dropped, the frame's bytes from 16 on, the state and the other ranges kept. -/
theorem h2_after (hpre : Pre K m) {x : BitVec 64 × Nat} {ps : List (BitVec 64 × Nat)} {d d2 : MachineData}
    (h : H2 K m (x :: ps) d) (hxb : x ∈ blks m) (hf : SameOutside d.dmem d2.dmem (FX K m x))
    (hcf : CallFrameOut m (B m) (ws m) (InAny (blks m)) d2) (hL : Lay K m d2.dmem ps)
    (hsp : rspOf d2 = B m + BitVec.ofNat 64 16) (h13 : reg d2 .r13 = reg d .r13) : H2 K m ps d2 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  refine ⟨hsp, hcf, (h.dty.trans hf).mono fun q hq => ?_, hL, ?_, h13.trans h.r13, ?_,
    g0_congr (fun j hj => hf _ (nX_self hpre h.lay hj)) h.g0⟩
  · rcases hq with hq | hq | hq | hq
    · exact hq
    · exact .inr (.inr (.inl ⟨x, hxb, hq⟩))
    · exact .inr (.inr (.inr (.inl hq)))
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      obtain ⟨hwn, hBW⟩ := w_geo hpre h.lay
      rw [inRange_iff (by omega)]
      omega
  · rw [fsOf_congr fun j hj => hf _ (nX_self hpre h.lay hj)]
    exact h.fs
  · rw [hf.word fun j hj => nX_B8 hpre h.lay (by decide) (by decide) hj]
    exact h.cw

/-- Bytes of `r` kept. -/
def RK (d d' : DataMem) (r : BitVec 64 × Nat) : Prop :=
  ∀ i < r.2, d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i)

omit [AllocModel] [XHostV] in
theorem hdr_words {d d' : DataMem} {v : BitVec 64} (h : RK d d' (v, 24)) :
    word d' v = word d v ∧ ptrAt d' v = ptrAt d v ∧ lenAt d' v = lenAt d v ∧ capAt d' v = capAt d v ∧
      blkR d' v 16 = blkR d v 16 := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h (o + i) (by omega)
  have h0 : word d' v = word d v := by simpa only [add_ofNat_zero] using hw 0 (by decide)
  have hp : ptrAt d' v = ptrAt d v := hw 8 (by decide)
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [h0]
  refine ⟨h0, hp, by unfold lenAt; rw [hw 16 (by decide)], hc, ?_⟩
  unfold blkR blkAt
  rw [hp, hc]

omit [AllocModel] [XHostV] in
/-- Elements in a kept range. -/
theorem elV_keep {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : RK d d' (p, 16 * n)) : elV d' p n = elV d p n := by
  unfold elV
  refine List.map_congr_left fun t ht => word128_congr fun j hj => ?_
  have := List.mem_range.mp ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

omit [XHostV] in
/-- **A vector whose header and block are kept**, its block in a layout. -/
theorem vec_keep {d d' : DataMem} {v : BitVec 64} {ps : List (BitVec 64 × Nat)} (hv : VecAt d v 16)
    (hh : RK d d' (v, 24)) (hb : RK d d' (blkR d v 16)) (hL : Lay K m d' ps) (hr : blkR d v 16 ∈ ps) :
    VecAt d' v 16 ∧ vecV d' v = vecV d v := by
  obtain ⟨h0, hp, hl, hc, hB⟩ := hdr_words hh
  refine ⟨⟨by rw [hl, hc]; exact hv.le, by rw [hc]; exact hv.capOk, fun h0' => ?_⟩, ?_⟩
  · rw [hc] at h0' ⊢
    rw [hp]
    obtain ⟨o1, -, -, o4, o5, o6⟩ := hv.own h0'
    have e : blkR d v 16 = (ptrAt d v, capAt d v * 16) := by
      unfold blkR blkAt; rw [ite_eq_right (show ¬capAt d v = 0 from h0')]
    rw [e] at hr
    exact ⟨o1, hL.lv _ hr (by have := Nat.pos_of_ne_zero h0'; omega), (hL.map _ hr).1, o4, o5, o6⟩
  · unfold vecV
    rw [hp, hl]
    refine elV_keep fun i hi => ?_
    have hle := hv.le
    have e : blkR d v 16 = (ptrAt d v, capAt d v * 16) := by
      unfold blkR blkAt; rw [ite_eq_right (show ¬capAt d v = 0 by intro h0'; dsimp only at hi; omega)]
    have := hb i (by rw [e]; dsimp only at hi ⊢; omega)
    rw [e] at this
    exact this

end

end

end X86.Pilot.DRd.F4
