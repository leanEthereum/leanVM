module

public import X86.Pilot.RV2Defs
public import X86.Pilot.RV2Walks
public import X86.Cfg.Tac2Kit

/-!
# `whir::replay_whir`: the points between calls

A callee's window below the frame's base (`win_*`), the offsets' words a callee keeps (`keep336`, `keep344`). The
frame's words: the pushes and the return address (`ws0`), the configuration's words the setup writes (`wsC`), all at
offsets a callee or a call's walk never writes (`offOk`). `PtB m c st`: what every point after `derive_config` holds
(R14 the transcript, RSP the frame's base plus 8, the words, the configuration, every byte outside `Fr` the entry's).
`At k m c i x K R st`: at `k + i` with the state `x` in memory, the run the continuation `K` from `x`. `Back k m c i r K
R g st`: back from a callee with result `r` in RAX, the run `r.bind K`.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)

@[expose] public section

variable [AllocModel] [XHostV]

/-! ## A callee's window -/

theorem win_e {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k : Nat} (hk : k ≤ stack + 1128) :
    (rspOf d1 - BitVec.ofNat 64 k).toNat = (rspOf m).toNat - 272 - k := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  rw [hsp, toNat_below (by omega_only [hB, h0, hk]), hB]

/-- A callee's window below the frame's base lies in `XT`'s stack. -/
theorem win_in {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k n : Nat} (hk : k ≤ stack + 1128)
    (hn : n ≤ k) {q : BitVec 64} (h : InRange (rspOf d1 - BitVec.ofNat 64 k) n q) :
    InRange (W m) (stack + 1136) q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e := win_e hpre hsp hk
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  rw [e] at h
  have := q.isLt
  omega_only [h, e, hW, h0, w0, hk, hn, this]

theorem win_xt {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k n : Nat} (hk : k ≤ stack + 1128)
    (hn : n ≤ k) {q : BitVec 64} (h : InRange (rspOf d1 - BitVec.ofNat 64 k) n q) : XT m q :=
  .inr (.inr (.inl (win_in hpre hsp hk hn h)))

/-- What is apart from the stack is apart from a callee's window. -/
theorem win_apart {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k n : Nat} (hk : k ≤ stack + 1128)
    (hn : n ≤ k + 280) {a : BitVec 64} {N : Nat} (h : Apart a N (W m) (stack + 1408)) :
    Apart a N (rspOf d1 - BitVec.ofNat 64 k) n := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e := win_e hpre hsp hk
  exact apart_in h (by rw [e, hW]; omega_only [h0, hk]) (by rw [e, hW]; omega_only [h0, hk, hn])

theorem win_map {m d1 : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) (hsp : rspOf d1 = B m)
    {k n : Nat} (hk1 : k ≤ stack + 1128) (hn : n ≤ k + 280) :
    Mapped d (rspOf d1 - BitVec.ofNat 64 k) n ∧ NoWrap (rspOf d1 - BitVec.ofNat 64 k) n := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e := win_e hpre hsp hk1
  exact part_ok (wMap hpre.stk) (wNw hpre.stk) hk (by rw [e, hW]; omega_only [h0, hk1])
    (by rw [e, hW]; omega_only [h0, hk1, hn, w0])

theorem al_B {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) : (rspOf d1).toNat % 16 = 8 := by
  obtain ⟨hB, -, h0, -⟩ := geo hpre
  have := hpre.al
  rw [hsp, hB]
  omega_only [this, h0]

theorem sp_B {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) : stack + 1128 ≤ (rspOf d1).toNat := by
  obtain ⟨hB, -, h0, -⟩ := geo hpre
  rw [hsp, hB]
  omega_only [h0]

/-- The results' slot `B + 64` (64 bytes) lies in the stack. -/
theorem out_nat {m : MachineData} (hpre : Pre m) : (B m + BitVec.ofNat 64 64).toNat = (rspOf m).toNat - 208 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hW]), hB]
  omega_only [h0]

theorem out_apart {m : MachineData} (hpre : Pre m) {a : BitVec 64} {N : Nat} (h : Apart a N (W m) (stack + 1408))
    {n : Nat} (hn : n ≤ 64) : Apart (B m + BitVec.ofNat 64 64) n a N := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e := out_nat hpre
  exact (apart_in h (by rw [e, hW]; omega_only [h0]) (by rw [e, hW]; omega_only [h0, hn])).symm

theorem out_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {n : Nat} (hn : n ≤ 64)
    (hn0 : 0 < n) :
    Mapped d (B m + BitVec.ofNat 64 64) n ∧ NoWrap (B m + BitVec.ofNat 64 64) n := by
  obtain ⟨bM, bN⟩ := B_ok hpre hk
  exact ⟨bM.shift (o := 64) (n' := n) (by omega), bN.shift (o := 64) (n' := n) (by omega) (by omega)⟩

omit [XHostV] in
theorem out_xt {m : MachineData} {q : BitVec 64} {n : Nat} (hn : n ≤ 64)
    (h : InRange (B m + BitVec.ofNat 64 64) n q) : XT m q :=
  .inr (.inr (.inr (by unfold InRange at *; omega)))

/-! ## The offsets a callee keeps -/

/-- The stack and the registry: apart from the transcript. -/
def St (m : MachineData) (q : BitVec 64) : Prop := InRange (W m) (stack + 1408) q ∨ InRange base size q

theorem st_self {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 360) : ¬St m (selfOf m + BitVec.ofNat 64 i) :=
  fun h => h.elim (nin0 hpre.sN (wNw hpre.stk) hpre.sW (Nat.le_refl _) hi)
    (nin0 hpre.sN base_nw hpre.sG (Nat.le_refl _) hi)

theorem xt_st {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (W m) (stack + 1136) q ∨
    InRange (B m + BitVec.ofNat 64 64) 64 q) : St m q := by
  rcases xt_in hpre (.inr (.inr h)) with h' | h'
  · exfalso
    obtain ⟨j, hj, rfl⟩ := in_split h'
    rcases h with h | h
    · exact nin0 hpre.sN (wNw hpre.stk) hpre.sW (by omega) hj h
    · obtain ⟨hB, hW, h0, w0⟩ := geo hpre
      have e := out_nat hpre
      have a := hpre.sW
      have s0 := hpre.sN
      unfold Apart at a
      unfold NoWrap at s0
      unfold InRange at h
      rw [BitVec.toNat_sub, e, toNat_add_ofNat _ _ (by omega_only [s0, hj])] at h
      omega_only [h, a, s0, hW, h0, w0, hj]
  · exact .inl h'

/-- The word at `self + j`, `j` from 328 to 352, through a write missing it. -/
theorem keepw {m : MachineData} (hpre : Pre m) {d1 d2 : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d1 d2 X)
    {j : Nat} (hj : 328 ≤ j ∧ j ≤ 352)
    (hX : ∀ q, X q → InRange (selfOf m + BitVec.ofNat 64 j) 8 q → St m q) :
    X86.word d2 (selfOf m + BitVec.ofNat 64 j) = X86.word d1 (selfOf m + BitVec.ofNat 64 j) := by
  have s0 := hpre.sN
  unfold NoWrap at s0
  refine hf.word fun i hi h => ?_
  have hin : InRange (selfOf m + BitVec.ofNat 64 j) 8 (selfOf m + BitVec.ofNat 64 j + BitVec.ofNat 64 i) := by
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  have := hX _ h hin
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  exact st_self hpre (by omega) this

/-- A transcript byte below 328 misses `self + j` for `j ≥ 328`; the offsets' words miss each other. -/
theorem self_lo {m : MachineData} (hpre : Pre m) {q : BitVec 64} {j : Nat} (hj : 328 ≤ j ∧ j ≤ 352)
    (h : InRange (selfOf m) 328 q) : ¬InRange (selfOf m + BitVec.ofNat 64 j) 8 q := by
  have s0 := hpre.sN
  unfold NoWrap at s0
  intro h'
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h'
  omega

theorem self_mid {m : MachineData} (hpre : Pre m) {q : BitVec 64} {j o : Nat} (hj : 328 ≤ j ∧ j ≤ 352)
    (ho : 328 ≤ o ∧ o ≤ 352) (hjo : j + 8 ≤ o ∨ o + 8 ≤ j)
    (h : InRange (selfOf m + BitVec.ofNat 64 o) 8 q) :
    ¬InRange (selfOf m + BitVec.ofNat 64 j) 8 q := by
  have s0 := hpre.sN
  unfold NoWrap at s0
  intro h'
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h h'
  omega

/-! ## The frame's words -/

/-- The pushes and the return address. -/
def ws0 (m : MachineData) : List (Nat × BitVec 64) :=
  [(224, reg m .rbx), (232, reg m .r12), (240, reg m .r13), (248, reg m .r14), (256, reg m .r15), (264, reg m .rbp),
    (272, word m.dmem (rspOf m))]

/-- The setup's words: the query counts' slice, the levels, the configuration's pointers and copy. -/
def wsC (m : MachineData) (c : Cfg) : List (Nat × BitVec 64) :=
  [(16, qpOf m), (24, qlW m), (40, BitVec.ofNat 64 (LOf m - 1)), (48, BitVec.ofNat 64 (LOf m)), (136, c.pF),
    (144, BitVec.ofNat 64 (LOf m)), (152, c.pL), (160, BitVec.ofNat 64 c.cL), (168, c.pL),
    (176, BitVec.ofNat 64 (LOf m)), (184, BitVec.ofNat 64 c.cF), (192, c.pF), (200, BitVec.ofNat 64 (LOf m)),
    (208, qpOf m), (216, qlW m)]

def ws (m : MachineData) (c : Cfg) : List (Nat × BitVec 64) := ws0 m ++ wsC m c

/-- Offsets no callee and no call's walk writes: the locals at 8..64 and 128..272, the pushes, the return address. -/
def offOk (t : List (Nat × BitVec 64)) : Bool :=
  t.all fun p => (8 ≤ p.1 && p.1 + 8 ≤ 64) || (128 ≤ p.1 && p.1 + 8 ≤ 280)

omit [AllocModel] in
theorem ws_off (m : MachineData) (c : Cfg) : offOk (ws m c) = true := by
  simp [ws, ws0, wsC, offOk]

/-- Words at such offsets miss `XT`. -/
theorem words_XT {m : MachineData} (hpre : Pre m) {t : List (Nat × BitVec 64)} (hok : offOk t = true) :
    ∀ p ∈ t, ∀ i < 8, ¬XT m (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have s0 := hpre.sN
  have sW := hpre.sW
  unfold NoWrap at s0
  unfold Apart at sW
  intro p hp i hi
  have hpa := List.all_eq_true.mp hok p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpa
  have ho : 8 ≤ p.1 ∧ p.1 + 8 ≤ 280 := by omega
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 272 + p.1 + i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho, hi]), hB,
      Nat.add_assoc]
  rintro (h | h | h | h)
  · rw [inRange_iff (by omega_only [s0]), e] at h
    omega_only [h, sW, hW, h0, w0, ho, hi, s0]
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [s0])]; omega_only [s0]),
      toNat_add_ofNat _ _ (by omega_only [s0]), e] at h
    omega_only [h, sW, hW, h0, w0, ho, hi, s0]
  · rw [inRange_iff (by omega_only [w0]), e] at h
    omega_only [h, hW, h0, ho, hi]
  · rw [inRange_iff (by rw [out_nat hpre]; omega_only [h0]), out_nat hpre, e] at h
    omega_only [h, hpa, hi, h0]

/-- Words through a write in `XT`. -/
theorem words_xt {m : MachineData} (hpre : Pre m) {t : List (Nat × BitVec 64)} (hok : offOk t = true)
    {d d' : DataMem} (hw : WordsAt d (B m) t) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → XT m q) : WordsAt d' (B m) t :=
  hw.keep hf fun p hp i hi h => words_XT hpre hok p hp i hi (hX _ h)

/-- The call slot lies in `XT`. -/
theorem slot_xt {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 8 q) : XT m q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  refine .inr (.inr (.inl ?_))
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [h, hB, hW, h0, w0, this]

/-! ## The points -/

/-- **What every point after `derive_config` holds.** -/
structure PtB (m : MachineData) (c : Cfg) (st : MachineState) : Prop where
  r14 : reg st.data .r14 = selfOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  words : WordsAt st.data.dmem (B m) (ws m c)
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (Fr m)
  ko : Kept m.dmem st.data.dmem
  lv : Lv m st.data.dmem
  cfg : CfgB m c st.data.dmem

/-- **A point with the state in memory.** -/
structure At (k : Nat) (m : MachineData) (c : Cfg) (i : Nat) (x : WS) (K : WS → Res) (R : MachineData → Prop)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  b : PtB m c st
  run : runOf m = K x
  regs : R st.data
  mem : Mem m x.1 x.2.1 x.2.2 st.data.dmem
  gnd : X86.word st.data.dmem (selfOf m) = 0

/-- **Back from a callee** with result `r`. -/
structure Back (k : Nat) (m : MachineData) (c : Cfg) (i : Nat) (r : Res) (K : WS → Res) (R : MachineData → Prop)
    (g : Bool) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  b : PtB m c st
  run : runOf m = r.bind K
  rax : reg st.data .rax = resWord r
  ne : ∀ e, r = .error e → e ≠ 18446744073709551615#64
  regs : R st.data
  ok : ∀ x, r = .ok x → Mem m x.1 x.2.1 x.2.2 st.data.dmem ∧ (g = true → X86.word st.data.dmem (selfOf m) = 0)

/-- A walk's environment over the frame. -/
abbrev E1 (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(B m, 280)] (fun _ => 0) ret

theorem E1_wf {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) :
    (E1 m d ret).WF := by
  obtain ⟨hBm, hBn⟩ := B_ok hpre hk
  exact Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)

/-- The frame's word at `o`. -/
theorem E1_load {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64)
    {o : Nat} (ho : o + 8 ≤ 280) : (Sym.load 0 o 8).eval (E1 m d ret) = X86.word d.dmem (B m + BitVec.ofNat 64 o) :=
  load_eq (r := 0) rfl (B_ok hpre hk).1 ho

/-- A point's walk start, RSP at 8. -/
theorem E1_match {m : MachineData} {c : Cfg} {st : MachineState} (h : PtB m c st) (ret : BitVec 64) :
    Match (E1 m st.data ret) (init [280] [(.rsp, .ptr 0 8)]) st.data :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial

end

end X86.Pilot.RV2
