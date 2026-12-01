module

public import X86.Pilot.ADCuts
public import X86.Pilot.ADAbsorb
public import X86.Cfg.Tac2

/-!
# `aggregate_deferred_claims`: the steps' kit

The frame's numbers (`geo`, `fa_nat`), region 0 of the walks (`r0`, the stack from `G m - 8` to the stack arguments'
end), the stack below the saves (`Lo`), and what every cut keeps carried through a write there (`body_lo`, `heap_lo`,
`fsAt_keep`, `ws_keep`).
-/

namespace X86.Pilot.ADKit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADModel
open X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel

@[expose] public section

/-- Two ranges of a separated list. -/
theorem Sep.ap {l : List (BitVec 64 × Nat)} (h : Sep l) {i j : Nat} (hij : i < j) (hj : j < l.length) :
    l[i].2 ≠ 0 → l[j].2 ≠ 0 → Apart l[i].1 l[i].2 l[j].1 l[j].2 :=
  List.pairwise_iff_getElem.mp h i j (by omega) hj hij

section
variable [XHostV] [AllocModel] {K Kc : Nat} {m : MachineData}

/-- Region 0's base. -/
def R0 (m : MachineData) : BitVec 64 := G m - 8#64

/-- **The frame's numbers.** -/
theorem geo (hpre : Pre K Kc m) :
    stack + K ≤ (rspOf m).toNat ∧ 1000 + Kc + 4096 ≤ K ∧ (rspOf m).toNat + 24 ≤ 2 ^ 64 ∧
    (W K m).toNat = (rspOf m).toNat - (stack + K) ∧ (G m).toNat = (rspOf m).toNat - 1000 ∧
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (R0 m).toNat = (rspOf m).toNat - 1008 ∧
    (rspOf m + 8#64).toNat = (rspOf m).toNat + 8 := by
  have h1 := hpre.stk.sp
  have h2 := hpre.kLo
  have h3 := hpre.aLt
  have hg : (G m).toNat = (rspOf m).toNat - 1000 := toNat_below (by omega)
  refine ⟨h1, h2, h3, toNat_below h1, hg, toNat_below (by omega), ?_, toNat_add_ofNat _ _ (by omega)⟩
  unfold R0
  rw [toNat_below (by rw [hg]; omega), hg]
  omega

theorem w_le (hpre : Pre K Kc m) : (W K m).toNat + 5096 + Kc ≤ (rspOf m).toNat := by
  have h1 := hpre.stk.sp
  have h2 := hpre.kLo
  unfold W
  rw [toNat_below h1]
  omega

theorem fa_nat (hpre : Pre K Kc m) {o : Nat} (ho : o ≤ 1023) : (fa m o).toNat = (G m).toNat + o := by
  obtain ⟨-, -, h3, -, hg, -⟩ := geo hpre
  exact toNat_add_ofNat _ _ (by omega)

omit [XHostV] [AllocModel] in
theorem r0_add (m : MachineData) (o : Nat) : R0 m + BitVec.ofNat 64 (o + 8) = fa m o := by
  unfold R0 fa
  rw [show o + 8 = 8 + o from Nat.add_comm _ _, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

omit [XHostV] [AllocModel] in
theorem r0_8 (m : MachineData) : R0 m + BitVec.ofNat 64 8 = G m := by
  unfold R0
  exact BitVec.sub_add_cancel _ _

/-- The stack below the saves. -/
def Lo (K : Nat) (m : MachineData) (q : BitVec 64) : Prop := (W K m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat

/-- The window's bytes miss the registry. -/
theorem win_reg (hpre : Pre K Kc m) {q : BitVec 64} (hq : (W K m).toNat ≤ q.toNat)
    (hq' : q.toNat < (rspOf m).toNat + 8) : ∀ i < size, base + BitVec.ofNat 64 i ≠ q := by
  obtain ⟨h1, -, h3, hw, -⟩ := geo hpre
  have wG := hpre.stk.wG
  have bnw := AllocModel.base_nw
  unfold Apart at wG
  unfold NoWrap at bnw
  intro i hi he
  rw [← he, toNat_add_ofNat _ _ (by omega)] at hq hq'
  omega

/-- **What every cut keeps, through writes below the saves.** -/
theorem body_lo (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {d' : MachineData} {pc : Int64}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem X) (hX : ∀ q, X q → Lo K m q)
    (hk : Kept st.data.dmem d'.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m) :
    Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, -, h3, hw, -, hs, -, h8⟩ := geo hpre
  refine ⟨hsp, hB.saves.keep hf fun p hp i hi hx => ?_, ⟨?_, ?_⟩, hdf.trans hB.df, ?_, hB.ko.trans hk, ?_⟩
  · have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := (hX _ hx).2
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  · rw [hf.word fun i hi hx => by
      have := (hX _ hx).2
      rw [toNat_add_ofNat _ _ (by omega), h8] at this
      omega]
    exact hB.args.1
  · rw [hf.word fun i hi hx => by
      have := (hX _ hx).2
      rw [toNat_add_ofNat _ _ (by rw [show (rspOf m + 16#64).toNat = (rspOf m).toNat + 16 from
        toNat_add_ofNat _ _ (by omega)]; omega), show (rspOf m + 16#64).toNat = (rspOf m).toNat + 16 from
        toNat_add_ofNat _ _ (by omega)] at this
      omega]
    exact hB.args.2
  · refine (hB.fr.trans hf).mono fun q h => h.elim id fun hx => .inl ⟨(W K m, stack + K + 8), by simp [wrL], ?_⟩
    obtain ⟨a, b⟩ := hX q hx
    show InRange (W K m) (stack + K + 8) q
    rw [inRange_iff (by omega)]
    omega
  · intro q hq hn
    rw [live_eq hf (fun i hi hx => win_reg hpre (hX _ hx).1 (by have := (hX _ hx).2; omega) i hi rfl) q]
    exact hB.lv q hq hn

/-- **The vectors at a cut, through writes in the window** that miss their headers. -/
theorem heap_lo (hpre : Pre K Kc m) {d d' : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d hs ex) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8)
    (hh : ∀ v ∈ hs, ∀ i < 24, ¬X (v + BitVec.ofNat 64 i)) (hk : Kept d d') : Heap K m d' hs ex := by
  have hw : ∀ v ∈ hs, ∀ o, o ≤ 16 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) :=
    fun v hv o ho => hf.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hh v hv (o + i) (by omega)
  have hw0 : ∀ v ∈ hs, word d' v = word d v := fun v hv => by
    have := hw v hv 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hlive : ∀ q, live d' q = live d q :=
    live_eq hf fun i hi hx => win_reg hpre (hX _ hx).1 (hX _ hx).2 i hi rfl
  have hblk : ∀ v ∈ hs, blkR d' v 16 = blkR d v 16 := fun v hv => by
    unfold blkR blkAt capAt ptrAt
    rw [hw0 v hv, hw v hv 8 (by decide)]
  have hmap : hs.map (blkR d' · 16) = hs.map (blkR d · 16) := List.map_congr_left hblk
  refine ⟨fun v hv => ?_, by rw [hmap]; exact hH.sep, by rw [hmap]; exact hH.new,
    fun r hr h0 => by rw [hlive]; exact hH.exLive r hr h0⟩
  exact (hH.vec v hv).keep (hw0 v hv) (hw v hv 8 (by decide)) (by unfold lenAt; rw [hw v hv 16 (by decide)]) hlive hk

omit [XHostV] [AllocModel] in
/-- **The transcript, through writes that miss it.** -/
theorem fsAt_keep {d d' : DataMem} {f : Fs} (h : FsAt m d f) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ i < 232, ¬X (fa m 488 + BitVec.ofNat 64 i)) : FsAt m d' f :=
  ⟨(fsOf_congr fun i hi => hf _ (hX i hi)).trans h.1, (hf.word fun i hi => hX i (by omega)).trans h.2⟩

/-- **Frame words, through writes outside `[G + a, G + b)`.** -/
theorem ws_keep (hpre : Pre K Kc m) {d d' : DataMem} {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) ws)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a b : Nat}
    (hX : ∀ q, X q → q.toNat < (G m).toNat + a ∨ (G m).toNat + b ≤ q.toNat)
    (hws : ws.all (fun p => decide (a ≤ p.1 ∧ p.1 + 8 ≤ b ∧ p.1 ≤ 1000)) = true) : WordsAt d' (G m) ws := by
  obtain ⟨-, -, h3, -, hg, -⟩ := geo hpre
  refine h.keep hf fun p hp i hi hx => ?_
  have hq := of_decide_eq_true (List.all_eq_true.mp hws p hp)
  have := hX _ hx
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- A walk's frame in region 0, by ranges, as numbers. -/
def InLim (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  ∃ p ∈ lim, (R0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + p.2.2

/-- A frame in region 0 below the saves. -/
theorem lim_lo (hpre : Pre K Kc m) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => decide (p.2.2 ≤ 960)) = true) : ∀ q, InLim m lim q → Lo K m q := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, -⟩ := geo hpre
  intro q ⟨p, hp, a, b⟩
  have := of_decide_eq_true (List.all_eq_true.mp hl p hp)
  exact ⟨by omega, by omega⟩

omit [XHostV] [AllocModel] in
/-- A frame in region 0 outside `[R0 + a, R0 + b)`. -/
theorem lim_out {lim : List (Nat × Nat × Nat)} {a b : Nat}
    (hl : lim.all (fun p => decide (p.2.2 ≤ a ∨ b ≤ p.2.1)) = true) :
    ∀ q, InLim m lim q → q.toNat < (R0 m).toNat + a ∨ (R0 m).toNat + b ≤ q.toNat := by
  intro q ⟨p, hp, x, y⟩
  have := of_decide_eq_true (List.all_eq_true.mp hl p hp)
  omega

/-- The transcript's bytes, as numbers. -/
theorem fs_nat (hpre : Pre K Kc m) {i : Nat} (hi : i < 232) :
    (fa m 488 + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 496 + i := by
  obtain ⟨h1, h2, h3, -, hg, -, hr, -⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by rw [fa_nat hpre (by decide)]; omega), fa_nat hpre (by decide)]
  omega

/-! ## The writable ranges, the read-only ones, region 0 -/

omit [XHostV] [AllocModel] in
theorem trunc_eq {a : BitVec 64} (h : a.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 a = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

/-- `sums`' block apart from the window, the stack arguments, the slot and `sums`' header. -/
theorem wsep (hpre : Pre K Kc m) (h0 : (sBlk m).2 ≠ 0) :
    Apart (W K m) (stack + K + 8) (sBlk m).1 (sBlk m).2 ∧ Apart (rspOf m + 8#64) 16 (sBlk m).1 (sBlk m).2 ∧
      Apart (outOf m) 64 (sBlk m).1 (sBlk m).2 ∧ Apart (sv m) 24 (sBlk m).1 (sBlk m).2 :=
  ⟨Sep.ap hpre.wSep (i := 1) (j := 4) (by decide) (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) h0,
    Sep.ap hpre.wSep (i := 2) (j := 4) (by decide) (by simp [wrL]) (by simp [wrL]) h0,
    Sep.ap hpre.wSep (i := 0) (j := 4) (by decide) (by simp [wrL]) (by simp [wrL]) h0,
    Sep.ap hpre.wSep (i := 3) (j := 4) (by decide) (by simp [wrL]) (by simp [wrL]) h0⟩

/-- The writable ranges do not wrap. -/
theorem wr_nw (hpre : Pre K Kc m) : ∀ w ∈ wrL K m, NoWrap w.1 w.2 := by
  intro w hw
  simp only [wrL, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpre.oNw
  · exact hpre.stk.wNw
  · exact hpre.aNw
  · exact hpre.sNw
  · by_cases h : capAt m.dmem (sv m) = 0
    · show NoWrap (ptrAt m.dmem (sv m)) (blkAt m.dmem (sv m) 16)
      unfold blkAt NoWrap
      rw [ite_eq_left h]
      have := (ptrAt m.dmem (sv m)).isLt
      omega
    · show NoWrap (ptrAt m.dmem (sv m)) (blkAt m.dmem (sv m) 16)
      unfold blkAt
      rw [ite_eq_right h]
      exact (hpre.sVec.own h).2.2.2.1
  · exact AllocModel.base_nw

/-- A byte of a range apart from the writable ones is in none of them. -/
theorem not_wr (hpre : Pre K Kc m) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hap : ∀ w ∈ wrL K m, w.2 ≠ 0 → Apart a n w.1 w.2) {i : Nat} (hi : i < n) :
    ¬InAny (wrL K m) (a + BitVec.ofNat 64 i) := by
  rintro ⟨w, hw, hin⟩
  have h0 : w.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  have hA := hap w hw h0
  have hN := wr_nw hpre w hw
  unfold Apart at hA
  unfold NoWrap at hnw hN
  rw [inRange_iff hN, toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- **A read-only byte at a cut** is the entry's. -/
theorem ro_same (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {r : BitVec 64 × Nat}
    (hr : r ∈ roL m) {i : Nat} (hi : i < r.2) : st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) =
      m.dmem.get? (r.1 + BitVec.ofNat 64 i) :=
  hB.fr _ fun h => h.elim (not_wr hpre (hpre.roMap r hr).2 (fun w hw h0 => hpre.roSep r hr w hw (by omega) h0) hi)
    fun hn => by have := (hpre.roMap r hr).1 i hi; rw [hn] at this; simp at this

theorem ro_map (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {r : BitVec 64 × Nat}
    (hr : r ∈ roL m) : Mapped st.data.dmem r.1 r.2 := fun i hi => by
  rw [ro_same hpre hB hr hi]; exact (hpre.roMap r hr).1 i hi

/-- A read-only range is apart from the window. -/
theorem ro_win (hpre : Pre K Kc m) {r : BitVec 64 × Nat} (hr : r ∈ roL m) (h0 : r.2 ≠ 0) :
    Apart r.1 r.2 (W K m) (stack + K + 8) :=
  hpre.roSep r hr (W K m, stack + K + 8) (by simp [wrL]) h0 (by show stack + K + 8 ≠ 0; omega)

/-- A read-only byte is not below the saves. -/
theorem ro_lo (hpre : Pre K Kc m) {r : BitVec 64 × Nat} (hr : r ∈ roL m) {i : Nat} (hi : i < r.2) :
    ¬Lo K m (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨h1, -, h3, hw, -, hs, -⟩ := geo hpre
  have hA := ro_win hpre hr (by omega)
  have hN := (hpre.roMap r hr).2
  unfold Apart at hA
  unfold NoWrap at hN
  intro ⟨a, b⟩
  rw [toNat_add_ofNat _ _ (by omega)] at a b
  omega

/-- The window and the stack arguments at a cut: region 0 mapped. -/
theorem r0_map (hpre : Pre K Kc m) {d : DataMem} (hk : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2)) :
    Mapped d (R0 m) 1032 ∧ NoWrap (R0 m) 1032 := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hsn := wr_nw hpre (sBlk m) (by simp [wrL])
  unfold NoWrap at hsn
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega⟩
  have hq : (R0 m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 1008 + i := by
    rw [toNat_add_ofNat _ _ (by omega), hr]
  refine hk _ (fun hin => ?_) ?_
  · have h0 : (sBlk m).2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
    obtain ⟨a1, a2, -, -⟩ := wsep hpre h0
    unfold Apart at a1 a2
    rw [inRange_iff hsn, hq] at hin
    omega
  · by_cases hl : i < 1016
    · have e : R0 m + BitVec.ofNat 64 i = W K m + BitVec.ofNat 64 (stack + K - 1008 + i) := by
        apply BitVec.eq_of_toNat_eq
        rw [hq, toNat_add_ofNat _ _ (by omega), hw]
        omega
      rw [e]
      exact hpre.stk.wMap _ (by omega)
    · have e : R0 m + BitVec.ofNat 64 i = rspOf m + 8#64 + BitVec.ofNat 64 (i - 1016) := by
        apply BitVec.eq_of_toNat_eq
        rw [hq, toNat_add_ofNat _ _ (by omega), h8]
        omega
      rw [e]
      exact hpre.aMap _ (by omega)

/-- The window at a cut. -/
theorem win_map (hpre : Pre K Kc m) {d : DataMem} (hk : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2)) :
    Mapped d (W K m) (stack + K + 8) := fun i hi => by
  obtain ⟨h1, h2, h3, hw, -⟩ := geo hpre
  have hsn := wr_nw hpre (sBlk m) (by simp [wrL])
  have hwn := hpre.stk.wNw
  unfold NoWrap at hsn hwn
  refine hk _ (fun hin => ?_) (hpre.stk.wMap i hi)
  have h0 : (sBlk m).2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  obtain ⟨a1, -, -, -⟩ := wsep hpre h0
  unfold Apart at a1
  rw [inRange_iff hsn, toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- **`sums`' header and block, through writes in the window.** -/
theorem sums_win (hpre : Pre K Kc m) {d d' : DataMem} (h : SumsAt m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8) :
    SumsAt m d' := fun q hq => by
  refine (hf q fun hx => ?_).trans (h q hq)
  obtain ⟨h1, -, h3, hw, -, hs, -, -⟩ := geo hpre
  obtain ⟨a, b⟩ := hX q hx
  have hsn := wr_nw hpre (sBlk m) (by simp [wrL])
  have hvn := hpre.sNw
  have hA : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  unfold NoWrap at hsn hvn
  unfold Apart at hA
  rcases hq with hq | hq
  · rw [inRange_iff hvn] at hq; omega
  · have h0 : (sBlk m).2 ≠ 0 := fun e => by unfold InRange at hq; rw [e] at hq; omega
    have a1 := (wsep hpre h0).1
    unfold Apart at a1
    rw [inRange_iff hsn] at hq
    omega

/-- **`sums`' header and block, through writes below the saves.** -/
theorem sums_lo (hpre : Pre K Kc m) {d d' : DataMem} (h : SumsAt m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → Lo K m q) : SumsAt m d' :=
  sums_win hpre h hf fun q hx => by
    obtain ⟨-, -, -, -, -, hs, -, -⟩ := geo hpre
    have := w_le hpre
    exact ⟨(hX q hx).1, by have := (hX q hx).2; omega⟩

/-- A part of the window. -/
theorem win_part (hpre : Pre K Kc m) {d : DataMem} (hM : Mapped d (W K m) (stack + K + 8)) {b : BitVec 64} {n : Nat}
    (h1 : (W K m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) : Mapped d b n ∧ NoWrap b n := by
  obtain ⟨-, -, h3, hw, -⟩ := geo hpre
  have := hpre.stk.sp
  exact part_ok hM hpre.stk.wNw (Kept.refl _) h1 (by omega)

end

end

end X86.Pilot.ADKit
