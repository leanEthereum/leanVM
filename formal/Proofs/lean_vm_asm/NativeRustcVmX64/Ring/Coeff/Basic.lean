module

public import NativeRustcVmX64.Ring.Coeff.Exec
public import Bridge.Elf.X64.Spec.Mem
public meta import NativeRustcVmX64.Ring.Coeff.Exec
public meta import NativeRustcVmX64.Spec.Field

namespace NativeRustcVmX64.Ring.Coeff

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript LeafFrame
open NativeRustcVm.Transcript (off off_add off_zero toNat_off inRange_off_iff inRange_off_self)
open NativeRustcVm (EWAt EWsAt ewOf ewsOf WordAt)
open NativeVm.Model NativeRustcVm.Ring

@[expose] public section

abbrev f (m : MachineData) := reg m .rdi
abbrev g (m : MachineData) := reg m .rsi
abbrev out (m : MachineData) := reg m .rdx
abbrev B (m : MachineData) := stackBelow m 304
abbrev N := ringCoefficientsStack
abbrev W (m : MachineData) := InRange (out m) 1536
abbrev Ctx (m : MachineData) := Body m 304 N slots (W m)
abbrev loc (m : MachineData) (o : Nat) := off (B m) o
abbrev fp (m : MachineData) (p : Nat) := off (f m) (24 * p)
abbrev row (m : MachineData) (p : Nat) := off (out m) (192 * p)
abbrev cell (m : MachineData) (p j : Nat) := off (row m p) (24 * j)
abbrev slotG (m : MachineData) (j : Nat) := loc m (gOff j)

def rc (m : MachineData) (p : Nat) := rcAt (ewsOf m.dmem (f m) 8) (ewsOf m.dmem (g m) 8).toArray p
abbrev G (m : MachineData) (p j : Nat) := (rc m p).2.getD j 0
abbrev F (m : MachineData) (p : Nat) := ewOf m.dmem (fp m p)

/-- The nonvolatile loop bases and the spilled `f` pointer. -/
structure Bases (m : MachineData) (p : Nat) (d : MachineData) : Prop where
  out : reg d .rbx = Coeff.out m
  idx : reg d .r12 = BitVec.ofNat 64 (24 * p)
  tmp : reg d .rbp = loc m 8
  f : WordAt d.dmem (loc m 56) (UInt64.ofBitVec (Coeff.f m))

/-- Full preceding rows, then the current row through `j` columns. -/
def Rows (m : MachineData) (p j : Nat) (d : MachineData) : Prop :=
  EWsAt d.dmem (out m) (rc m p).1.toList ∧
  ∀ i < j, EWAt d.dmem (cell m p i) (F m p * G m p i)

/-- Working `G` has advanced exactly its first `j` elements. -/
def WorkG (m : MachineData) (p j : Nat) (d : MachineData) : Prop :=
  ∀ i < 8, EWAt d.dmem (slotG m i) (if i < j then EW.sqIter 8 (G m p i) else G m p i)

abbrev Same (d d' : MachineData) (R : BitVec 64 → Prop) := SameOutside d.dmem d'.dmem R
abbrev FrameRange (m : MachineData) (o n : Nat) := InRange (loc m o) n

end

public section

variable {m d d' : MachineData}

theorem frameLe : 304 ≤ N := by native_decide
theorem mulLe : 304 + ewMulStack ≤ N := by native_decide
theorem sqLe : 304 + ewSqIterStack ≤ N := by native_decide
theorem slotBounds : ∀ p ∈ slots, 256 ≤ p.1 ∧ p.1 + 8 ≤ 304 := by native_decide

variable [Labels]

theorem readableOut (h : RingCoefficientsPre m) : Readable m (out m) 1536 := h.2.2.2.1.1
theorem offOut (h : RingCoefficientsPre m) : OffStack m (out m) 1536 N := h.2.2.2.1.2

theorem frameWF {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (h : RingCoefficientsPre m) (hk : Kept m.dmem d.dmem)
    (hR : ∀ p ∈ rest, Readable m p.1 p.2)
    (hA : ((B m, 312) :: rest).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    (frameEnv m d 304 rest (fun _ ↦ 0) ret).WF :=
  frame_wf ⟨fun i hi ↦ hk _ (frame_mapped h.1 frameLe i hi), frame_noWrap h.1 frameLe⟩
    (fun p hp ↦ ⟨fun i hi ↦ hk _ ((hR p hp).1 i hi), (hR p hp).2⟩) hA

theorem bareWF {ret : BitVec 64} (h : RingCoefficientsPre m) (hk : Kept m.dmem d.dmem) :
    (frameEnv m d 304 [] (fun _ ↦ 0) ret).WF :=
  frameWF h hk nofun (List.pairwise_singleton _ _)


omit [Labels] in
theorem rangeSub {a q : BitVec 64} {size o n : Nat} (hnw : NoWrap a size) (ho : o + n ≤ size)
    (hn : 0 < n) (hq : InRange (off a o) n q) : InRange a size q := by
  have hw : a.toNat + size ≤ 2 ^ 64 := hnw
  have ht := toNat_off (b := a) (j := o) (by omega)
  rw [Sym.inRange_iff (by omega), ht] at hq
  rw [Sym.inRange_iff hw]
  omega

omit [Labels] in
theorem outsideOff {a : BitVec 64} {size o n i : Nat} (hnw : NoWrap a size) (ho : o + n ≤ size)
    (hi : i < size) (ha : i < o ∨ o + n ≤ i) : ¬ InRange (off a o) n (off a i) := by
  have hw : a.toNat + size ≤ 2 ^ 64 := hnw
  change ¬ NativeRustcVm.InRange (off a o) n (off a i)
  rw [inRange_off_iff (by omega) (by omega)]
  omega

omit [Labels] in
theorem apartOff {a b : BitVec 64} {n l i : Nat} (h : Apart a n b l)
    (hn : NoWrap a n) (hl : NoWrap b l) (hi : i < n) : ¬ InRange b l (off a i) :=
  fun hq ↦ NativeRustcVm.Apart.not_inRange h hn hl
    (inRange_off_self hi (by change a.toNat + n ≤ 2 ^ 64 at hn; omega)) hq

theorem offFrame {a : BitVec 64} {n i : Nat} (h : RingCoefficientsPre m)
    (ha : OffStack m a n N) (hn : NoWrap a n) (hi : i < n) : ¬ InRange (B m) 312 (off a i) :=
  apartOff (apart_frame ha h.1.1 frameLe) hn (frame_noWrap h.1 frameLe) hi

theorem outStack {i : Nat} (h : RingCoefficientsPre m) (hi : i < 1536) :
    ¬ StackWrites m N (off (out m) i) := by
  have hn : N ≤ (rspOf m).toNat := h.1.1
  have hb := stackBelow_toNat (m := m) (n := N) hn
  have h8 := h.1.2.1
  exact fun hq ↦ apartOff (offOut h) (readableOut h).2 (by unfold NoWrap; rw [hb]; omega) hi
    (inRange_mono hq (by omega))

theorem localOwn (h : RingCoefficientsPre m) {o n : Nat} (ho : o + n ≤ 304)
    {q : BitVec 64} (hq : FrameRange m o n q) : Own m N (W m) q :=
  (localArea h.1 frameLe (L := 304) (by native_decide) ho).own q hq

theorem rowRead (h : RingCoefficientsPre m) {p : Nat} (hp : p < 8) : Readable m (row m p) 192 := by
  refine ⟨fun i hi ↦ ?_, NativeRustcVm.NoWrap.sub (readableOut h).2 (by omega)⟩
  change (m.dmem.get? (row m p + BitVec.ofNat 64 i)).isSome
  rw [off_add]
  exact (readableOut h).1 _ (by omega)

theorem rowWF {p : Nat} {ret : BitVec 64} (h : RingCoefficientsPre m) (hp : p < 8)
    (hk : Kept m.dmem d.dmem) : (frameEnv m d 304 [(row m p, 192)] (fun _ ↦ 0) ret).WF := by
  apply frameWF h hk
  · intro a ha
    rw [List.mem_singleton] at ha
    subst a
    exact rowRead h hp
  · apply List.pairwise_pair.mpr
    have h₀ := apart_frame (offOut h) h.1.1 frameLe
    have h₁ : (out m).toNat + 1536 ≤ 2 ^ 64 := (readableOut h).2
    have he := toNat_off (b := out m) (j := 192 * p) (by omega)
    apply NativeRustcVmX64.Transcript.Apart.symm'
    change Apart (out m) 1536 (B m) 312 at h₀
    change Apart (row m p) 192 (B m) 312
    unfold Apart at *
    rw [he]
    omega

theorem fRead (h : RingCoefficientsPre m) (hc : Ctx m 0 d) {p : Nat} (hp : p < 8) :
    ewOf d.dmem (fp m p) = F m p := by
  apply NativeRustcVm.ewOf_congr
  intro i hi
  rw [off_add]
  have hpos : 24 * p + i < 192 := by omega
  apply hc.same
  rintro (ho | hs)
  · exact apartOff (NativeRustcVmX64.Transcript.Apart.symm' h.2.2.2.2.1)
      h.2.1.1.2 (readableOut h).2 hpos ho
  · have hn : N ≤ (rspOf m).toNat := h.1.1
    have hb := stackBelow_toNat (m := m) (n := N) hn
    have h8 := h.1.2.1
    have ha : OffStack m (f m) 192 N := h.2.1.2
    exact apartOff ha h.2.1.1.2 (by unfold NoWrap; rw [hb]; omega) hpos (inRange_mono hs (by omega))

omit [Labels] in
theorem wordKeep {a : BitVec 64} {w : UInt64} {R : BitVec 64 → Prop}
    (h : WordAt d.dmem a w) (hs : Same d d' R) (he : ∀ i < 8, ¬ R (off a i)) :
    WordAt d'.dmem a w := by
  exact NativeRustcVm.BytesAt.of_sameOutside h hs (fun i hi ↦ he i hi)

theorem frameCopy {r o i sz : Nat} {a : BitVec 64} {S : SState} {ret : BitVec 64}
    {rest : List (BitVec 64 × Nat)} {x : EW}
    (hm : Match (frameEnv m d 304 rest (fun _ ↦ 0) ret) S d')
    (hr : (frameEnv m d 304 rest (fun _ ↦ 0) ret).regions[r]? = some (a, sz))
    (ho : o + 24 ≤ sz) (hc : Copy24 S r o i) (hx : EWAt d.dmem (loc m i) x) :
    EWAt d'.dmem (off a o) x := by
  obtain ⟨h0, h1, h2⟩ := hc
  have he := Arrays.ewAt_of_writes hm hr ho h0 h1 h2
  let E := frameEnv m d 304 rest (fun _ ↦ 0) ret
  change EWAt d'.dmem (off a o) (ewArg (E.load 0 i 8) (E.load 0 (i + 8) 8) (E.load 0 (i + 16) 8)) at he
  rw [← Arrays.ewOf_loads _ 0 i] at he
  exact (NativeRustcVm.ewOf_of_ewAt hx) ▸ he

omit [Labels] in
theorem withinRange {E : Env} (hwf : E.WF) {w : Write} {r o n sz : Nat} {a q : BitVec 64}
    (hR : Within w r o n) (hr : E.regions[w.r]? = some (a, sz)) (hpos : 0 < n) (hsz : o + n ≤ sz)
    (h₁ : a.toNat + w.off ≤ q.toNat) (h₂ : q.toNat < a.toNat + w.off + w.n) :
    InRange (off a o) n q := by
  have hw := hwf.noWrap _ _ _ hr
  have hh := toNat_off (b := a) (j := o) (by omega)
  rcases hR with ⟨_, hl, hh'⟩
  rw [Sym.inRange_iff (by omega), hh]
  omega

omit [Labels] in
theorem rcSize1 {p : Nat} (hp : p ≤ 8) : (rc m p).1.size = 8 * p := by
  apply rcAt_size1
  simpa using hp

omit [Labels] in
theorem rcSize2 {p : Nat} (hp : p ≤ 8) : (rc m p).2.size = 8 := by
  rw [rc, rcAt_size2]
  · simp
  · simpa using hp

omit [Labels] in
theorem rcNext {p : Nat} (hp : p < 8) :
    rc m (p + 1) = ((rc m p).1 ++ (rc m p).2.map (F m p * ·), (rc m p).2.map (frobenius8 · 1)) := by
  have hl : p < (ewsOf m.dmem (f m) 8).length := by simpa using hp
  rw [rc, rcAt_succ _ _ hl, NativeRustcVm.getElem_ewsOf]
  rfl

omit [Labels] in
theorem gNext {p i : Nat} (hp : p < 8) (hi : i < 8) : G m (p + 1) i = EW.sqIter 8 (G m p i) := by
  have h₁ : i < (rc m p).2.size := by rw [rcSize2 (by omega)]; exact hi
  have h₂ : i < ((rc m p).2.map (frobenius8 · 1)).size := by simpa using h₁
  rw [show G m (p + 1) i = _ from congrArg (fun a : Array EW × Array EW ↦ a.2.getD i 0) (rcNext hp)]
  simp only [G, Array.getD, dite_eq_left h₂, dite_eq_left h₁]
  change ((rc m p).2.map (frobenius8 · 1))[i] = EW.sqIter 8 ((rc m p).2[i])
  rw [Array.getElem_map, frobenius8_one]

omit [Labels] in
theorem packRow {p : Nat} (hp : p < 8) (h : Rows m p 8 d) : EWsAt d.dmem (out m) (rc m (p + 1)).1.toList := by
  rw [rcNext hp, Array.toList_append, NativeRustcVm.ewsAt_append_iff, Array.length_toList, rcSize1 (by omega)]
  refine ⟨h.1, NativeRustcVm.ewsAt_iff.mpr fun i hi ↦ ?_⟩
  have h₁ : i < 8 := by simpa [rcSize2 (m := m) (by omega : p ≤ 8)] using hi
  have h₂ : i < (rc m p).2.size := by rw [rcSize2 (by omega)]; exact h₁
  have eq : out m + BitVec.ofNat 64 (24 * (8 * p)) + BitVec.ofNat 64 (24 * i) = cell m p i := by
    rw [show 24 * (8 * p) = 192 * p by omega]
  have hg : G m p i = (rc m p).2[i] := by
    rw [G, Array.getD, dite_eq_left h₂]
    rfl
  have hw := h.2 i h₁
  rw [hg] at hw
  simpa only [Array.getElem_toList, Array.getElem_map, eq] using hw

theorem missLow (h : RingCoefficientsPre m) {o n i : Nat} (hn : o + n ≤ 312) (hi : i < 312)
    (ha : i < o ∨ o + n ≤ i) : ¬ FrameRange m o n (loc m i) :=
  outsideOff (frame_noWrap h.1 frameLe) hn hi ha

omit [Labels] in
theorem cellOff (m : MachineData) (p j : Nat) : cell m p j = off (out m) (192 * p + 24 * j) := by
  show row m p + BitVec.ofNat 64 (24 * j) = _
  rw [off_add]

theorem cellOwn (h : RingCoefficientsPre m) {p j : Nat} (hp : p < 8) (hj : j < 8)
    {q : BitVec 64} (hq : InRange (cell m p j) 24 q) : W m q := by
  rw [cellOff] at hq
  exact rangeSub (readableOut h).2 (by omega) (by native_decide) hq

omit [Labels] in
theorem preserveG {p j : Nat} {R : BitVec 64 → Prop} (hg : WorkG m p j d) (hs : Same d d' R)
    (hm : ∀ i < 8, ∀ b < 24, ¬ R (loc m (gOff i + b))) : WorkG m p j d' := by
  intro i hi
  refine ewKeep (hg i hi) hs fun b hb ↦ ?_
  change ¬ R (slotG m i + BitVec.ofNat 64 b)
  rw [off_add]
  exact hm i hi b hb
omit [Labels] in

theorem updateG {p j : Nat} {R : BitVec 64 → Prop} (_hj : j < 8)
    (hg : WorkG m p j d) (hs : Same d d' R) (hn : EWAt d'.dmem (slotG m j) (EW.sqIter 8 (G m p j)))
    (hm : ∀ i < 8, i ≠ j → ∀ b < 24, ¬ R (loc m (gOff i + b))) : WorkG m p (j + 1) d' := by
  intro i hi
  by_cases he : i = j
  · subst i
    simpa only [ite_eq_left (Nat.lt_succ_self j)] using hn
  · have eq : (i < j + 1) ↔ (i < j) := by omega
    simp only [eq]
    refine ewKeep (hg i hi) hs fun b hb ↦ ?_
    change ¬ R (slotG m i + BitVec.ofNat 64 b)
    rw [off_add]
    exact hm i hi he b hb

theorem keepRows {p j : Nat} {R : BitVec 64 → Prop} (_h : RingCoefficientsPre m) (hp : p < 8) (hj : j ≤ 8)
    (hr : Rows m p j d) (hs : Same d d' R) (hm : ∀ i < 192 * p + 24 * j, ¬ R (off (out m) i)) :
    Rows m p j d' := by
  refine ⟨NativeRustcVm.BytesAt.of_sameOutside hr.1 hs (fun i hi ↦ ?_), fun i hi ↦ ?_⟩
  · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, rcSize1 (by omega)] at hi
    exact hm _ (by omega)
  · refine ewKeep (hr.2 i hi) hs fun b hb ↦ ?_
    change ¬ R (cell m p i + BitVec.ofNat 64 b)
    rw [cellOff, off_add]
    exact hm _ (by omega)

theorem addRowCell {p j : Nat} {R : BitVec 64 → Prop} (h : RingCoefficientsPre m) (hp : p < 8) (hj : j < 8)
    (hr : Rows m p j d) (hs : Same d d' R) (hn : EWAt d'.dmem (cell m p j) (F m p * G m p j))
    (hm : ∀ i < 192 * p + 24 * j, ¬ R (off (out m) i)) : Rows m p (j + 1) d' := by
  have hr' := keepRows h hp (by omega) hr hs hm
  refine ⟨hr'.1, fun i hi ↦ ?_⟩
  by_cases he : i = j
  · subst i
    exact hn
  · exact hr'.2 i (by omega)

omit [Labels] in
theorem keepBases {p : Nat} {R : BitVec 64 → Prop} (hb : Bases m p d) (hs : Same d d' R)
    (hr : reg d' .rbx = reg d .rbx) (hi : reg d' .r12 = reg d .r12)
    (ht : reg d' .rbp = reg d .rbp) (hm : ∀ i, 56 ≤ i → i < 64 → ¬ R (loc m i)) : Bases m p d' :=
  ⟨hr.trans hb.out, hi.trans hb.idx, ht.trans hb.tmp, wordKeep hb.f hs (fun i hi ↦ by
    change ¬ R (loc m 56 + BitVec.ofNat 64 i)
    rw [off_add]
    exact hm _ (by omega) (by omega))⟩

omit [Labels] in
theorem callBases {p : Nat} {R : BitVec 64 → Prop} (hb : Bases m p d) (hs : Same d d' R)
    (hsv : Saved d d') (hm : ∀ i, 56 ≤ i → i < 64 → ¬ R (loc m i)) : Bases m p d' :=
  keepBases hb hs (hsv.1 .rbx rfl) (hsv.1 .r12 rfl) (hsv.1 .rbp rfl) hm

theorem rowAlias {p : Nat} {ret : BitVec 64} (hb : Bases m p d) :
    rowKey.eval (frameEnv m d 304 [(row m p, 192)] (fun _ ↦ 0) ret) = row m p := by
  change reg d .rbx + reg d .r12 * 8#64 = out m + BitVec.ofNat 64 (192 * p)
  rw [hb.out, hb.idx]
  rw [← BitVec.ofNat_mul, show 24 * p * 8 = 192 * p by omega]

theorem prodChange {p j n : Nat} {ret : BitVec 64} {S : SState}
    (hwf : (frameEnv m d 304 [(row m p, 192)] (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m d 304 [(row m p, 192)] (fun _ ↦ 0) ret) S d')
    (hj : j < 8) (hn : 0 < n) (hn' : n ≤ 312) (hw : ∀ w ∈ S.mem, Within w 0 0 n ∨ Within w 1 (24 * j) 24) :
    Same d d' (fun q ↦ FrameRange m 0 n q ∨ InRange (cell m p j) 24 q) := by
  apply writesOutside hm hwf
  intro w hmem a sz ha q hq hq'
  rcases hw w hmem with h₀ | h₁
  · have eq := h₀.1
    rw [eq] at ha
    change some (B m, 312) = some (a, sz) at ha
    cases ha
    exact .inl (withinRange hwf h₀ (by simp [eq]; rfl) hn (by omega) hq hq')
  · have eq := h₁.1
    rw [eq] at ha
    change some (row m p, 192) = some (a, sz) at ha
    cases ha
    exact .inr (withinRange hwf h₁ (by simp [eq]; rfl) (by native_decide) (by omega) hq hq')

theorem frobChange {j : Nat} {ret : BitVec 64} {S : SState}
    (hwf : (frameEnv m d 304 [] (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m d 304 [] (fun _ ↦ 0) ret) S d')
    (hj : j < 8) (hw : ∀ w ∈ S.mem, Within w 0 0 32 ∨ Within w 0 (gOff j) 24) :
    Same d d' (fun q ↦ FrameRange m 0 32 q ∨ FrameRange m (gOff j) 24 q) := by
  apply writesOutside hm hwf
  intro w hmem a sz ha q hq hq'
  have eq := (hw w hmem).elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hr := ha
  rw [eq] at ha
  change some (B m, 312) = some (a, sz) at ha
  cases ha
  rcases hw w hmem with h₀ | h₁
  · exact .inl (withinRange hwf h₀ hr (by native_decide) (by native_decide) hq hq')
  · exact .inr (withinRange hwf h₁ hr (by native_decide) (by unfold gOff; omega) hq hq')

theorem afterProd {p j o o' n : Nat} {ret : BitVec 64} {S : SState} (h : RingCoefficientsPre m)
    (hc : Ctx m o d) (hp : p < 8) (hj : j < 8)
    (hwf : (frameEnv m d 304 [(row m p, 192)] (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m d 304 [(row m p, 192)] (fun _ ↦ 0) ret) S d')
    (hs : MidOk 304 o' slots S = true) (hchg : Same d d' (fun q ↦ FrameRange m 0 n q ∨ InRange (cell m p j) 24 q))
    (hle : n ≤ 304) : Ctx m o' d' :=
  hc.block hwf hm hs (fun p hp ↦ (slotBounds p hp).2)
    (NativeRustcVm.SameOutside.mono hchg fun q hq ↦ hq.elim
      (localOwn h (by omega)) (fun hq' ↦ .inl (cellOwn h hp hj hq')))

theorem rowPrefixMiss {p j i : Nat} (h : RingCoefficientsPre m) (hp : p < 8) (hj : j < 8)
    (hi : i < 192 * p + 24 * j) : ¬ InRange (cell m p j) 24 (off (out m) i) := by
  rw [cellOff]
  exact outsideOff (readableOut h).2 (by omega) (by omega) (.inl hi)

theorem frameMissOutput {o n i : Nat} (h : RingCoefficientsPre m) (hn : o + n ≤ 312)
    (hpos : 0 < n) (hi : i < 1536) : ¬ FrameRange m o n (off (out m) i) :=
  fun hp ↦ offFrame h (offOut h) (readableOut h).2 hi (rangeSub (frame_noWrap h.1 frameLe) hn hpos hp)

theorem cellMissFrame {p j i : Nat} (h : RingCoefficientsPre m) (hp : p < 8) (hj : j < 8)
    (hi : i < 312) : ¬ InRange (cell m p j) 24 (loc m i) := by
  intro hq
  exact apartOff (NativeRustcVmX64.Transcript.Apart.symm' (apart_frame (offOut h) h.1.1 frameLe))
    (frame_noWrap h.1 frameLe) (readableOut h).2 hi (cellOwn h hp hj hq)

theorem callMissFrame (h : RingCoefficientsPre m) {C i : Nat} (hC : 304 + C ≤ N)
    (hc : Ctx m 0 d) (hi : i < 312) : ¬ StackWrites d C (loc m i) := by
  have hh : CallArea m 304 N 0 (W m) _ := calleeArea h.1 hC (hc.frame.sp.trans (off_zero _))
  exact hh.spared i (Nat.zero_le _) hi
end
end NativeRustcVmX64.Ring.Coeff
