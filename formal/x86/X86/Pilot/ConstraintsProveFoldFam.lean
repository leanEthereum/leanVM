module

public import X86.Pilot.FoldStateTask
public import X86.Pilot.DispatchView

/-!
# `constraints::prove`: `fold_state`'s dispatch family

`fold_state` calls `dispatch(tasks, New_call_12, &closure)`, the closure (56 bytes) `highs` (pointer, length),
`&chunk`, `&r`, then `lows`' pointer, the chunk and `lows`' length. The family `fsF`: stack 880 (`FoldStateTask.T`
and the return address), inputs the closure, `chunk`, `r`, `highs` and `reduce`'s table, range `s..e`'s outputs its
own elements of `lows` (`outR`, from `chunk * s` to `min (chunk * e) len`), its result the elements folded. From the
dispatch entry's facts (`FsOk`), every range's entry meets `FoldStateTask.PreR` (`pre_of`) and its `PostR` is the
range's return (`out_of`), so `Tasks fsF d` from the task's contract (`fsTasks`).
-/

namespace X86.Pilot.ConstraintsProveFoldFam

open X86 X86.Sym X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

theorem az (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

/-! ## The closure seen from the dispatch entry -/

def cl (d : MachineData) : BitVec 64 := dataOf d
def cw (d : MachineData) (o : Nat) : BitVec 64 := word d.dmem (cl d + BitVec.ofNat 64 o)
def hiQ (d : MachineData) : BitVec 64 := cw d 0
def HQ (d : MachineData) : Nat := (cw d 8).toNat
def cpQ (d : MachineData) : BitVec 64 := cw d 16
def rQ (d : MachineData) : BitVec 64 := cw d 24
def loQ (d : MachineData) : BitVec 64 := cw d 32
def WQ (d : MachineData) : Nat := (cw d 40).toNat
def LQ (d : MachineData) : Nat := (cw d 48).toNat
def CQ (d : MachineData) : Nat := (word d.dmem (cpQ d)).toNat

/-- Range `s..e`'s elements of `lows`. -/
def outR (d : MachineData) (s e : Nat) : BitVec 64 × Nat :=
  (loQ d + BitVec.ofNat 64 (128 * (WQ d * s)), 128 * (min (WQ d * e) (LQ d) - WQ d * s))

section
variable [XHostV]

/-- The inputs: the closure, `chunk`, `r`, `highs`, `reduce`'s table. -/
def insQ (d : MachineData) : List (BitVec 64 × Nat) :=
  [(cl d, 56), (cpQ d, 8), (rQ d, 128), (hiQ d, 128 * HQ d), (AccReduce.T, 16)]

/-- **The task family.** -/
def fsF : Family where
  S := 880
  ro := fun d q => ∃ x ∈ insQ d, InRange x.1 x.2 q
  out := fun d s e q => InRange (outR d s e).1 (outR d s e).2 q
  post := fun _ s e m1 m1' => ∀ i, s ≤ i → i < e → ∀ j < FoldStateTask.cnt m1 i, ∀ w < 16,
    word m1'.dmem (FoldStateTask.loE m1 (FoldStateTask.Wn m1 * i + j) + BitVec.ofNat 64 (8 * w)) =
      FoldStateTask.newW m1 i j w

/-- **At the dispatch entry**: a positive chunk, each task's chunk starting inside `lows`, inside `highs`; the inputs
and `lows` data memory, not wrapping, nonempty; `lows` and `r` 32-byte aligned; the table's words; `lows` apart from
`highs`, `r`, the table, the closure and `chunk`, the closure from `chunk`. -/
structure FsOk (d : MachineData) : Prop where
  w0 : 0 < WQ d
  vB : ∀ i < nOf d, WQ d * i < LQ d
  hB : ∀ i < nOf d, CQ d * i ≤ HQ d
  ins : ∀ x ∈ insQ d, Mapped d.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧ 0 < x.2
  lMap : Mapped d.dmem (loQ d) (128 * LQ d)
  lNw : NoWrap (loQ d) (128 * LQ d)
  lAl : (loQ d).toNat % 32 = 0
  rAl : (rQ d).toNat % 32 = 0
  t0 : word d.dmem AccReduce.T = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  t1 : word d.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  cP : Apart (cl d) 56 (cpQ d) 8
  lH : Apart (loQ d) (128 * LQ d) (hiQ d) (128 * HQ d)
  lR : Apart (loQ d) (128 * LQ d) (rQ d) 128
  lT : Apart (loQ d) (128 * LQ d) AccReduce.T 16
  lC : Apart (loQ d) (128 * LQ d) (cl d) 56
  lP : Apart (loQ d) (128 * LQ d) (cpQ d) 8

variable {d m1 m1' : MachineData} {s e : Nat}

theorem mem_ins0 (d : MachineData) : (cl d, 56) ∈ insQ d := by simp [insQ]
theorem mem_ins1 (d : MachineData) : (cpQ d, 8) ∈ insQ d := by simp [insQ]
theorem mem_ins2 (d : MachineData) : (rQ d, 128) ∈ insQ d := by simp [insQ]
theorem mem_ins3 (d : MachineData) : (hiQ d, 128 * HQ d) ∈ insQ d := by simp [insQ]
theorem mem_ins4 (d : MachineData) : (AccReduce.T, 16) ∈ insQ d := by simp [insQ]

/-- An input's bytes at a range's entry are the dispatch entry's. -/
theorem agI (hi : TaskIn fsF d s e m1) {x : BitVec 64 × Nat} (hx : x ∈ insQ d) :
    ∀ q, InRange x.1 x.2 q → m1.dmem.get? q = d.dmem.get? q := fun q hq => hi.shared q (.inl ⟨x, hx, hq⟩)

theorem mapI (h : FsOk d) (hi : TaskIn fsF d s e m1) {x : BitVec 64 × Nat} (hx : x ∈ insQ d) :
    Mapped m1.dmem x.1 x.2 ∧ NoWrap x.1 x.2 :=
  ⟨mapped_of_agree (h.ins x hx).1 (h.ins x hx).2.1 (agI hi hx), (h.ins x hx).2.1⟩

/-- The task's stack misses a range of the footprint. -/
theorem kAp (hi : TaskIn fsF d s e m1) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hin : ∀ q, InRange a n q → fsF.ro d q ∨ fsF.out d s e q) : Apart a n (FoldStateTask.T m1) 888 :=
  apart_of_notIn hn (by decide) fun q hq hk => hi.apart q hk (hin q hq)

theorem kI (h : FsOk d) (hi : TaskIn fsF d s e m1) {x : BitVec 64 × Nat} (hx : x ∈ insQ d) :
    Apart x.1 x.2 (FoldStateTask.T m1) 888 :=
  kAp hi (h.ins x hx).2.2 fun _ hq => .inl ⟨x, hx, hq⟩

/-- The closure's words at a range's entry. -/
theorem cwS (h : FsOk d) (hi : TaskIn fsF d s e m1) {o : Nat} (ho : o + 8 ≤ 56) :
    word m1.dmem (cl d + BitVec.ofNat 64 o) = cw d o :=
  word_of_agree (h.ins _ (mem_ins0 d)).2.1 ho (agI hi (mem_ins0 d))

/-- The task's view of the closure is the dispatch entry's. -/
structure Same (d m1 : MachineData) (s e : Nat) : Prop where
  cl : FoldStateTask.clOf m1 = cl d
  hi : FoldStateTask.hiP m1 = hiQ d
  hn : FoldStateTask.Hn m1 = HQ d
  cp : FoldStateTask.cpOf m1 = cpQ d
  cn : FoldStateTask.Cn m1 = CQ d
  r : FoldStateTask.rP m1 = rQ d
  lo : FoldStateTask.loP m1 = loQ d
  wn : FoldStateTask.Wn m1 = WQ d
  ln : FoldStateTask.Ln m1 = LQ d
  s : FoldStateTask.sOf m1 = s
  e : FoldStateTask.eOf m1 = e

theorem same (h : FsOk d) (hi : TaskIn fsF d s e m1) (hs : s < e) (he : e ≤ nOf d) : Same d m1 s e := by
  have hc : FoldStateTask.clOf m1 = cl d := hi.data
  have w : ∀ o, o + 8 ≤ 56 → word m1.dmem (FoldStateTask.clOf m1 + BitVec.ofNat 64 o) = cw d o := fun o ho => by
    rw [hc]; exact cwS h hi ho
  have hn : nOf d < 2 ^ 64 := BitVec.isLt _
  have hcp : FoldStateTask.cpOf m1 = cpQ d := w 16 (by decide)
  refine ⟨hc, ?_, by unfold FoldStateTask.Hn FoldStateTask.Hw; rw [w 8 (by decide)]; rfl, hcp, ?_,
    w 24 (by decide), w 32 (by decide), by unfold FoldStateTask.Wn FoldStateTask.Ww; rw [w 40 (by decide)]; rfl,
    by unfold FoldStateTask.Ln FoldStateTask.Lw; rw [w 48 (by decide)]; rfl, ?_, ?_⟩
  · unfold FoldStateTask.hiP
    rw [← az (FoldStateTask.clOf m1)]
    exact w 0 (by decide)
  · unfold FoldStateTask.Cn FoldStateTask.Cw
    rw [hcp, ← az (cpQ d), word_of_agree (h.ins _ (mem_ins1 d)).2.1 (o := 0) (by simp)
      (agI hi (mem_ins1 d))]
    unfold CQ
    rw [show (cpQ d, 8).fst = cpQ d from rfl, az]
  · unfold FoldStateTask.sOf
    rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hs (Nat.le_trans he (Nat.le_of_lt hn)))
  · unfold FoldStateTask.eOf
    rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt he hn)

omit [XHostV] in
/-- The range's elements, as the task names them. -/
theorem outR_eq (hS : Same d m1 s e) :
    (FoldStateTask.loE m1 (FoldStateTask.lo0 m1), 128 * (FoldStateTask.lo1 m1 - FoldStateTask.lo0 m1)) =
      outR d s e := by
  unfold FoldStateTask.loE FoldStateTask.lo0 FoldStateTask.lo1 outR
  rw [hS.lo, hS.wn, hS.s, hS.e, hS.ln]

theorem outR_nat (h : FsOk d) (hs : s < e) (he : e ≤ nOf d) :
    (outR d s e).1.toNat = (loQ d).toNat + 128 * (WQ d * s) ∧
      WQ d * s < min (WQ d * e) (LQ d) := by
  have l0 := h.lNw
  unfold NoWrap at l0
  have hv := h.vB s (by omega)
  have hw := Nat.mul_lt_mul_of_pos_left hs h.w0
  refine ⟨toNat_add_ofNat _ _ (by omega), by omega⟩

/-- **`PreR` at every range's entry.** -/
theorem pre_of (h : FsOk d) (hi : TaskIn fsF d s e m1) (hs : s < e) (he : e ≤ nOf d) : FoldStateTask.PreR m1 := by
  have hS := same h hi hs he
  obtain ⟨k1, k2, k3⟩ : StackOk m1 880 := hi.stack
  have hT : (FoldStateTask.T m1).toNat = (rspOf m1).toNat - 880 := toNat_below k1
  obtain ⟨o1, o2⟩ := outR_nat h hs he
  have l0 := h.lNw
  unfold NoWrap at l0
  have hO := outR_eq hS
  have hO1 := congrArg Prod.fst hO
  have hO2 := congrArg Prod.snd hO
  simp only at hO1 hO2
  -- The range's elements: data memory at the dispatch entry, so at the task's.
  have oNw : NoWrap (outR d s e).1 (outR d s e).2 := by
    unfold NoWrap; rw [o1]; unfold outR; simp only; omega
  have oMd : Mapped d.dmem (outR d s e).1 (outR d s e).2 :=
    mapped_sub h.lMap h.lNw (by rw [o1]; omega) (by rw [o1]; unfold outR; simp only; omega)
  have oM : Mapped m1.dmem (outR d s e).1 (outR d s e).2 :=
    mapped_of_agree oMd oNw fun q hq => hi.shared q (.inr hq)
  have oK : Apart (outR d s e).1 (outR d s e).2 (FoldStateTask.T m1) 888 :=
    kAp hi (by unfold outR; simp only; omega) fun q hq => .inr hq
  have t0 : word m1.dmem AccReduce.T = word d.dmem AccReduce.T := by
    rw [← az AccReduce.T]
    exact word_of_agree (h.ins _ (mem_ins4 d)).2.1 (o := 0) (by simp) (agI hi (mem_ins4 d))
  have t1 : word m1.dmem (AccReduce.T + BitVec.ofNat 64 8) = word d.dmem (AccReduce.T + BitVec.ofNat 64 8) :=
    word_of_agree (h.ins _ (mem_ins4 d)).2.1 (o := 8) (by simp) (agI hi (mem_ins4 d))
  have i0 := mapI h hi (mem_ins0 d)
  have i1 := mapI h hi (mem_ins1 d)
  have i2 := mapI h hi (mem_ins2 d)
  have i3 := mapI h hi (mem_ins3 d)
  have i4 := mapI h hi (mem_ins4 d)
  refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, k1, k3, by unfold NoWrap; rw [hT]; omega, by rw [hS.cl]; exact i0.1,
    by rw [hS.cl]; exact i0.2, by rw [hS.cp]; exact i1.1, by rw [hS.cp]; exact i1.2, by rw [hO1, hO2]; exact oM,
    by rw [hS.lo, hS.ln]; exact h.lNw, by rw [hS.hi, hS.hn]; exact i3.1, by rw [hS.hi, hS.hn]; exact i3.2,
    by rw [hS.r]; exact i2.1, by rw [hS.r]; exact i2.2, by rw [hS.lo]; exact h.lAl, by rw [hS.r]; exact h.rAl,
    i4.1, i4.2, t0.trans h.t0, t1.trans h.t1, by rw [hS.cl]; exact kI h hi (mem_ins0 d),
    by rw [hS.cp]; exact kI h hi (mem_ins1 d), by rw [hS.cl, hS.cp]; exact h.cP, ?_,
    by rw [hS.hi, hS.hn]; exact kI h hi (mem_ins3 d), by rw [hS.r]; exact kI h hi (mem_ins2 d),
    kI h hi (mem_ins4 d), by rw [hS.lo, hS.ln, hS.hi, hS.hn]; exact h.lH, by rw [hS.lo, hS.ln, hS.r]; exact h.lR,
    by rw [hS.lo, hS.ln]; exact h.lT⟩
  · have e1 := hS.e
    rw [hS.wn, hS.ln]
    exact Nat.le_of_lt (h.vB i (by omega))
  · have e1 := hS.e
    rw [hS.cn, hS.hn]
    exact h.hB i (by omega)
  · unfold Apart at oK
    rw [o1] at oK
    unfold FoldStateTask.lo0 FoldStateTask.lo1
    rw [hS.lo, hS.wn, hS.s, hS.e, hS.ln]
    unfold outR at oK
    simp only at oK
    omega

/-- **`PostR` is the range's return.** -/
theorem out_of (h : FsOk d) (hi : TaskIn fsF d s e m1) (hs : s < e) (he : e ≤ nOf d)
    (hq : FoldStateTask.PostR m1 m1') : TaskOut fsF d s e m1 m1' := by
  have hS := same h hi hs he
  refine ⟨fun i h1 h2 j hj w hw => hq.1 i (by rw [hS.s]; exact h1) (by rw [hS.e]; exact h2) j hj w hw,
    hq.2.1.mono fun p hp => ?_, hq.2.2⟩
  rcases hp with hp | hp
  · refine .inl ?_
    have hO := outR_eq hS
    show InRange (outR d s e).1 (outR d s e).2 p
    rw [← hO]
    exact hp
  · exact .inr hp

/-- **The tasks' contracts** from the task's `PreR`/`PostR` contract at `call`. -/
theorem fsTasks (hfs : Spec (callOf d) FoldStateTask.PreR FoldStateTask.PostR) (h : FsOk d) : Tasks fsF d :=
  tasks_of hfs (fun _ _ _ hs he hi => pre_of h hi hs he) fun _ _ _ _ hs he hi hq => out_of h hi hs he hq


/-! ## The ranges' outputs -/

/-- A byte of range `s..e`'s outputs, as numbers. -/
theorem out_iff (h : FsOk d) (hs : s < e) (he : e ≤ nOf d) {q : BitVec 64} :
    fsF.out d s e q ↔ (loQ d).toNat + 128 * (WQ d * s) ≤ q.toNat ∧
      q.toNat < (loQ d).toNat + 128 * min (WQ d * e) (LQ d) := by
  obtain ⟨o1, o2⟩ := outR_nat h hs he
  have l0 := h.lNw
  unfold NoWrap at l0
  have hn : NoWrap (outR d s e).1 (outR d s e).2 := by unfold NoWrap; rw [o1]; unfold outR; simp only; omega
  show InRange (outR d s e).1 (outR d s e).2 q ↔ _
  rw [inRange_iff hn, o1]
  unfold outR
  simp only
  omega

/-- The outputs within `lows`. -/
theorem out_lows (h : FsOk d) (hs : s < e) (he : e ≤ nOf d) {q : BitVec 64} (hq : fsF.out d s e q) :
    InRange (loQ d) (128 * LQ d) q := by
  rw [out_iff h hs he] at hq
  rw [inRange_iff h.lNw]
  omega

/-- **`Pre.sub`**: a range's outputs are the whole's, off the inputs. -/
theorem fs_sub (h : FsOk d) : ∀ s e q, s < e → e ≤ nOf d → fsF.out d s e q → fsF.out d 0 (nOf d) q ∧ ¬fsF.ro d q := by
  intro s e q hs he hq
  have hn : 0 < nOf d := by omega
  have hq' := (out_iff h hs he).mp hq
  refine ⟨(out_iff h hn (Nat.le_refl _)).mpr ?_, fun ⟨x, hx, hxq⟩ => ?_⟩
  · have := Nat.mul_le_mul_left (WQ d) he
    omega
  · have hl := out_lows h hs he hq
    have ap : Apart (loQ d) (128 * LQ d) x.1 x.2 := by
      simp only [insQ, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h.lC
      · exact h.lP
      · exact h.lR
      · exact h.lH
      · exact h.lT
    have l0 := h.lNw
    have x0 := (h.ins x hx).2.1
    unfold NoWrap at l0 x0
    unfold Apart at ap
    rw [inRange_iff (by omega)] at hl hxq
    omega

/-- **`Pre.disj`**: ranges' outputs are disjoint. -/
theorem fs_disj (h : FsOk d) : ∀ s1 e1 s2 e2 q, s1 < e1 → e1 ≤ s2 → s2 < e2 → e2 ≤ nOf d →
    fsF.out d s1 e1 q → ¬fsF.out d s2 e2 q := by
  intro s1 e1 s2 e2 q h1 h2 h3 h4 hq1 hq2
  rw [out_iff h h1 (by omega)] at hq1
  rw [out_iff h h3 h4] at hq2
  have := Nat.mul_le_mul_left (WQ d) h2
  omega

end

end

end X86.Pilot.ConstraintsProveFoldFam
