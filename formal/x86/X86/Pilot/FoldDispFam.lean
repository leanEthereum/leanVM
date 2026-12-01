module

public import X86.Pilot.FoldDispVal

/-!
# `Lanes::fold`'s dispatch family

`Lanes::fold` calls `dispatch(chunks, New_call_33, &closure)`. The family `famB`: stack 1376 (`NC33Model.Pre` reads
1376 bytes from 1368 below the task's RSP), inputs the closure, `stride`, `self`, `alpha`, `beta`, the lane buffer and
the two tables, range `s..e`'s outputs its chunks of 128 bytes (none past `n_tasks`: `Pre.disj` quantifies over every
range), its result `NC33Model.Done`. From what `Lanes::fold` knows at the call (`At`), the task's contract gives
`Tasks famB m` (`tasks`), and the join every chunk below `chunks` over the dispatch entry's values (`rows`).
-/

namespace X86.Pilot.FoldDispFam

open X86 X86.Sym X86.Pilot.DispatchKit X86.Pilot.FoldDispVal
open X86.End (stackWin)

@[expose] public section

/-! ## The closure seen from the dispatch entry -/

def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (dataOf m + BitVec.ofNat 64 o)
def spQ (m : MachineData) : BitVec 64 := cw m 0
def lnQ (m : MachineData) : BitVec 64 := cw m 8
def alQ (m : MachineData) : BitVec 64 := cw m 16
def beQ (m : MachineData) : BitVec 64 := cw m 24
def outQ (m : MachineData) : BitVec 64 := cw m 32
def lwQ (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (lnQ m + BitVec.ofNat 64 o)
def SQ (m : MachineData) : Nat := (word m.dmem (spQ m)).toNat
def rowQ (m : MachineData) (i : Nat) : BitVec 64 := outQ m + BitVec.ofNat 64 (128 * i)

section
variable [XHostV]

/-- Chunk `i` written, over the dispatch entry's values. -/
def ChunkAt (m : MachineData) (d : DataMem) (i : Nat) : Prop :=
  ∀ e < 8, ∀ c < 2, word d (rowQ m i + BitVec.ofNat 64 (16 * e + 8 * c)) =
    val m.dmem (lwQ m) (SQ m) (NC33Model.pr m.dmem (alQ m) e) (NC33Model.pr m.dmem (beQ m) e) i e c

/-- The inputs. -/
def inp (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (dataOf m) 40 p ∨ InRange (spQ m) 8 p ∨ InRange (lnQ m) 40 p ∨ InRange (alQ m) 128 p ∨
    InRange (beQ m) 128 p ∨ InRange (vPv (lwQ m)) (vNv (lwQ m)) p ∨ InRange NC33Model.XT 1536 p ∨
    InRange AccReduce.T 16 p

/-- **The task family**, outputs bounded by `n_tasks`. -/
def famB : Family where
  S := 1376
  ro := inp
  out := fun m s e p ↦ e ≤ nOf m ∧ InRange (rowQ m s) (128 * (e - s)) p
  post := fun _ _ _ m1 m1' ↦ NC33Model.Done m1 m1'.dmem (NC33Model.eOf m1)

/-- **What `Lanes::fold` knows at the call**: the footprint mapped, not wrapping, the outputs apart from the inputs;
the stride a nonzero multiple of eight; the tables. -/
structure At (m : MachineData) : Prop where
  cMap : Mapped m.dmem (dataOf m) 40
  cNw : NoWrap (dataOf m) 40
  pMap : Mapped m.dmem (spQ m) 8
  pNw : NoWrap (spQ m) 8
  lMap : Mapped m.dmem (lnQ m) 40
  lNw : NoWrap (lnQ m) 40
  pL : Apart (spQ m) 8 (lnQ m) 40
  aMap : Mapped m.dmem (alQ m) 128
  aNw : NoWrap (alQ m) 128
  aAl : (alQ m).toNat % 32 = 0
  bMap : Mapped m.dmem (beQ m) 128
  bNw : NoWrap (beQ m) 128
  bAl : (beQ m).toNat % 32 = 0
  vMap : Mapped m.dmem (vPv (lwQ m)) (vNv (lwQ m))
  vNw : NoWrap (vPv (lwQ m)) (vNv (lwQ m))
  vX : Apart (vPv (lwQ m)) (vNv (lwQ m)) NC33Model.XT 1536
  vPos : 0 < nOf m → 0 < vNv (lwQ m)
  xMap : Mapped m.dmem NC33Model.XT 1536
  xNw : NoWrap NC33Model.XT 1536
  x8 : 8 ≤ NC33Model.XT.toNat
  rMap : Mapped m.dmem AccReduce.T 16
  rNw : NoWrap AccReduce.T 16
  r0 : word m.dmem AccReduce.T = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  r1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  oMap : Mapped m.dmem (outQ m) (128 * nOf m)
  oNw : NoWrap (outQ m) (128 * nOf m)
  oC : 0 < nOf m → Apart (outQ m) (128 * nOf m) (dataOf m) 40
  oP : 0 < nOf m → Apart (outQ m) (128 * nOf m) (spQ m) 8
  oL : 0 < nOf m → Apart (outQ m) (128 * nOf m) (lnQ m) 40
  oA : 0 < nOf m → Apart (outQ m) (128 * nOf m) (alQ m) 128
  oB : 0 < nOf m → Apart (outQ m) (128 * nOf m) (beQ m) 128
  oV : 0 < nOf m → Apart (outQ m) (128 * nOf m) (vPv (lwQ m)) (vNv (lwQ m))
  oX : 0 < nOf m → Apart (outQ m) (128 * nOf m) NC33Model.XT 1536
  oR : 0 < nOf m → Apart (outQ m) (128 * nOf m) AccReduce.T 16
  big : 8 * nOf m + 8 ≤ 2 ^ 64
  sNz : SQ m ≠ 0
  s8 : SQ m % 8 = 0

end

/-! ## The task's entry -/

/-- The task's stack inside its window. -/
theorem tIn' {m1 : MachineData} (hk : StackOk m1 1376) {p : BitVec 64} {n : Nat} (hn : n ≤ 1376)
    (h : InRange (rspOf m1 - BitVec.ofNat 64 1368) n p) : InRange (stackWin 1376 m1) 1384 p := by
  obtain ⟨h1, h2, -⟩ := hk
  have e1 : (rspOf m1 - BitVec.ofNat 64 1368).toNat = (rspOf m1).toNat - 1368 := toNat_below (by omega)
  have e2 : (stackWin 1376 m1).toNat = (rspOf m1).toNat - 1376 := toNat_below h1
  have h' := (inRange_iff (x := rspOf m1 - BitVec.ofNat 64 1368) (n := n) (by rw [e1]; omega)).mp h
  rw [e1] at h'
  obtain ⟨a, b⟩ := h'
  refine (inRange_iff (x := stackWin 1376 m1) (n := 1384) (by rw [e2]; omega)).mpr ?_
  rw [e2, show (rspOf m1).toNat - 1376 + 1384 = (rspOf m1).toNat + 8 by omega]
  exact ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) a, by omega⟩

theorem rowQ_add (m : MachineData) {s i : Nat} (h : s ≤ i) :
    rowQ m s + BitVec.ofNat 64 (128 * (i - s)) = rowQ m i := by
  unfold rowQ
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * s + 128 * (i - s) = 128 * i by omega]

section
variable [XHostV] {m m1 : MachineData} {s e : Nat}

/-- The range's chunks inside the whole output. -/
theorem out_part (hA : At m) (hs : s < e) (he : e ≤ nOf m) :
    NoWrap (rowQ m s) (128 * (e - s)) ∧ (rowQ m s).toNat = (outQ m).toNat + 128 * s := by
  have h := hA.oNw
  unfold NoWrap at h ⊢
  have e1 : (rowQ m s).toNat = (outQ m).toNat + 128 * s := frame_nat h (by omega)
  exact ⟨by rw [e1]; omega, e1⟩

theorem ag (hi : TaskIn famB m s e m1) {p : BitVec 64} (h : inp m p) : m1.dmem.get? p = m.dmem.get? p :=
  hi.shared p (.inl h)

theorem wd (hi : TaskIn famB m s e m1) {a : BitVec 64} {n o : Nat} (hn : NoWrap a n) (ho : o + 8 ≤ n)
    (hin : ∀ p, InRange a n p → inp m p) : word m1.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  word_of_agree hn ho fun p hp ↦ ag hi (hin p hp)

theorem wd0 (hi : TaskIn famB m s e m1) {a : BitVec 64} {n : Nat} (hn : NoWrap a n) (ho : 8 ≤ n)
    (hin : ∀ p, InRange a n p → inp m p) : word m1.dmem a = word m.dmem a := by
  have := wd hi hn ho hin (o := 0)
  rwa [BitVec.add_zero] at this

/-- The values the task reads are the dispatch entry's. -/
structure Same (m m1 : MachineData) : Prop where
  cl : NC33Model.clOf m1 = dataOf m
  sp : NC33Model.spP m1 = spQ m
  ln : NC33Model.lnP m1 = lnQ m
  al : NC33Model.alP m1 = alQ m
  be : NC33Model.beP m1 = beQ m
  out : NC33Model.outP m1 = outQ m
  lw : ∀ o, o + 8 ≤ 40 → NC33Model.lw m1 o = lwQ m o
  S : NC33Model.Sn m1 = SQ m

theorem same (hA : At m) (hi : TaskIn famB m s e m1) : Same m m1 := by
  have hcl : NC33Model.clOf m1 = dataOf m := hi.data
  have hc : ∀ o, o + 8 ≤ 40 → NC33Model.cw m1 o = cw m o := fun o ho ↦ by
    unfold NC33Model.cw cw
    rw [hcl]
    exact wd hi hA.cNw ho fun p hp ↦ .inl hp
  have hl : NC33Model.lnP m1 = lnQ m := hc 8 (by omega)
  have hp : NC33Model.spP m1 = spQ m := hc 0 (by omega)
  refine ⟨hcl, hp, hl, hc 16 (by omega), hc 24 (by omega), hc 32 (by omega), fun o ho ↦ ?_, ?_⟩
  · unfold NC33Model.lw lwQ
    rw [hl]
    exact wd hi hA.lNw ho fun p hp ↦ .inr (.inr (.inl hp))
  · unfold NC33Model.Sn NC33Model.Sw SQ
    rw [hp, wd0 hi hA.pNw (by omega) fun p hp ↦ .inr (.inl hp)]

theorem lw_fun (hA : At m) (hi : TaskIn famB m s e m1) :
    NC33Model.lw m1 0 = lwQ m 0 ∧ NC33Model.lw m1 8 = lwQ m 8 ∧ NC33Model.lw m1 16 = lwQ m 16 ∧
      NC33Model.lw m1 24 = lwQ m 24 ∧ NC33Model.lw m1 32 = lwQ m 32 := by
  have h := (same hA hi).lw
  exact ⟨h 0 (by omega), h 8 (by omega), h 16 (by omega), h 24 (by omega), h 32 (by omega)⟩

theorem vP_eq (hA : At m) (hi : TaskIn famB m s e m1) :
    NC33Model.vP m1 = vPv (lwQ m) ∧ NC33Model.vN m1 = vNv (lwQ m) ∧ NC33Model.stk m1 = stkv (lwQ m) := by
  obtain ⟨h0, -, h16, h24, -⟩ := lw_fun hA hi
  have hs : NC33Model.stk m1 = stkv (lwQ m) := by unfold NC33Model.stk stkv; rw [h0]
  unfold NC33Model.vP NC33Model.vN vPv vNv
  rw [hs, h16, h24, show NC33Model.lw m1 8 = lwQ m 8 from (same hA hi).lw 8 (by omega)]
  exact ⟨rfl, rfl, rfl⟩

theorem sOf_eq (hA : At m) (hi : TaskIn famB m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC33Model.sOf m1 = s := by
  have := hA.big
  unfold NC33Model.sOf
  rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
  show s % 2 ^ 64 = s
  omega

theorem eOf_eq (hA : At m) (hi : TaskIn famB m s e m1) (he : e ≤ nOf m) : NC33Model.eOf m1 = e := by
  have := hA.big
  unfold NC33Model.eOf
  rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
  show e % 2 ^ 64 = e
  omega

omit [XHostV] in
/-- `NC33Model.T` from the task's stack window. -/
theorem stk_of (hk : StackOk m1 1376) :
    1376 ≤ (rspOf m1).toNat ∧ Mapped m1.dmem (NC33Model.T m1) 1376 ∧ NoWrap (NC33Model.T m1) 1376 := by
  obtain ⟨h1, h2, h3⟩ := hk
  have e : NC33Model.T m1 = rspOf m1 - BitVec.ofNat 64 1376 + BitVec.ofNat 64 8 := by
    unfold NC33Model.T
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [toNat_below h1]; omega), toNat_below h1, toNat_below (by omega)]
    omega
  refine ⟨h1, by rw [e]; exact h3.shift (by omega), ?_⟩
  unfold NoWrap
  unfold NC33Model.T
  rw [toNat_below (by omega)]
  omega

/-- **The task's precondition at every range's entry.** -/
theorem pre_of (hA : At m) (hi : TaskIn famB m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC33Model.Pre m1 := by
  have hS := same hA hi
  obtain ⟨hvP, hvN, -⟩ := vP_eq hA hi
  have hs1 := sOf_eq hA hi hs he
  have he1 := eOf_eq hA hi he
  obtain ⟨onw, -⟩ := out_part hA hs he
  have hk := hi.stack
  obtain ⟨klo, kmap, knw⟩ := stk_of hk
  have hout : NC33Model.oA m1 = rowQ m s := by
    unfold NC33Model.oA NC33Model.outE rowQ; rw [hS.out, hs1]
  have hn : NC33Model.oN m1 = 128 * (e - s) := by unfold NC33Model.oN; rw [hs1, he1]
  have ag' : ∀ p, inp m p → m1.dmem.get? p = m.dmem.get? p := fun p hp ↦ hi.shared p (.inl hp)
  have agO : ∀ p, InRange (rowQ m s) (128 * (e - s)) p → m1.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ hi.shared p (.inr ⟨he, hp⟩)
  have kA : ∀ (a : BitVec 64) (n : Nat), 0 < n → (∀ p, InRange a n p → inp m p ∨
      InRange (rowQ m s) (128 * (e - s)) p) → Apart a n (NC33Model.T m1) 1376 := fun a n hn0 hin ↦
    apart_of_notIn hn0 (by decide) fun p hp hk' ↦ hi.apart p (tIn' hk (by omega) hk')
      ((hin p hp).elim .inl fun h ↦ .inr ⟨he, h⟩)
  have oPart : ∀ (a : BitVec 64) (n : Nat), Apart (outQ m) (128 * nOf m) a n →
      Apart (rowQ m s) (128 * (e - s)) a n := fun a n h ↦ by
    have := frame_apart_out (o := 128 * s) (k := 128 * (e - s)) h hA.oNw (by
      have : 128 * s + 128 * (e - s) = 128 * e := by omega
      have : 128 * e ≤ 128 * nOf m := by omega
      omega) (by omega)
    exact this
  have oM : Mapped m.dmem (rowQ m s) (128 * (e - s)) := fun i hi' ↦ by
    have := hA.oMap (128 * s + i) (by
      have : 128 * s + 128 * (e - s) = 128 * e := by omega
      have : 128 * e ≤ 128 * nOf m := by omega
      omega)
    unfold rowQ
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  have vpos : ∀ p, InRange (vPv (lwQ m)) (vNv (lwQ m)) p → 0 < vNv (lwQ m) := fun p hp ↦ by
    unfold InRange at hp; omega
  refine ⟨?_, ?_, ?_, klo, kmap, knw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he1]; have := hA.big; omega
  · rw [hS.S]; exact hA.sNz
  · rw [hS.S]; exact hA.s8
  · rw [hS.cl]; exact mapped_of_agree hA.cMap hA.cNw fun p hp ↦ ag' p (.inl hp)
  · rw [hS.cl]; exact hA.cNw
  · rw [hS.cl]; exact kA _ _ (by decide) fun p hp ↦ .inl (.inl hp)
  · rw [hS.sp]; exact mapped_of_agree hA.pMap hA.pNw fun p hp ↦ ag' p (.inr (.inl hp))
  · rw [hS.sp]; exact hA.pNw
  · rw [hS.sp]; exact kA _ _ (by decide) fun p hp ↦ .inl (.inr (.inl hp))
  · rw [hS.sp, hS.ln]; exact hA.pL
  · rw [hS.ln]; exact mapped_of_agree hA.lMap hA.lNw fun p hp ↦ ag' p (.inr (.inr (.inl hp)))
  · rw [hS.ln]; exact hA.lNw
  · rw [hS.ln]; exact kA _ _ (by decide) fun p hp ↦ .inl (.inr (.inr (.inl hp)))
  · rw [hS.al]; exact mapped_of_agree hA.aMap hA.aNw fun p hp ↦ ag' p (.inr (.inr (.inr (.inl hp))))
  · rw [hS.al]; exact hA.aNw
  · rw [hS.al]; exact kA _ _ (by decide) fun p hp ↦ .inl (.inr (.inr (.inr (.inl hp))))
  · rw [hS.al]; exact hA.aAl
  · rw [hS.be]; exact mapped_of_agree hA.bMap hA.bNw fun p hp ↦ ag' p (.inr (.inr (.inr (.inr (.inl hp)))))
  · rw [hS.be]; exact hA.bNw
  · rw [hS.be]; exact kA _ _ (by decide) fun p hp ↦ .inl (.inr (.inr (.inr (.inr (.inl hp)))))
  · rw [hS.be]; exact hA.bAl
  · rw [hout, hn]; exact mapped_of_agree oM onw agO
  · rw [hout, hn]; exact onw
  · rw [hout, hn]; exact kA _ _ (by omega) fun p hp ↦ .inr hp
  · rw [hout, hn, hS.cl]; exact oPart _ _ (hA.oC (by omega))
  · rw [hout, hn, hS.sp]; exact oPart _ _ (hA.oP (by omega))
  · rw [hout, hn, hS.ln]; exact oPart _ _ (hA.oL (by omega))
  · rw [hout, hn, hS.al]; exact oPart _ _ (hA.oA (by omega))
  · rw [hout, hn, hS.be]; exact oPart _ _ (hA.oB (by omega))
  · rw [hout, hn, hvP, hvN]; exact oPart _ _ (hA.oV (by omega))
  · rw [hout, hn]; exact oPart _ _ (hA.oX (by omega))
  · rw [hout, hn]; exact oPart _ _ (hA.oR (by omega))
  · rw [hvP, hvN]
    exact mapped_of_agree hA.vMap hA.vNw fun p hp ↦ ag' p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
  · rw [hvP, hvN]; exact hA.vNw
  · rw [hvP, hvN]
    exact kA _ _ (hA.vPos (by omega)) fun p hp ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
  · rw [hvP, hvN]; exact hA.vX
  · exact mapped_of_agree hA.xMap hA.xNw fun p hp ↦ ag' p (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))
  · exact hA.xNw
  · exact kA _ _ (by decide) fun p hp ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))
  · exact hA.x8
  · exact mapped_of_agree hA.rMap hA.rNw fun p hp ↦ ag' p (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))
  · exact hA.rNw
  · exact kA _ _ (by decide) fun p hp ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))
  · rw [wd0 hi hA.rNw (by omega) fun p hp ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))]; exact hA.r0
  · rw [wd hi hA.rNw (by omega) fun p hp ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))]; exact hA.r1

/-- **The task's postcondition is its return in the family.** -/
theorem out_of (hA : At m) (hi : TaskIn famB m s e m1) (hs : s < e) (he : e ≤ nOf m) {m1' : MachineData}
    (hq : NC33Model.Post m1 m1') : TaskOut famB m s e m1 m1' := by
  have hs1 := sOf_eq hA hi hs he
  have he1 := eOf_eq hA hi he
  have hS := same hA hi
  have hout : NC33Model.oA m1 = rowQ m s := by
    unfold NC33Model.oA NC33Model.outE rowQ; rw [hS.out, hs1]
  obtain ⟨hd, hf, hsv⟩ := hq
  refine ⟨hd, hf.mono fun p hp ↦ ?_, hsv⟩
  unfold NC33Model.Wr at hp
  rw [hout, hs1, he1] at hp
  rcases hp with hp | hp
  · exact .inl ⟨he, hp⟩
  · refine .inr ?_
    have hk : StackOk m1 1376 := hi.stack
    obtain ⟨h1, h2, -⟩ := hk
    have e1 : (NC33Model.T m1).toNat = (rspOf m1).toNat - 1368 := toNat_below (by omega)
    have e2 : (stackWin 1376 m1).toNat = (rspOf m1).toNat - 1376 := toNat_below h1
    show InRange (stackWin 1376 m1) 1376 p
    have h' := (inRange_iff (x := NC33Model.T m1) (n := 1368) (by rw [e1]; omega)).mp hp
    rw [e1, show (rspOf m1).toNat - 1368 + 1368 = (rspOf m1).toNat by omega] at h'
    obtain ⟨a, b⟩ := h'
    refine (inRange_iff (x := stackWin 1376 m1) (n := 1376) (by rw [e2]; omega)).mpr ?_
    rw [e2, show (rspOf m1).toNat - 1376 + 1376 = (rspOf m1).toNat by omega]
    exact ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) a, b⟩

/-- **`Tasks` from `New_call_33`'s contract** at the closure's code pointer. -/
theorem tasks {a : Int64} (h33 : Spec a NC33Model.Pre NC33Model.Post) (hc : callOf m = a) (hA : At m) :
    Tasks famB m := by
  subst hc
  exact tasks_of h33 (fun _ _ _ hs he hi ↦ pre_of hA hi hs he) fun _ _ _ _ hs he hi hq ↦ out_of hA hi hs he hq

/-- A chunk the task wrote, read over the dispatch entry's values. -/
theorem chunkAt_of (hA : At m) (hi : TaskIn famB m s e m1) (hs : s < e) (he : e ≤ nOf m) {d : DataMem} {i : Nat}
    (h1 : s ≤ i) (h2 : i < e) (h : NC33Model.Done m1 d (NC33Model.eOf m1)) : ChunkAt m d i := by
  have hS := same hA hi
  obtain ⟨hvP, hvN, -⟩ := vP_eq hA hi
  have hs1 := sOf_eq hA hi hs he
  have he1 := eOf_eq hA hi he
  intro e' he' c hc
  have hw := h i (by omega) (by omega) e' he' c hc
  have hoe : NC33Model.outE m1 i = rowQ m i := by unfold NC33Model.outE rowQ; rw [hS.out]
  rw [hoe, FoldDispVal.outV_eq] at hw
  rw [hw]
  obtain ⟨l0, l8, l16, l24, l32⟩ := lw_fun hA hi
  rw [FoldDispVal.val_lw l0 l8 l16 l24 l32, hS.S, hS.al, hS.be]
  have hpr : ∀ a, NoWrap a 128 → (∀ p, InRange a 128 p → inp m p) →
      NC33Model.pr m1.dmem a e' = NC33Model.pr m.dmem a e' := fun a hn hin ↦ by
    unfold NC33Model.pr
    rw [wd hi hn (by omega) hin, wd hi hn (by omega) hin]
  rw [hpr _ hA.aNw fun p hp ↦ .inr (.inr (.inr (.inl hp))), hpr _ hA.bNw fun p hp ↦ .inr (.inr (.inr (.inr (.inl hp))))]
  exact val_congr hA.vNw (fun p hp ↦ ag hi (.inr (.inr (.inr (.inr (.inr (.inl hp))))))) hA.xNw
    fun p hp ↦ ag hi (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))

/-- **Every chunk below `chunks`** on the join. -/
theorem rows {m' : MachineData} (hA : At m) (hj : Joined famB m m') : ∀ i, i < nOf m → ChunkAt m m'.dmem i := by
  refine hj.each (Res := fun i d ↦ ChunkAt m d i)
    (fun _ _ _ _ hs he hi ho i h1 h2 ↦ chunkAt_of hA hi hs he h1 h2 ho.1)
    fun s e i d d' h1 h2 he hag hr e' he' c hc ↦ ?_
  rw [← hr e' he' c hc]
  obtain ⟨onw, -⟩ := out_part hA (s := s) (e := e) (by omega) he
  rw [← rowQ_add m h1, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact word_of_agree onw (by omega) fun p hp ↦ hag p ⟨he, hp⟩

end

end

end X86.Pilot.FoldDispFam
