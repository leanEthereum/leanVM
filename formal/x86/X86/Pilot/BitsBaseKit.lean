module

public import X86.Pilot.BitsBaseDefs

/-!
# `cpu::execute::bits_base`: the steps' lemmas

The frame's geometry (`geo`, `frame_ok`, `frame_off`, `places`, `env_wf`), the exit's callee-saved registers
(`exit_regs`, `KS`), a 4-byte tag's low byte (`byte0_of`), the walks' branch conditions (`heapC`, `tagC`, `runC`), and
what `log_at` keeps of a range apart from it (`log_keep`).
-/

namespace X86.Pilot.BitsBase

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GPowX
open X86.Pilot.ExecDlogAt (BoxD)

@[expose] public section

theorem wordN4_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) : (wordN d a 4).toNat < 2 ^ 32 := by
  have h := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 4 = [0, 1, 2, 3] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have l1 := ((d.get? (a + BitVec.ofNat 64 1)).getD 0).toNat_lt
  have l2 := ((d.get? (a + BitVec.ofNat 64 2)).getD 0).toNat_lt
  have l3 := ((d.get? (a + BitVec.ofNat 64 3)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

/-- A 4-byte word below 2: its first byte. -/
theorem byte0_of {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) {v : Nat} (hv : v < 2)
    (h : wordN d a 4 = BitVec.ofNat 64 v) : ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat = v := by
  have h4 := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN at h
  rw [h4, show List.range 4 = [0, 1, 2, 3] from rfl] at h
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have l1 := ((d.get? (a + BitVec.ofNat 64 1)).getD 0).toNat_lt
  have l2 := ((d.get? (a + BitVec.ofNat 64 2)).getD 0).toNat_lt
  have l3 := ((d.get? (a + BitVec.ofNat 64 3)).getD 0).toNat_lt
  have h' := congrArg BitVec.toNat h
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat] at h'
  omega

theorem eq32 (x y : BitVec 64) : CmpOp.apply .eq .W32 x y = decide (x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32) := by
  simp only [CmpOp.apply, low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_setWidth]

theorem ult64 (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rfl

/-- `dest`'s tag against 1. -/
theorem heapC [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (SBool.not (SBool.cmp .eq .W32 (t32 .r9) (.lit 1))).eval (Env.ofMachine m R vars ret) =
      decide ((reg m .r9).toNat % 2 ^ 32 ≠ 1) := by
  show (!(CmpOp.apply .eq .W32 (UnOp.apply .trunc .W32 (reg m .r9)) (BitVec.ofNat 64 1))) = _
  rw [eq32]
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [decide_not]
  exact congrArg (!·) (decide_eq_decide.mpr (by omega))

/-- `log_at`'s tag byte against 0. -/
theorem tagC [Labels] {E : Env} {v : Nat} (hv : v < 2) (h : (Sym.load 0 32 1).eval E = BitVec.ofNat 64 v) :
    (SBool.cmp .eq .W8 (Sym.load 0 32 1) (.lit 0)).eval E = decide (v = 0) := by
  show CmpOp.apply .eq .W8 ((Sym.load 0 32 1).eval E) (BitVec.ofNat 64 0) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

/-- `run_at`'s bound. -/
theorem runC [Labels] {E : Env} {s : Nat} {l : BitVec 64} (hs : s < 2 ^ 33) (h1 : E.regs .rax = BitVec.ofNat 64 s)
    (h2 : E.regs .rbp = l) (hl : l.toNat < 2 ^ 32) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rax) (t32 .rbp)) (.lit 268435457)).eval E =
      decide (s + l.toNat < 268435457) := by
  show CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (E.regs .rax) (UnOp.apply .trunc .W32 (E.regs .rbp)))
    (BitVec.ofNat 64 268435457) = _
  rw [h1, h2, ult64]
  simp only [BinOp.apply, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_add]
  exact decide_eq_decide.mpr (by omega)

theorem r80 (m : MachineData) : R 112 m + BitVec.ofNat 64 32 = R 80 m := by
  apply BitVec.eq_of_toNat_eq
  simp only [R, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

theorem rtop (m : MachineData) (c : Nat) : R 112 m + BitVec.ofNat 64 (112 + c) = rspOf m + BitVec.ofNat 64 c := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, r_add]

/-- A caller's word, its offset. -/
theorem ws_off {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : 88 ≤ p.1 ∧ p.1 ≤ 112 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp

/-- The callee-saved registers not pushed, the entry's. -/
def KS (m d : MachineData) : Prop := ∀ q, calleeSaved q = true → q ∉ pushes.map Prod.fst → reg d q = reg m q

theorem KS.walk [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} (h : KS m d) (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hk : keep3.all (fun q => S.reg q == some (.reg q)) = true) : KS m st.data := fun q hq hn => by
  simp only [keep3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨k12, k13, k15⟩ := hk
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by simp [pushes]) hn
  · exact absurd (by simp [pushes]) hn
  · exact (hm.regs .r12 _ k12).trans (h _ hq hn)
  · exact (hm.regs .r13 _ k13).trans (h _ hq hn)
  · exact absurd (by simp [pushes]) hn
  · exact (hm.regs .r15 _ k15).trans (h _ hq hn)

theorem KS.call {m d d' : MachineData} (h : KS m d) (hcs : ∀ r, calleeSaved r = true → reg d' r = reg d r) :
    KS m d' := fun q hq hn => (hcs q hq).trans (h q hq hn)

/-- The pushed registers at the exit, from the caller's words. -/
theorem pops_ok {m d : MachineData} {B : BitVec 64} (hw : WordsAt d.dmem B (ws m)) :
    ∀ p ∈ pushes, p.2 + 8 ≤ 152 ∧ word d.dmem (B + BitVec.ofNat 64 p.2) = reg m p.1 := fun p hp => by
  simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨by decide, hw (88, reg m .rbx) (by simp [ws])⟩
  · exact ⟨by decide, hw (96, reg m .r14) (by simp [ws])⟩
  · exact ⟨by decide, hw (104, reg m .rbp) (by simp [ws])⟩

section
variable [AllocModel]

/-! ## Geometry -/

/-- The frame and the window as numbers. -/
theorem geo {m : MachineData} (sp : stack + 648 ≤ (rspOf m).toNat) (w : NoWrap (W 648 m) (stack + 688)) :
    (R 112 m).toNat = (rspOf m).toNat - 112 ∧ (W 648 m).toNat = (rspOf m).toNat - (stack + 648) ∧
      (rspOf m).toNat + 40 ≤ 2 ^ 64 := by
  have hW : (W 648 m).toNat = (rspOf m).toNat - (stack + 648) := toNat_below sp
  refine ⟨toNat_below (by omega), hW, ?_⟩
  unfold NoWrap at w
  omega

theorem frame_off {m : MachineData} (sp : stack + 648 ≤ (rspOf m).toNat) (w : NoWrap (W 648 m) (stack + 688))
    {o : Nat} (ho : o < 152) : (R 112 m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 112 + o := by
  obtain ⟨hR, -, ht⟩ := geo sp w
  rw [toNat_add_ofNat _ _ (by rw [hR]; omega), hR]

/-- A part of the frame: data memory if the window is, not wrapping. -/
theorem frame_ok {m : MachineData} (sp : stack + 648 ≤ (rspOf m).toNat) (w : NoWrap (W 648 m) (stack + 688))
    {d : DataMem} (hWm : Mapped d (W 648 m) (stack + 688)) {o n : Nat} (h : o + n ≤ 152) (ho : o < 152) :
    Mapped d (R 112 m + BitVec.ofNat 64 o) n ∧ NoWrap (R 112 m + BitVec.ofNat 64 o) n := by
  obtain ⟨-, hW, -⟩ := geo sp w
  have e := frame_off sp w (o := o) (by omega)
  refine part_ok hWm w (Kept.refl _) ?_ ?_
  · rw [e, hW]; omega
  · rw [e, hW]; omega

/-- A part of the frame apart from a range apart from the window. -/
theorem frame_apart {m : MachineData} (sp : stack + 648 ≤ (rspOf m).toNat) (w : NoWrap (W 648 m) (stack + 688))
    {a : BitVec 64} {k : Nat} (hA : Apart (W 648 m) (stack + 688) a k) {o n : Nat} (h : o + n ≤ 152)
    (ho : o < 152) :
    Apart (R 112 m + BitVec.ofNat 64 o) n a k := by
  obtain ⟨-, hW, -⟩ := geo sp w
  have e := frame_off sp w (o := o) (by omega)
  refine (ExecDlogAt.apart_in hA.symm (b' := R 112 m + BitVec.ofNat 64 o) (k' := n) ?_ ?_).symm
  · rw [e, hW]; omega
  · rw [e, hW]; omega

omit [AllocModel] in
theorem inWb_aux {B V q : BitVec 64} {r s o n : Nat} (hB : B.toNat = r - 112) (hV : V.toNat = r - (s + 648))
    (sp : s + 648 ≤ r) (top : r + 40 ≤ 2 ^ 64) (h : o + n ≤ 112) (hq : InRange (B + BitVec.ofNat 64 o) n q) :
    InRange V (s + 648) q := by
  have e : (B + BitVec.ofNat 64 o).toNat = r - 112 + o := by rw [toNat_add_ofNat _ _ (by omega), hB]
  have a1 : (B + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64 := by rw [e]; omega
  have a2 : V.toNat + (s + 648) ≤ 2 ^ 64 := by rw [hV, Nat.sub_add_cancel sp]; clear hq; omega
  rw [inRange_iff (x := B + BitVec.ofNat 64 o) (n := n) a1, e] at hq
  rw [inRange_iff (x := V) (n := s + 648) a2, hV]
  omega

/-- A byte of the frame below the return address is a byte of the window below it. -/
theorem inWb {m : MachineData} (sp : stack + 648 ≤ (rspOf m).toNat) (w : NoWrap (W 648 m) (stack + 688))
    {o n : Nat} (h : o + n ≤ 112) {q : BitVec 64} (hq : InRange (R 112 m + BitVec.ofNat 64 o) n q) : Wb m q :=
  have e := geo sp w
  inWb_aux e.1 e.2.1 sp e.2.2 h hq

section
variable [XHostV]

/-- The frame's and the result's places. -/
theorem places {m : MachineData} (hpre : Pre m) :
    NoWrap (R 112 m) 152 ∧ Apart (R 112 m) 152 (outOf m) 16 ∧ Apart (R 112 m) 152 base size := by
  have h1 := (frame_ok hpre.sp hpre.wNw hpre.wMap (o := 0) (n := 152) (by decide) (by decide)).2
  have h2 := frame_apart hpre.sp hpre.wNw hpre.oW.symm (o := 0) (n := 152) (by decide) (by decide)
  have h3 := frame_apart hpre.sp hpre.wNw hpre.wG (o := 0) (n := 152) (by decide) (by decide)
  rw [BitVec.add_zero] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The walks' environment: the frame and the result. -/
theorem env_wf {m : MachineData} (hpre : Pre m) {d : DataMem} (hFm : Mapped d (R 112 m) 152)
    (hOm : Mapped d (outOf m) 16) {e : MachineData} (he : e.dmem = d) {v : Nat → BitVec 64} {r : BitVec 64} :
    (Env.ofMachine e [(R 112 m, 152), (outOf m, 16)] v r).WF := by
  obtain ⟨hFn, hFO, -⟩ := places hpre
  subst he
  exact Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hOm, hpre.oNw⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hFO)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))

/-! ## Through `log_at` -/

open X86.Pilot.ExecDlogAt (cD hiD) in
/-- **Through `log_at`** from its call `d`: a range apart from the `GPow`'s blocks, data memory, stays so (with
`log_at`'s result, which `specM` keeps); one also apart from `log_at`'s window, its result, the registry and the
`GPow`'s box word keeps its bytes. -/
theorem log_keep {d d' : MachineData} (hpre : ExecLogAt.Pre d) (hq : ExecLogAt.Post d d')
    (hOd : Mapped d'.dmem (ExecLogAt.outOf d) 16) {a : BitVec 64} {n : Nat}
    (haw : Away d.dmem (ExecLogAt.gOf d) a n) (ha : NoWrap a n) (hm : Mapped d.dmem a n) :
    Mapped d'.dmem a n ∧ (Apart a n (W 536 d) (stack + 560) → Apart a n (ExecLogAt.outOf d) 16 →
      Apart a n base size → Apart a n (ExecLogAt.gOf d + BitVec.ofNat 64 88) 8 →
      ∀ i < n, d'.dmem.get? (a + BitVec.ofNat 64 i) = d.dmem.get? (a + BitVec.ofNat 64 i)) := by
  obtain ⟨-, -, hnot, hhit, -, -⟩ := hq
  have wn : NoWrap (W 536 d) (stack + 536) := hpre.wNw.mono (by omega)
  have notY : ∀ {dd : DataMem}, Mapped dd a n → Apart a n (W 536 d) (stack + 560) →
      Apart a n (ExecLogAt.outOf d) 16 → Apart a n base size → ∀ i < n, ¬ExecLogAt.Y d dd (a + BitVec.ofNat 64 i) :=
    fun {dd} hmd hA hO hG i hi h => by
      rcases h with h | h | h | h
      · exact not_inRange_of_apart (hA.mono (Nat.le_refl _) (by omega)) ha wn hi h
      · exact not_inRange_of_apart hO ha hpre.oNw hi h
      · exact not_inRange_of_apart hG ha base_nw hi h
      · have := hmd i hi
        rw [h] at this
        exact absurd this (by decide)
  by_cases hc : cD d < 2 ^ 28 ∧ hiD d = 0
  · obtain ⟨d0, d0', hcall, hfin⟩ := hhit hc.1 hc.2
    obtain ⟨hm0', hk0⟩ := ExecLogAt.lb_keep hpre hcall.rsp hcall.rdi hcall.so hcall.kp hcall.pre hcall.post haw ha
      (hm.of_kept hcall.kp)
    have e0 : Apart a n (W 536 d) (stack + 560) → ∀ i < n,
        d0.dmem.get? (a + BitVec.ofNat 64 i) = d.dmem.get? (a + BitVec.ofNat 64 i) := fun hA i hi =>
      hcall.so _ (not_inRange_of_apart (hA.mono (Nat.le_refl _) (by omega)) ha wn hi)
    rcases hr : LogBelow.resM d0 with _ | K
    · obtain ⟨-, -, hso, hk, -⟩ := hfin.2 hr
      refine ⟨hm0'.of_kept hk, fun hA hO hG h88 i hi => ?_⟩
      rw [hso _ (notY hm0' hA hO hG i hi), hk0 (hA.mono (Nat.le_refl _) (by omega)) hG h88 i hi, e0 hA i hi]
    · obtain ⟨-, -, hso⟩ := hfin.1 K hr
      refine ⟨fun i hi => ?_, fun hA hO hG h88 i hi => ?_⟩
      · by_cases hx : InRange (ExecLogAt.outOf d) 8 (a + BitVec.ofNat 64 i)
        · obtain ⟨e, hlt⟩ := Dlog.inRange_at hx
          rw [e]
          exact hOd _ (by omega)
        · rw [hso _ hx]
          exact hm0' i hi
      · rw [hso _ fun h => not_inRange_of_apart (hO.mono (Nat.le_refl _) (by decide)) ha
          (hpre.oNw.mono (by decide)) hi h, hk0 (hA.mono (Nat.le_refl _) (by omega)) hG h88 i hi, e0 hA i hi]
  · obtain ⟨hso, hk, -⟩ := hnot hc
    exact ⟨hm.of_kept hk, fun hA hO hG _ i hi => hso _ (notY hm hA hO hG i hi)⟩

end

end

end

end X86.Pilot.BitsBase
