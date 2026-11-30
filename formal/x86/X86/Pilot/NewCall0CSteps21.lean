module

public import X86.Pilot.NewCall0CSteps20
import all X86.Pilot.NewCall0CW1661
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers, the frees after an error (1799, 1804, 1809)

`s1799`: the challenges' block freed when its capacity is nonzero; `s1804`: the point's; `s1809`: RBP one, R13 the
frame's 1247, to the heights' free (1615). `fw_free`: a frame word through a `free` of a block fresh since the head;
`VH.free`: a vector's header through a `free` of another block.
-/

namespace X86.Pilot.NewCall0CSteps21

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1661 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHost] in
/-- **A frame word through a `free`** of a block fresh since the head. -/
theorem fw_free (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {d1 d2 : DataMem} {p : BitVec 64} {N : Nat}
    (hp : ∀ j < N, d0.get? (p + BitVec.ofNat 64 j) = none)
    (hfr : SameOutside d1 d2 fun q => InRange p N q ∨ q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat)
    {a : Nat} (h1 : 16 ≤ a) (h2 : a + 8 ≤ 3392) :
    word d2 (R m + BitVec.ofNat 64 a) = word d1 (R m + BitVec.ofNat 64 a) := by
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  exact keepW hfr (by rw [r_off hpre (by omega)]; omega) fun q hq => by
    rw [r_off hpre (by omega)]
    rcases hq with hq | hq | hq
    · have := fresh_Z hpre hB hp hq
      omega
    · omega
    · omega

omit [XHost] in
/-- **A vector's header through a `free`** of a block apart from its own. -/
theorem _root_.X86.Pilot.NewCall0CCuts.VH.free (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {o n : Nat}
    (ho : o = 480 ∨ o = 592) {st1 st2 : MachineState} (h : VH m d0 o n st1) {p : BitVec 64} {N : Nat}
    (hp : FB d0 st1.data.dmem p N)
    (hap : PushKit.capAt st1.data.dmem (vA m o) ≠ 0 →
      Apart (PushKit.ptrAt st1.data.dmem (vA m o)) (PushKit.capAt st1.data.dmem (vA m o) * 16) p N)
    (hfr : SameOutside st1.data.dmem st2.data.dmem
      fun q => InRange p N q ∨ q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat)
    (hs : ∀ q, ¬InRange p N q → (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome)
    (hlv : ∀ q, q ≠ p → live st2.data.dmem q = live st1.data.dmem q)
    (hbx : st2.data.regs.get64 .rbx = st1.data.regs.get64 .rbx) : VH m d0 o n st2 := by
  have kw : ∀ a, 16 ≤ a → a + 8 ≤ 3392 → word st2.data.dmem (R m + BitVec.ofNat 64 a) =
      word st1.data.dmem (R m + BitVec.ofNat 64 a) := fun a h1 h2 => fw_free hpre hB hp.fresh hfr h1 h2
  have hc : PushKit.capAt st2.data.dmem (vA m o) = PushKit.capAt st1.data.dmem (vA m o) := by
    unfold PushKit.capAt vA
    rw [kw o (by omega) (by omega)]
  have hpt : PushKit.ptrAt st2.data.dmem (vA m o) = PushKit.ptrAt st1.data.dmem (vA m o) := by
    unfold PushKit.ptrAt vA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, kw (o + 8) (by omega) (by omega)]
  have hl : PushKit.lenAt st2.data.dmem (vA m o) = PushKit.lenAt st1.data.dmem (vA m o) := by
    unfold PushKit.lenAt vA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, kw (o + 16) (by omega) (by omega)]
  have h32 := kw 32 (by decide) (by decide)
  refine ⟨by rw [hl]; exact h.len, by rw [hc]; exact h.le, by rw [hc]; exact h.cap, fun h0 => ?_, fun h0 => ?_,
    fun h0 => ?_, fun h0 => ?_⟩
  · rw [hc] at h0 ⊢
    rw [hpt]
    exact fb_free (h.blk h0) hp (hap h0) hs hlv
  · rw [hc] at h0
    rw [hpt]
    exact h.nz h0
  · rw [hc] at h0 ⊢
    rw [hpt, hbx]
    exact h.apR h0
  · rw [hc] at h0 ⊢
    rw [hpt, h32]
    exact h.apH h0

omit [XHost] in
theorem _root_.X86.Pilot.NewCall0CCuts.VH.same {o n : Nat} {st st' : MachineState} (h : VH m d0 o n st)
    (he : st'.data.dmem = st.data.dmem) (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) :
    VH m d0 o n st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [hbx]) <;> rw [he] <;> assumption

omit [AllocModel] [XHost] in
/-- The frame's word at `o + 8`: the vector's pointer. -/
theorem ptr_w {o : Nat} {d : DataMem} : PushKit.ptrAt d (vA m o) = word d (R m + BitVec.ofNat 64 (o + 8)) := by
  unfold PushKit.ptrAt vA
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [AllocModel] [XHost] in
theorem cap_ne {o : Nat} {d : DataMem} (h : CmpOp.apply .eq .W64 (word d (R m + BitVec.ofNat 64 o))
    (BitVec.ofNat 64 0) = false) : PushKit.capAt d (vA m o) ≠ 0 := by
  intro e
  have hw : word d (R m + BitVec.ofNat 64 o) = 0 := by
    apply BitVec.eq_of_toNat_eq
    unfold PushKit.capAt vA at e
    rw [e]
    rfl
  rw [hw] at h
  exact absurd h (by decide)

/-- **A vector's block freed** from a walk's leaf writing its return slot: back with `CB`, the rows' and the
heights' blocks, and any other vector's header apart from the freed block. -/
theorem vfree {k ret : Nat} {env : Env} (hfree : Spec (Labels.label "free") FreePre FreePost) (hpre : Pre m)
    {st st1 : MachineState} (hB : CB m i d0 st) {o n : Nat} (hV : VH m d0 o n st)
    (hc0 : PushKit.capAt st.data.dmem (vA m o) ≠ 0) (hblk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48)
    (hhb : FB d0 st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48)
    (hap : Apart (st.data.regs.get64 .rbx) 48 (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 8, 16)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = PushKit.ptrAt st.data.dmem (vA m o))
    (hbx1 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hpc : Stop.Ok env k st1 (.call "free" ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      FB d0 st2.data.dmem (st2.data.regs.get64 .rbx) 48 →
      FB d0 st2.data.dmem (word st2.data.dmem (R m + BitVec.ofNat 64 32)) 48 →
      Apart (st2.data.regs.get64 .rbx) 48 (word st2.data.dmem (R m + BitVec.ofNat 64 32)) 48 →
      (∀ o' n', (o' = 480 ∨ o' = 592) → VH m d0 o' n' st →
        (PushKit.capAt st.data.dmem (vA m o') ≠ 0 → Apart (PushKit.ptrAt st.data.dmem (vA m o'))
          (PushKit.capAt st.data.dmem (vA m o') * 16) (PushKit.ptrAt st.data.dmem (vA m o))
          (PushKit.capAt st.data.dmem (vA m o) * 16)) → VH m d0 o' n' st2) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  have hF := hV.blk hc0
  have hlv1 := fw_lv hpre (lim := [(0, 8, 16)]) (by decide) hf1
  refine fc_call hfree hpre hB (lim := [(0, 8, 16)]) (by decide) hF (hf1.mono fun _ h => .inl h) hk1 hdf1 hsp1 hrdi hpc
    fun st2 hpc2 hB2 hcs hfr hs hlv => ?_
  have hfr' : SameOutside st.data.dmem st2.data.dmem fun q => InRange (PushKit.ptrAt st.data.dmem (vA m o))
      (PushKit.capAt st.data.dmem (vA m o) * 16) q ∨ q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat :=
    (hf1.trans hfr).mono fun q h => by
      rcases h with h | h | h | h
      · exact .inr (.inl (inLim1 h).2)
      · exact .inl h
      · exact .inr (.inl (by omega))
      · exact .inr (.inr h)
  have hs' : ∀ q, ¬InRange (PushKit.ptrAt st.data.dmem (vA m o)) (PushKit.capAt st.data.dmem (vA m o) * 16) q →
      (st.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome := fun q h1 h2 => hs q h1 (hk1 q h2)
  have hlv' : ∀ q, q ≠ PushKit.ptrAt st.data.dmem (vA m o) → live st2.data.dmem q = live st.data.dmem q :=
    fun q h => (hlv q h).trans (congrFun hlv1 q)
  have hbx2 : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx := (hcs .rbx rfl).trans hbx1
  have h32 := fw_free hpre hB hF.fresh hfr' (a := 32) (by decide) (by decide)
  have hblk2 := fb_free hblk hF (hV.apR hc0).symm hs' hlv'
  have hhb2 := fb_free hhb hF (hV.apH hc0).symm hs' hlv'
  refine cont st2 hpc2 hB2 hcs (by rw [hbx2]; exact hblk2) (by rw [h32]; exact hhb2) (by rw [hbx2, h32]; exact hap)
    fun o' n' ho' hV' hap' => hV'.free hpre hB ho' hF hap' hfr' hs' hlv' hbx2

/-- **The heights' free reached** (1809 to 1615). -/
theorem s1809 {k : Nat} (hp : Placed code k) : S1809 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1809c st.data := mS hpre hX.cb _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  ok_split w1809c_ok with kp0 di0 bp0 r130 sp0 mem0 rg0
  walk_open hp w1809c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
  have hdi : st1.data.regs.get64 .rdi = word st.data.dmem (R m + BitVec.ofNat 64 32) :=
    (reg_of hm1 di0).trans (load_eq (r := 0) rfl hmR (by decide))
  exact .done _ ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)),
    (reg_of hm1 r130).trans (eval_ptr rfl 1247), (reg_of hm1 bp0).trans rfl, hX.nr,
    by rw [he, hbx]; exact hX.blk, by rw [he, hdi]; exact hX.hb, by rw [hbx, hdi]; exact hX.ap⟩

/-- **The point's free** (1804 to 1809). -/
theorem s1804 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S1804 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1809)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1804c st.data := mS hpre hX.cb _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨n, hV⟩ := hX.v1
  ok_split w1804c_ok with kp0 sp0 mem0 rg0 kp1 di1 sp1 ra1 rg1 ww1
  walk_open hp w1804c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- capacity zero
    have he := hm1.dmem_eq hwf mem0
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    exact .done _ ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)), hX.nr,
      by rw [he, hbx]; exact hX.blk, by rw [he]; exact hX.hb, by rw [he, hbx]; exact hX.ap⟩
  · have h := hc1.1
    change CmpOp.apply .eq .W64 (E.load 0 480 8) (BitVec.ofNat 64 0) = false at h
    rw [load_eq (r := 0) rfl hmR (by decide)] at h
    exact vfree hfree hpre hX.cb hV (cap_ne h) hX.blk hX.hb hX.ap (frR hm1 hwf ww1 (r := 0) rfl (by decide))
      (hm1.kept hwf) hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8))
      ((reg_of hm1 di1).trans ((load_eq (r := 0) rfl hmR (by decide)).trans ptr_w.symm))
      (reg_all hm1 kp1 (q := .rbx) (by simp)) hpc1
      fun st2 hpc2 hB2 _ hblk hhb hap _ => .done _ ⟨hpc2, hB2, hX.nr, hblk, hhb, hap⟩

/-- **The challenges' free** (1799 to 1804). -/
theorem s1799 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S1799 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1804)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1799c st.data := mS hpre hX.cb _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨n1, hV1⟩ := hX.v1
  obtain ⟨n2, hV2⟩ := hX.v2
  ok_split w1799c_ok with kp0 sp0 mem0 rg0 kp1 di1 sp1 ra1 rg1 ww1
  walk_open hp w1799c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- capacity zero
    have he := hm1.dmem_eq hwf mem0
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    exact .done _ ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)), hX.nr,
      by rw [he, hbx]; exact hX.blk, by rw [he]; exact hX.hb, by rw [he, hbx]; exact hX.ap, ⟨n1, hV1.same he hbx⟩⟩
  · have h := hc1.1
    change CmpOp.apply .eq .W64 (E.load 0 592 8) (BitVec.ofNat 64 0) = false at h
    rw [load_eq (r := 0) rfl hmR (by decide)] at h
    have hc0 := cap_ne h
    exact vfree hfree hpre hX.cb hV2 hc0 hX.blk hX.hb hX.ap (frR hm1 hwf ww1 (r := 0) rfl (by decide))
      (hm1.kept hwf) hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8))
      ((reg_of hm1 di1).trans ((load_eq (r := 0) rfl hmR (by decide)).trans ptr_w.symm))
      (reg_all hm1 kp1 (q := .rbx) (by simp)) hpc1
      fun st2 hpc2 hB2 _ hblk hhb hap hvh => .done _ ⟨hpc2, hB2, hX.nr, hblk, hhb, hap,
        ⟨n1, hvh 480 n1 (by decide) hV1 fun h1 => hX.va h1 hc0⟩⟩

end

end X86.Pilot.NewCall0CSteps21
