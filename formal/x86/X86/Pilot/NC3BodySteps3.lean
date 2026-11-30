module

public import X86.Pilot.NC3BodySteps1
public import X86.Pilot.NC3Done

/-!
# `product::polynomial`'s pool task (`New_call_3`): the bits

Task `j`'s head (67): on with the bits it has (`hstep`), or, on the first task, `calloc(307200, 1)` (to 75), then the
bits to frame words 56 and 64 (`cstep`), the `free` of the old ones dead (capacity 0).
-/

namespace X86.Pilot.NC3BodySteps3

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3Done
open X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyWalks1

@[expose] public section

variable [AllocModel] [XHost]

/-- Back from `calloc` (75): the bits' block in RAX, `j` at frame word 96. -/
structure C75 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 75)
  it : It c m i d0 st
  ge : loN m i ≤ j
  lt : j < hiN m i
  w64 : fw m st.data.dmem 64 = 0
  w80 : fw m st.data.dmem 80 = sp
  w96 : fw m st.data.dmem 96 = BitVec.ofNat 64 j
  w144 : fw m st.data.dmem 144 = hiV m i
  sums : Sums c m i (j - loN m i) d0 st.data.dmem sp
  bnb : NB d0 st.data.dmem (st.data.regs.get64 .rax) 307200
  bsp : Apart (st.data.regs.get64 .rax) 307200 sp 49152

omit [AllocModel] [XHost] in
theorem r15z : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 0)) 0)) = false := by
  simp only [CmpOp.apply, BinOp.apply, BitVec.and_self]
  rfl

/-- **Task `j`'s head**: the bits allocated (`calloc`) on the first task, kept after. -/
theorem hstep {k : Nat} (hp : Placed code k)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost)) {c : Cf} {m : MachineData}
    (hpre : Pre m) {i j : Nat} {d0 : DataMem} {sp bc bp : BitVec 64} (st : MachineState)
    (hT : T67 k c m i j d0 sp bc bp st) :
    Eventually stepX (fun st' => B87 k c m i j d0 sp bp st' ∨ C75 k c m i j d0 sp st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hT.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 75)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E NC3BodyWalks1.ST st.data := by match_auto using [NC3BodyWalks1.ST, fr] [hI.rsp, hI.fx.rbp]
  ok_split wT_ok with f0 kp0 w960 ww0 c1 di1 si1 kp1 w961 ww1 rg0 rg1
  unfold kp at kp0 kp1
  have hX0 : ∀ p, limF m [(0, 96, 104)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hX1 : ∀ p, limF m [(0, 24, 32), (0, 96, 104)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  rcases hT.bits with ⟨hb0, hbp⟩ | ⟨hb, hnb, hap⟩
  · -- The first task: `calloc`.
    have hr : st.data.regs.get64 .r15 = BitVec.ofNat 64 0 := by rw [hT.r15, hb0]; rfl
    walk_open hp wT hwf hT.pc hm [hr] [] as st1 hm1 hc1 hpc1
    · have h := hc1.1
      change (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
        0)) = true at h
      rw [hr, r15z] at h
      exact absurd h (by decide)
    unfold NC3Walks.callOk at c1
    ok_split c1 with hsp hbp1
    have hf1 := frW hm1 hwf ww1 rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      (reg_of hm1 hbp1).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
    have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .rcx], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp1 hq
    have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
      (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
    have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
    have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
    have hF24 : (F m + BitVec.ofNat 64 24).toNat = (F m).toNat + 24 := f_add hpre (by decide)
    have hwin : (win st1.data).toNat + stack = (F m).toNat + 24 := by
      have hFl := (F m).isLt
      have hs : stack % 2 ^ 64 = stack := Nat.mod_eq_of_lt (by omega)
      unfold win; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hs, hsp1, hF24]
      omega
    have gK := hpre.gK
    have k0 := hpre.kNw
    unfold Apart KN at gK
    unfold NoWrap KN at k0
    have bw := base_nw (self := ‹AllocModel›)
    unfold NoWrap at bw
    have hk01 := hk.trans hk1
    have hmw : Mapped st1.data.dmem (win st1.data) (stack + 8) :=
      (mapped_sub hpre.kMap hpre.kNw (by omega) (by unfold KN; omega)).of_kept hk01
    have hPre : CallocPre st1.data :=
      ⟨by rw [hsp1, hF24]; omega, hmw, by unfold NoWrap; omega, by unfold Apart; omega, hdf1⟩
    let X : BitVec 64 → Prop := fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (win st1.data) stack q
    have hQ : ∀ d', MallocKit.NonNull CallocPost st1.data d' → SameOutside st1.data.dmem d'.dmem X ∧
        Saved st1.data d' := by
      rintro d' ⟨⟨-, h1, hsv⟩, hax⟩
      obtain ⟨-, hFr, -, -, -, hAF⟩ := h1 hax
      refine ⟨hAF.mono fun q h => ?_, hsv⟩
      rcases h with h | h | h
      · obtain ⟨b, hb, rfl⟩ := in_off h
        exact .inl (hFr.2.1 b hb)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    have hXZ : ∀ q, X q → Z m d0 q ∧ (Lo m q → q.toNat < (F m).toNat + 24) := by
      intro q h
      rcases h with h | h | h
      · refine ⟨.inr (.inr ?_), fun ⟨a, b⟩ => absurd h (stk_out hpre hk01 ⟨a, by omega⟩).2⟩
        cases hq : d0.get? q with
        | none => rfl
        | some v => have := (hI.kd.trans hk1) q (by rw [hq]; rfl); rw [h] at this; exact absurd this (by decide)
      · refine ⟨.inr (.inl h), fun ⟨a, b⟩ => absurd h (stk_out hpre hk01 ⟨a, by omega⟩).1⟩
      · rw [inRange_iff (by omega)] at h
        exact ⟨.inl ⟨⟨by omega, by omega⟩, by unfold Cs; omega⟩, fun _ => by omega⟩
    refine CallFrame.step hF1.cf hpc1 hca hPre (X := X) hQ
      (ws_avoidZ hpre hI.k0 fun q h => (hXZ q h).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inr ?_)
    have hS2 := (hQ _ hq).1
    obtain ⟨⟨-, h1, hsv⟩, hax⟩ := hq
    obtain ⟨-, hFr, -, -, -, -⟩ := h1 hax
    simp -failIfUnchanged only [reg] at hFr hax
    have hdi : (st1.data.regs.get64 .rdi).toNat * (st1.data.regs.get64 .rsi).toNat = 307200 := by
      have e1 : st1.data.regs.get64 .rdi = BitVec.ofNat 64 307200 := reg_of hm1 di1
      have e2 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 1 := reg_of hm1 si1
      rw [e1, e2]
      decide
    rw [hdi] at hFr
    have hf12 := hf1.trans hS2
    have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
    have hav : ∀ q, (limF m [(0, 24, 32), (0, 96, 104)] q ∨ X q) → Lo m q →
        q.toNat < (F m).toNat + 56 ∨ ((F m).toNat + 104 ≤ q.toNat ∧ q.toNat < (F m).toNat + 144) ∨
          (F m).toNat + 152 ≤ q.toNat ∨ ((F m).toNat + 96 ≤ q.toNat ∧ q.toNat < (F m).toNat + 104) := by
      intro q h hl
      rcases h with h | h
      · have := limF_in (lo := 24) (hi := 104) (by decide) q h
        have := limF_av (lo := 32) (hi := 96) (by decide) q h
        omega
      · have := (hXZ q h).2 hl; omega
    have kw : ∀ o, (o = 64 ∨ o = 80 ∨ o = 144) → fw m st2.data.dmem o = fw m st.data.dmem o := by
      intro o ho
      refine fw_keep hpre hf12 (by omega) fun p hp => ?_
      by_cases hin : (T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43864
      · have hs := stk_out hpre hI.k0 hin
        have hl : Lo m p := by
          rcases hp with h | h
          · exact (hX1 p h).1
          · rcases (hXZ p h).1 with ⟨hl, -⟩ | hx | hx
            · exact hl
            · exact absurd hx hs.1
            · exact absurd hx hs.2
        have := hav p hp hl
        omega
      · omega
    have hw96 : fw m st2.data.dmem 96 = BitVec.ofNat 64 j := by
      rw [fw_keep hpre hS2 (o := 96) (by decide) fun p hp => ?_,
        show fw m st1.data.dmem 96 = _ from hm1.word hwf (r := 0) (sz := 35584) (by rw [rg1]; rfl) rfl
          (show 96 + 8 ≤ 35584 by decide), w961]
      · exact hT.rcx
      · by_cases hin : (T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43864
        · have hs := stk_out hpre hI.k0 hin
          rcases (hXZ p hp).1 with ⟨hl, -⟩ | hx | hx
          · have := (hXZ p hp).2 hl; omega
          · exact absurd hx hs.1
          · exact absurd hx hs.2
        · omega
    have hmS2 : Mapped st1.data.dmem sp 49152 := hT.sums.nb.map.of_kept hk1
    refine ⟨hpc2, it_keep hpre hI hf12 (fun q h => h.elim (fun h => .inl (hX1 q h)) fun h => (hXZ q h).1)
        (fun q h hl => by have := hav q h hl; omega) (by rw [rsp_back hsp1 hsp2]) ?_ ?_ ?_ ?_
        (hcf2.df.trans hI.fx.cf.df.symm) hk2, hT.ge, hT.lt, (kw 64 (.inl rfl)).trans (hT.w64.trans hb0),
      (kw 80 (.inr (.inl rfl))).trans hT.w80, hw96, (kw 144 (.inr (.inr rfl))).trans hT.w144,
      ⟨nb_kept hT.sums.nb hk2, hT.sums.al, acc_keep hT.sums.acc hT.sums.nb.nw hf12 fun q h hs => ?_⟩,
      ⟨hax, hFr.1, hFr.2.2.1, hFr.2.2.2, fun b hb => ?_⟩,
      fresh_apart hFr.2.1 hFr.1 hmS2 (by decide) (by decide)⟩
    · rw [hcs2 .rbp rfl]; exact hrbp1
    · rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp)
    · rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp)
    · rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp)
    · obtain ⟨b, hb, rfl⟩ := in_off hs
      rcases h with h | h | h | h
      · exact stk_some hpre hI.k0 (hX1 _ h).1 (hT.sums.nb.fresh b hb)
      · exact absurd (hmS2 b hb) (by rw [h]; decide)
      · have ar := hT.sums.nb.rg
        have nw := hT.sums.nb.nw
        unfold Apart at ar
        unfold NoWrap at nw
        rw [inRange_iff bw, toNat_add_ofNat _ _ (by omega)] at h
        omega
      · rw [inRange_iff (by omega)] at h
        exact stk_some hpre hI.k0 ⟨by omega, by omega⟩ (hT.sums.nb.fresh b hb)
    · cases hq : d0.get? (st2.data.regs.get64 .rax + BitVec.ofNat 64 b) with
      | none => rfl
      | some v =>
        have := (hI.kd.trans hk1) _ (by rw [hq]; rfl); rw [hFr.2.1 b hb] at this; exact absurd this (by decide)
  · -- A later task: the bits kept.
    have hr : st.data.regs.get64 .r15 = BitVec.ofNat 64 38400 := by rw [hT.r15, hb]; rfl
    walk_open hp wT hwf hT.pc hm [hr] [] as st1 hm1 hc1 hpc1
    unfold frOk at f0
    ok_split f0 with hsp hbp1
    have hf1 := frW hm1 hwf ww0 rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rcx], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp0 hq
    have kw : ∀ o, (o = 56 ∨ o = 64 ∨ o = 80 ∨ o = 144) → fw m st1.data.dmem o = fw m st.data.dmem o :=
      fun o ho => fw_keep hpre hf1 (by omega) fun p hp => by
        have := limF_av (lo := 56) (hi := 96) (by decide) p hp
        have := limF_av (lo := 144) (hi := 152) (by decide) p hp
        omega
    refine .done _ (.inl ⟨hpc1, ⟨it_keep hpre hI hf1 (fun q h => .inl (hX0 q h))
        (fun q h _ => limF_av (lo := 72) (hi := 80) (by decide) q h) ((reg_of hm1 hsp).trans (eval_ptr rfl 32))
        ((reg_of hm1 hbp1).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)) (hkp' .rbx (by simp))
        (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1, hT.ge, hT.lt,
      (kw 56 (.inl rfl)).trans hT.w56, (kw 64 (.inr (.inl rfl))).trans (hT.w64.trans hb),
      (kw 80 (by simp)).trans hT.w80,
      by rw [show fw m st1.data.dmem 96 = _ from hm1.word hwf (r := 0) (sz := 35584) (by rw [rg0]; rfl) rfl
          (show 96 + 8 ≤ 35584 by decide), w960]; exact hT.rcx,
      (kw 144 (by simp)).trans hT.w144, nb_kept hT.sums.nb hk1, hT.sums.al, nb_kept hnb hk1, hap⟩,
      by rw [hkp' .r15 (by simp)]; exact hr, acc_keep hT.sums.acc hT.sums.nb.nw hf1 fun q h hs => ?_⟩)
    obtain ⟨b, hb, rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hX0 _ h).1 (hT.sums.nb.fresh b hb)

omit [AllocModel] [XHost] in
theorem andz {x : BitVec 64} (h : x ≠ 0) : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) 0 = false := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.and_self]
  simpa using h

/-- **Back from `calloc`**: the bits to frame words 56 and 64, R15 their length. -/
theorem cstep {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem}
    {sp : BitVec 64} (st : MachineState) (hC : C75 k c m i j d0 sp st) :
    Eventually stepX (B87 k c m i j d0 sp (st.data.regs.get64 .rax)) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hC.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 83)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SC st.data := by match_auto using [SC, fr] [hI.rsp, hI.fx.rbp]
  have h64 : E.load 0 64 8 = BitVec.ofNat 64 0 := by
    rw [load_eq (r := 0) rfl hmF (by decide)]; exact hC.w64
  ok_split wC_ok with f1 r12 r15 kp1 w56 w64 ww1 rg1
  unfold kp at kp1
  walk_open hp wC hwf hC.pc hm [h64] [] as st1 hm1 hc1 hpc1
  · have h := hc1.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax)) 0 =
      true at h
    rw [andz hC.bnb.ne] at h
    exact absurd h (by decide)
  unfold frOk at f1
  ok_split f1 with hsp hbp1
  have hf1 := frW hm1 hwf ww1 rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 56, 72)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hkp' : ∀ q ∈ [Reg64.rbx, .r13, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 kp1 hq
  have hW : ∀ o, o + 8 ≤ 35584 → fw m st1.data.dmem o = (loadSym wC.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 35584) (by rw [rg1]; rfl) rfl ho
  have kw : ∀ o, (o = 80 ∨ o = 96 ∨ o = 144) → fw m st1.data.dmem o = fw m st.data.dmem o :=
    fun o ho => fw_keep hpre hf1 (by omega) fun p hp => by
      have := limF_in (lo := 56) (hi := 72) (by decide) p hp
      omega
  refine .done _ ⟨hpc1, ⟨it_keep hpre hI hf1 (fun q h => .inl (hX1 q h))
      (fun q h _ => limF_av (lo := 72) (hi := 80) (by decide) q h) ((reg_of hm1 hsp).trans (eval_ptr rfl 32))
      ((reg_of hm1 hbp1).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)) (hkp' .rbx (by simp))
      (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1, hC.ge, hC.lt,
    by rw [hW 56 (by decide), w56]; rfl, by rw [hW 64 (by decide), w64]; rfl, (kw 80 (by simp)).trans hC.w80,
    (kw 96 (by simp)).trans hC.w96, (kw 144 (by simp)).trans hC.w144, nb_kept hC.sums.nb hk1, hC.sums.al,
    nb_kept hC.bnb hk1, hC.bsp⟩, reg_of hm1 r15, acc_keep hC.sums.acc hC.sums.nb.nw hf1 fun q h hs => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hX1 _ h).1 (hC.sums.nb.fresh b hb)
  · have h := hc1.1
    change CmpOp.apply .eq .W64 (E.load 0 64 8) 0 = false at h
    rw [h64] at h
    exact absurd h (by decide)

/-- **The bits**: allocated on the first task, kept after. -/
theorem s67 {k : Nat} (hp : Placed code k)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost)) {BP : MachineData → Prop} :
    S67 k BP := fun _ hpre _ _ _ _ _ _ bp st hT =>
  Eventually.bind (hstep hp hca hpre st hT) fun st1 h1 => h1.elim (fun h => .done _ ⟨bp, h⟩)
    fun h => Eventually.mono (cstep hp hpre st1 h) fun _ h' => ⟨_, h'⟩

end

end X86.Pilot.NC3BodySteps3
