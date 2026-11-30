module

public import X86.Cfg.SpecWNC3BodyKit
public import X86.Cfg.SpecWLayerState
public import X86.Pilot.NC3BodySteps3
public import X86.Pilot.NC3BodyS93

/-!
# `product::polynomial`'s fold body, every step's writes confined: the bits, `layer.task(j)`

The pilot's `s67` (`hstep`, `cstep`: `calloc` (`Libc.callocWX`) its stack window, inside the stack) and `s93`
(`vstep`, `vcall`: the `DIV`s, `Layer::state`, which writes nothing) over `wstepX Alloc.Reg (Wt m)`.
-/

namespace X86.Pilot.NC3BodyWalks1
open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks
@[expose] public section
theorem wT_w : allWithin (run code jumps [87] 67 ST) [(0, 0, 35584)] = true := by decide +kernel
theorem wC_w : allWithin (run code jumps [87] 75 SC) [(0, 0, 35584)] = true := by decide +kernel
theorem wV64_w : allWithin (run code jumps [] 113 ((divState .W64 .rcx (leafState (run code jumps [112, 119] 93 SV) 2
    SV)).getD SV)) [(0, 0, 35584)] = true := by decide +kernel
theorem wV32_w : allWithin (run code jumps [] 120 ((divState .W32 .rcx (leafState (run code jumps [112, 119] 93 SV) 1
    SV)).getD SV)) [(0, 0, 35584)] = true := by decide +kernel
end
end X86.Pilot.NC3BodyWalks1

namespace X86.Pilot.NC3BodyS93Walks
open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks
@[expose] public section
theorem wV_w : allWithin (run code jumps [112, 119] 93 NC3BodyWalks1.SV) [(0, 0, 35584)] = true := by decide +kernel
theorem wV_l1 : writesWithin (leafState (run code jumps [112, 119] 93 NC3BodyWalks1.SV) 1 NC3BodyWalks1.SV)
    [(0, 0, 35584)] = true := by decide +kernel
theorem wV_l2 : writesWithin (leafState (run code jumps [112, 119] 93 NC3BodyWalks1.SV) 2 NC3BodyWalks1.SV)
    [(0, 0, 35584)] = true := by decide +kernel
theorem wV_s1 : writesWithin wV.S1 [(0, 0, 35584)] = true := lV1 ▸ wV_l1
theorem wV_s2 : writesWithin wV.S2 [(0, 0, 35584)] = true := lV2 ▸ wV_l2
end
end X86.Pilot.NC3BodyS93Walks

namespace X86.Pilot.NC3BodySteps3

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3Done
open X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyWalks1

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Task `j`'s head**: the bits allocated (`calloc`) on the first task, kept after. -/
theorem hstepW {k : Nat} (hp : Placed code k)
    (hca : SpecWX Alloc.Reg (Labels.label "calloc") CallocPre Alloc.Win
      (MallocKit.NonNull CallocPost)) {c : Cf} {m : MachineData}
    (hpre : Pre m) {i j : Nat} {d0 : DataMem} {sp bc bp : BitVec 64} (st : MachineState)
    (hT : T67 k c m i j d0 sp bc bp st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => B87 k c m i j d0 sp bp st' ∨ C75 k c m i j d0 sp st') st := by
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
    walk_openWX hp wT hwf
      (allWithin_box wT wT_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre))
      hT.pc hm [hr] [] as st1 hm1 hc1 hpc1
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
    refine CallFrame.stepWX hF1.cf hpc1 hca hPre (fun p h => by
      unfold Alloc.Win at h
      rw [inRange_iff (by omega_only [hwin, g2, g3, g4, g5])] at h
      exact .inr (.inl (inRange_of_nat (by unfold KN; omega_only [g5]) (by omega_only [h, hwin, g1])
        (by unfold KN; omega_only [h, hwin, g1, g2, g3, g4])))) (X := X) hQ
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
    walk_openWX hp wT hwf
      (allWithin_box wT wT_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre))
      hT.pc hm [hr] [] as st1 hm1 hc1 hpc1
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

/-- **Back from `calloc`**: the bits to frame words 56 and 64, R15 their length. -/
theorem cstepW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem}
    {sp : BitVec 64} (st : MachineState) (hC : C75 k c m i j d0 sp st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (B87 k c m i j d0 sp (st.data.regs.get64 .rax)) st := by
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
  walk_openWX hp wC hwf
    (allWithin_box wC wC_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre))
    hC.pc hm [h64] [] as st1 hm1 hc1 hpc1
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
theorem s67W {k : Nat} (hp : Placed code k)
    (hca : SpecWX Alloc.Reg (Labels.label "calloc") CallocPre Alloc.Win
      (MallocKit.NonNull CallocPost)) {BP : MachineData → Prop} :
    S67W k BP := fun _ hpre _ _ _ _ _ _ bp st hT =>
  Eventually.bindWX (hstepW hp hca hpre st hT) fun st1 h1 => h1.elim (fun h => .done _ ⟨bp, h⟩)
    fun h => Eventually.monoWX (cstepW hp hpre st1 h) fun _ h' => ⟨_, h'⟩

end

end

end X86.Pilot.NC3BodySteps3

namespace X86.Pilot.NC3BodyS93Call

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyS93Defs

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The call to `Layer::state`**, from the call leaf with the task's quotient `q` and remainder `r`. -/
theorem vcallW {k : Nat} (hls : SpecWX Alloc.Reg (Labels.label lsL) LayerState.Pre LayerState.Wt LayerState.Post)
  {c : Cf} {m : MachineData}
    (hpre : Pre m) (hb : B93 m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} {st : MachineState}
    (hM : M93 k c m i j d0 sp bp st) {E : Env}
    (hE : E = Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 127)).toBitVec)
    (hwf : E.WF) {S : SState} {q r : Sym} (hok : NC3BodyWalks1.vOk S q r = true) {st3 : MachineState}
    (hm3 : Match E S st3.data) (hpc3 : Stop.Ok E k st3 (.call lsL 127)) (hq : q.eval E = sg m j)
    (hr : r.eval E = gb m j) : Eventually (wstepX Alloc.Reg (Wt m)) (R127 k c m i j d0 sp bp) st3 := by
  subst hE
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hM.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  have ht := hb.tp i j hI.ge hI.lt hB.ge hB.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hmL := hb.l.map.of_kept hk
  have hmV := hb.v.map.of_kept hk
  have rd0 : ∀ {a : BitVec 64} {n : Nat}, Rd m a n → ∀ {o : Nat}, o + 8 ≤ n →
      word st.data.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := fun {_ _} hr {_} ho =>
    rdW hpre hI hr (SameOutside.refl _ fun _ => False) (fun _ h => h.elim) ho
  unfold NC3BodyWalks1.vOk at hok
  ok_split hok with hc hdi hsi hdx hcx h12 hkp h152 h184 h176 hww hrg
  unfold NC3Walks.callOk at hc
  ok_split hc with hsp hbp
  unfold kp at hkp
  have hf3 := frW hm3 hwf hww (m := m) (sz := 35584) rfl (by decide)
  have hk3 := hm3.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32), (0, 152, 160), (0, 176, 192)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA1 := av_lim (m := m) (lim := [(0, 24, 32), (0, 152, 160), (0, 176, 192)]) (by decide) (by decide)
    (by decide)
  have hrbp3 : st3.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm3 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r13, .r14, .r15], st3.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm3 hkp hq
  have hF3 := fx_keep hpre hI.fx hI.k0 hf3 (fun p hp => .inl (hX1 p hp)) hrbp3 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm3.df hk3
  have hsp3 : rspOf st3.data = F m + BitVec.ofNat 64 24 := (reg_of hm3 hsp).trans (eval_ptr rfl 24)
  have hdi3 : st3.data.regs.get64 .rdi = wtP m := by
    rw [reg_of hm3 hdi, show (Sym.load 3 0 8).eval _ = Env.load _ 3 0 8 from rfl, load_eq rfl hmL (by decide),
      rd0 hb.l (by decide), BitVec.add_zero]; rfl
  have hsi3 : st3.data.regs.get64 .rsi = stp m := by
    rw [reg_of hm3 hsi, show (Sym.load 3 8 8).eval _ = Env.load _ 3 8 8 from rfl, load_eq rfl hmL (by decide),
      rd0 hb.l (by decide)]; rfl
  obtain ⟨hP, hblk⟩ := ls_pre hpre hb ht hI hf3 (fun p hp => (hX1 p hp).1) (hk.trans hk3) hdi3 hsi3
    ((reg_of hm3 hdx).trans hq) ((reg_of hm3 hcx).trans hr) hsp3
  refine CallFrame.stepWX hF3.cf hpc3 hls hP (fun _ h => h.elim) (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st4 hpc4 hsp4 hq hcf4 hcs4 => .done _ ?_
  obtain ⟨hax, -, hd4, -⟩ := hq
  have hf4 : SameOutside st.data.dmem st4.data.dmem (limF m [(0, 24, 32), (0, 152, 160), (0, 176, 192)]) :=
    fun p hp => by rw [hd4]; exact hf3 p hp
  have hW : ∀ o, o + 8 ≤ 35584 → fw m st4.data.dmem o = (loadSym S.mem 0 o 8).eval
      (Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 127)).toBitVec) := fun o ho => by
    unfold fw
    rw [hd4]
    exact hm3.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
  have h96 : (Sym.load 0 96 8).eval (Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 127)).toBitVec) =
      BitVec.ofNat 64 j := by
    rw [show (Sym.load 0 96 8).eval _ = Env.load _ 0 96 8 from rfl, load_eq rfl hmF (by decide)]
    exact hB.w96
  refine ⟨hpc4, bk_keep hpre hB hf4 (fun q h => .inl (hX1 q h)) (fun q h _ => hA1 q h)
      (by rw [rsp_back hsp3 hsp4]) (by rw [hcs4 .rbp rfl]; exact hrbp3)
      (by rw [hcs4 .rbx rfl]; exact hkp' .rbx (by simp)) (by rw [hcs4 .r13 rfl]; exact hkp' .r13 (by simp))
      (by rw [hcs4 .r14 rfl]; exact hkp' .r14 (by simp)) (hcf4.df.trans hI.fx.cf.df.symm) (by rw [hd4]; exact hk3),
    by rw [hcs4 .r15 rfl, hkp' .r15 (by simp)]; exact hM.r15,
    acc_keep hM.acc hB.snb.nw hf4 fun q h hs => ?_, by rw [hax, hblk],
    by rw [hcs4 .r12 rfl, reg_of hm3 h12]; exact eval_ptr rfl 736, ?_, ?_, ?_⟩
  · obtain ⟨b, hb', rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hX1 _ h).1 (hB.snb.fresh b hb')
  · rw [hW 152 (by decide), h152]
    show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval _) (BitVec.ofNat 64 1) = _
    rw [h96, add1]
  · rw [hW 176 (by decide), h176, show (Sym.load 5 16 8).eval _ = Env.load _ 5 16 8 from rfl,
      load_eq rfl hmV (by decide), rd0 hb.v (by decide)]; rfl
  · rw [hW 184 (by decide), h184, show (Sym.load 5 8 8).eval _ = Env.load _ 5 8 8 from rfl,
      load_eq rfl hmV (by decide), rd0 hb.v (by decide)]; rfl

end

end

end X86.Pilot.NC3BodyS93Call

namespace X86.Pilot.NC3BodyS93

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyS93Defs
open X86.Pilot.NC3BodyS93Call X86.Pilot.NC3BodyS93Walks

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **`layer.task(j)`**: from 93 back from `Layer::state` at 127. -/
theorem vstepW {k : Nat} (hp : Placed code k)
  (hls : SpecWX Alloc.Reg (Labels.label lsL) LayerState.Pre LayerState.Wt LayerState.Post)
    {c : Cf} {m : MachineData} (hpre : Pre m) (hb : B93 m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64}
    (st : MachineState) (hM : M93 k c m i j d0 sp bp st) : Eventually (wstepX Alloc.Reg (Wt m))
      (R127 k c m i j d0 sp bp) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hM.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmC := hb.f.map.of_kept hk
  have hmL := hb.l.map.of_kept hk
  have hmW := hb.w.map.of_kept hk
  have hmV := hb.v.map.of_kept hk
  have rd0 : ∀ {a : BitVec 64} {n : Nat}, Rd m a n → ∀ {o : Nat}, o + 8 ≤ n →
      word st.data.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := fun {_ _} hr {_} ho =>
    rdW hpre hI hr (SameOutside.refl _ fun _ => False) (fun _ h => h.elim) ho
  have nC := hb.f.nw
  have nL := hb.l.nw
  have nW := hb.w.nw
  have nV := hb.v.nw
  have aC := hb.f.k
  have aL := hb.l.k
  have aW := hb.w.k
  have aV := hb.v.k
  have a1 := hb.fl
  have a2 := hb.fw
  have a3 := hb.fv
  have a4 := hb.lw
  have a5 := hb.lv
  have a6 := hb.wv
  rw [NoWrap] at hnF hnS nC nL nW nV
  unfold Apart KN at aC aL aW aV
  unfold Apart at a1 a2 a3 a4 a5 a6
  let E := Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 127)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E NC3BodyWalks1.SV st.data := by
    have h0 : Match E (fr [32, 16, 56, 24]) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
    have h1 := (h0.withAlias (alias_ld (r0 := 0) (r := 2) rfl hmF (by decide) rfl hI.fx.c88)).withAlias
      (alias_ld (r0 := 2) (r := 3) rfl hmC (by decide) rfl (rd0 hb.f (o := 8) (by decide)))
    exact (h1.withAlias (alias_ld (r0 := 3) (r := 4) rfl hmL (by decide) rfl
      ((rd0 hb.l (o := 0) (by decide)).trans (by rw [BitVec.add_zero]; rfl)))).withAlias
      (alias_ld (r0 := 2) (r := 5) rfl hmC (by decide) rfl
        ((rd0 hb.f (o := 0) (by decide)).trans (by rw [BitVec.add_zero]; rfl)))
  have hhd : (Sym.load 4 16 8).eval E = hd m := by
    rw [show (Sym.load 4 16 8).eval E = E.load 4 16 8 from rfl, load_eq rfl hmW (by decide), rd0 hb.w (by decide)]
    rfl
  have h96 : (Sym.load 0 96 8).eval E = BitVec.ofNat 64 j := by
    rw [show (Sym.load 0 96 8).eval E = E.load 0 96 8 from rfl, load_eq rfl hmF (by decide)]
    exact hB.w96
  ok_split wV_ok with ax1 ax2 cx1 cx2
  ok_split wV_dx with dl1 dl2
  walk_leavesWX hp wV hwf
    (allWithin_box wV wV_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hM.pc hm [] as st1 hm1 hc1 hpc1
  · have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 4 16 8).eval E) ((Sym.load 4 16 8).eval E))
        (BitVec.ofNat 64 0) = true := hc1.1
    rw [hhd] at h
    exact absurd (andz h) hb.hdPos
  · -- `DIV` at 32 bits
    have h1 : BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((Sym.load 0 96 8).eval E) ((Sym.load 4 16 8).eval E))
        (BitVec.ofNat 64 32) = BitVec.ofNat 64 0 := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((Sym.load 0 96 8).eval E)
          ((Sym.load 4 16 8).eval E)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hc1.1
      simpa only [CmpOp.apply, low_W64, beq_iff_eq] using h
    rw [h96, hhd] at h1
    obtain ⟨hx, hy⟩ := Block.lt32 h1
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wV_d32
    obtain ⟨d1, pc1⟩ := st1
    subst hpc1
    have hdp : (divD .W32 .rcx :: b22.drop 4).IsInfixAt Host.prog (k + 119) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans
        (show (divD .W32 .rcx :: b22.drop 4).IsInfixAt b22 3 from ⟨[], rfl⟩) b22_in_code
        (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = hd m := (hm1.regs .rcx _ cx1).trans hhd
    refine Eventually.bindWX (Eventually.toX <| div_okW rfl hdp hwf hm1 hS' ?_ ?_
        (written_box (r := 0) (lo := 0) (hi := 35584) wV_s1 rfl (by decide) (covF hpre))) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR dl1]; rfl
    · rw [get_low, hcx]
      simp only [low, BitVec.toNat_setWidth, Width.bits]
      have := hb.hdPos
      rw [Nat.mod_eq_of_lt hy]
      exact fun h0 => this (BitVec.eq_of_toNat_eq h0)
    have hst : (divState .W32 .rcx (leafState (run code jumps [112, 119] 93 NC3BodyWalks1.SV) 1
        NC3BodyWalks1.SV)).getD NC3BodyWalks1.SV = S' := by
      rw [lV1, hS']; rfl
    walk_leavesWX hp NC3BodyWalks1.wV32 hwf
      (allWithin_box NC3BodyWalks1.wV32 NC3BodyWalks1.wV32_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide)
        (covF hpre))
      hpc2 (hst ▸ hm2) [] as st3 hm3 hc3 hpc3
    refine vcallW hls hpre hb hM rfl hwf NC3BodyWalks1.wV32_ok hm3 hpc3 ?_ ?_
    · show BinOp.apply .udiv .W32 (UnOp.apply .trunc .W32 ((Sym.load 0 96 8).eval E)) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, UnOp.apply, low_ext]
      rw [h96, hhd, Block.div32 hx hy]; rfl
    · show BinOp.apply .umod .W32 (UnOp.apply .trunc .W32 ((Sym.load 0 96 8).eval E)) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, UnOp.apply, low_ext]
      rw [h96, hhd, mod32 hx hy]; rfl
  · -- `DIV` at 64 bits
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wV_d64
    obtain ⟨d1, pc1⟩ := st1
    subst hpc1
    have hdp : (divD .W64 .rcx :: b20.drop 3).IsInfixAt Host.prog (k + 112) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans
        (show (divD .W64 .rcx :: b20.drop 3).IsInfixAt b20 2 from ⟨[], rfl⟩) b20_in_code
        (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = hd m := (hm1.regs .rcx _ cx2).trans hhd
    refine Eventually.bindWX (Eventually.toX <| div_okW rfl hdp hwf hm1 hS' ?_ ?_
        (written_box (r := 0) (lo := 0) (hi := 35584) wV_s2 rfl (by decide) (covF hpre))) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR dl2]; rfl
    · rw [get_low, hcx, low_W64]
      exact fun h0 => hb.hdPos (BitVec.eq_of_toNat_eq h0)
    have hst : (divState .W64 .rcx (leafState (run code jumps [112, 119] 93 NC3BodyWalks1.SV) 2
        NC3BodyWalks1.SV)).getD NC3BodyWalks1.SV = S' := by
      rw [lV2, hS']; rfl
    walk_leavesWX hp NC3BodyWalks1.wV64 hwf
      (allWithin_box NC3BodyWalks1.wV64 NC3BodyWalks1.wV64_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide)
        (covF hpre))
      hpc2 (hst ▸ hm2) [] as st3 hm3 hc3 hpc3
    refine vcallW hls hpre hb hM rfl hwf NC3BodyWalks1.wV64_ok hm3 hpc3 ?_ ?_
    · show BinOp.apply .udiv .W64 ((Sym.load 0 96 8).eval E) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h96, hhd]; rfl
    · show BinOp.apply .umod .W64 ((Sym.load 0 96 8).eval E) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h96, hhd]; rfl

/-- **`layer.task(j)`** under any body precondition giving `B93`. -/
theorem s93W {k : Nat} (hp : Placed code k)
  (hls : SpecWX Alloc.Reg (Labels.label lsL) LayerState.Pre LayerState.Wt LayerState.Post)
    {BP : MachineData → Prop} (hbp : ∀ m, BP m → B93 m) : NC3BodyIface.S93W k BP :=
  fun m hpre h _ _ _ _ _ st hM => vstepW hp hls hpre (hbp m h) st hM

end

end

end X86.Pilot.NC3BodyS93
