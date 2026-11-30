module

public import X86.Pilot.LayoutBuildShIface
public import X86.Pilot.LayoutBuildFreeKit
public import X86.Pilot.LayoutBuildSWalks
public import X86.Pilot.LayoutBuildColHead

/-!
# `cpu::layout::build`: `free` of the outputs (`ShFreeOk`)

`freeCoreG`: through `free` of one of a list of owned buffers, called from the frame's base: the frame's words,
`Keep`, every buffer apart from the freed one owned with its words (`TS.freeCore` without the turn). `Body.toF`:
`Body` without the outputs. `shFreeOk`: `wS0` from 558, `free(O)` when `nrows ≠ 0`, to 562.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildSWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel] [XHost]

omit [XHost] in
/-- **Through `free` of a buffer `b` of owned buffers `bs`**, called from the frame's base. -/
theorem freeCoreG {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m)
    {L : List (Nat × BitVec 64)} {bs : List (BitVec 64 × Nat)} {d d' : MachineData}
    (cf : CallFrame m (F m) (ws m ++ L) d) (hLo : ∀ p ∈ L, 16 ≤ p.1 ∧ p.1 ≤ 744) (kp : Keep D m d.dmem)
    (own : ∀ c ∈ bs, Own m d.dmem c.1 c.2) (hsp : rspOf d = R 752 m) {b : BitVec 64 × Nat} (hb : b ∈ bs)
    (hb0 : b.2 ≠ 0) (hdi : reg d .rdi = b.1) (hq : FreePost d d') :
    CallFrame m (F m) (ws m ++ L) d' ∧ Keep D m d'.dmem ∧
      (∀ c ∈ bs, (c.2 ≠ 0 → Apart c.1 c.2 b.1 b.2) →
        Own m d'.dmem c.1 c.2 ∧ ∀ i, 8 * i + 8 ≤ c.2 →
          word d'.dmem (c.1 + BitVec.ofNat 64 (8 * i)) = word d.dmem (c.1 + BitVec.ofNat 64 (8 * i))) ∧
      (∀ r, calleeSaved r = true → reg d' r = reg d r) := by
  have bO := own b hb
  obtain ⟨bnz, blv, bm, bnw, bg, bf⟩ := bO.2 hb0
  have hk0 := cf.kept
  obtain ⟨-, -, hWx⟩ := freeBase h hk0 cf.df hsp
  have hlv : live d.dmem (reg d .rdi) = some b.2 := by rw [hdi]; exact blv
  obtain ⟨-, -, hl, hfr, hsv⟩ := hq.2 b.2 hlv (by rw [hdi]; exact bnz)
  rw [hdi] at hl hfr hsv
  have hWe : ∀ a, InRange (Alloc.win d) stack a → InRange (W D m) (wN D) a ∧ (m.dmem.get? a).isSome :=
    fun a ha => ⟨wrW h (hWx a ha), mapAt (h.wMap.mono (by omega)) (wrW h (hWx a ha))⟩
  have notB : ∀ q, (m.dmem.get? q).isSome → ¬InRange b.1 b.2 q := fun q hq hin => by
    rw [bO.none hin] at hq
    exact absurd hq (by decide)
  have fB : ∀ o j, 16 ≤ o ∧ o ≤ 744 → j < 8 →
      ¬(InRange b.1 b.2 (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange base size (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (Alloc.win d) stack (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := fun o j ho hj hx => by
    obtain ⟨hs, hg, hw⟩ := frameByteR h ho hj
    rcases hx with hx | hx | hx
    · exact notB _ hs hx
    · exact hg hx
    · exact hw (hWx _ hx)
  have hLx : ∀ p ∈ ws m ++ L, 16 ≤ p.1 ∧ p.1 ≤ 744 := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact wsx_off p (List.mem_append_left _ hp)
    · exact hLo p hp
  have cf' : CallFrame m (F m) (ws m ++ L) d' :=
    ⟨fun p hp => (hfr.word fun j hj => fB p.1 j (hLx p hp) hj).trans (cf.words p hp),
      hsv.2.2.trans cf.df, fun q hq => hsv.2.1 q (notB q hq) (hk0 q hq)⟩
  have kp' : Keep D m d'.dmem := ⟨(kp.fr.trans hfr).mono fun a ha => ha.elim id fun hx => by
      rcases hx with hx | hx | hx
      · exact .inr (.inr (bO.none hx))
      · exact .inr (.inl hx)
      · exact .inl (hWe a hx).1, fun q hq => by
      have hne : q ≠ b.1 := by
        rintro rfl
        have := bf 0 (by omega)
        rw [BitVec.add_zero] at this
        rw [this] at hq
        exact absurd hq (by decide)
      exact (hl q hne).trans (kp.lv q hq)⟩
  refine ⟨cf', kp', fun c hc hA => ?_, hsv.1⟩
  have cO := own c hc
  by_cases hc0 : c.2 = 0
  · exact ⟨⟨cO.1, fun h0 => absurd hc0 h0⟩, fun i hi => absurd hi (by omega)⟩
  obtain ⟨cnz, clv, cm, cnw, cg, cf0⟩ := cO.2 hc0
  have hAc := hA hc0
  have hne : c.1 ≠ b.1 := fun e => by
    have := hAc
    unfold Apart at this
    rw [e] at this
    omega
  have miss : ∀ a, (InRange b.1 b.2 a ∨ InRange base size a ∨ InRange (Alloc.win d) stack a) →
      InRange c.1 c.2 a → False := fun a hx hin => by
    rcases hx with hx | hx | hx
    · exact apX hAc cnw bnw hin hx
    · obtain ⟨j, hj, rfl⟩ := lbOff hin
      exact not_inRange_of_apart cg cnw base_nw hj hx
    · have := (hWe a hx).2
      rw [cO.none hin] at this
      exact absurd this (by decide)
  refine ⟨⟨cO.1, fun _ => ⟨cnz, (hl c.1 hne).trans clv, fun i hi => hsv.2.1 _ (fun hx =>
    apX hAc cnw bnw (inRange_add cnw hi) hx) (cm i hi), cnw, cg, cf0⟩⟩, fun i hi => bufKeep cnw hfr miss i hi⟩

omit [AllocModel] [XHost] in
theorem list_eq (B : Bufs) (m : MachineData) : B.list m = B.listF m ++ [(B.O, 200 * nrows m)] := rfl

/-- `Body` without the outputs. -/
theorem Body.toF {D : Nat} {V : Vals} {m : MachineData} {B : Bufs} {d : MachineData} (hb : Body D V m B d) :
    BodyF D V m B d := by
  have dj := hb.dj
  rw [list_eq] at dj
  exact ⟨hb.cf, fun c hc => hb.own c (by rw [list_eq]; exact List.mem_append_left _ hc),
    (List.pairwise_append.mp dj).1, hb.gV, hb.wins, hb.inp, hb.kp, hb.pc⟩

/-- **`free` of the outputs** (558 to 562). -/
theorem shFreeOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) (hlibc : Alloc.Libc) :
    ShFreeOk D TP V k := by
  intro m B st h hA
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hb := hA.bd
  have hk0 := hb.cf.kept
  let E := Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 562)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match E SS st.data := by match_with using [SS] [hrsp] []
  have ld : ∀ o w, (o, w) ∈ fws m B → o ≤ 744 → E.load 0 (o + 8) 8 = w := fun o w hw ho => by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
    exact hA.fw (o, w) hw
  have l192 := ld 184 (BitVec.ofNat 64 (nrows m)) (by simp [fws]) (by decide)
  have l48 := ld 40 B.O (by simp [fws]) (by decide)
  ok_split wS0_ok with a_k a_sp a_m a_rg b_cs b_di b_sp b_ra b_ww b_rg
  walk_open hp wS0 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- No rows: on to 562.
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a_m
    have hdf : st1.data.df = st.data.df := hm1.df
    have bF := hb.toF
    refine .done _ ⟨hpc1, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)), by rw [hd1]; exact hA.fw,
      by rw [hd1]; exact hA.cols, ⟨⟨by rw [hd1]; exact bF.cf.words, by rw [hdf]; exact bF.cf.df,
        by rw [hd1]; exact bF.cf.kept⟩, by rw [hd1]; exact bF.own, bF.dj, by rw [hd1]; exact bF.gV,
        by rw [hd1]; exact bF.wins, by rw [hd1]; exact bF.inp, by rw [hd1]; exact bF.kp, bF.pc⟩⟩
  -- `free(O)`.
  have hn0 : nrows m ≠ 0 := by
    have c := cmpF (show CmpOp.apply .eq .W64 (E.load 0 192 8) (BitVec.ofNat 64 0) = false from hc1.1)
    rw [l192] at c
    intro h0
    rw [h0] at c
    exact c rfl
  have hk01 := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 752 m := (hm1.regs .rsp _ b_sp).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf b_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ fws m B) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hb.cf.words p) (hA.fw p), hb.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf b_ww rfl (by simp [wordsAvoid, sh, ws, fws]) (by decide)
  have gO := hb.own' (p := B.G) (n := 8 * gpn m) (by simp [Bufs.list])
  obtain ⟨-, kp1, hl1⟩ := memStep h gO hb.gV hb.kp hf1 fun a ha => b0X h ha
  have hX : BodyX m st.data.dmem (InRange (B0 m) 752) := fun a ha => .inl (b0X h ha).1
  have hb1 := hb.keep h ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1 hX
    (fun b _ _ => hl1 _) kp1
  have qO := hb.own' (p := B.Q) (n := 8 * qn m) (by simp [Bufs.list])
  have pO := hb.own' (p := B.P) (n := 8 * B.Pc) (by simp [Bufs.list])
  have hpc := hb.pc
  have cols1 := ColsP.keep h hA.cols (fun j hj => qO.word hf1 hX (by omega)) (fun x hx => pO.word hf1 hX (by omega))
  have hdi1 : reg st1.data .rdi = B.O := (hm1.regs .rdi _ b_di).trans l48
  have oO := hb1.own' (p := B.O) (n := 200 * nrows m) (by simp [Bufs.list])
  have hpre1 : FreePre st1.data := by
    obtain ⟨hB, mW, -⟩ := freeBase h hb1.cf.kept hb1.cf.df hsp1
    obtain ⟨-, blv, bm, bnw, bg, bf⟩ := oO.2 (by omega)
    exact ⟨hB, .inr ⟨_, by rw [hdi1]; exact ⟨blv, bm, bnw, bg, fApart bf bnw mW (by omega) (by omega)⟩⟩⟩
  refine call_leaf hpc1 hlibc.free hpre1 fun st2 hpc2 hsp2 hqq => ?_
  have fwOff : ∀ p ∈ fws m B, 16 ≤ p.1 ∧ p.1 ≤ 744 := fun p hp => fwsLT_off (t := 0) (Pd := 0) (pcap := 0) p
    (List.mem_append_left _ hp)
  obtain ⟨cf2, kp2, ownK, hcs2⟩ := freeCoreG (L := fws m B) h cf1 fwOff hb1.kp hb1.own hsp1
    (b := (B.O, 200 * nrows m)) (by simp [Bufs.list]) (by simp only; omega) hdi1 hqq
  have dj := hb1.dj
  rw [list_eq] at dj
  have apO : ∀ c ∈ B.listF m, c.2 ≠ 0 → Apart c.1 c.2 B.O (200 * nrows m) := fun c hc hc0 =>
    (List.pairwise_append.mp dj).2.2 c hc _ List.mem_cons_self hc0 (by omega)
  have kw : ∀ c ∈ B.listF m, Own m st2.data.dmem c.1 c.2 ∧ ∀ i, 8 * i + 8 ≤ c.2 →
      word st2.data.dmem (c.1 + BitVec.ofNat 64 (8 * i)) = word st1.data.dmem (c.1 + BitVec.ofNat 64 (8 * i)) :=
    fun c hc => ownK c (by rw [list_eq]; exact List.mem_append_left _ hc) (apO c hc)
  have nc := h.ck.nc
  have wG := (kw (B.G, 8 * gpn m) (by simp [Bufs.listF])).2
  have wW := (kw (B.Wp, 16 * ncol m) (by simp [Bufs.listF])).2
  have wI := (kw (B.I, 200 * nrows m) (by simp [Bufs.listF])).2
  have wQ := (kw (B.Q, 8 * qn m) (by simp [Bufs.listF])).2
  have wP := (kw (B.P, 8 * B.Pc) (by simp [Bufs.listF])).2
  refine .done _ ⟨hpc2, hsp2.trans (by rw [hsp1]; exact fB hN), fun p hp => cf2.words p (List.mem_append_right _ hp),
    ColsP.keep h cols1 (fun j hj => wQ j (by omega)) (fun x hx => wP x (by omega)),
    ⟨⟨fun p hp => cf2.words p (List.mem_append_left _ hp), cf2.df, cf2.kept⟩, fun c hc => (kw c hc).1,
      (List.pairwise_append.mp dj).1, fun i hi => ?_, fun c hc => ?_, inAt_keep hb1.inp fun i hi => wI i hi, kp2,
      hb1.pc⟩⟩
  · rw [wG i (by omega)]
    exact hb1.gV i hi
  · obtain ⟨h1, h2⟩ := hb1.wins c hc
    have e0 := wW (2 * c) (by omega)
    have e8 := wW (2 * c + 1) (by omega)
    rw [show 8 * (2 * c) = 16 * c by omega] at e0
    rw [show 8 * (2 * c + 1) = 16 * c + 8 by omega] at e8
    exact ⟨e8.trans h1, fun hn => e0.trans (h2 hn)⟩

end

end

end X86.Pilot.LayoutBuild
