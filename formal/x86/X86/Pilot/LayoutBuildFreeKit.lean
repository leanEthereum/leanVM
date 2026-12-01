module

public import X86.Pilot.LayoutBuildTsKit

/-!
# `cpu::layout::build`: `TS` through a `free` of a turn's buffer

`free` called from the frame's base (`freeBase`: its window inside `__rust_alloc`'s, `Base`); `TS.freePre` (the
block owned); `TS.freeCore` (the frame's words, `Keep`, the order bytes, every buffer apart from the freed one owned
with its words); `TS.free` (the first of the turn's buffers freed: `TS` without it); `TS.freePd` (the padding row
freed, the turn's buffers gone: `Body`, the frame's words, the outputs, the columns).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- `free`'s window, called from the frame's base: 32 bytes into `__rust_alloc`'s. -/
theorem winF {D : Nat} {TP : MachineData → Prop} {m d : MachineData} (h : Pre D TP m) (hsp : rspOf d = R 752 m) :
    Alloc.win d = WR 752 m + BitVec.ofNat 64 32 := by
  have rs := rstk h
  have hs := rs.sp
  obtain ⟨hW, hR⟩ := rs.nat
  have := (rspOf m).isLt
  apply BitVec.eq_of_toNat_eq
  unfold Alloc.win
  rw [hsp, toNat_below (by rw [hR]; omega), hR, toNat_add_ofNat _ _ (by rw [hW]; omega), hW]
  omega

omit [XHostV] in
/-- **`free`'s stack** from the frame's base: `Base`, the window data memory at the entry, inside ours. -/
theorem freeBase {D : Nat} {TP : MachineData → Prop} {m d : MachineData} (h : Pre D TP m)
    (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df) (hsp : rspOf d = R 752 m) :
    Base d ∧ Mapped m.dmem (Alloc.win d) (stack + 8) ∧
      ∀ a, InRange (Alloc.win d) stack a → InRange (WR 752 m) (stack + 32) a := by
  have rs := rstk h
  have e := winF h hsp
  obtain ⟨hW, hR⟩ := rs.nat
  have hs := rs.sp
  have w0 := rs.wNw
  unfold NoWrap at w0
  have g := rs.wG
  unfold Apart at g
  have mW : Mapped m.dmem (Alloc.win d) (stack + 8) := by
    rw [e]
    exact rs.wMap.shift (by omega)
  refine ⟨⟨by rw [hsp, hR]; omega, mW.of_kept hk, ?_, ?_, hdf.trans rs.df⟩, mW, fun a ha => ?_⟩
  · rw [e]
    exact rs.wNw.shift (by omega) (by omega)
  · rw [e]
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [e, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at ha
    rw [inRange_iff (by omega)]
    omega

/-- **The turn's buffers reordered.** -/
theorem TS.perm {D : Nat} {V : Vals} {m : MachineData} {B : Bufs} {t : Nat} {Pd : BitVec 64} {pcap : Nat}
    {xs ys : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)} {done : Nat → Prop} {d : MachineData}
    (hT : TS D V m B t Pd pcap xs L done d) (hp : xs.Perm ys) :
    TS D V m B t Pd pcap ys L done d :=
  { hT with
    xo := fun b hb => hT.xo b ((hp.cons _).mem_iff.mpr hb)
    xd := hT.xd.perm ((hp.cons _).append_left _) fun h1 h2 h3 => (h1 h3 h2).symm }

/-- The turn's buffers and `Body`'s, each owned. -/
theorem TS.ownAll {D : Nat} {V : Vals} {m : MachineData} {B : Bufs} {t : Nat} {Pd : BitVec 64} {pcap : Nat}
    {xs : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)} {done : Nat → Prop} {d : MachineData}
    (hT : TS D V m B t Pd pcap xs L done d) : ∀ c ∈ B.list m ++ (Pd, 8 * pcap) :: xs, Own m d.dmem c.1 c.2 :=
  fun c hc => (List.mem_append.mp hc).elim (hT.bd.own c) (hT.xo c)

/-- **`free`'s precondition** for a turn's buffer, called from the frame's base. -/
theorem TS.freePre {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {xs : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d : MachineData} (hT : TS D V m B t Pd pcap xs L done d) (hsp : rspOf d = R 752 m)
    {b : BitVec 64 × Nat} (hb : b ∈ (Pd, 8 * pcap) :: xs) (hb0 : b.2 ≠ 0) (hdi : reg d .rdi = b.1) :
    FreePre d := by
  obtain ⟨hB, mW, -⟩ := freeBase h hT.bd.cf.kept hT.bd.cf.df hsp
  obtain ⟨-, blv, bm, bnw, bg, bf⟩ := (hT.xo b hb).2 hb0
  exact ⟨hB, .inr ⟨b.2, by rw [hdi]; exact ⟨blv, bm, bnw, bg, fApart bf bnw mW (by omega) (by omega)⟩⟩⟩

/-- **Through `free` of the turn's buffer `b`**, called from the frame's base: the frame's words, `Keep`, the order
bytes, every buffer apart from `b` owned with its words, the callee-saved registers. -/
theorem TS.freeCore {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {xs : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d d' : MachineData} (hT : TS D V m B t Pd pcap xs L done d)
    (hLo : ∀ p ∈ L, 16 ≤ p.1 ∧ p.1 ≤ 744) (hsp : rspOf d = R 752 m) {b : BitVec 64 × Nat}
    (hb : b ∈ (Pd, 8 * pcap) :: xs) (hb0 : b.2 ≠ 0) (hdi : reg d .rdi = b.1) (hq : FreePost d d') :
    CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ L)) d' ∧ Keep D m d'.dmem ∧ OrdAt t d'.dmem (F m) ∧
      (∀ c ∈ B.list m ++ (Pd, 8 * pcap) :: xs, (c.2 ≠ 0 → Apart c.1 c.2 b.1 b.2) →
        Own m d'.dmem c.1 c.2 ∧ ∀ i, 8 * i + 8 ≤ c.2 →
          word d'.dmem (c.1 + BitVec.ofNat 64 (8 * i)) = word d.dmem (c.1 + BitVec.ofNat 64 (8 * i))) ∧
      (∀ r, calleeSaved r = true → reg d' r = reg d r) := by
  have own := hT.ownAll
  have bO := hT.xo b hb
  obtain ⟨bnz, blv, bm, bnw, bg, bf⟩ := bO.2 hb0
  have hk0 := hT.bd.cf.kept
  obtain ⟨-, -, hWx⟩ := freeBase h hk0 hT.bd.cf.df hsp
  have hlv : live d.dmem (reg d .rdi) = some b.2 := by rw [hdi]; exact blv
  obtain ⟨-, -, hl, hfr, hsv⟩ := hq.2 b.2 hlv (by rw [hdi]; exact bnz)
  rw [hdi] at hl hfr hsv
  have hWe : ∀ a, InRange (Alloc.win d) stack a → InRange (W D m) (wN D) a ∧ (m.dmem.get? a).isSome :=
    fun a ha => ⟨wrW h (hWx a ha), mapAt (h.wMap.mono (by omega)) (wrW h (hWx a ha))⟩
  have notB : ∀ q, (m.dmem.get? q).isSome → ¬InRange b.1 b.2 q := fun q hq hin => by
    rw [bO.none hin] at hq
    exact absurd hq (by decide)
  -- The frame's bytes.
  have fB : ∀ o j, 16 ≤ o ∧ o ≤ 744 → j < 8 →
      ¬(InRange b.1 b.2 (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange base size (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (Alloc.win d) stack (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := fun o j ho hj hx => by
    obtain ⟨hs, hg, hw⟩ := frameByteR h ho hj
    rcases hx with hx | hx | hx
    · exact notB _ hs hx
    · exact hg hx
    · exact hw (hWx _ hx)
  have hLx : ∀ p ∈ ws m ++ (fws m B ++ LT m t Pd pcap ++ L), 16 ≤ p.1 ∧ p.1 ≤ 744 := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact wsx_off p (List.mem_append_left _ hp)
    · rcases List.mem_append.mp hp with hp | hp
      · exact fwsLT_off p hp
      · exact hLo p hp
  have cf : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ L)) d' :=
    ⟨fun p hp => (hfr.word fun j hj => fB p.1 j (hLx p hp) hj).trans
      ((List.mem_append.mp hp).elim (hT.bd.cf.words p) (hT.fw p)),
      hsv.2.2.trans hT.bd.cf.df, fun q hq => hsv.2.1 q (notB q hq) (hk0 q hq)⟩
  have ord : OrdAt t d'.dmem (F m) := hT.ordAt.keep fun o ho => by
    have ho' : ∃ o' j, 16 ≤ o' ∧ o' ≤ 744 ∧ j < 8 ∧ o = o' + j := by
      rcases ho with rfl | ho | ho
      · exact ⟨120, 0, by decide, by decide, by decide, rfl⟩
      · exact ⟨128, o - 128, by decide, by decide, by omega, by omega⟩
      · exact ⟨152, o - 152, by decide, by decide, by omega, by omega⟩
    obtain ⟨o', j, h1, h2, hj, rfl⟩ := ho'
    rw [show F m + BitVec.ofNat 64 (o' + j) = F m + BitVec.ofNat 64 o' + BitVec.ofNat 64 j by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact hfr _ (fB o' j ⟨h1, h2⟩ hj)
  have kp : Keep D m d'.dmem := ⟨(hT.bd.kp.fr.trans hfr).mono fun a ha => ha.elim id fun hx => by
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
      exact (hl q hne).trans (hT.bd.kp.lv q hq)⟩
  refine ⟨cf, kp, ord, fun c hc hA => ?_, hsv.1⟩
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

/-- **`Body`, the outputs and the columns** from each of `Body`'s buffers owned with its words kept. -/
theorem Body.ofWords {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {done : Nat → Prop} {d d' : MachineData} (hb : Body D V m B d) (out : OutAt V m d.dmem B.O)
    (cols : ColsP done V m d.dmem B) (cf : CallFrame m (F m) (ws m) d') (kp : Keep D m d'.dmem)
    (hw : ∀ c ∈ B.list m, Own m d'.dmem c.1 c.2 ∧ ∀ i, 8 * i + 8 ≤ c.2 →
      word d'.dmem (c.1 + BitVec.ofNat 64 (8 * i)) = word d.dmem (c.1 + BitVec.ofNat 64 (8 * i))) :
    Body D V m B d' ∧ OutAt V m d'.dmem B.O ∧ ColsP done V m d'.dmem B := by
  have nc := h.ck.nc
  have wk : ∀ p n, (p, n) ∈ B.list m → ∀ i, 8 * i + 8 ≤ n →
      word d'.dmem (p + BitVec.ofNat 64 (8 * i)) = word d.dmem (p + BitVec.ofNat 64 (8 * i)) :=
    fun p n hp => (hw (p, n) hp).2
  have wG := wk B.G (8 * gpn m) (by simp [Bufs.list])
  have wW := wk B.Wp (16 * ncol m) (by simp [Bufs.list])
  have wI := wk B.I (200 * nrows m) (by simp [Bufs.list])
  have wO := wk B.O (200 * nrows m) (by simp [Bufs.list])
  have wQ := wk B.Q (8 * qn m) (by simp [Bufs.list])
  have wP := wk B.P (8 * B.Pc) (by simp [Bufs.list])
  have hpc := hb.pc
  refine ⟨⟨cf, fun c hc => (hw c hc).1, hb.dj, fun i hi => ?_, fun c hc => ?_,
    inAt_keep hb.inp fun i hi => wI i hi, kp, hb.pc⟩, OutAt.keep out fun i hi => wO i hi,
    ColsP.keep h cols (fun j hj => wQ j (by omega)) (fun x hx => wP x (by omega))⟩
  · rw [wG i (by omega)]
    exact hb.gV i hi
  · obtain ⟨h1, h2⟩ := hb.wins c hc
    have e0 := wW (2 * c) (by omega)
    have e8 := wW (2 * c + 1) (by omega)
    rw [show 8 * (2 * c) = 16 * c by omega] at e0
    rw [show 8 * (2 * c + 1) = 16 * c + 8 by omega] at e8
    exact ⟨e8.trans h1, fun hn => e0.trans (h2 hn)⟩

/-- **Through `free` of the first of the turn's buffers**, called from the frame's base: `TS` without it, the other
buffers' words, the callee-saved registers. -/
theorem TS.free {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {b : BitVec 64 × Nat} {xs : List (BitVec 64 × Nat)}
    {L : List (Nat × BitVec 64)} {done : Nat → Prop} {d d' : MachineData}
    (hT : TS D V m B t Pd pcap (b :: xs) L done d)
    (hLo : ∀ p ∈ L, 16 ≤ p.1 ∧ p.1 ≤ 744) (hsp : rspOf d = R 752 m) (hb0 : b.2 ≠ 0) (hdi : reg d .rdi = b.1)
    (hq : FreePost d d') :
    TS D V m B t Pd pcap xs L done d' ∧
      (∀ c ∈ xs, ∀ i, 8 * i + 8 ≤ c.2 →
        word d'.dmem (c.1 + BitVec.ofNat 64 (8 * i)) = word d.dmem (c.1 + BitVec.ofNat 64 (8 * i))) ∧
      (∀ r, calleeSaved r = true → reg d' r = reg d r) := by
  obtain ⟨cf, kp, ord, hcore, hcs⟩ :=
    hT.freeCore h hLo hsp (List.mem_cons_of_mem _ List.mem_cons_self) hb0 hdi hq
  have dj := hT.xd
  rw [show B.list m ++ (Pd, 8 * pcap) :: b :: xs = (B.list m ++ [(Pd, 8 * pcap)]) ++ b :: xs by simp] at dj
  have hA : ∀ c ∈ B.list m ++ (Pd, 8 * pcap) :: xs, c.2 ≠ 0 → Apart c.1 c.2 b.1 b.2 := fun c hc h0 => by
    rcases List.mem_append.mp hc with hc' | hc'
    · exact disj_app dj (List.mem_append_left _ hc') List.mem_cons_self h0 hb0
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact disj_app dj (by simp) List.mem_cons_self h0 hb0
      · exact ((List.pairwise_cons.mp (List.pairwise_append.mp dj).2.1).1 c hc' hb0 h0).symm
  have sub : ∀ c, c ∈ B.list m ++ (Pd, 8 * pcap) :: xs → c ∈ B.list m ++ (Pd, 8 * pcap) :: b :: xs := by
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc ⊢
    rcases hc with hc | hc | hc
    · exact .inl hc
    · exact .inr (.inl hc)
    · exact .inr (.inr (.inr hc))
  have hw : ∀ c ∈ B.list m ++ (Pd, 8 * pcap) :: xs, Own m d'.dmem c.1 c.2 ∧ ∀ i, 8 * i + 8 ≤ c.2 →
      word d'.dmem (c.1 + BitVec.ofNat 64 (8 * i)) = word d.dmem (c.1 + BitVec.ofNat 64 (8 * i)) :=
    fun c hc => hcore c (sub c hc) (hA c hc)
  obtain ⟨bd, out, cols⟩ := hT.bd.ofWords h hT.out hT.cols
    ⟨fun p hp => cf.words p (List.mem_append_left _ hp), cf.df, cf.kept⟩ kp
    fun c hc => hw c (List.mem_append_left _ hc)
  have pd := hw (Pd, 8 * pcap) (by simp)
  have pcB := hT.pcB
  refine ⟨⟨hT.t6, fun p hp => cf.words p (List.mem_append_right _ hp), ord.1, ord.2, out, cols, bd,
    hT.pcB, fun i hi => ?_, fun c hc => (hw c (List.mem_append_right _ hc)).1, ?_⟩,
    fun c hc => (hw c (by simp [hc])).2, hcs⟩
  · rw [pd.2 i (by omega)]
    exact hT.pad i hi
  · refine hT.xd.sublist ?_
    exact List.Sublist.append_left ((List.sublist_cons_self b xs).cons_cons _) _

/-- **Through `free` of the padding row**, the turn's buffers gone: `Body`, the frame's words, the order bytes, the
outputs, the columns, the callee-saved registers. -/
theorem TS.freePd {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {L : List (Nat × BitVec 64)} {done : Nat → Prop} {d d' : MachineData}
    (hT : TS D V m B t Pd pcap [] L done d) (hLo : ∀ p ∈ L, 16 ≤ p.1 ∧ p.1 ≤ 744) (hsp : rspOf d = R 752 m)
    (hp0 : pcap ≠ 0) (hdi : reg d .rdi = Pd) (hq : FreePost d d') :
    Body D V m B d' ∧ WordsAt d'.dmem (F m) (fws m B ++ LT m t Pd pcap ++ L) ∧ OrdAt t d'.dmem (F m) ∧
      OutAt V m d'.dmem B.O ∧ ColsP done V m d'.dmem B ∧ (∀ r, calleeSaved r = true → reg d' r = reg d r) := by
  obtain ⟨cf, kp, ord, hw, hcs⟩ := hT.freeCore h hLo hsp (b := (Pd, 8 * pcap)) List.mem_cons_self (by omega) hdi hq
  have dj := hT.xd
  obtain ⟨bd, out, cols⟩ := hT.bd.ofWords h hT.out hT.cols
    ⟨fun p hp => cf.words p (List.mem_append_left _ hp), cf.df, cf.kept⟩ kp
    fun c hc => hw c (List.mem_append_left _ hc) fun h0 =>
      disj_app dj hc List.mem_cons_self h0 (show 8 * pcap ≠ 0 by omega)
  exact ⟨bd, fun p hp => cf.words p (List.mem_append_right _ hp), ord, out, cols, hcs⟩

end

end

end X86.Pilot.LayoutBuild
