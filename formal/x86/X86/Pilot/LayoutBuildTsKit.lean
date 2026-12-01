module

public import X86.Pilot.LayoutBuildTurnKit

/-!
# `cpu::layout::build`: `TS` through a turn's steps

- `TS.keep`: through a step whose writes are data memory at the entry, the registry, bytes not data memory before, or
  bytes of the turn's buffers `xs`, given the registry at the buffers, `Keep`, the frame's words and bytes;
- `TS.frame`: through a step writing the frame's top only;
- `TS.add`: a new buffer owned, apart from the others;
- `TS.alloc`: through a nonnull `__rust_alloc` from the frame, the block added to `xs`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The order bytes and the table's byte at 120, in `d`. -/
def OrdAt (t : Nat) (d : DataMem) (F0 : BitVec 64) : Prop :=
  ((∀ i < 6, d.get? (F0 + BitVec.ofNat 64 (152 + i)) = some (UInt8.ofNat i)) ∧
    ∀ i < 4, d.get? (F0 + BitVec.ofNat 64 (132 + i)) = some (UInt8.ofNat i)) ∧
  d.get? (F0 + BitVec.ofNat 64 120) = some (UInt8.ofNat t)

theorem TS.ordAt {D : Nat} {V : Vals} {m : MachineData} {B : Bufs} {t : Nat} {Pd : BitVec 64} {pcap : Nat}
    {xs : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)} {done : Nat → Prop} {d : MachineData}
    (hT : TS D V m B t Pd pcap xs L done d) : OrdAt t d.dmem (F m) := ⟨hT.order, hT.tb⟩

omit [AllocModel] [XHostV] in
/-- The order's and the table's bytes through a step keeping the frame's bytes there. -/
theorem OrdAt.keep {t : Nat} {d d' : DataMem} {F0 : BitVec 64} (ho : OrdAt t d F0)
    (hk : ∀ o, (o = 120 ∨ (132 ≤ o ∧ o < 136) ∨ (152 ≤ o ∧ o < 158)) →
      d'.get? (F0 + BitVec.ofNat 64 o) = d.get? (F0 + BitVec.ofNat 64 o)) : OrdAt t d' F0 :=
  ⟨⟨fun i hi => (hk _ (by omega)).trans (ho.1.1 i hi), fun i hi => (hk _ (by omega)).trans (ho.1.2 i hi)⟩,
    (hk _ (.inl rfl)).trans ho.2⟩

omit [AllocModel] [XHostV] in
/-- `Body`'s and the padding row's buffers, and the turn's, as one `Disj` split. -/
theorem ts_split (B : Bufs) (m : MachineData) (Pd : BitVec 64) (pcap : Nat) (xs : List (BitVec 64 × Nat)) :
    B.list m ++ (Pd, 8 * pcap) :: xs = (B.list m ++ [(Pd, 8 * pcap)]) ++ xs := by simp

/-- **`TS` through a step** whose writes are data memory at the entry, the registry, bytes not data memory before,
or bytes of the turn's buffers `xs`. -/
theorem TS.keep {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {xs : List (BitVec 64 × Nat)} {L L' : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d d' : MachineData} (hT : TS D V m B t Pd pcap xs L done d)
    (cf : CallFrame m (F m) (ws m) d') (hkd : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ a, X a → (m.dmem.get? a).isSome ∨ InRange base size a ∨ d.dmem.get? a = none ∨
      ∃ b ∈ xs, InRange b.1 b.2 a)
    (hl : ∀ b ∈ B.list m ++ (Pd, 8 * pcap) :: xs, b.2 ≠ 0 → live d'.dmem b.1 = live d.dmem b.1)
    (kp : Keep D m d'.dmem) (fw : WordsAt d'.dmem (F m) (fws m B ++ LT m t Pd pcap ++ L'))
    (ord : OrdAt t d'.dmem (F m)) : TS D V m B t Pd pcap xs L' done d' := by
  have dj := hT.xd
  rw [ts_split] at dj
  have own1 : ∀ b ∈ B.list m ++ [(Pd, 8 * pcap)], Own m d.dmem b.1 b.2 := fun b hb => by
    rcases List.mem_append.mp hb with hb | hb
    · exact hT.bd.own b hb
    · exact hT.xo b (by rw [List.mem_singleton] at hb; rw [hb]; exact List.mem_cons_self)
  have miss : ∀ b ∈ B.list m ++ [(Pd, 8 * pcap)], ∀ a, X a → InRange b.1 b.2 a → False := by
    intro b hb a hx hin
    have bO := own1 b hb
    have hb0 : b.2 ≠ 0 := by intro h0; unfold InRange at hin; omega
    obtain ⟨-, -, bm, bnw, bg, -⟩ := bO.2 hb0
    rcases hX a hx with hs | hr | hn | ⟨c, hc, hcin⟩
    · rw [bO.none hin] at hs
      exact absurd hs (by decide)
    · exact apX bg bnw base_nw hin hr
    · have := mapAt bm hin
      rw [hn] at this
      exact absurd this (by decide)
    · have hc0 : c.2 ≠ 0 := by intro h0; unfold InRange at hcin; omega
      obtain ⟨-, -, -, cnw, -, -⟩ := (hT.xo c (List.mem_cons_of_mem _ hc)).2 hc0
      exact apX (disj_app dj hb hc hb0 hc0) bnw cnw hin hcin
  have wk : ∀ p n, (p, n) ∈ B.list m ++ [(Pd, 8 * pcap)] → ∀ i, 8 * i + 8 ≤ n →
      word d'.dmem (p + BitVec.ofNat 64 (8 * i)) = word d.dmem (p + BitVec.ofNat 64 (8 * i)) := by
    intro p n hb i hi
    obtain ⟨-, -, -, bnw, -, -⟩ := (own1 _ hb).2 (show n ≠ 0 by omega)
    exact bufKeep bnw hf (miss _ hb) i hi
  have nc := h.ck.nc
  have hbl : ∀ b ∈ B.list m, b ∈ B.list m ++ [(Pd, 8 * pcap)] := fun b hb => List.mem_append_left _ hb
  have wG := wk B.G (8 * gpn m) (hbl _ (by simp [Bufs.list]))
  have wW := wk B.Wp (16 * ncol m) (hbl _ (by simp [Bufs.list]))
  have wI := wk B.I (200 * nrows m) (hbl _ (by simp [Bufs.list]))
  have wO := wk B.O (200 * nrows m) (hbl _ (by simp [Bufs.list]))
  have wQ := wk B.Q (8 * qn m) (hbl _ (by simp [Bufs.list]))
  have wP := wk B.P (8 * B.Pc) (hbl _ (by simp [Bufs.list]))
  have wPd := wk Pd (8 * pcap) (by simp)
  have bd : Body D V m B d' := by
    refine ⟨cf, fun b hb => (hT.bd.own b hb).keep (hl b (List.mem_append_left _ hb)) hkd, hT.bd.dj,
      fun i hi => ?_, fun c hc => ?_, inAt_keep hT.bd.inp fun i hi => wI i hi, kp, hT.bd.pc⟩
    · rw [wG i (by omega)]
      exact hT.bd.gV i hi
    · obtain ⟨h1, h2⟩ := hT.bd.wins c hc
      have e0 := wW (2 * c) (by omega)
      have e8 := wW (2 * c + 1) (by omega)
      rw [show 8 * (2 * c) = 16 * c by omega] at e0
      rw [show 8 * (2 * c + 1) = 16 * c + 8 by omega] at e8
      exact ⟨e8.trans h1, fun hn => e0.trans (h2 hn)⟩
  have pcB := hT.pcB
  have hpc := hT.bd.pc
  refine ⟨hT.t6, fw, ord.1, ord.2, OutAt.keep hT.out fun i hi => wO i hi,
    ColsP.keep h hT.cols (fun j hj => wQ j (by omega)) (fun x hx => wP x (by omega)), bd,
    hT.pcB, fun i hi => ?_, fun b hb => (hT.xo b hb).keep (hl b (List.mem_append_right _ hb)) hkd, hT.xd⟩
  rw [wPd i (by omega)]
  exact hT.pad i hi

/-- **`TS` through a step writing the frame's top only.** -/
theorem TS.frame {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {xs : List (BitVec 64 × Nat)} {L L' : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d d' : MachineData} (hT : TS D V m B t Pd pcap xs L done d)
    (cf : CallFrame m (F m) (ws m) d') (hkd : Kept d.dmem d'.dmem)
    (hf : SameOutside d.dmem d'.dmem (InRange (B0 m) 752))
    (fw : WordsAt d'.dmem (F m) (fws m B ++ LT m t Pd pcap ++ L')) (ord : OrdAt t d'.dmem (F m)) :
    TS D V m B t Pd pcap xs L' done d' := by
  have gO := hT.bd.own' (p := B.G) (n := 8 * gpn m) (by simp [Bufs.list])
  obtain ⟨-, kp, hl⟩ := memStep h gO hT.bd.gV hT.bd.kp hf fun a ha => b0X h ha
  exact TS.keep h hT cf hkd hf (fun a ha => .inl (b0X h ha).1) (fun b _ _ => hl _) kp fw ord

/-- **A new buffer** owned and apart from the others. -/
theorem TS.add {D : Nat} {V : Vals} {m : MachineData} {B : Bufs} {t : Nat} {Pd : BitVec 64} {pcap : Nat}
    {xs : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)} {done : Nat → Prop} {d : MachineData}
    (hT : TS D V m B t Pd pcap xs L done d) {p : BitVec 64} {n : Nat} (pO : Own m d.dmem p n)
    (hA : ∀ b ∈ B.list m ++ (Pd, 8 * pcap) :: xs, b.2 ≠ 0 → n ≠ 0 → Apart b.1 b.2 p n) :
    TS D V m B t Pd pcap (xs ++ [(p, n)]) L done d := by
  refine ⟨hT.t6, hT.fw, hT.order, hT.tb, hT.out, hT.cols, hT.bd, hT.pcB, hT.pad, fun b hb => ?_, ?_⟩
  · rcases List.mem_cons.mp hb with hb | hb
    · exact hT.xo b (by rw [hb]; exact List.mem_cons_self)
    · rcases List.mem_append.mp hb with hb | hb
      · exact hT.xo b (List.mem_cons_of_mem _ hb)
      · rw [List.mem_singleton] at hb
        rw [hb]
        exact pO
  · have e : B.list m ++ (Pd, 8 * pcap) :: (xs ++ [(p, n)]) = (B.list m ++ (Pd, 8 * pcap) :: xs) ++ [(p, n)] := by
      simp
    rw [e]
    exact List.pairwise_append.mpr ⟨hT.xd, List.pairwise_singleton _ _, fun a ha b hb h1 h2 => by
      rw [List.mem_singleton] at hb
      subst hb
      exact hA a ha h1 h2⟩

omit [AllocModel] [XHostV] in
/-- The turn's frame offsets. -/
theorem fwsLT_off {m : MachineData} {B : Bufs} {t : Nat} {Pd : BitVec 64} {pcap : Nat} :
    ∀ p ∈ fws m B ++ LT m t Pd pcap, 16 ≤ p.1 ∧ p.1 ≤ 744 := by
  have hoffs : ((fws m B ++ LT m t Pd pcap).map Prod.fst).all (fun o => decide (16 ≤ o ∧ o ≤ 744)) = true := by
    simp [fws, LT]
  exact fun p hp => by simpa using List.all_eq_true.mp hoffs p.1 (List.mem_map_of_mem hp)

/-- **Through a nonnull `__rust_alloc`** of `n > 0` bytes from the frame: `TS` gains the block. -/
theorem TS.alloc {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {xs : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d d' : MachineData} (hT : TS D V m B t Pd pcap xs L done d)
    (hLo : ∀ p ∈ L, 16 ≤ p.1 ∧ p.1 ≤ 744) (hsp : rspOf d = R 752 m) {n : Nat} (hn : RustAlloc.sizeOf d = n)
    (hn0 : n ≠ 0) (hq : NonNull RustAlloc.Post d d') :
    TS D V m B t Pd pcap (xs ++ [(reg d' .rax, n)]) L done d' ∧
      (∀ r, calleeSaved r = true → reg d' r = reg d r) := by
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, hadd, hfr⟩ := hok h0
  rw [hn] at hF hadd hfr
  rw [(rstk h).atCall hsp] at hfr
  have hk2 := hT.bd.cf.kept
  have hPm : ∀ i < n, m.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) = none := fun i hi => by
    rcases hmq : m.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk2 _ (by rw [hmq]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  have hP0 : m.dmem.get? (reg d' .rax) = none := by
    have := hPm 0 (by omega)
    rwa [BitVec.add_zero] at this
  have own : ∀ b ∈ B.list m ++ (Pd, 8 * pcap) :: xs, Own m d.dmem b.1 b.2 := fun b hb => by
    rcases List.mem_append.mp hb with hb | hb
    · exact hT.bd.own b hb
    · exact hT.xo b hb
  have hB : ∀ b ∈ B.list m ++ (Pd, 8 * pcap) :: xs, b.2 ≠ 0 → reg d' .rax ≠ b.1 ∧ Apart b.1 b.2 (reg d' .rax) n := by
    intro b hb hn'
    obtain ⟨-, -, bm, bnw, -, -⟩ := (own b hb).2 hn'
    refine ⟨fun e => ?_, (AllocZeroed.fresh_apart hF (by omega) bm (by omega) bnw).symm⟩
    have g0 := bm 0 (by omega)
    have q0 := hF.2.1 0 (by omega)
    rw [e] at q0
    rw [q0] at g0
    exact absurd g0 (by decide)
  have hLx : ∀ p ∈ fws m B ++ LT m t Pd pcap ++ L, 16 ≤ p.1 ∧ p.1 ≤ 744 := fun p hp =>
    (List.mem_append.mp hp).elim (fwsLT_off p) (hLo p)
  have cfL : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ L)) d' :=
    (⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) (hT.fw p), hT.bd.cf.df, hT.bd.cf.kept⟩ :
      CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ L)) d).call hsv hfr fun p hp i hi hx => by
        have ho : 16 ≤ p.1 ∧ p.1 ≤ 744 := by
          rcases List.mem_append.mp hp with hp | hp
          · exact wsx_off p (List.mem_append_left _ hp)
          · exact hLx p hp
        obtain ⟨hs, hg, hw⟩ := frameByteR h ho hi
        rcases hx with hx | hx | hx
        · exact RustAlloc.not_fresh hF (hk2 _ hs) hx
        · exact hg hx
        · exact hw hx
  have ord : OrdAt t d'.dmem (F m) := hT.ordAt.keep fun o ho => by
    have ho' : ∃ o' j, 16 ≤ o' ∧ o' ≤ 744 ∧ j < 8 ∧ o = o' + j := by
      rcases ho with rfl | ho | ho
      · exact ⟨120, 0, by decide, by decide, by decide, rfl⟩
      · exact ⟨128, o - 128, by decide, by decide, by omega, by omega⟩
      · exact ⟨152, o - 152, by decide, by decide, by omega, by omega⟩
    obtain ⟨o', j, h1, h2, hj, rfl⟩ := ho'
    obtain ⟨hs, hg, hw⟩ := frameByteR h ⟨h1, h2⟩ hj
    rw [show F m + BitVec.ofNat 64 (o' + j) = F m + BitVec.ofNat 64 o' + BitVec.ofNat 64 j by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    refine hfr _ fun hx => ?_
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hk2 _ hs) hx
    · exact hg hx
    · exact hw hx
  have kp : Keep D m d'.dmem := ⟨(hT.bd.kp.fr.trans hfr).mono fun a ha => ha.elim id fun hx => by
      rcases hx with hx | hx | hx
      · exact .inr (.inr (by rw [inR_eq (p := reg d' .rax) (a := a)]; exact hPm _ hx))
      · exact .inr (.inl hx)
      · exact .inl (wrW h hx), fun q hq => by
      have hne : q ≠ reg d' .rax := by
        rintro rfl
        rw [hP0] at hq
        exact absurd hq (by decide)
      exact (hadd.2 q hne).trans (hT.bd.kp.lv q hq)⟩
  have hT' : TS D V m B t Pd pcap xs L done d' :=
    TS.keep h hT ⟨fun p hp => cfL.words p (List.mem_append_left _ hp), cfL.df, cfL.kept⟩ hsv.2.1 hfr
      (fun a hx => by
        rcases hx with hx | hx | hx
        · exact .inr (.inr (.inl (by
            obtain ⟨i, hi, rfl⟩ := lbOff hx
            exact hF.2.1 i hi)))
        · exact .inr (.inl hx)
        · exact .inl (mapAt (h.wMap.mono (by omega)) (wrW h hx)))
      (fun b hb hn' => hadd.2 _ (hB b hb hn').1.symm) kp
      (fun p hp => cfL.words p (List.mem_append_right _ hp)) ord
  refine ⟨hT'.add ⟨fun h0' => absurd h0' hn0, fun _ => ⟨h0, hadd.1, hF.2.2.1, hF.1, hF.2.2.2, hPm⟩⟩
    fun b hb h1 _ => (hB b hb h1).2, hsv.1⟩

end

end

end X86.Pilot.LayoutBuild
