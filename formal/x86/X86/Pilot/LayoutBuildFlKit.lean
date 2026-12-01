module

public import X86.Pilot.LayoutBuildFlLoc
public import X86.Pilot.LayoutBuildDisp

/-!
# `cpu::layout::build`: steps that write `q` and `virt`

- `dwinS`: `dwin` for a task stack up to `stack + 4096` bytes (an allocating task's), with the window apart from the
  registry.
- `disj_idx`: two buffers of a `Disj` list by index.
- `Body.keepQP`, `TS.keepQP`: `Body` and `TS` through a step whose writes are data memory at the entry, the registry,
  bytes not data memory before, or bytes of `q` and `virt`; the columns' new state given.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.End (stackWin)

@[expose] public section

/-- Two buffers of a `Disj` list, by index. -/
theorem disj_idx {L : List (BitVec 64 × Nat)} (hd : Disj L) {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (hij : i ≠ j) (h1 : L[i].2 ≠ 0) (h2 : L[j].2 ≠ 0) : Apart L[i].1 L[i].2 L[j].1 L[j].2 := by
  rcases Nat.lt_or_gt_of_ne hij with hl | hl
  · exact List.pairwise_iff_getElem.mp hd i j hi hj hl h1 h2
  · exact (List.pairwise_iff_getElem.mp hd j i hj hi hl h2 h1).symm

section
variable [AllocModel]

/-- **The stack at a dispatch from the frame**, for a task of up to `stack + 4096` bytes; the window apart from the
registry. -/
theorem dwinS {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {d : MachineData}
    (hsp : rspOf d = B0 m) (hk : Kept m.dmem d.dmem) {S : Nat} (hS : S ≤ stack + 4096) :
    StackOk d (D + S) ∧ (rspOf d).toNat % 16 = 8 ∧
      (∀ p, InRange (stackWin (D + S) d) (D + S + 8) p →
        InRange (W D m) (wN D + 8) p ∧ (m.dmem.get? p).isSome ∧ p.toNat < (F m).toNat) ∧
      (∀ p, InRange (stackWin (D + S) d) (D + S) p → InRange (W D m) (wN D) p) ∧
      (∀ o j, 16 ≤ o → o ≤ 744 → j < 8 → ¬InRange (stackWin (D + S) d) (D + S) (F m + BitVec.ofNat 64 o +
        BitVec.ofNat 64 j)) ∧
      Apart (stackWin (D + S) d) (D + S + 8) base size := by
  have hN := nums h
  have r0 := hN.r0
  have top := hN.top
  have hb := hN.b0
  have hf := hN.f
  have hw := hN.w
  have al := h.al
  have big : 752 + D + S + 8 ≤ wN D := by unfold wN; omega
  have hsw : (stackWin (D + S) d).toNat = (rspOf m).toNat - 752 - (D + S) := by
    unfold stackWin
    rw [hsp, toNat_below (by rw [hb]; omega), hb]
  have e : stackWin (D + S) d = W D m + BitVec.ofNat 64 (wN D - 752 - (D + S)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hsw, toNat_add_ofNat _ _ (by rw [hw]; omega), hw]
    omega
  have wnw := h.wNw
  unfold NoWrap at wnw
  rw [hw] at wnw
  refine ⟨⟨by rw [hsp, hb]; omega, by rw [hsp, hb]; omega, ?_⟩, by rw [hsp, hb]; omega, fun p hp => ?_,
    fun p hp => ?_, fun o j h1 h2 hj hx => ?_, ?_⟩
  · have := (h.wMap.shift (o := wN D - 752 - (D + S)) (n' := D + S + 8) (by omega)).of_kept hk
    rwa [← e] at this
  · have hp' := (inRange_iff (by rw [hsw]; omega)).mp hp
    rw [hsw] at hp'
    have hin : InRange (W D m) (wN D + 8) p := (inRange_iff (by rw [hw]; omega)).mpr (by rw [hw]; omega)
    exact ⟨hin, mapAt h.wMap hin, by rw [hf]; omega⟩
  · have hp' := (inRange_iff (by rw [hsw]; omega)).mp hp
    rw [hsw] at hp'
    exact (inRange_iff (by rw [hw]; omega)).mpr (by rw [hw]; omega)
  · have hx' := (inRange_iff (by rw [hsw]; omega)).mp hx
    rw [hsw, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by rw [hf]; omega), hf]; omega),
      toNat_add_ofNat _ _ (by rw [hf]; omega), hf] at hx'
    omega
  · have wg := h.wG
    unfold Apart at wg ⊢
    rw [hw] at wg
    rw [hsw]
    omega

variable [XHostV]

omit [AllocModel] [XHostV] in
/-- The buffers of `Body`'s list and the padding row, by index: `G` 0, `q` 1, the windows 2, `virt` 3, the inputs
4, the outputs 5, the padding row 6. -/
theorem qp_apart {m : MachineData} {B : Bufs} {Pd : BitVec 64} {pcap : Nat}
    {xs : List (BitVec 64 × Nat)} (hd : Disj (B.list m ++ (Pd, 8 * pcap) :: xs)) {b : BitVec 64} {n : Nat}
    (hb : (b, n) = (B.G, 8 * gpn m) ∨ (b, n) = (B.Wp, 16 * ncol m) ∨ (b, n) = (B.I, 200 * nrows m) ∨
      (b, n) = (B.O, 200 * nrows m) ∨ (b, n) = (Pd, 8 * pcap)) (hn : n ≠ 0) :
    (8 * qn m ≠ 0 → Apart b n B.Q (8 * qn m)) ∧ (8 * B.Pc ≠ 0 → Apart b n B.P (8 * B.Pc)) := by
  have hl : (B.list m ++ (Pd, 8 * pcap) :: xs).length = 7 + xs.length := by simp [Bufs.list]; omega
  rcases hb with e | e | e | e | e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
  · exact ⟨fun h1 => disj_idx hd (i := 0) (j := 1) (by omega) (by omega) (by decide) hn h1,
      fun h1 => disj_idx hd (i := 0) (j := 3) (by omega) (by omega) (by decide) hn h1⟩
  · exact ⟨fun h1 => disj_idx hd (i := 2) (j := 1) (by omega) (by omega) (by decide) hn h1,
      fun h1 => disj_idx hd (i := 2) (j := 3) (by omega) (by omega) (by decide) hn h1⟩
  · exact ⟨fun h1 => disj_idx hd (i := 4) (j := 1) (by omega) (by omega) (by decide) hn h1,
      fun h1 => disj_idx hd (i := 4) (j := 3) (by omega) (by omega) (by decide) hn h1⟩
  · exact ⟨fun h1 => disj_idx hd (i := 5) (j := 1) (by omega) (by omega) (by decide) hn h1,
      fun h1 => disj_idx hd (i := 5) (j := 3) (by omega) (by omega) (by decide) hn h1⟩
  · exact ⟨fun h1 => disj_idx hd (i := 6) (j := 1) (by omega) (by omega) (by decide) hn h1,
      fun h1 => disj_idx hd (i := 6) (j := 3) (by omega) (by omega) (by decide) hn h1⟩

/-- The writes of a step that may also write `q` and `virt`. -/
def QPX (m : MachineData) (B : Bufs) (d : DataMem) (X : BitVec 64 → Prop) : Prop :=
  ∀ a, X a → (m.dmem.get? a).isSome ∨ InRange base size a ∨ d.get? a = none ∨ InRange B.Q (8 * qn m) a ∨
    InRange B.P (8 * B.Pc) a

omit [XHostV] in
/-- An owned buffer apart from `q` and `virt` keeps its words through such a step. -/
theorem ownWordQP {m : MachineData} {d d' : DataMem} {B : Bufs} {b : BitVec 64} {n : Nat} (bO : Own m d b n)
    (qO : Own m d B.Q (8 * qn m)) (pO : Own m d B.P (8 * B.Pc))
    (hq : n ≠ 0 → 8 * qn m ≠ 0 → Apart b n B.Q (8 * qn m)) (hp : n ≠ 0 → 8 * B.Pc ≠ 0 → Apart b n B.P (8 * B.Pc))
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : QPX m B d X) {i : Nat} (hi : 8 * i + 8 ≤ n) :
    word d' (b + BitVec.ofNat 64 (8 * i)) = word d (b + BitVec.ofNat 64 (8 * i)) := by
  have hn : n ≠ 0 := by omega
  obtain ⟨-, -, bm, bnw, bg, -⟩ := bO.2 hn
  refine bufKeep bnw hf (fun a ha hin => ?_) i hi
  rcases hX a ha with h1 | h1 | h1 | h1 | h1
  · rw [bO.none hin] at h1
    exact absurd h1 (by decide)
  · exact apX bg bnw base_nw hin h1
  · have := mapAt bm hin
    rw [h1] at this
    exact absurd this (by decide)
  · have hq0 : 8 * qn m ≠ 0 := by intro h0; unfold InRange at h1; omega
    exact apX (hq hn hq0) bnw (qO.2 hq0).2.2.2.1 hin h1
  · have hp0 : 8 * B.Pc ≠ 0 := by intro h0; unfold InRange at h1; omega
    exact apX (hp hn hp0) bnw (pO.2 hp0).2.2.2.1 hin h1

/-- **`TS` through a step writing `q` and `virt`** besides data memory at the entry, the registry and fresh bytes,
the columns `done'` at its end given. -/
theorem TS.keepQP {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {xs : List (BitVec 64 × Nat)} {L L' : List (Nat × BitVec 64)}
    {done done' : Nat → Prop} {d d' : MachineData} (hT : TS D V m B t Pd pcap xs L done d)
    (cf : CallFrame m (F m) (ws m) d') (hkd : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : QPX m B d.dmem X)
    (hl : ∀ b ∈ B.list m ++ (Pd, 8 * pcap) :: xs, b.2 ≠ 0 → live d'.dmem b.1 = live d.dmem b.1)
    (kp : Keep D m d'.dmem) (fw : WordsAt d'.dmem (F m) (fws m B ++ LT m t Pd pcap ++ L'))
    (ord : OrdAt t d'.dmem (F m)) (cols : ColsP done' V m d'.dmem B) : TS D V m B t Pd pcap xs L' done' d' := by
  have hb := hT.bd
  have nc := h.ck.nc
  have qO := hb.own' (p := B.Q) (n := 8 * qn m) (by simp [Bufs.list])
  have pO := hb.own' (p := B.P) (n := 8 * B.Pc) (by simp [Bufs.list])
  have wk : ∀ b n, Own m d.dmem b n → ((b, n) = (B.G, 8 * gpn m) ∨ (b, n) = (B.Wp, 16 * ncol m) ∨
      (b, n) = (B.I, 200 * nrows m) ∨ (b, n) = (B.O, 200 * nrows m) ∨ (b, n) = (Pd, 8 * pcap)) → ∀ i,
      8 * i + 8 ≤ n → word d'.dmem (b + BitVec.ofNat 64 (8 * i)) = word d.dmem (b + BitVec.ofNat 64 (8 * i)) :=
    fun b n bO he i hi => ownWordQP bO qO pO (fun hn => (qp_apart hT.xd he hn).1) (fun hn => (qp_apart hT.xd he hn).2)
      hf hX hi
  have wG := wk _ _ (hb.own' (by simp [Bufs.list])) (.inl rfl)
  have wW := wk _ _ (hb.own' (by simp [Bufs.list])) (.inr (.inl rfl))
  have wI := wk _ _ (hb.own' (by simp [Bufs.list])) (.inr (.inr (.inl rfl)))
  have wO := wk _ _ (hb.own' (by simp [Bufs.list])) (.inr (.inr (.inr (.inl rfl))))
  have wPd := wk _ _ (hT.xo _ List.mem_cons_self) (.inr (.inr (.inr (.inr rfl))))
  have bd : Body D V m B d' := by
    refine ⟨cf, fun b hb' => (hb.own b hb').keep (hl b (List.mem_append_left _ hb')) hkd, hb.dj,
      fun i hi => ?_, fun c hc => ?_, inAt_keep hb.inp fun i hi => wI i hi, kp, hb.pc⟩
    · rw [wG i (by omega)]
      exact hb.gV i hi
    · obtain ⟨h1, h2⟩ := hb.wins c hc
      have e0 := wW (2 * c) (by omega)
      have e8 := wW (2 * c + 1) (by omega)
      rw [show 8 * (2 * c) = 16 * c by omega] at e0
      rw [show 8 * (2 * c + 1) = 16 * c + 8 by omega] at e8
      exact ⟨e8.trans h1, fun hn => e0.trans (h2 hn)⟩
  have pcB := hT.pcB
  refine ⟨hT.t6, fw, ord.1, ord.2, OutAt.keep hT.out fun i hi => wO i hi, cols, bd, hT.pcB, fun i hi => ?_,
    fun b hb' => (hT.xo b hb').keep (hl b (List.mem_append_right _ hb')) hkd, hT.xd⟩
  rw [wPd i (by omega)]
  exact hT.pad i hi

end

end

end X86.Pilot.LayoutBuild
