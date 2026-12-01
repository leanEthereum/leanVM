module

public import X86.Pilot.LayoutBuildN7Fam
public import X86.Pilot.LayoutBuildCnJoin

/-!
# `cpu::layout::build`: `run_blocks`' join

`n7Slot`: on the join every slot done (`SlotOk`), its block fresh at the dispatch entry; `n7Apart`: the blocks
pairwise apart (one range's by its result, two ranges' by their new bytes). `BodyF.keepT`: `BodyF` through a step
that also writes a buffer apart from the others (the slots).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
  X86.Pilot.NC7Model

@[expose] public section

/-- A slot byte of the range. -/
theorem n7_in {T7 : BitVec 64} {n : Nat} (hnw : NoWrap T7 (24 * n)) {s e g x : Nat} (h1 : s ≤ g) (h2 : g < e)
    (he : e ≤ n) (hx : x < 24) : n7Out T7 s e (T7 + BitVec.ofNat 64 (24 * g + x)) := by
  unfold NoWrap at hnw
  unfold n7Out
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- A slot's word where the range's slots agree. -/
theorem n7_word {d2 r2 : DataMem} {T7 : BitVec 64} {n : Nat} (hnw : NoWrap T7 (24 * n)) {s e g o : Nat}
    (h1 : s ≤ g) (h2 : g < e) (he : e ≤ n) (ho : o + 8 ≤ 24) (hag : ∀ p, n7Out T7 s e p → d2.get? p = r2.get? p) :
    word d2 (T7 + BitVec.ofNat 64 (24 * g + o)) = word r2 (T7 + BitVec.ofNat 64 (24 * g + o)) :=
  word_congr fun j hj => by
    rw [addr_add, Nat.add_assoc]
    exact hag _ (n7_in hnw h1 h2 he (x := o + j) (by omega))

theorem oLen_pos : 0 < 8 * oLen := by decide +kernel

section
variable [AllocModel] [XHostV] {D : Nat} {TP : MachineData → Prop} {V : Vals} {m d d2 : MachineData} {B : Bufs}
  {T7 : BitVec 64}

/-- **Every slot done** on the join, its block fresh at the dispatch entry. -/
theorem n7Slot (hD : N7D D V m B T7 d) (hj : AJoined (n7F D V m T7) d d2) :
    ∀ g < nHeld m, SlotOk V m T7 d.dmem d2.dmem g := by
  intro g hg
  refine AJoined.each hj (Res := fun g => SlotOk V m T7 d.dmem d2.dmem g) (fun t r _ h2 hr g hg1 hg2 => ?_) g
    (by rw [hD.nn]; exact hg)
  have he : t.2 ≤ nHeld m := by rw [← hD.nn]; exact h2
  have h0 : 24 * nHeld m ≠ 0 := by omega
  have tnw := (hD.t7.2 h0).2.2.2.1
  have hs := hr.ret.1.1 g hg1 hg2
  have wE : ∀ o, o + 8 ≤ 24 → word d2.dmem (T7 + BitVec.ofNat 64 (24 * g + o)) =
      word r.2.dmem (T7 + BitVec.ofNat 64 (24 * g + o)) := fun o ho => n7_word tnw hg1 hg2 he ho hr.out
  have eP : sp7 T7 d2.dmem g = sp7 T7 r.2.dmem g := wE 8 (by decide)
  have hnew : ∀ i < 8 * oLen, NewIn r.1 r.2 (sp7 T7 r.2.dmem g + BitVec.ofNat 64 i) :=
    newIn_of_block hs.nw hs.rg hs.fresh hs.map
  have hb : ∀ i < 8 * oLen, d2.dmem.get? (sp7 T7 r.2.dmem g + BitVec.ofNat 64 i) =
      r.2.dmem.get? (sp7 T7 r.2.dmem g + BitVec.ofNat 64 i) := fun i hi => hr.new _ (hnew i hi)
  refine ⟨(wE 0 (by decide)).trans hs.cap, (wE 16 (by decide)).trans hs.len, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eP]; exact hs.ne
  · rw [eP]; exact hs.nw
  · rw [eP]
    intro i hi
    rw [hb i hi]
    exact hs.map i hi
  · rw [eP]; exact hs.rg
  · rw [eP]
    exact fun i hi => hr.fresh _ (hnew i hi)
  · rw [eP]
    have h0 := hnew 0 oLen_pos
    rw [BitVec.add_zero] at h0
    exact (hr.reg _ h0).trans hs.lv
  · rw [eP]
    intro j hj
    refine (word_congr fun i hi => ?_).trans (hs.val j hj)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb _ (by omega)

/-- **The blocks pairwise apart** on the join. -/
theorem n7Apart (hD : N7D D V m B T7 d) (hj : AJoined (n7F D V m T7) d d2) {g1 g2 : Nat} (h12 : g1 < g2)
    (h2 : g2 < nHeld m) : Apart (sp7 T7 d2.dmem g1) (8 * oLen) (sp7 T7 d2.dmem g2) (8 * oLen) := by
  obtain ⟨t, r, t', r', a1, a2, a3, hr, b1, b2, b3, hr', hc⟩ :=
    hj.pair (i := g1) (j := g2) (by rw [hD.nn]; omega) (by rw [hD.nn]; omega)
  have h0 : 24 * nHeld m ≠ 0 := by omega
  have tnw := (hD.t7.2 h0).2.2.2.1
  have e1 : sp7 T7 d2.dmem g1 = sp7 T7 r.2.dmem g1 :=
    n7_word tnw a1 a2 (by rw [← hD.nn]; exact a3) (by decide) hr.out
  have e2 : sp7 T7 d2.dmem g2 = sp7 T7 r'.2.dmem g2 :=
    n7_word tnw b1 b2 (by rw [← hD.nn]; exact b3) (by decide) hr'.out
  rw [e1, e2]
  rcases hc with ⟨rfl, rfl⟩ | hd
  · exact hr.ret.1.2 g1 g2 a1 h12 b2
  · have s1 := hr.ret.1.1 g1 a1 a2
    have s2 := hr'.ret.1.1 g2 b1 b2
    exact apart_of_newIn hd oLen_pos oLen_pos (newIn_of_block s1.nw s1.rg s1.fresh s1.map)
      (newIn_of_block s2.nw s2.rg s2.fresh s2.map)

omit [XHostV] in
/-- An owned buffer apart from `T` keeps its words through a step writing `T` besides data memory at the entry, the
registry and fresh bytes. -/
theorem ownWordT {d d' : DataMem} {b T : BitVec 64} {n N : Nat} (bO : Own m d b n)
    (hap : n ≠ 0 → N ≠ 0 → Apart b n T N) (tnw : N ≠ 0 → NoWrap T N) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X)
    (hX : ∀ a, X a → (m.dmem.get? a).isSome ∨ InRange base size a ∨ d.get? a = none ∨ InRange T N a) {i : Nat}
    (hi : 8 * i + 8 ≤ n) : word d' (b + BitVec.ofNat 64 (8 * i)) = word d (b + BitVec.ofNat 64 (8 * i)) := by
  have hn : n ≠ 0 := by omega
  obtain ⟨-, -, bm, bnw, bg, -⟩ := bO.2 hn
  refine bufKeep bnw hf (fun a ha hin => ?_) i hi
  rcases hX a ha with h1 | h1 | h1 | h1
  · rw [bO.none hin] at h1
    exact absurd h1 (by decide)
  · exact apX bg bnw base_nw hin h1
  · have := mapAt bm hin
    rw [h1] at this
    exact absurd this (by decide)
  · have hN : N ≠ 0 := by intro h0; unfold InRange at h1; omega
    exact apX (hap hn hN) bnw (tnw hN) hin h1

/-- **`BodyF` through a step also writing a buffer `T` apart from its buffers.** -/
theorem BodyF.keepT (h : Pre D TP m) {d d' : MachineData} (hb : BodyF D V m B d) (cf : CallFrame m (F m) (ws m) d')
    (hkd : Kept d.dmem d'.dmem) {T : BitVec 64} {N : Nat} (hT : Disj (B.listF m ++ [(T, N)]))
    (tnw : N ≠ 0 → NoWrap T N) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ a, X a → (m.dmem.get? a).isSome ∨ InRange base size a ∨ d.dmem.get? a = none ∨ InRange T N a)
    (hl : ∀ b ∈ B.listF m, b.2 ≠ 0 → live d'.dmem b.1 = live d.dmem b.1) (kp : Keep D m d'.dmem) :
    BodyF D V m B d' := by
  have nc := h.ck.nc
  have gO := hb.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  have wO := hb.own (B.Wp, 16 * ncol m) (by simp [Bufs.listF])
  have iO := hb.own (B.I, 200 * nrows m) (by simp [Bufs.listF])
  have wG := fun i (hi : 8 * i + 8 ≤ 8 * gpn m) => ownWordT gO
    (fun h1 h2 => disj_idx hT (i := 0) (j := 5) (by simp [Bufs.listF]) (by simp [Bufs.listF]) (by decide) h1 h2)
    tnw hf hX hi
  have wW := fun i (hi : 8 * i + 8 ≤ 16 * ncol m) => ownWordT wO
    (fun h1 h2 => disj_idx hT (i := 2) (j := 5) (by simp [Bufs.listF]) (by simp [Bufs.listF]) (by decide) h1 h2)
    tnw hf hX hi
  have wI := fun i (hi : 8 * i + 8 ≤ 200 * nrows m) => ownWordT iO
    (fun h1 h2 => disj_idx hT (i := 4) (j := 5) (by simp [Bufs.listF]) (by simp [Bufs.listF]) (by decide) h1 h2)
    tnw hf hX hi
  refine ⟨cf, fun b hb' => (hb.own b hb').keep (hl b hb') hkd, hb.dj, fun i hi => ?_, fun c hc => ?_,
    inAt_keep hb.inp fun i hi => wI i hi, kp, hb.pc⟩
  · rw [wG i (by omega)]
    exact hb.gV i hi
  · obtain ⟨h1, h2⟩ := hb.wins c hc
    have e0 := wW (2 * c) (by omega)
    have e8 := wW (2 * c + 1) (by omega)
    rw [show 8 * (2 * c) = 16 * c by omega] at e0
    rw [show 8 * (2 * c + 1) = 16 * c + 8 by omega] at e8
    exact ⟨e8.trans h1, fun hn => e0.trans (h2 hn)⟩

end

end

end X86.Pilot.LayoutBuild
