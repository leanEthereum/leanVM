module

public import X86.Pilot.AHxAlEntry

/-!
# `cpu::execute::alloc`: the `GPow` and the `Mem` through changes beside them

`frameX`: a `GPowOk` through a change missing its headers, its blocks and the registry (`GPowOk.frame` with any set in
place of a window). `GS m e`: what `alloc` carries at a memory `e` before `grow`: the `Mem` (`MemAt N`, the entry's
model and blocks), the `GPow` (`GPowOk`, apart from the window, its headers and blocks apart from the `Mem`), the slot
`next_free` data memory outside both. `gs0`: `GS` after the frame's writes and the slot's.
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

variable [AllocModel]

/-- **A `GPowOk` through a change `X`** missing its headers, its blocks and the registry: the headers, the powers and
both maps as they were. -/
theorem frameX {d d' : DataMem} {s : BitVec 64} {X : BitVec 64 → Prop} (gp : GPowX.GPowOk d s)
    (hX : ∀ q, X q → ¬InRange s 88 q ∧ ¬GPowN.FrN d s q ∧ ¬InRange base size q)
    (hf : SameOutside d d' X) (hk : Kept d d') :
    GPowX.GPowOk d' s ∧ ptrW d' s = ptrW d s ∧ capW d' s = capW d s ∧ lenW d' s = lenW d s ∧
      (∀ j < capW d s, GPowX.pw d' s j = GPowX.pw d s j) ∧
      GPowX.MapIs d' (s + BitVec.ofNat 64 24) (GPowX.stOf d (s + BitVec.ofNat 64 24)) ∧
      GPowX.mP d' (s + BitVec.ofNat 64 24) = GPowX.mP d (s + BitVec.ofNat 64 24) ∧
      GPowX.MapIs d' (s + BitVec.ofNat 64 56) (GPowX.stOf d (s + BitVec.ofNat 64 56)) ∧
      GPowX.mP d' (s + BitVec.ofNat 64 56) = GPowX.mP d (s + BitVec.ofNat 64 56) := by
  have sn := gp.sNw
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun i hi hx =>
    (hX _ hx).2.2 (inRange_add base_nw hi)
  have hs : ∀ i < 88, ¬X (s + BitVec.ofNat 64 i) := fun i hi hx => (hX _ hx).1 (inRange_add sn hi)
  have e0 : word d' s = word d s := hf.word fun i hi => hs i (by omega)
  have e8 : ptrW d' s = ptrW d s := hf.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (by omega)
  have e16 : lenW d' s = lenW d s := by
    unfold lenW
    rw [hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega)]
  have hc : capW d' s = capW d s := by unfold capW; rw [e0]
  have hpw : ∀ j < capW d s, GPowX.pw d' s j = GPowX.pw d s j := fun j hj => by
    unfold GPowX.pw
    rw [e8]
    exact hf.word fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact (hX _ hx).2.1 (.inl (.inl (inRange_add gp.pNw (by omega))))
  have hh : ∀ {o : Nat}, o + 32 ≤ 88 → ∀ q, X q → ¬InRange (s + BitVec.ofNat 64 o) 32 q :=
    fun ho q hq h => (hX q hq).1 (h.widen ho sn (by decide))
  obtain ⟨hidx, hiIs, hiP⟩ := gp.idx.keep hf (fun q hq => ⟨hh (by decide) q hq, fun _ h =>
    (hX q hq).2.1 (.inr h)⟩) fun _ => hlv _
  obtain ⟨hcrs, hcIs, hcP⟩ := gp.crs.keep hf (fun q hq => ⟨hh (by decide) q hq, fun _ h =>
    (hX q hq).2.1 (.inl (.inr h))⟩) fun _ => hlv _
  have hiN : GPowX.mN d' (s + BitVec.ofNat 64 24) = GPowX.mN d (s + BitVec.ofNat 64 24) := hiIs.1
  have hcN : GPowX.mN d' (s + BitVec.ofNat 64 56) = GPowX.mN d (s + BitVec.ofNat 64 56) := hcIs.1
  refine ⟨⟨gp.sMap.of_kept hk, sn, gp.sG, by rw [e16]; exact gp.len1, by rw [e16, hc]; exact gp.lenle,
    by rw [hc]; exact gp.capOk, by rw [e8]; exact gp.pNz, by rw [e8, hc, hlv]; exact gp.pLive,
    by rw [e8, hc]; exact gp.pMap.of_kept hk, by rw [e8, hc]; exact gp.pNw, by rw [e8, hc]; exact gp.pG,
    by rw [e8, hc]; exact gp.pS, hidx, hcrs, fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_,
    fun hn hn' => ?_⟩, e8, hc, e16, hpw, hiIs, hiP, hcIs, hcP⟩
  · rw [hiN] at hn ⊢
    rw [hiP]
    exact gp.iS hn
  · rw [hcN] at hn ⊢
    rw [hcP]
    exact gp.cS hn
  · rw [hiN] at hn ⊢
    rw [hiP, e8, hc]
    exact gp.pI hn
  · rw [hcN] at hn ⊢
    rw [hcP, e8, hc]
    exact gp.pC hn
  · rw [hiN] at hn ⊢
    rw [hcN] at hn' ⊢
    rw [hiP, hcP]
    exact gp.iC hn hn'

/-- The blocks a `GPow` call may free miss a range the `GPow` is away from. -/
theorem frN_out {e : DataMem} {g W : BitVec 64} {nW : Nat} (gp : GPowX.GPowOk e g) (aw : GPowX.Away e g W nW)
    (hwn : NoWrap W nW) {q : BitVec 64} (h : GPowN.FrN e g q) : ¬InRange W nW q := by
  rcases h with (h | h) | h
  · obtain ⟨i1, i2⟩ := inRange_eq h
    rw [← i2]
    exact not_inRange_of_apart aw.hp gp.pNw hwn i1
  · by_cases hn : GPowX.mN e (g + BitVec.ofNat 64 56) = 0
    · rw [hn] at h; unfold InRange at h; omega
    · obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2]
      exact not_inRange_of_apart (aw.hc hn) (gp.crs.tbl hn).2.1 hwn i1
  · by_cases hn : GPowX.mN e (g + BitVec.ofNat 64 24) = 0
    · unfold GPowN.FrI at h; rw [hn] at h; unfold InRange at h; omega
    · obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2]
      exact not_inRange_of_apart (aw.hi hn) (gp.idx.tbl hn).2.1 hwn i1

/-- What `alloc` carries at a memory `e` before `grow`: see the module doc. -/
structure GS (m : MachineData) (e : DataMem) : Prop where
  mem : MemAt N (withMem m e) (MOf m)
  mo : memOf e (MOf m) = memOf m.dmem (MOf m)
  gp : GPowX.GPowOk e (gOf m)
  aw : GPowX.Away e (gOf m) (W N m) (stack + N + 8)
  sep : ∀ q, InRange (gOf m) 88 q ∨ GPowN.FrN e (gOf m) q → ¬InRange (MOf m) 144 q ∧ ¬InMem e (MOf m) q
  pM : Mapped e (pOf m) 4
  pX : ∀ i < 4, ¬InMem e (MOf m) (pOf m + BitVec.ofNat 64 i) ∧ ¬GPowN.FrN e (gOf m) (pOf m + BitVec.ofNat 64 i)

/-- The `Mem` through a change `Y` missing it, its blocks still live and data memory: `MemAt`, the model and the
blocks as they were. -/
theorem memFor {m : MachineData} {e e' : DataMem} (hA : MemAt N (withMem m e) (MOf m)) {Y : BitVec 64 → Prop}
    (hf : SameOutside e e' Y) (hY : ∀ q, Y q → ¬InRange (MOf m) 144 q ∧ ¬InMem e (MOf m) q)
    (hl : ∀ b ∈ memBlocks e (MOf m), b.2 ≠ 0 → live e' b.1 = live e b.1)
    (hk : ∀ b ∈ memBlocks e (MOf m), b.2 ≠ 0 → Mapped e' b.1 b.2)
    (hw : Mapped e' (W N m) (stack + N + 8)) (hh : Mapped e' (MOf m) 144) :
    MemAt N (withMem m e') (MOf m) ∧ memOf e' (MOf m) = memOf e (MOf m) ∧
      memBlocks e' (MOf m) = memBlocks e (MOf m) :=
  have h := AHx.MemAt.foreign hA (d := withMem m e') rfl rfl hf hY hl hk hw hh
  ⟨h.1, h.2, (Put.inv_reg hA.inv hA.hNw hf hY hl hk).2.1⟩

/-- A window byte misses a `GPow` away from the window, and the registry. -/
theorem winX {m : MachineData} {e : DataMem} {g : BitVec 64} (hA : MemAt N (withMem m e) (MOf m))
    (gp : GPowX.GPowOk e g) (aw : GPowX.Away e g (W N m) (stack + N + 8)) {q : BitVec 64} (hq : WinN N m q) :
    ¬InRange g 88 q ∧ ¬GPowN.FrN e g q ∧ ¬InRange base size q := by
  have hwn := hA.stk.wNw
  refine ⟨fun h => ?_, fun h => frN_out gp aw hwn h hq, fun h => ?_⟩
  · obtain ⟨i1, i2⟩ := inRange_eq h
    rw [← i2] at hq
    exact not_inRange_of_apart aw.hs gp.sNw hwn i1 hq
  · obtain ⟨i1, i2⟩ := inRange_eq h
    rw [← i2] at hq
    exact AHxBd.base_notWinN (a := withMem m e) hA rfl _ i1 hq

/-- A slot byte misses the `GPow`'s headers and the registry. -/
theorem slotX {m : MachineData} (hp : Pre m) {q : BitVec 64} (hq : InRange (pOf m) 4 q) :
    ¬InRange (gOf m) 88 q ∧ ¬InRange base size q ∧ ¬WinN N m q ∧ ¬InRange (MOf m) 144 q := by
  obtain ⟨i1, i2⟩ := inRange_eq hq
  rw [← i2]
  exact ⟨not_inRange_of_apart hp.pS hp.pN hp.gp.sNw i1, not_inRange_of_apart hp.pG hp.pN base_nw i1,
    slot_notWin hp i1, not_inRange_of_apart hp.pH hp.pN hp.mem.hNw i1⟩

/-- **`GS` after the frame's writes and the slot's**, the `GPow`'s headers and powers the entry's. -/
theorem gs0 {m : MachineData} (hp : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d fun q => WinN N m q ∨ InRange (pOf m) 4 q) (hk : Kept m.dmem d) :
    GS m d ∧ ptrW d (gOf m) = ptrW m.dmem (gOf m) ∧ capW d (gOf m) = capW m.dmem (gOf m) ∧
      lenW d (gOf m) = lenW m.dmem (gOf m) ∧
      (∀ j < capW m.dmem (gOf m), GPowX.pw d (gOf m) j = GPowX.pw m.dmem (gOf m) j) ∧
      GPowX.mL d (gOf m + BitVec.ofNat 64 56) = GPowX.mL m.dmem (gOf m + BitVec.ofNat 64 56) ∧
      GPowX.mL d (gOf m + BitVec.ofNat 64 24) = GPowX.mL m.dmem (gOf m + BitVec.ofNat 64 24) := by
  have hA : MemAt N (withMem m m.dmem) (MOf m) := hp.mem
  have hX : ∀ q, (WinN N m q ∨ InRange (pOf m) 4 q) →
      ¬InRange (gOf m) 88 q ∧ ¬GPowN.FrN m.dmem (gOf m) q ∧ ¬InRange base size q := fun q h => by
    rcases h with h | h
    · exact winX hA hp.gp hp.aw h
    · obtain ⟨a1, a2, -, -⟩ := slotX hp h
      refine ⟨a1, fun hF => ?_, a2⟩
      obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2] at hF
      exact (hp.pX _ i1).2 hF
  obtain ⟨gp1, e8, ec, el, epw, hiIs, hiP, hcIs, hcP⟩ := frameX hp.gp hX hf hk
  have hiN : GPowX.mN d (gOf m + BitVec.ofNat 64 24) = GPowX.mN m.dmem (gOf m + BitVec.ofNat 64 24) := hiIs.1
  have hcN : GPowX.mN d (gOf m + BitVec.ofNat 64 56) = GPowX.mN m.dmem (gOf m + BitVec.ofNat 64 56) := hcIs.1
  have frD : ∀ q, GPowN.FrN d (gOf m) q → GPowN.FrN m.dmem (gOf m) q := fun q h =>
    GPowN.frN_congr e8 ec hiP hiN hcP hcN h
  have hY : ∀ q, (WinN N m q ∨ InRange (pOf m) 4 q) → ¬InRange (MOf m) 144 q ∧ ¬InMem m.dmem (MOf m) q :=
    fun q h => by
      rcases h with h | h
      · refine ⟨fun hM => ?_, hp.mem.notMemQ h⟩
        obtain ⟨i1, i2⟩ := inRange_eq hM
        rw [← i2] at h
        exact not_inRange_of_apart hp.mem.hW hp.mem.hNw hp.mem.stk.wNw i1 h
      · refine ⟨(slotX hp h).2.2.2, ?_⟩
        obtain ⟨i1, i2⟩ := inRange_eq h
        rw [← i2]
        exact (hp.pX _ i1).1
  have hlv : ∀ q, live d q = live m.dmem q := live_eq hf fun i hi h => by
    rcases h with h | h
    · exact AHxBd.base_notWinN (a := m) hp.mem rfl i hi h
    · exact (slotX hp h).2.1 (inRange_add base_nw hi)
  obtain ⟨hM1, hmo, eB⟩ := memFor hA hf hY (fun b _ _ => hlv _)
    (fun b hb h0 => (hp.mem.inv.own b hb h0).1.of_kept hk) (hp.mem.stk.wMap.of_kept hk) (hp.mem.hMap.of_kept hk)
  have inM : ∀ q, InMem d (MOf m) q ↔ InMem m.dmem (MOf m) q := fun q => by unfold InMem; rw [eB]
  refine ⟨⟨hM1, hmo, gp1, GPowN.awayCongr hp.aw e8 ec hiP hiN hcP hcN, fun q h => ?_, hp.pM.of_kept hk,
    fun i hi => ⟨fun h => (hp.pX i hi).1 ((inM _).1 h), fun h => (hp.pX i hi).2 (frD _ h)⟩⟩, e8, ec, el, epw,
    hcIs.2.1, hiIs.2.1⟩
  rw [inM]
  exact hp.sep q (h.imp_right (frD q))

end

end X86.Pilot.AHxAl
