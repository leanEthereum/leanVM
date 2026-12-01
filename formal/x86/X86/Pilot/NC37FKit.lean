module

public import X86.Pilot.NC37HDefs

/-!
# `induce_basis`' tables task: `free` of a query block

`free`'s precondition for a query block at a call from the frame's base (`preFree`), and what a point of the query
keeps through it (`after_free`): `Bs`, the other blocks and their words, the frame's table.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] in
theorem FB.sub {m : MachineData} {i : Nat} {bl bl' : List (BitVec 64 × Nat)} {d : DataMem} (h : FB m i bl d)
    (hs : bl'.Sublist bl) : FB m i bl' d :=
  ⟨fun x hx => h.blk x (hs.subset hx), fun x hx => h.pos x (hs.subset hx), h.pw.sublist hs,
    fun i' h1 h2 x hx y hy => h.sap i' h1 h2 x hx y (hs.subset hy)⟩

/-- `free`'s window, called from the frame's base. -/
theorem freeW_nat {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) :
    (Alloc.win d).toNat = (rspOf m).toNat - (stack + 368) := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e := b8 hpre
  unfold Alloc.win
  rw [hsp, toNat_below (by omega_only [e, g0]), e]
  omega_only [g0]

theorem freeW {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) {a : BitVec 64}
    (h : InRange (Alloc.win d) stack a) : InRange (Wn m) (stack + 296) a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e := freeW_nat hpre hsp
  exact inW_sub hpre (by omega_only []) (by omega_only [e, g0]) (by omega_only [e, g0]) h

/-- **`free`'s precondition** for a query block, at a call from the frame's base. -/
theorem preFree {m d : MachineData} (hpre : Pre m) (hkm : Kept m.dmem d.dmem)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) (hdf : d.df = false) {q : BitVec 64} {n : Nat} (hb : Blk m d.dmem q n)
    (hn : 0 < n) (hdi : reg d .rdi = q) : Alloc.FreePre d := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e := freeW_nat hpre hsp
  have e8 := b8 hpre
  obtain ⟨wm, wn⟩ := win_part hpre hkm (b := Alloc.win d) (n := stack + 8) (by omega_only [e, g0])
    (by omega_only [e, g0, g3])
  have wG := hpre.stk.wG
  rw [show W 664 m = Wn m from rfl] at wG
  unfold Apart at wG
  rw [g1] at wG
  have hw := blk_win hpre hb hn
  unfold Apart at hw
  have e' : (Alloc.win d).toNat + (stack + 368) = (rspOf m).toNat := by
    rw [e]; exact Nat.sub_add_cancel (by omega_only [g0])
  have g1' : (Wn m).toNat + (stack + 664) = (rspOf m).toNat := by rw [g1]; exact Nat.sub_add_cancel g0
  refine ⟨⟨by rw [hsp, e8]; omega_only [g0], wm, wn, ?_, hdf⟩, .inr ⟨n, ?_⟩⟩
  · unfold Apart
    rw [e]
    omega_only [wG, g0]
  · rw [hdi]
    refine ⟨hb.lv, hb.map, hb.nw, hb.rg, ?_⟩
    unfold Apart
    omega_only [hw, e', g1']

omit [XHostV] in
/-- A block's base is in it. -/
theorem blk_base {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n) (hn : 0 < n) :
    InRange p n p := by
  have := inRange_add hb.nw hn
  rwa [add_ofNat_zero] at this

/-- **Through `free` of the query block `y`**: `Bs`, the blocks `bl'` (apart from `y`) and their words, the frame's
table. -/
theorem after_free {m : MachineData} (hpre : Pre m) {i : Nat} {bl : List (BitVec 64 × Nat)} {d d' : MachineData}
    (hbs : Bs m i d) (hie : i < eOf m) (hfb : FB m i bl d.dmem) {y : BitVec 64 × Nat} (hy : y ∈ bl)
    (hfr : SameOutside d.dmem d'.dmem
      (fun a => InRange y.1 y.2 a ∨ InRange base size a ∨ InRange (Wn m) (stack + 296) a))
    (hcfo : CallFrameOut m (B m) (ws m) (InRange y.1 y.2) d')
    (hso : ∀ q, ¬InRange y.1 y.2 q → (d.dmem.get? q).isSome → (d'.dmem.get? q).isSome)
    (hlq : ∀ q, q ≠ y.1 → live d'.dmem q = live d.dmem q) {bl' : List (BitVec 64 × Nat)} (hsub : bl'.Sublist bl)
    (hap : ∀ z ∈ bl', Apart z.1 z.2 y.1 y.2) {tb : List (Nat × BitVec 64)} (htw : WordsAt d.dmem (B m) tb)
    (htb : ∀ p ∈ tb, 8 ≤ p.1 ∧ p.1 + 8 ≤ 384) :
    Bs m i d' ∧ FB m i bl' d'.dmem ∧ WordsAt d'.dmem (B m) tb ∧
      ∀ z ∈ bl', ∀ o, o + 8 ≤ z.2 → word d'.dmem (z.1 + BitVec.ofNat 64 o) = word d.dmem (z.1 + BitVec.ofNat 64 o) := by
  have hk := hbs.cf.kept
  have hB := hfb.blk y hy
  have hpos := hfb.pos y hy
  have hy0 : m.dmem.get? y.1 = none := by
    have := hB.fresh 0 hpos
    rwa [BitVec.add_zero] at this
  have hkm2 : Kept m.dmem d'.dmem := fun q hq =>
    hcfo.kept q (fun hr => by rw [blk_none hB hr] at hq; exact absurd hq (by decide)) hq
  have hcf2 := CallFrame.rebase hcfo rfl hkm2
  have hX : ∀ a, (InRange y.1 y.2 a ∨ InRange base size a ∨ InRange (Wn m) (stack + 296) a) → Wr m d.dmem i a :=
    fun a h => by
      rcases h with h | h | h
      · exact hfb.wr hbs.done hy h
      · exact .inr (.inl h)
      · exact wr_callee hpre hk (.inr (.inr h))
  have hkx : KeptX m i d.dmem d'.dmem := fun q hq => by
    by_cases hr : InRange y.1 y.2 q
    · refine .inr ⟨blk_none hB hr, fun i' h1 h2 x hx hx' => ?_⟩
      obtain ⟨-, hX', -⟩ := bk_base hbs.done h1 h2 hx
      exact not_both (hfb.sap i' h1 h2 x hx y hy) hX'.nw hB.nw hx' hr
    · exact .inl (hso q hr hq)
  have hne : ∀ {x : BitVec 64 × Nat}, Blk m d.dmem x.1 x.2 → 0 < x.2 → Apart x.1 x.2 y.1 y.2 → x.1 ≠ y.1 :=
    fun {x} hx hxp ha he => not_both ha hx.nw hB.nw (blk_base hx hxp)
      (show InRange y.1 y.2 x.1 by rw [he]; exact blk_base hB hpos)
  refine ⟨hbs.gen hpre (Nat.le_of_lt hie) hcf2 hkx hfr hX (fun a ha => hlq a fun he => by
      rw [he, hy0] at ha; exact absurd ha (by decide))
    (fun i' h1 h2 x hx => by
      obtain ⟨-, hX', hxp⟩ := bk_base hbs.done h1 h2 hx
      exact hlq _ (hne hX' hxp (hfb.sap i' h1 h2 x hx y hy))), ?_, ?_, ?_⟩
  · refine (hfb.sub hsub).gen hpre (Nat.le_of_lt hie) hk hfr hX (fun z hz j hj => ?_)
      fun z hz => hlq _ (hne (hfb.blk z (hsub.subset hz)) (hfb.pos z (hsub.subset hz)) (hap z hz))
    have hZ := hfb.blk z (hsub.subset hz)
    exact hso _ (not_inRange_of_apart (hap z hz) hZ.nw hB.nw hj) (hZ.map j hj)
  · refine htw.keep hfr fun p hp j hj hx => ?_
    have hpl := htb p hp
    obtain ⟨h1, -, -⟩ := frame_byte hpre hk (o := p.1) (j := j) (by omega)
    rcases hx with h | h | h
    · rw [blk_none hB h] at h1
      exact absurd h1 (by decide)
    · exact fr_notCall hpre hk (o := p.1) hpl.1 hpl.2 hj (.inr (.inl h))
    · exact fr_notCall hpre hk (o := p.1) hpl.1 hpl.2 hj (.inr (.inr h))
  · intro z hz o ho
    have hz' := hsub.subset hz
    refine hfb.word hfr hz' (fun a ha hx => ?_) ho
    rcases hx with h | h
    · exact not_both (hap z hz) (hfb.blk z hz').nw hB.nw ha h
    · exact hfb.call_not hpre hz' ha (.inr h)

end

end

end X86.Pilot.NC37Model
