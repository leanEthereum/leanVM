module

public import X86.Pilot.LayoutBuildN7Spec
public import X86.Pilot.LayoutBuildN7Fam
public import X86.Pilot.ImageFacts2

/-!
# `cpu::layout::build`: `run_blocks`' tasks' inputs and view

`N7Tab` (a `TP` item): the image loaded and off the window and the registry (`ImgOff`), the Keccak-f and
`transpose64` tables' places, the KECCAK rows nonempty and below `2^50` (`New_call_7`'s exact arithmetic). The
inputs (`n7_roM`: data memory at the entry off the window and the registry; `n7_roF`: frame bytes; `n7_roB`: a buffer
apart from the slots) and the closure in a task's view (`n7_view`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
  X86.Pilot.NC7Model
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV]

/-- **The image's bytes avoid `X`**: loaded in `d`, it is loaded in every memory agreeing with `d` on its data bytes
outside `X`. -/
def ImgOff (X : BitVec 64 → Prop) : Prop :=
  ∀ d d' : DataMem, Loaded X86.Code.image d → (∀ p, (d.get? p).isSome → ¬X p → d'.get? p = d.get? p) →
    Loaded X86.Code.image d'

variable [AllocModel]

/-- **`run_blocks`' tasks' facts at the entry** (a `TP` item). -/
structure N7Tab (D : Nat) (m : MachineData) : Prop where
  img : X86.Code.ImageLoaded m
  off : ImgOff fun p => InRange (W D m) (wN D + 8) p ∨ InRange base size p
  tNw : NoWrap Transpose64.tbl 48
  piNw : NoWrap (KeccakF.tbl KeccakF.piL) 200
  rhoNw : NoWrap (KeccakF.tbl KeccakF.rhoL) 100
  rcNw : NoWrap (KeccakF.tbl KeccakF.rcL) 192
  rhoPi : Apart (KeccakF.tbl KeccakF.rhoL) 100 (KeccakF.tbl KeccakF.piL) 200
  tW : Apart Transpose64.tbl 48 (W D m) (wN D + 8)
  piW : Apart (KeccakF.tbl KeccakF.piL) 200 (W D m) (wN D + 8)
  rhoW : Apart (KeccakF.tbl KeccakF.rhoL) 100 (W D m) (wN D + 8)
  rcW : Apart (KeccakF.tbl KeccakF.rcL) 192 (W D m) (wN D + 8)
  tR : Apart base size Transpose64.tbl 48
  piR : Apart base size (KeccakF.tbl KeccakF.piL) 200
  rhoR : Apart base size (KeccakF.tbl KeccakF.rhoL) 100
  rcR : Apart base size (KeccakF.tbl KeccakF.rcL) 192
  rows : 0 < nrows m ∧ nrows m < 2 ^ 50

variable {D : Nat} {TP : MachineData → Prop} {V : Vals} {m d m1 : MachineData} {B : Bufs} {T7 : BitVec 64}

/-- Data memory at the entry, off the window (or above the frame's base) and the registry, is an input. -/
theorem n7_roM (h : Pre D TP m) (hD : N7D D V m B T7 d) {p : BitVec 64} (hs : (m.dmem.get? p).isSome)
    (hw : (F m).toNat ≤ p.toNat ∨ ¬InRange (W D m) (wN D + 8) p) (hg : ¬InRange base size p) :
    (n7F D V m T7).ro d p := by
  have hk := hD.bd.cf.kept
  obtain ⟨-, -, wIn, -, -⟩ := dwin7 h hD.rsp hk n7S_le
  refine ⟨hk p hs, fun hx => ?_, hg, fun ho => ?_⟩
  · obtain ⟨h1, -, h3⟩ := wIn p hx
    rcases hw with hw | hw
    · omega
    · exact hw h1
  · rw [(n7_out hD (Nat.le_refl _) ho).2.1] at hs
    exact absurd hs (by decide)

/-- A frame byte is an input. -/
theorem n7_roF (h : Pre D TP m) (hD : N7D D V m B T7 d) {o : Nat} (ho : o < 744) :
    (n7F D V m T7).ro d (F m + BitVec.ofNat 64 o) := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have e : F m + BitVec.ofNat 64 o = B0 m + BitVec.ofNat 64 (o + 8) := by rw [f_b0]
  have hin : InRange (B0 m) 760 (F m + BitVec.ofNat 64 o) := by rw [e]; exact inRange_self b0n (by omega)
  refine n7_roM h hD (mapAt b0m hin) (.inl ?_) fun hx => apX b0g b0n base_nw hin hx
  have hf := hN.f
  have top := hN.top
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of an owned buffer apart from the slots is an input. -/
theorem n7_roB (h : Pre D TP m) (hD : N7D D V m B T7 d) {b : BitVec 64} {n : Nat} (bO : Own m d.dmem b n)
    (hap : n ≠ 0 → 24 * nHeld m ≠ 0 → Apart b n T7 (24 * nHeld m)) {p : BitVec 64} (hp : InRange b n p) :
    (n7F D V m T7).ro d p := by
  have n0 : n ≠ 0 := by intro h0; unfold InRange at hp; omega
  obtain ⟨-, -, bm, bnw, bg, -⟩ := bO.2 n0
  obtain ⟨-, -, wIn, -, -⟩ := dwin7 h hD.rsp hD.bd.cf.kept n7S_le
  refine ⟨mapAt bm hp, fun hx => ?_, fun hx => apX bg bnw base_nw hp hx, fun ho => ?_⟩
  · have := (wIn p hx).2.1
    rw [bO.none hp] at this
    exact absurd this (by decide)
  · have hT := (n7_out hD (Nat.le_refl _) ho).1
    have t0 : 24 * nHeld m ≠ 0 := by intro h0; unfold InRange at hT; omega
    exact apX (hap n0 t0) bnw (hD.t7.2 t0).2.2.2.1 hp hT

/-- **The closure in a task's view.** -/
theorem n7_view (h : Pre D TP m) (hD : N7D D V m B T7 d) {s e : Nat} (hi : TaskIn (n7F D V m T7) d s e m1)
    (hs : s < e) (he : e ≤ nOf d) :
    NC7Inv1.clo m1 = F m + BitVec.ofNat 64 264 ∧ NC7Inv1.depthP m1 = F m + BitVec.ofNat 64 400 ∧
      NC7Inv1.inpP m1 = F m + BitVec.ofNat 64 432 ∧ NC7Inv1.keepP m1 = F m + BitVec.ofNat 64 240 ∧
      NC7Inv1.outP m1 = T7 ∧ NC7Inv1.depthOf m1 = depth ∧ NC7Inv1.keepOf m1 = false ∧
      NC7Inv1.inW m1 0 = 0 ∧ NC7Inv1.inW m1 1 = B.I ∧ (NC7Inv1.inW m1 2).toNat = nrows m ∧
      NC7Inv1.sOf m1 = s ∧ NC7Inv1.eOf m1 = e ∧ NC7Inv1.lenOf m1 = oLen := by
  have fw := hD.fw
  have hn := hD.nn
  have hnr : nrows m < 2 ^ 64 := by have := h.ck.nlog; omega
  have fwd : ∀ o, o + 8 ≤ 744 → word m1.dmem (F m + BitVec.ofNat 64 o) = word d.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun j hj => by
      rw [addr_add]
      exact hi.shared _ (.inl (n7_roF h hD (by omega)))
  have fl : ∀ o v, (o, v) ∈ LFn m B T7 → word d.dmem (F m + BitVec.ofNat 64 o) = v := fun o v hv =>
    fw (o, v) (List.mem_append_right _ hv)
  have hcl : NC7Inv1.clo m1 = F m + BitVec.ofNat 64 264 := hi.data.trans hD.data
  have hdp : NC7Inv1.depthP m1 = F m + BitVec.ofNat 64 400 := by
    unfold NC7Inv1.depthP
    rw [hcl, fwd 264 (by decide)]
    exact fl _ _ (by simp [LFn])
  have hip : NC7Inv1.inpP m1 = F m + BitVec.ofNat 64 432 := by
    unfold NC7Inv1.inpP
    rw [hcl, addr_add, fwd 272 (by decide)]
    exact fl _ _ (by simp [LFn])
  have hkp : NC7Inv1.keepP m1 = F m + BitVec.ofNat 64 240 := by
    unfold NC7Inv1.keepP
    rw [hcl, addr_add, fwd 280 (by decide)]
    exact fl _ _ (by simp [LFn])
  have hop : NC7Inv1.outP m1 = T7 := by
    unfold NC7Inv1.outP
    rw [hcl, addr_add, fwd 288 (by decide)]
    exact fl _ _ (by simp [LFn])
  have hdep : NC7Inv1.depthOf m1 = depth := by
    unfold NC7Inv1.depthOf
    rw [hdp, fwd 400 (by decide), fl 400 12#64 (by simp [LFn])]
    rfl
  have hkb : NC7Inv1.keepOf m1 = false := by
    unfold NC7Inv1.keepOf NC7Inv1.keepB
    rw [hkp, hi.shared _ (.inl (n7_roF h hD (by decide))), hD.keep]
    rfl
  have hw : ∀ i, i < 3 → NC7Inv1.inW m1 i = word d.dmem (F m + BitVec.ofNat 64 (432 + 8 * i)) := fun i hi3 => by
    unfold NC7Inv1.inW
    rw [hip, addr_add, fwd _ (by omega)]
  refine ⟨hcl, hdp, hip, hkp, hop, hdep, hkb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw 0 (by decide)]
    exact fl _ _ (by simp [LFn])
  · rw [hw 1 (by decide)]
    exact fl _ _ (by simp [LFn])
  · rw [hw 2 (by decide), fl (432 + 8 * 2) (BitVec.ofNat 64 (nrows m)) (by simp [LFn]), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hnr
  · unfold NC7Inv1.sOf
    rw [show reg m1 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show s < 2 ^ 64 by have := (reg d .rdi).isLt; unfold nOf at he; omega)
  · unfold NC7Inv1.eOf
    rw [show reg m1 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show e < 2 ^ 64 by have := (reg d .rdi).isLt; unfold nOf at he; omega)
  · unfold NC7Inv1.lenOf oLen
    rw [hdep, hkb]

end

end

end X86.Pilot.LayoutBuild
