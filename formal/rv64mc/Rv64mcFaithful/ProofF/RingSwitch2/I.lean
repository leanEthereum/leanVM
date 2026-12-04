/-
  Rv64mcFaithful.ProofF.RingSwitch2.I

  **Part I of `ring_switch`** (labels 1203 to 1225, `Defs.lean`'s map): the product `f_p * pw[b]` stored at
  `kb[8 p + b]`, the cursor advanced, and either the next product (`MulAt p (b + 1)` at label 588) or, after the
  eighth, row `p`'s Frobenius updates (`SqAt p 0 0` at label 1226).

  ## Main results

  * `blk_stepW`, `coefAcc_succ`, `i_keep`, `i_mul`, `slot_set`, `slot_sk`, `blk_slot`, `co_set`, `i_sq`
  * `partI`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.G

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)
open LeanVM.Parameters (E)
open Rv64mc.ProofF.Auto (allocFacts)


section

variable {X : Ctx} {need : Nat}

/-- **A word in a block the call allocated is a low write**: `cb_stepW` for any of the call's blocks. -/
theorem blk_stepW {M : MachineState} {g : LHeap} {l : List Hole} (hA : AllocAt X.env.alloc M g (l ++ X.live))
    {b : Hole} (hb : b ∈ l) {sp a : Word} (h1 : b.addr ≤ a.toNat) (h2 : a.toNat < b.addr + b.size) :
    StepW X.env X.live sp a := by
  have hc := hA.1.2.2.1
  have hbk := hc.block b (List.mem_append_left _ hb)
  rw [hA.1.1, hA.1.2.1] at hbk
  simp only [Hole.stop] at hbk
  refine StepW.free (by omega) (by omega) fun c hcl hm => ?_
  have hd := (List.pairwise_append.1 (List.pairwise_append.1 hc.disj).2.1).2.2 b hb c hcl
  unfold Disj Hole.stop at hd
  simp only [Hole.Mem, Hole.stop] at hm
  omega

/-- `coefAcc` one row on. -/
theorem coefAcc_succ {chs : List E} {q : Nat} (hq : q < 8) (hl : chs.length = 16) :
    coefAcc (chs.take 8) (chs.drop 8) (q + 1) = coefStep (coefAcc (chs.take 8) (chs.drop 8) q) (chs.getD q 0) := by
  have h : q < (chs.take 8).length := by simp [hl]; omega
  rw [coefAcc, coefAcc, List.take_add_one (l := chs.take 8) (i := q), List.getElem?_eq_getElem h, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_take,
    List.getD_eq_getElem _ _ (show q < chs.length by omega)]

/-- **Product `b` stored** (labels 1203 to 1207): the cut's memory with `f_q * pw[b]`'s limbs at `kb[8 q + b]`
keeps `Co`, `Fr`, `Inp` and the frame, and `kb` holds one more product. -/
theorem i_keep (hX : X.Ok need) {r R' : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M)
    {q b : Nat} {chs : List E} {t' : Model.TState} {cb kb pw : Hole} (hC : Co X M chs t' cb kb pw)
    (hRw : Row X M chs kb pw q b) (h2 : R' .x2 = X.sp) {A : Word}
    (hA : A = BitVec.ofNat 64 (kb.addr + 16 * (8 * q + b) + 8)) :
    let x := Model.limbs (chs.getD q 0 * (coefAcc (chs.take 8) (chs.drop 8) q).2.getD b 0)
    let M2 := (M.setMem (A + 18446744073709551608#64) x.1).setMem A x.2
    Fr X R' M2 ∧ Inp X M2 ∧ Co X M2 chs t' cb kb pw ∧
      (∀ o, o < 0x228 → M2.getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
      EListAtH M2 (BitVec.ofNat 64 pw.addr) ((coefAcc (chs.take 8) (chs.drop 8) q).2.map Model.limbs) ∧
      EListAtH M2 (BitVec.ofNat 64 kb.addr)
        (((coefAcc (chs.take 8) (chs.drop 8) q).1 ++
          ((coefAcc (chs.take 8) (chs.drop 8) q).2.take (b + 1)).map (chs.getD q 0 * ·)).map Model.limbs) := by
  intro x M2
  have hn := hX.need_ge
  have hroom := hX.room
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hlay := X.env.layout
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  obtain ⟨⟨hpre, hT, hcF, hEc⟩, hFx, hkF, hpF, hck, hcp, hkp, hH, hkbt, s1f8, s200, s38, s30⟩ := hC
  obtain ⟨hq, hb, -, -, -, hEp, hEk⟩ := hRw
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hlen := pre_length hpre
  have hkl := coefAcc_len (chs.take 8) (chs.drop 8) q
  simp only [List.length_take, List.length_drop, hlen] at hkl
  have h1024 : alignSize 1024 = 1024 := alignSize_eq ⟨128, rfl⟩ (by decide)
  have hksz := hkF.2.1
  have hk1 := hkF.2.2.2.2.1
  rw [h1024] at hksz
  have hAn : A.toNat = kb.addr + 16 * (8 * q + b) + 8 := by rw [hA, BitVec.toNat_ofNat]; omega
  have hA8 : (A + 18446744073709551608#64).toNat = kb.addr + 16 * (8 * q + b) := by
    rw [BitVec.toNat_add, hAn]; simp only [BitVec.toNat_ofNat]; omega
  have hW : ∀ a : Word, (a = A + 18446744073709551608#64 ∨ a = A) →
      kb.addr ≤ a.toNat ∧ a.toNat < kb.addr + kb.size := by
    rintro a (h | h) <;> subst h <;> omega
  have hf : FrameW (fun a => a = A + 18446744073709551608#64 ∨ a = A) M M2 :=
    ((FrameW.refl _ M).setMem (.inl rfl)).setMem (.inr rfl)
  have hkS : ∀ {sp a : Word}, (a = A + 18446744073709551608#64 ∨ a = A) → StepW X.env X.live sp a :=
    fun h => blk_stepW (l := [pw, kb, cb]) hAg (by simp) (hW _ h).1 (hW _ h).2
  have hfL : FrameW (LowW X) M M2 := hf.mono fun a h => .inl (hkS h)
  have hcd : M2.code = M.code := by simp only [M2, MachineState.code_setMem]
  have hsl : ∀ o, o < 0x228 → M2.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => by
    have e := at_toNat hX (o := o) (by omega)
    exact hf _ fun h => by have := (hW _ h).2; omega
  have hapart : ∀ (c : Hole), c ∈ pw :: kb :: cb :: X.live → c ≠ kb → c.addr < 2 ^ 64 → ∀ a : Word,
      (BitVec.ofNat 64 c.addr).toNat ≤ a.toNat → a.toNat < (BitVec.ofNat 64 c.addr).toNat + c.size →
      ¬ (a = A + 18446744073709551608#64 ∨ a = A) := fun c hc hne hcb a h1 h2 h => by
    have hd := blk_disj hAg hc (by simp) hne
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcb] at h1 h2
    have := hW a h
    omega
  have h256 : alignSize 256 = 256 := alignSize_eq ⟨32, rfl⟩ (by decide)
  have h128 : alignSize 128 = 128 := alignSize_eq ⟨16, rfl⟩ (by decide)
  have hcsz := hcF.2.1
  have hpsz := hpF.2.1
  have hc1 := hcF.2.2.2.2.1
  have hp1 := hpF.2.2.2.2.1
  rw [h256] at hcsz
  rw [h128] at hpsz
  obtain ⟨f0, f8, f10, f18, f20, f48, f40⟩ := hFx
  have hbC : b < (coefAcc (chs.take 8) (chs.drop 8) q).2.length := by omega
  have c1 : Fr X R' M2 := Fr.keepL hX hF h2 hfL hcd
  have c2 : Inp X M2 := Inp.keepL hX hF hI hin hfL
  have c3 : Tr X t' M2 := Tr.keep hX hF.1 hF.2.1 hin hT hf fun a h => hkS h
  have c4 : EListAtH M2 (BitVec.ofNat 64 cb.addr) (chs.map Model.limbs) :=
    elistAtH_keep hEc hf fun a h1 h2 => hapart cb (by simp) hck (by omega) a h1 (by
      simp only [List.length_map, hlen] at h2; omega)
  have c5 : Fx X M2 cb := ⟨(hsl 0x0 (by omega)).trans f0, (hsl 0x8 (by omega)).trans f8,
    (hsl 0x10 (by omega)).trans f10, (hsl 0x18 (by omega)).trans f18, (hsl 0x20 (by omega)).trans f20,
    (hsl 0x48 (by omega)).trans f48, (hsl 0x40 (by omega)).trans f40⟩
  have c6 : Hp X M2 (pw :: kb :: cb :: X.live) (ringSwitchP 0) :=
    Hp.keepL hF hH (fun b hb => by simp [hb]) hf (fun a h => .inr (.inr ⟨kb, by simp, hW a h⟩))
  have c7 := elistAtH_keep hEp hf fun a h1 h2 => hapart pw (by simp) (Ne.symm hkp) (by omega) a h1 (by
      simp only [List.length_map, hkl.2] at h2; omega)
  refine ⟨c1, c2, ⟨⟨hpre, c3, hcF, c4⟩, c5, hkF, hpF, hck, hcp, hkp, c6, hkbt,
      (hsl 0x1f8 (by omega)).trans s1f8, (hsl 0x200 (by omega)).trans s200, (hsl 0x38 (by omega)).trans s38,
      (hsl 0x30 (by omega)).trans s30⟩, hsl, c7, ?_⟩
  have hL : (((coefAcc (chs.take 8) (chs.drop 8) q).1 ++ ((coefAcc (chs.take 8) (chs.drop 8) q).2.take b).map
      (chs.getD q 0 * ·)).map Model.limbs).length = 8 * q + b := by
    simp only [List.length_map, List.length_append, List.length_take, hkl.1, hkl.2]; omega
  have hkb : (BitVec.ofNat 64 kb.addr).toNat = kb.addr := by rw [BitVec.toNat_ofNat]; omega
  have hs := elist_snoc (a0 := A + 18446744073709551608#64) (a1 := A) (x := x) hEk (by rw [hL, hkb]; omega)
    (by rw [hL, hA8, hkb]) (by rw [hL, hAn, hkb])
  convert hs using 2
  rw [List.take_add_one (l := (coefAcc (chs.take 8) (chs.drop 8) q).2) (i := b), List.getElem?_eq_getElem hbC,
    Option.toList_some]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, x, List.getD_eq_getElem _ _ hbC]

/-- **The next product** (label 588): `MulAt q (b + 1)` after product `b < 7` stored. -/
theorem i_mul (hX : X.Ok need) {r R' : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hMk : Masks X r M) {q b : Nat} {chs : List E} {t' : Model.TState} {cb kb pw : Hole}
    (hC : Co X M chs t' cb kb pw) (hRw : Row X M chs kb pw q b) (hb1 : b + 1 < 8) {A P : Word}
    (hA : A = BitVec.ofNat 64 (kb.addr + 16 * (8 * q + b) + 8)) (hP : P = BitVec.ofNat 64 (pw.addr + 16 * b + 8))
    (hR : R' .x2 = X.sp ∧ R' .x8 = r .x8 ∧ R' .x9 = r .x9 ∧ R' .x18 = r .x18 ∧ R' .x19 = r .x19 ∧
      R' .x22 = r .x22 ∧ R' .x23 = r .x23 ∧ R' .x24 = r .x24 ∧ R' .x25 = r .x25 ∧ R' .x27 = r .x27 ∧
      R' .x10 = 0#64 - BitVec.ofNat 64 b + 18446744073709551615#64 ∧ R' .x11 = A + 16#64 ∧ R' .x12 = P + 16#64 ∧
      R' .x30 = 0xff00#64) :
    MulAt X q (b + 1) R' ((M.setMem (A + 18446744073709551608#64)
      (Model.limbs (chs.getD q 0 * (coefAcc (chs.take 8) (chs.drop 8) q).2.getD b 0)).1).setMem A
      (Model.limbs (chs.getD q 0 * (coefAcc (chs.take 8) (chs.drop 8) q).2.getD b 0)).2) := by
  obtain ⟨r2, r8, r9, r18, r19, r22, r23, r24, r25, r27, r10, r11, r12, r30⟩ := hR
  obtain ⟨c1, c2, c3, hsl, c7, c8⟩ := i_keep hX hF hI hC hRw r2 hA
  obtain ⟨hq, -, s50, s58, hPc, -, -⟩ := hRw
  obtain ⟨m28, m60, m128, m180, m188, m190, m198, m1a0, m1a8, k8, k9, k18, k19, k22, k23, k24, k25, k27⟩ := hMk
  have hk1 := hC.2.2.1.2.2.2.2.1
  have hp1 := hC.2.2.2.1.2.2.2.2.1
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  refine ⟨c1, c2, ⟨(hsl _ (by omega)).trans m28, (hsl _ (by omega)).trans m60, (hsl _ (by omega)).trans m128,
    (hsl _ (by omega)).trans m180, (hsl _ (by omega)).trans m188, (hsl _ (by omega)).trans m190,
    (hsl _ (by omega)).trans m198, (hsl _ (by omega)).trans m1a0, (hsl _ (by omega)).trans m1a8, r8.trans k8,
    r9.trans k9, r18.trans k18, r19.trans k19, r22.trans k22, r23.trans k23, r24.trans k24, r25.trans k25,
    r27.trans k27⟩, chs, t', cb, kb, pw, c3, ⟨hq, hb1, (hsl _ (by omega)).trans s50, (hsl _ (by omega)).trans s58,
    fun j hj => (hsl _ (by omega)).trans (hPc j hj), c7, c8⟩, ?_, ?_, ?_, r30⟩
  · rw [r10]; bv_omega
  · rw [r11, hA]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [r12, hP]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega


/-- **A frame store misses another frame slot.** -/
theorem slot_set (hX : X.Ok need) {M : MachineState} {o o' : Nat} (ho : o < 0x228) (ho' : o' < 0x228)
    (hne : o ≠ o') (v : Word) : (M.setMem (X.at_ o) v).getMem (X.at_ o') = M.getMem (X.at_ o') :=
  get_ne (by rw [at_toNat hX (by omega), at_toNat hX (by omega)]; omega)

/-- A frame slot below the saved registers: in the stack, below `0x228` and the top. -/
theorem slot_sk (hX : X.Ok need) {o : Nat} (ho : o < 0x228) : X.env.stackLimit.toNat ≤ (X.at_ o).toNat ∧
    (X.at_ o).toNat < (X.at_ 0x228).toNat ∧ (X.at_ o).toNat < X.top.toNat := by
  have hn := hX.need_ge
  have hroom := hX.room
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  rw [at_toNat hX (by omega), at_toNat hX (by omega)]; omega

/-- **A heap block's bytes are no frame slot.** -/
theorem blk_slot (hX : X.Ok need) {b n o : Nat} (hb : b + n ≤ X.env.alloc.top) (ho : o < 0x228) (a : Word)
    (h1 : (BitVec.ofNat 64 b).toNat ≤ a.toNat) (h2 : a.toNat < (BitVec.ofNat 64 b).toNat + n) : ¬ a = X.at_ o := by
  rintro rfl
  have := (slot_sk hX ho).1
  have hl := X.env.layout
  obtain ⟨-, -, f3, -⟩ := allocFacts X.env hX.win
  rw [BitVec.toNat_ofNat] at h1 h2
  have : b % 2 ^ 64 ≤ b := Nat.mod_le _ _
  omega

/-- **`Co` kept by a store to a frame slot it does not name.** -/
theorem co_set (hX : X.Ok need) {r : Reg → Word} {M : MachineState} (hF : Fr X r M) {chs : List E}
    {t' : Model.TState} {cb kb pw : Hole} (hC : Co X M chs t' cb kb pw) {o : Nat} (ho : o < 0x228)
    (hno : o ∉ [0x0, 0x8, 0x10, 0x18, 0x20, 0x48, 0x40, 0x1f8, 0x200, 0x38, 0x30]) (v : Word) :
    Co X (M.setMem (X.at_ o) v) chs t' cb kb pw := by
  have hf : FrameW (fun a => a = X.at_ o) M (M.setMem (X.at_ o) v) := (FrameW.refl _ M).setMem rfl
  have sk := slot_sk hX ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hno
  obtain ⟨⟨hpre, hT, hcF, hEc⟩, ⟨f0, f8, f10, f18, f20, f48, f40⟩, hkF, hpF, hck, hcp, hkp, hH, hkbt, s1f8,
    s200, s38, s30⟩ := hC
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hlen := pre_length hpre
  have hc1 := hcF.2.2.2.2.1
  have ks : ∀ o', o' < 0x228 → o ≠ o' → ∀ w, M.getMem (X.at_ o') = w →
      (M.setMem (X.at_ o) v).getMem (X.at_ o') = w :=
    fun o' h1 h2 w h => (slot_set hX ho h1 h2 v).trans h
  refine ⟨⟨hpre, Tr.keep hX hF.1 hF.2.1 hin hT hf fun a h => h ▸ StepW.stack sk.1 sk.2.2, hcF,
    elistAtH_keep hEc hf fun a h1 h2 => blk_slot hX hc1 ho a h1 (by simp only [List.length_map, hlen] at h2; omega)⟩,
    ⟨ks _ (by omega) (by omega) _ f0, ks _ (by omega) (by omega) _ f8, ks _ (by omega) (by omega) _ f10,
      ks _ (by omega) (by omega) _ f18, ks _ (by omega) (by omega) _ f20, ks _ (by omega) (by omega) _ f48,
      ks _ (by omega) (by omega) _ f40⟩, hkF, hpF, hck, hcp, hkp,
    Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) hf
      (fun a h => .inl (h ▸ ⟨sk.1, sk.2.2⟩)), hkbt, ks _ (by omega) (by omega) _ s1f8,
    ks _ (by omega) (by omega) _ s200, ks _ (by omega) (by omega) _ s38, ks _ (by omega) (by omega) _ s30⟩

/-- **Row `q`'s Frobenius updates begin** (label 1226): `SqAt q 0 0` after product 7 stored and the length
`8 (q + 1)` at `0x208`. -/
theorem i_sq (hX : X.Ok need) {r R' : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hMk : Masks X r M) {q b : Nat} {chs : List E} {t' : Model.TState} {cb kb pw : Hole}
    (hC : Co X M chs t' cb kb pw) (hRw : Row X M chs kb pw q b) (hb7 : b = 7) {A v : Word}
    (hA : A = BitVec.ofNat 64 (kb.addr + 16 * (8 * q + b) + 8)) (hv : v = BitVec.ofNat 64 (8 * (q + 1))) :
    let x := Model.limbs (chs.getD q 0 * (coefAcc (chs.take 8) (chs.drop 8) q).2.getD b 0)
    let Mf := ((M.setMem (A + 18446744073709551608#64) x.1).setMem A x.2).setMem (X.sp + 520#64) v
    (R' .x2 = X.sp ∧ R' .x8 = r .x8 ∧ R' .x9 = r .x9 ∧ R' .x18 = r .x18 ∧ R' .x19 = r .x19 ∧
      R' .x22 = r .x22 ∧ R' .x23 = r .x23 ∧ R' .x24 = r .x24 ∧ R' .x25 = r .x25 ∧ R' .x27 = r .x27 ∧
      R' .x7 = 0xaaaaaaaaaaaaaaaa#64 ∧ R' .x10 = BitVec.ofNat 64 pw.addr ∧ R' .x11 = BitVec.ofNat 64 pw.addr ∧
      R' .x12 = 8#64 ∧ R' .x13 = Mf.getMem (BitVec.ofNat 64 pw.addr + 8#64) ∧
      R' .x14 = Mf.getMem (BitVec.ofNat 64 pw.addr) ∧ R' .x20 = 0x00ff00ff00ff00ff#64 ∧
      R' .x26 = BitVec.ofNat 64 cb.addr ∧ R' .x28 = 128#64 ∧ R' .x29 = 0#64 ∧
      R' .x30 = BitVec.ofNat 64 (8 * (q + 1))) → SqAt X q 0 0 R' Mf := by
  intro x Mf hR
  obtain ⟨r2, r8, r9, r18, r19, r22, r23, r24, r25, r27, r7, r10, r11, r12, r13, r14, r20, r26, r28, r29, r30⟩ := hR
  obtain ⟨c1, c2, c3, hsl, c7, c8⟩ := i_keep hX hF hI hC hRw r2 hA
  obtain ⟨hq, hb, s50, s58, -, -, -⟩ := hRw
  subst hb7
  obtain ⟨m28, m60, m128, m180, m188, m190, m198, m1a0, m1a8, k8, k9, k18, k19, k22, k23, k24, k25, k27⟩ := hMk
  have sk := slot_sk hX (o := 0x208) (by omega)
  have hf : FrameW (fun a => a = X.at_ 0x208) ((M.setMem (A + 18446744073709551608#64) x.1).setMem A x.2) Mf :=
    (FrameW.refl _ _).setMem rfl
  have hfL : FrameW (LowW X) ((M.setMem (A + 18446744073709551608#64) x.1).setMem A x.2) Mf :=
    hf.mono fun a h => by subst h; exact .inl (StepW.stack sk.1 sk.2.1)
  have hcd : Mf.code = ((M.setMem (A + 18446744073709551608#64) x.1).setMem A x.2).code := MachineState.code_setMem
  obtain ⟨g, hAg, -⟩ := id c3.2.2.2.2.2.2.2.1
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hlen := pre_length c3.1.1
  have hkl := coefAcc_len (chs.take 8) (chs.drop 8) q
  simp only [List.length_take, List.length_drop, hlen] at hkl
  have hk1 := c3.2.2.1.2.2.2.2.1
  have hp1 := c3.2.2.2.1.2.2.2.2.1
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have ks : ∀ o', o' < 0x228 → 0x208 ≠ o' → ∀ w, M.getMem (X.at_ o') = w → Mf.getMem (X.at_ o') = w :=
    fun o' h1 h2 w h => (slot_set hX (by omega) h1 h2 v).trans ((hsl o' h1).trans h)
  have c7' := elistAtH_keep c7 hf fun a h1 h2 => blk_slot hX hp1 (by omega) a h1 (by
    simp only [List.length_map, hkl.2] at h2; omega)
  have h8 : 8 ≤ (coefAcc (chs.take 8) (chs.drop 8) q).2.length := by omega
  have hpw0 : 0 < ((coefAcc (chs.take 8) (chs.drop 8) q).2.map Model.limbs).length := by simp; omega
  obtain ⟨e0, e1⟩ := c7'.2 0 hpw0
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1, Nat.mul_zero, BitVec.add_zero,
    List.getElem_map] at e0 e1
  refine ⟨Fr.keepL hX c1 r2 hfL hcd, Inp.keepL hX c1 c2 hin hfL, ⟨ks _ (by omega) (by omega) _ m28,
    ks _ (by omega) (by omega) _ m60, ks _ (by omega) (by omega) _ m128, ks _ (by omega) (by omega) _ m180,
    ks _ (by omega) (by omega) _ m188, ks _ (by omega) (by omega) _ m190, ks _ (by omega) (by omega) _ m198,
    ks _ (by omega) (by omega) _ m1a0, ks _ (by omega) (by omega) _ m1a8, r8.trans k8, r9.trans k9,
    r18.trans k18, r19.trans k19, r22.trans k22, r23.trans k23, r24.trans k24, r25.trans k25, r27.trans k27⟩,
    hq, by omega, by omega, chs, t', cb, kb, pw, co_set hX c1 c3 (by omega) (by decide) v,
    ks _ (by omega) (by omega) _ s58, MachineState.getMem_setMem_eq.trans hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    r28, ?_, ?_, r7, r20⟩
  · rw [coefAcc_succ hq hlen]
    refine elistAtH_keep ?_ hf fun a h1 h2 => blk_slot hX hk1 (by omega) a h1 (by
      simp only [List.length_map, coefStep, List.length_append, hkl.1, hkl.2] at h2; omega)
    simpa only [coefStep, List.take_of_length_le (show (coefAcc (chs.take 8) (chs.drop 8) q).2.length ≤ 7 + 1 by
      omega)] using c8
  · simpa only [frobRow, List.take_zero, List.map_nil, List.drop_zero, List.nil_append] using c7'
  · rw [r14, e0, List.range_zero, List.foldl_nil, List.getD_eq_getElem _ _ (by omega)]
  · rw [r13, e1, List.range_zero, List.foldl_nil, List.getD_eq_getElem _ _ (by omega)]
  · rw [r12]
  · rw [r10]; simp
  · exact r11
  · rw [r29]
  · exact r30
  · exact r26

end

set_option hygiene false in
/-- The window, alignment and code side goals of the stores into `kb` (`hWM`, `hcM`, `hAn`, `hA8`). -/
local macro "ihw" : tactic => `(tactic| first
  | ((with_reducible refine WindowsH.noCodeAt (hX.win.after ?_) (hWM.heap ?_ ?_) (by decide)) <;>
      (try simp only [MachineState.code_setMem]) <;> first | exact hcM | (rw [hA8]; omega) | (rw [hAn]; omega))
  | ((with_reducible refine hWM.heap ?_ ?_) <;> first | (rw [hA8]; omega) | (rw [hAn]; omega))
  | (rw [hA8]; omega)
  | (rw [hAn]; omega))

set_option rv_sym.heap true in
/-- **Part I**: from `MulEnd q b` at label 1203 to `MulAt q (b + 1)` at label 588, or after the eighth product to
`SqAt q 0 0` at label 1226. -/
theorem partI {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hX : X.Ok need) {q b : Nat}
    (hkM : ∀ r M, MulAt X q (b + 1) r M → At X p i Q rest 1176 r M)
    (hkS : ∀ r M, SqAt X q 0 0 r M → At X p i Q rest 2452 r M) {R : Reg → Word} {M : MachineState}
    (hS : MulEnd X q b R M) : At X p i Q rest 2406 R M := by
  obtain ⟨hF, hI, hMk, chs, t', cb, kb, pw, hC, hRw, h11, h10, s168, s170, s178, h7, h30⟩ := hS
  obtain ⟨x, hx⟩ : ∃ x, x = Model.limbs (chs.getD q 0 * (coefAcc (chs.take 8) (chs.drop 8) q).2.getD b 0) :=
    ⟨_, rfl⟩
  rw [← hx] at h11 h10
  have hR := And.intro hF.2.2.1 (And.intro h11 (And.intro h10 (And.intro h7 h30)))
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hX.win.after hcM
  obtain ⟨hq, hb, -⟩ := id hRw
  obtain ⟨-, hksz, hk8, hklo, hkhi, -⟩ := id hC.2.2.1
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hlay := X.env.layout
  have hwf := hX.win.winFacts
  unfold WinFacts at hwf
  obtain ⟨A, hA⟩ : ∃ a, a = BitVec.ofNat 64 (kb.addr + 16 * (8 * q + b) + 8) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ a, a = BitVec.ofNat 64 (pw.addr + 16 * b + 8) := ⟨_, rfl⟩
  have hAn : A.toNat = kb.addr + 16 * (8 * q + b) + 8 := by rw [hA, BitVec.toNat_ofNat]; omega
  have hA8 : (A + 18446744073709551608#64).toNat = kb.addr + 16 * (8 * q + b) := by
    rw [BitVec.toNat_add, hAn]; simp only [BitVec.toNat_ofNat]; omega
  have eo : ∀ o : Nat, o < 0x228 → (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := fun o ho => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have g178 : M.getMem (X.sp + 376#64) = A := hA ▸ s178
  have g168 : M.getMem (X.sp + 360#64) = P := hP ▸ s168
  have g170 : M.getMem (X.sp + 368#64) = 0#64 - BitVec.ofNat 64 b := s170
  have g60 : M.getMem (X.sp + 96#64) = 0xaaaaaaaaaaaaaaaa#64 := hMk.2.1
  have g28 : M.getMem (X.sp + 40#64) = 0x00ff00ff00ff00ff#64 := hMk.1
  have g38 : M.getMem (X.sp + 56#64) = BitVec.ofNat 64 pw.addr := hC.2.2.2.2.2.2.2.2.2.2.2.1
  have g40 : M.getMem (X.sp + 64#64) = BitVec.ofNat 64 cb.addr := hC.2.1.2.2.2.2.2.2
  have g50 : M.getMem (X.sp + 80#64) = BitVec.ofNat 64 (8 * q) := hRw.2.2.1
  obtain ⟨-, hpsz, hp8, hplo, hphi, -⟩ := id hC.2.2.2.1
  have hpv : (BitVec.ofNat 64 pw.addr).toNat = pw.addr := by rw [BitVec.toNat_ofNat]; omega
  have hpv8 : (BitVec.ofNat 64 pw.addr + 8#64).toNat = pw.addr + 8 := by
    rw [BitVec.toNat_add, hpv, BitVec.toNat_ofNat]; omega
  have pw0w : inWindow (BitVec.ofNat 64 pw.addr) 8 = true := hWM.heap (by rw [hpv]; omega) (by rw [hpv]; omega)
  have pw0a : (BitVec.ofNat 64 pw.addr).toNat % 8 = 0 := by rw [hpv]; omega
  have pw8w : inWindow (BitVec.ofNat 64 pw.addr + 8#64) 8 = true :=
    hWM.heap (by rw [hpv8]; omega) (by rw [hpv8]; omega)
  have pw8a : (BitVec.ofNat 64 pw.addr + 8#64).toNat % 8 = 0 := by rw [hpv8]; omega
  have hkM' : b + 1 < 8 → ∀ R' : Reg → Word, (R' .x2 = X.sp ∧ R' .x8 = R .x8 ∧ R' .x9 = R .x9 ∧
      R' .x18 = R .x18 ∧ R' .x19 = R .x19 ∧ R' .x22 = R .x22 ∧ R' .x23 = R .x23 ∧ R' .x24 = R .x24 ∧
      R' .x25 = R .x25 ∧ R' .x27 = R .x27 ∧ R' .x10 = 0#64 - BitVec.ofNat 64 b + 18446744073709551615#64 ∧
      R' .x11 = A + 16#64 ∧ R' .x12 = P + 16#64 ∧ R' .x30 = 0xff00#64) →
      At X p i Q rest 1176 R' ((M.setMem (A + 18446744073709551608#64) x.1).setMem A x.2) := fun hb1 R' h => by
    subst hx; exact hkM _ _ (i_mul hX hF hI hMk hC hRw hb1 hA hP h)
  have hkS' : b = 7 → ∀ {v : Word}, v = BitVec.ofNat 64 (8 * (q + 1)) → ∀ R' : Reg → Word,
      (R' .x2 = X.sp ∧ R' .x8 = R .x8 ∧ R' .x9 = R .x9 ∧ R' .x18 = R .x18 ∧ R' .x19 = R .x19 ∧
      R' .x22 = R .x22 ∧ R' .x23 = R .x23 ∧ R' .x24 = R .x24 ∧ R' .x25 = R .x25 ∧ R' .x27 = R .x27 ∧
      R' .x7 = 0xaaaaaaaaaaaaaaaa#64 ∧ R' .x10 = BitVec.ofNat 64 pw.addr ∧ R' .x11 = BitVec.ofNat 64 pw.addr ∧
      R' .x12 = 8#64 ∧ R' .x13 = (((M.setMem (A + 18446744073709551608#64) x.1).setMem A x.2).setMem
        (X.sp + 520#64) v).getMem (BitVec.ofNat 64 pw.addr + 8#64) ∧
      R' .x14 = (((M.setMem (A + 18446744073709551608#64) x.1).setMem A x.2).setMem
        (X.sp + 520#64) v).getMem (BitVec.ofNat 64 pw.addr) ∧ R' .x20 = 0x00ff00ff00ff00ff#64 ∧
      R' .x26 = BitVec.ofNat 64 cb.addr ∧ R' .x28 = 128#64 ∧ R' .x29 = 0#64 ∧
      R' .x30 = BitVec.ofNat 64 (8 * (q + 1))) →
      At X p i Q rest 2452 R' (((M.setMem (A + 18446744073709551608#64) x.1).setMem A x.2).setMem
        (X.sp + 520#64) v) := fun hb7 v hv R' h => by
    subst hx; exact hkS _ _ (i_sq hX hF hI hMk hC hRw hb7 hA hv h)
  clear hkM hkS hF hI hMk hC hRw s178 s168 s170 hx
  unfold At
  rv_introT hR
  rv_symTH hp stop [2408] with [hn]
  refine total_upd .x12 (v := A) (by rw [Tactic.rf_get_x12, g178]) ?_
  rw [Tactic.rf_set_x12]
  rv_symTH hp stop [2414] with [hn]
  all_goals try ihw
  refine total_upd .x12 (v := P) (by rw [Tactic.rf_get_x12, get_ne (by rw [eo 360 (by omega), hA8]; omega), g168]) ?_
  rw [Tactic.rf_set_x12]
  refine total_upd .x11 (v := A) (by rw [Tactic.rf_get_x11, get_ne (by rw [eo 376 (by omega), hA8]; omega), g178]) ?_
  rw [Tactic.rf_set_x11]
  rv_symTH hp stop [2418] with [hn]
  all_goals try ihw
  refine total_upd .x10 (v := 0#64 - BitVec.ofNat 64 b) ?_ ?_
  · rw [Tactic.rf_get_x10, get_ne (by rw [eo 368 (by omega), hAn]; omega),
      get_ne (by rw [eo 368 (by omega), hA8]; omega), g170]
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [1176, 2452] with [hn]
  · exact hkM' (by bv_omega) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb7 : b = 7 := by bv_omega
  subst hb7
  have rd : ∀ o : Nat, o < 0x228 → ∀ v : Word, M.getMem (X.sp + BitVec.ofNat 64 o) = v →
      ((M.setMem (A + 18446744073709551608#64) x.1).setMem A x.2).getMem (X.sp + BitVec.ofNat 64 o) = v :=
    fun o ho v h => by rw [get_ne (by rw [eo o ho, hAn]; omega), get_ne (by rw [eo o ho, hA8]; omega), h]
  refine total_upd .x7 (v := 0xaaaaaaaaaaaaaaaa#64) (by rw [Tactic.rf_get_x7]; exact rd 96 (by omega) _ g60) ?_
  rw [Tactic.rf_set_x7]
  refine total_upd .x11 (v := BitVec.ofNat 64 pw.addr) (by rw [Tactic.rf_get_x11]; exact rd 56 (by omega) _ g38) ?_
  rw [Tactic.rf_set_x11]
  refine total_upd .x20 (v := 0x00ff00ff00ff00ff#64) (by rw [Tactic.rf_get_x20]; exact rd 40 (by omega) _ g28) ?_
  rw [Tactic.rf_set_x20]
  refine total_upd .x26 (v := BitVec.ofNat 64 cb.addr) (by rw [Tactic.rf_get_x26]; exact rd 64 (by omega) _ g40) ?_
  rw [Tactic.rf_set_x26]
  have hv : ((M.setMem (A + 18446744073709551608#64) x.1).setMem A x.2).getMem (X.sp + 80#64) -
      (0#64 - 7#64 + 18446744073709551615#64) = BitVec.ofNat 64 (8 * (q + 1)) := by
    rw [rd 80 (by omega) _ g50]; bv_omega
  refine total_upd .x30 (v := BitVec.ofNat 64 (8 * (q + 1))) (by rw [Tactic.rf_get_x30]; exact hv) ?_
  rw [Tactic.rf_set_x30]
  rv_symTH hp stop [2452] with [hn]
  all_goals try first | exact pw0w | exact pw8w
  exact hkS' rfl hv _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

end Rv64mc.ProofF.RingSwitch2
