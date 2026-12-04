/-
  Rv64mcFaithful.ProofF.RingSwitch2.J

  **Part J of `ring_switch`** (labels 1226 to 1330, `Defs.lean`'s map): one squaring of row `p`'s power `j` (the
  inlined `square`, as in `frobenius_8`'s loop); then the next squaring (`SqAt p j (i + 1)`), or after the eighth the
  power stored back and the next power loaded (`SqAt p (j + 1) 0`), or after the eighth power the next row
  (`CoefAt (p + 1)` at label 412) or the coefficients done (`CoefDone` at label 1343).

  ## Main definitions

  * `JR`

  ## Main results

  * `elist_set2`, `frobRow_succ`, `masks_of`, `j_keep`, `frobRow_eight`, `sq_limbs`, `sq_eight`, `aaaa_shr63`
  * `j_sq`, `j_next`, `j_coef`, `j_done`
  * `partJ`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.I
import Rv64mcFaithful.ProofF.RingSwitch.Frobenius8.Defs
import Rv64mcFaithful.ProofF.Field.EPowBlocks

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Field.EPowBlocks
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)
open LeanVM.Parameters (E)

/-- **Two stores into a list of `E`s** replace its element `k`, the stores' addresses given as numbers. -/
theorem elist_set2 {M : MachineState} {p a0 a1 : Word} {xs : List (Word × Word)} {x : Word × Word} {k : Nat}
    (h : EListAtH M p xs) (hk : k < xs.length)
    (ha0 : a0.toNat = p.toNat + 16 * k) (ha1 : a1.toNat = p.toNat + 16 * k + 8) :
    EListAtH ((M.setMem a0 x.1).setMem a1 x.2) p (xs.set k x) := by
  have hn := h.1
  simp only [GenF.Layouts.E.byteSize] at hn
  refine ⟨by simp only [GenF.Layouts.E.byteSize, List.length_set]; omega, fun n hn' => ?_⟩
  rw [List.length_set] at hn'
  have e : ∀ c : Nat, c < 16 → (p + BitVec.ofNat 64 (16 * n) + BitVec.ofNat 64 c).toNat = p.toNat + 16 * n + c :=
    fun c hc => by rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1]
  by_cases hnk : n = k
  · subst hnk
    rw [List.getElem_set_self]
    have g0 : ∀ y : Word, y.toNat = a0.toNat → ((M.setMem a0 x.1).setMem a1 x.2).getMem y = x.1 := fun y hy => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), BitVec.eq_of_toNat_eq hy,
        MachineState.getMem_setMem_eq]
    have g1 : ∀ y : Word, y.toNat = a1.toNat → ((M.setMem a0 x.1).setMem a1 x.2).getMem y = x.2 := fun y hy => by
      rw [BitVec.eq_of_toNat_eq hy, MachineState.getMem_setMem_eq]
    exact ⟨g0 _ (by rw [e 0 (by decide), ha0]; rfl), g1 _ (by rw [e 8 (by decide), ha1])⟩
  · rw [List.getElem_set_ne (Ne.symm hnk)]
    obtain ⟨h0, h1⟩ := h.2 n hn'
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at h0 h1
    have e0 := e 0 (by decide)
    have e1 := e 8 (by decide)
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), h0]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), h1]

/-- `frobRow` one power on. -/
theorem frobRow_succ {pw : List E} {j : Nat} (hj : j < pw.length) :
    frobRow pw (j + 1) = (frobRow pw j).set j (Model.frobenius8Rust (pw.getD j 0) 1) := by
  have hl : (frobRow pw j).length = pw.length := by simp [frobRow]; omega
  apply List.ext_getElem
  · simp [frobRow]; omega
  intro n h1 h2
  rw [List.getElem_set]
  simp only [frobRow, List.getElem_append, List.getElem_map, List.getElem_take, List.getElem_drop, List.length_map,
    List.length_take]
  split_ifs <;>
    first
    | (exfalso; omega)
    | (congr 1; done)
    | (congr 1; omega)
    | (subst_vars; rw [List.getD_eq_getElem _ _ hj])


section

variable {X : Ctx} {need : Nat}

/-- **The registers part J keeps** (or reloads to the same value): `sp`, the masks, `cb`, `0x80`, `8 (q + 1)`. -/
def JR (X : Ctx) (R R' : Reg → Word) (cb : Hole) (q : Nat) : Prop :=
  R' .x2 = X.sp ∧ R' .x8 = R .x8 ∧ R' .x22 = R .x22 ∧ R' .x23 = R .x23 ∧ R' .x27 = R .x27 ∧
    R' .x9 = 0x5555555555555555#64 ∧ R' .x18 = 0x3333333333333333#64 ∧ R' .x19 = 0x0f0f0f0f0f0f0f0f#64 ∧
    R' .x24 = 0x0000ffff0000ffff#64 ∧ R' .x25 = 0x00000000ffffffff#64 ∧ R' .x7 = 0xaaaaaaaaaaaaaaaa#64 ∧
    R' .x20 = 0x00ff00ff00ff00ff#64 ∧ R' .x26 = BitVec.ofNat 64 cb.addr ∧ R' .x28 = 0x80#64 ∧
    R' .x30 = BitVec.ofNat 64 (8 * (q + 1))

/-- **The masks kept** through stores that miss the frame's low slots. -/
theorem masks_of {r R R' : Reg → Word} {M M' : MachineState} (hMk : Masks X r M) (h8 : R .x8 = r .x8)
    (h22 : R .x22 = r .x22) (h23 : R .x23 = r .x23) (h27 : R .x27 = r .x27) {cb : Hole} {q : Nat}
    (hJ : JR X R R' cb q) (hsl : ∀ o, o < 0x228 → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) : Masks X R' M' := by
  obtain ⟨m28, m60, m128, m180, m188, m190, m198, m1a0, m1a8, k8, -, -, -, k22, k23, -, -, k27⟩ := hMk
  obtain ⟨-, r8, r22, r23, r27, r9, r18, r19, r24, r25, -⟩ := hJ
  exact ⟨(hsl _ (by omega)).trans m28, (hsl _ (by omega)).trans m60, (hsl _ (by omega)).trans m128,
    (hsl _ (by omega)).trans m180, (hsl _ (by omega)).trans m188, (hsl _ (by omega)).trans m190,
    (hsl _ (by omega)).trans m198, (hsl _ (by omega)).trans m1a0, (hsl _ (by omega)).trans m1a8,
    r8.trans (h8.trans k8), r9, r18, r19, r22.trans (h22.trans k22), r23.trans (h23.trans k23), r24, r25,
    r27.trans (h27.trans k27)⟩

/-- **Power `j` stored back** (labels 1322 to 1324): its eight squarings at `pw[j]` keep `Fr`, `Inp`, `Co`, the
frame and `kb`, and `pw` holds one more updated power. -/
theorem j_keep (hX : X.Ok need) {r R' : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M)
    {q j : Nat} (hq : q < 8) (hj : j < 8) {chs : List E} {t' : Model.TState} {cb kb pw : Hole}
    (hC : Co X M chs t' cb kb pw)
    (hEk : EListAtH M (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) (q + 1)).1.map Model.limbs))
    (hEp : EListAtH M (BitVec.ofNat 64 pw.addr)
      ((frobRow (coefAcc (chs.take 8) (chs.drop 8) q).2 j).map Model.limbs)) (h2 : R' .x2 = X.sp) :
    let z := Model.limbs (Model.frobenius8Rust ((coefAcc (chs.take 8) (chs.drop 8) q).2.getD j 0) 1)
    let M2 := (M.setMem (BitVec.ofNat 64 (pw.addr + 16 * j)) z.1).setMem
      (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) z.2
    Fr X R' M2 ∧ Inp X M2 ∧ Co X M2 chs t' cb kb pw ∧
      (∀ o, o < 0x228 → M2.getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
      EListAtH M2 (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) (q + 1)).1.map Model.limbs) ∧
      EListAtH M2 (BitVec.ofNat 64 pw.addr)
        ((frobRow (coefAcc (chs.take 8) (chs.drop 8) q).2 (j + 1)).map Model.limbs) := by
  intro z M2
  have hn := hX.need_ge
  have hroom := hX.room
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hlay := X.env.layout
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  obtain ⟨⟨hpre, hT, hcF, hEc⟩, hFx, hkF, hpF, hck, hcp, hkp, hH, hkbt, s1f8, s200, s38, s30⟩ := hC
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hlen := pre_length hpre
  have hkl := coefAcc_len (chs.take 8) (chs.drop 8) (q + 1)
  have hpl := coefAcc_len (chs.take 8) (chs.drop 8) q
  simp only [List.length_take, List.length_drop, hlen] at hkl hpl
  have hfl : (frobRow (coefAcc (chs.take 8) (chs.drop 8) q).2 j).length = 8 := by
    simp only [frobRow, List.length_append, List.length_map, List.length_take, List.length_drop, hpl.2]; omega
  have h128 : alignSize 128 = 128 := alignSize_eq ⟨16, rfl⟩ (by decide)
  have hpsz := hpF.2.1
  have hp1 := hpF.2.2.2.2.1
  rw [h128] at hpsz
  have hA0 : (BitVec.ofNat 64 (pw.addr + 16 * j)).toNat = pw.addr + 16 * j := by rw [BitVec.toNat_ofNat]; omega
  have hA1 : (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64).toNat = pw.addr + 16 * j + 8 := by
    rw [BitVec.toNat_add, hA0, BitVec.toNat_ofNat]; omega
  have hW : ∀ a : Word, (a = BitVec.ofNat 64 (pw.addr + 16 * j) ∨ a = BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) →
      pw.addr ≤ a.toNat ∧ a.toNat < pw.addr + pw.size := by
    rintro a (h | h) <;> subst h <;> omega
  have hf : FrameW (fun a => a = BitVec.ofNat 64 (pw.addr + 16 * j) ∨
      a = BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) M M2 := ((FrameW.refl _ M).setMem (.inl rfl)).setMem (.inr rfl)
  have hkS : ∀ {sp a : Word}, (a = BitVec.ofNat 64 (pw.addr + 16 * j) ∨
      a = BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) → StepW X.env X.live sp a :=
    fun h => blk_stepW (l := [pw, kb, cb]) hAg (by simp) (hW _ h).1 (hW _ h).2
  have hfL : FrameW (LowW X) M M2 := hf.mono fun a h => .inl (hkS h)
  have hcd : M2.code = M.code := by simp only [M2, MachineState.code_setMem]
  have hsl : ∀ o, o < 0x228 → M2.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => by
    have e := at_toNat hX (o := o) (by omega)
    exact hf _ fun h => by have := (hW _ h).2; omega
  have hapart : ∀ (c : Hole), c ∈ pw :: kb :: cb :: X.live → c ≠ pw → c.addr < 2 ^ 64 → ∀ a : Word,
      (BitVec.ofNat 64 c.addr).toNat ≤ a.toNat → a.toNat < (BitVec.ofNat 64 c.addr).toNat + c.size →
      ¬ (a = BitVec.ofNat 64 (pw.addr + 16 * j) ∨ a = BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) :=
    fun c hc hne hcb a h1 h2 h => by
      have hd := blk_disj hAg hc (by simp) hne
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcb] at h1 h2
      have := hW a h
      omega
  have h256 : alignSize 256 = 256 := alignSize_eq ⟨32, rfl⟩ (by decide)
  have h1024 : alignSize 1024 = 1024 := alignSize_eq ⟨128, rfl⟩ (by decide)
  have hcsz := hcF.2.1
  have hksz := hkF.2.1
  have hc1 := hcF.2.2.2.2.1
  have hk1 := hkF.2.2.2.2.1
  rw [h256] at hcsz
  rw [h1024] at hksz
  obtain ⟨f0, f8, f10, f18, f20, f48, f40⟩ := hFx
  refine ⟨Fr.keepL hX hF h2 hfL hcd, Inp.keepL hX hF hI hin hfL,
    ⟨⟨hpre, Tr.keep hX hF.1 hF.2.1 hin hT hf fun a h => hkS h, hcF,
      elistAtH_keep hEc hf fun a h1 h2 => hapart cb (by simp) hcp (by omega) a h1 (by
        simp only [List.length_map, hlen] at h2; omega)⟩,
      ⟨(hsl 0x0 (by omega)).trans f0, (hsl 0x8 (by omega)).trans f8, (hsl 0x10 (by omega)).trans f10,
        (hsl 0x18 (by omega)).trans f18, (hsl 0x20 (by omega)).trans f20, (hsl 0x48 (by omega)).trans f48,
        (hsl 0x40 (by omega)).trans f40⟩, hkF, hpF, hck, hcp, hkp,
      Hp.keepL hF hH (fun b hb => by simp [hb]) hf (fun a h => .inr (.inr ⟨pw, by simp, hW a h⟩)), hkbt,
      (hsl 0x1f8 (by omega)).trans s1f8, (hsl 0x200 (by omega)).trans s200, (hsl 0x38 (by omega)).trans s38,
      (hsl 0x30 (by omega)).trans s30⟩, hsl,
    elistAtH_keep hEk hf fun a h1 h2 => hapart kb (by simp) hkp (by omega) a h1 (by
      simp only [List.length_map, hkl.1] at h2; omega), ?_⟩
  have hpv : (BitVec.ofNat 64 pw.addr).toNat = pw.addr := by rw [BitVec.toNat_ofNat]; omega
  have hs := elist_set2 (x := z) (k := j) hEp (by simp only [List.length_map, hfl]; omega) (by rw [hA0, hpv])
    (by rw [hA1, hpv])
  rw [frobRow_succ (by omega), List.map_set]
  convert hs using 3


/-- **Row `q`'s powers after their eight updates** are the next row's powers. -/
theorem frobRow_eight {chs : List E} {q : Nat} (hq : q < 8) (hl : chs.length = 16) :
    frobRow (coefAcc (chs.take 8) (chs.drop 8) q).2 8 = (coefAcc (chs.take 8) (chs.drop 8) (q + 1)).2 := by
  have hpl := (coefAcc_len (chs.take 8) (chs.drop 8) q).2
  simp only [List.length_drop, hl] at hpl
  rw [coefAcc_succ hq hl, frobRow, List.take_of_length_le (l := (coefAcc (chs.take 8) (chs.drop 8) q).2) (by omega),
    List.drop_of_length_le (l := (coefAcc (chs.take 8) (chs.drop 8) q).2) (by omega), List.append_nil]
  rfl

/-- The squarings' value after `k + 1` steps, one `eSquare` on. -/
theorem sq_limbs (v : E) (k : Nat) :
    Model.limbs ((List.range (k + 1)).foldl (fun v _ ↦ Model.squareE v) v) =
      Model.eSquare (Model.limbs ((List.range k).foldl (fun v _ ↦ Model.squareE v) v)) :=
  Rv64mc.ProofF.RingSwitch.Frobenius8.limbs_sq_succ v k

/-- **The next squaring** (label 1226): `SqAt q j (k + 1)` after squaring `k + 1 < 8`. -/
theorem j_sq (hX : X.Ok need) {r R' : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hMk : Masks X r M)
    {q j k : Nat} (hq : q < 8) (hj : j < 8) (hk1 : k + 1 < 8) {chs : List E} {t' : Model.TState}
    {cb kb pw : Hole} (hC : Co X M chs t' cb kb pw)
    (s58 : M.getMem (X.at_ 0x58) = BitVec.ofNat 64 (16 * (q + 1)))
    (s208 : M.getMem (X.at_ 0x208) = BitVec.ofNat 64 (8 * (q + 1)))
    (hEk : EListAtH M (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) (q + 1)).1.map Model.limbs))
    (hEp : EListAtH M (BitVec.ofNat 64 pw.addr)
      ((frobRow (coefAcc (chs.take 8) (chs.drop 8) q).2 j).map Model.limbs)) {y : Word × Word}
    (hy : y = Model.limbs ((List.range k).foldl (fun v _ ↦ Model.squareE v)
      ((coefAcc (chs.take 8) (chs.drop 8) q).2.getD j 0)))
    (hJ : JR X r R' cb q) (h10 : R' .x10 = BitVec.ofNat 64 (pw.addr + 16 * j))
    (h11 : R' .x11 = BitVec.ofNat 64 pw.addr) (h29 : R' .x29 = BitVec.ofNat 64 (16 * j))
    (h14 : R' .x14 = (Model.eSquare y).1) (h13 : R' .x13 = (Model.eSquare y).2)
    (h12 : R' .x12 = BitVec.ofNat 64 (8 - k) + 18446744073709551615#64) : SqAt X q j (k + 1) R' M := by
  have hJ' := hJ
  obtain ⟨r2, -, -, -, -, -, -, -, -, -, r7, r20, r26, r28, r30⟩ := hJ'
  refine ⟨Fr.keepL hX hF r2 (FrameW.refl _ _) rfl, hI, masks_of hMk rfl rfl rfl rfl hJ fun _ _ => rfl, hq, hj, hk1,
    chs, t', cb, kb, pw, hC, s58, s208, hEk, hEp, ?_, ?_, ?_, h10, h11, h29, r28, r30, r26, r7, r20⟩
  · rw [h14, sq_limbs, ← hy]
  · rw [h13, sq_limbs, ← hy]
  · rw [h12]; bv_omega


/-- The stored power: after squaring 8, `frobenius_8(·, 1)`'s limbs. -/
theorem sq_eight {v : E} {y : Word × Word}
    (hy : y = Model.limbs ((List.range 7).foldl (fun v _ ↦ Model.squareE v) v)) :
    Model.eSquare y = Model.limbs (Model.frobenius8Rust v 1) := by
  rw [hy, ← sq_limbs]; rfl

/-- **The next power** (label 1226): `SqAt q (j + 1) 0` after power `j + 1 < 8`'s update stored. -/
theorem j_next (hX : X.Ok need) {r R' : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hMk : Masks X r M) {q j : Nat} (hq : q < 8) (hj1 : j + 1 < 8) {chs : List E} {t' : Model.TState}
    {cb kb pw : Hole} (hC : Co X M chs t' cb kb pw)
    (s58 : M.getMem (X.at_ 0x58) = BitVec.ofNat 64 (16 * (q + 1)))
    (s208 : M.getMem (X.at_ 0x208) = BitVec.ofNat 64 (8 * (q + 1)))
    (hEk : EListAtH M (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) (q + 1)).1.map Model.limbs))
    (hEp : EListAtH M (BitVec.ofNat 64 pw.addr)
      ((frobRow (coefAcc (chs.take 8) (chs.drop 8) q).2 j).map Model.limbs)) {y : Word × Word}
    (hy : y = Model.limbs ((List.range 7).foldl (fun v _ ↦ Model.squareE v)
      ((coefAcc (chs.take 8) (chs.drop 8) q).2.getD j 0))) :
    let M2 := (M.setMem (BitVec.ofNat 64 (pw.addr + 16 * j)) (Model.eSquare y).1).setMem
      (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) (Model.eSquare y).2
    JR X r R' cb q → R' .x10 = BitVec.ofNat 64 pw.addr + (BitVec.ofNat 64 (16 * j) + 16#64) →
      R' .x11 = BitVec.ofNat 64 pw.addr → R' .x29 = BitVec.ofNat 64 (16 * j) + 16#64 → R' .x12 = 8#64 →
      R' .x14 = M2.getMem (BitVec.ofNat 64 pw.addr + (BitVec.ofNat 64 (16 * j) + 16#64)) →
      R' .x13 = M2.getMem (BitVec.ofNat 64 pw.addr + (BitVec.ofNat 64 (16 * j) + 16#64) + 8#64) →
      SqAt X q (j + 1) 0 R' M2 := by
  intro M2 hJ h10 h11 h29 h12 h14 h13
  have e16 : BitVec.ofNat 64 (16 * j) + 16#64 = BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add]
  rw [e16] at h10 h29 h14 h13
  have hz := sq_eight hy
  have hJ' := hJ
  obtain ⟨r2, -, -, -, -, -, -, -, -, -, r7, r20, r26, r28, r30⟩ := hJ'
  obtain ⟨c1, c2, c3, hsl, c7, c8⟩ := j_keep hX hF hI hq (by omega) hC hEk hEp r2
  simp only [← hz] at c1 c2 c3 hsl c7 c8
  have hlen := pre_length hC.1.1
  have hpl := (coefAcc_len (chs.take 8) (chs.drop 8) q).2
  simp only [List.length_drop, hlen] at hpl
  have hfl : ((frobRow (coefAcc (chs.take 8) (chs.drop 8) q).2 (j + 1)).map Model.limbs).length = 8 := by
    simp only [List.length_map, frobRow, List.length_append, List.length_take, List.length_drop, hpl]; omega
  obtain ⟨e0, e1⟩ := c8.2 (j + 1) (by omega)
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero,
    List.getElem_map] at e0 e1
  have hfr : (frobRow (coefAcc (chs.take 8) (chs.drop 8) q).2 (j + 1))[j + 1]'(by simp at hfl; omega) =
      (coefAcc (chs.take 8) (chs.drop 8) q).2.getD (j + 1) 0 := by
    simp only [frobRow]
    rw [List.getElem_append_right (by simp only [List.length_map, List.length_take]; omega)]
    simp only [List.getElem_drop, List.length_map, List.length_take]
    rw [List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega
  have hpw1 := c3.2.2.2.1.2.2.2.2.1
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  refine ⟨c1, c2, masks_of hMk rfl rfl rfl rfl hJ hsl, hq, hj1, by omega, chs, t', cb, kb, pw, c3,
    (hsl _ (by omega)).trans s58, (hsl _ (by omega)).trans s208, c7, c8, ?_, ?_, h12, ?_, h11, h29, r28, r30, r26,
    r7, r20⟩
  · rw [h14, e0, hfr]; rfl
  · rw [h13, e1, hfr]; rfl
  · rw [h10, ← BitVec.ofNat_add]

/-- **The next row** (label 412): `CoefAt (q + 1)` after row `q`'s eighth power stored, `q + 1 < 8`. -/
theorem j_coef (hX : X.Ok need) {r R' : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hMk : Masks X r M) {q : Nat} (hq1 : q + 1 < 8) {chs : List E} {t' : Model.TState}
    {cb kb pw : Hole} (hC : Co X M chs t' cb kb pw)
    (s58 : M.getMem (X.at_ 0x58) = BitVec.ofNat 64 (16 * (q + 1)))
    (s208 : M.getMem (X.at_ 0x208) = BitVec.ofNat 64 (8 * (q + 1)))
    (hEk : EListAtH M (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) (q + 1)).1.map Model.limbs))
    (hEp : EListAtH M (BitVec.ofNat 64 pw.addr)
      ((frobRow (coefAcc (chs.take 8) (chs.drop 8) q).2 7).map Model.limbs)) {y : Word × Word}
    (hy : y = Model.limbs ((List.range 7).foldl (fun v _ ↦ Model.squareE v)
      ((coefAcc (chs.take 8) (chs.drop 8) q).2.getD 7 0))) :
    let M2 := (M.setMem (BitVec.ofNat 64 (pw.addr + 16 * 7)) (Model.eSquare y).1).setMem
      (BitVec.ofNat 64 (pw.addr + 16 * 7) + 8#64) (Model.eSquare y).2
    JR X r R' cb q → R' .x12 = M2.getMem (X.sp + 88#64) → R' .x6 = M2.getMem (X.sp + 384#64) →
      R' .x13 = M2.getMem (X.sp + 392#64) → CoefAt X (q + 1) R' M2 := by
  intro M2 hJ h12 h6 h13
  have hz := sq_eight hy
  have hJ' := hJ
  obtain ⟨r2, -, -, -, -, -, -, -, -, -, -, -, r26, -, r30⟩ := hJ'
  obtain ⟨c1, c2, c3, hsl, c7, c8⟩ := j_keep hX hF hI (by omega) (by omega) hC hEk hEp r2
  simp only [← hz] at c1 c2 c3 hsl c7 c8
  have hlen := pre_length hC.1.1
  rw [frobRow_eight (by omega) hlen] at c8
  refine ⟨c1, c2, masks_of hMk rfl rfl rfl rfl hJ hsl, hq1, chs, t', cb, kb, pw, c3, r26, ?_, r30, ?_, ?_,
    (hsl _ (by omega)).trans s208, c7, c8⟩
  · rw [h12]; exact (hsl 0x58 (by omega)).trans s58
  · rw [h6]; exact (hsl 0x180 (by omega)).trans hMk.2.2.2.1
  · rw [h13]; exact (hsl 0x188 (by omega)).trans hMk.2.2.2.2.1

/-- **The coefficients done** (label 1343): `CoefDone` after row 7's eighth power stored. -/
theorem j_done (hX : X.Ok need) {r R' : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hMk : Masks X r M) {chs : List E} {t' : Model.TState}
    {cb kb pw : Hole} (hC : Co X M chs t' cb kb pw)
    (s208 : M.getMem (X.at_ 0x208) = BitVec.ofNat 64 (8 * (7 + 1)))
    (hEk : EListAtH M (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) (7 + 1)).1.map Model.limbs))
    (hEp : EListAtH M (BitVec.ofNat 64 pw.addr)
      ((frobRow (coefAcc (chs.take 8) (chs.drop 8) 7).2 7).map Model.limbs)) {y : Word × Word}
    (hy : y = Model.limbs ((List.range 7).foldl (fun v _ ↦ Model.squareE v)
      ((coefAcc (chs.take 8) (chs.drop 8) 7).2.getD 7 0))) :
    let M2 := (M.setMem (BitVec.ofNat 64 (pw.addr + 16 * 7)) (Model.eSquare y).1).setMem
      (BitVec.ofNat 64 (pw.addr + 16 * 7) + 8#64) (Model.eSquare y).2
    JR X r R' cb 7 → R' .x11 = BitVec.ofNat 64 pw.addr → CoefDone X R' M2 := by
  intro M2 hJ h11
  have hz := sq_eight hy
  have hJ' := hJ
  obtain ⟨r2, -, -, -, -, -, -, -, -, -, -, r20, r26, -, -⟩ := hJ'
  obtain ⟨c1, c2, c3, hsl, c7, c8⟩ := j_keep hX hF hI (by omega) (by omega) hC hEk hEp r2
  simp only [← hz] at c1 c2 c3 hsl c7 c8
  have hlen := pre_length hC.1.1
  rw [frobRow_eight (by omega) hlen] at c8
  exact ⟨c1, c2, masks_of hMk rfl rfl rfl rfl hJ hsl, chs, t', cb, kb, pw, c3, (hsl _ (by omega)).trans s208, c7, c8,
    h11, r26, r20⟩

end

/-- Bit 63 of a word under the mask `0xaaaa..`, which keeps it. -/
theorem aaaa_shr63 (x : BitVec 64) : (x &&& 0xaaaaaaaaaaaaaaaa#64) >>> 63 = x >>> 63 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  interval_cases i <;> simp

set_option hygiene false in
/-- The window, alignment and code side goals of the accesses to `pw[j]` and `pw[j + 1]` (`hWM`, `hcM`, `hA0`,
`hA1`, `hB0`, `hB1`). -/
local macro "jw" : tactic => `(tactic| first
  | ((with_reducible refine WindowsH.noCodeAt (hX.win.after ?_) (hWM.heap ?_ ?_) (by decide)) <;>
      (try simp only [MachineState.code_setMem]) <;>
      (first | exact hcM | (rw [hA0]; omega) | (rw [hA1]; omega)))
  | ((with_reducible refine hWM.heap ?_ ?_) <;>
      (first | (rw [hA0]; omega) | (rw [hA1]; omega) | (rw [hB0]; omega) | (rw [hB1]; omega)))
  | (rw [hA0]; omega)
  | (rw [hA1]; omega)
  | (rw [hB0]; omega)
  | (rw [hB1]; omega))

set_option rv_sym.heap true in
/-- **Part J**: from `SqAt q j k` at label 1226 to `SqAt q j (k + 1)`, `SqAt q (j + 1) 0` (both at label 1226),
`CoefAt (q + 1)` at label 412 or `CoefDone` at label 1343. -/
theorem partJ {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hX : X.Ok need) {q j k : Nat}
    (hkI : ∀ r M, SqAt X q j (k + 1) r M → At X p i Q rest 2452 r M)
    (hkJ : ∀ r M, SqAt X q (j + 1) 0 r M → At X p i Q rest 2452 r M)
    (hkC : ∀ r M, CoefAt X (q + 1) r M → At X p i Q rest 824 r M)
    (hkD : ∀ r M, CoefDone X r M → At X p i Q rest 2686 r M) {R : Reg → Word} {M : MachineState}
    (hS : SqAt X q j k R M) : At X p i Q rest 2452 R M := by
  obtain ⟨hF, hI, hMk, hq, hj, hk, chs, t', cb, kb, pw, hC, s58, s208, hEk, hEp, h14, h13, h12, h10, h11, h29,
    h28, h30, h26, h7, h20⟩ := hS
  obtain ⟨y, hy⟩ : ∃ y, y = Model.limbs ((List.range k).foldl (fun v _ ↦ Model.squareE v)
      ((coefAcc (chs.take 8) (chs.drop 8) q).2.getD j 0)) := ⟨_, rfl⟩
  rw [← hy] at h14 h13
  obtain ⟨-, -, -, -, -, -, -, -, -, h8, h9, h18, h19, h22, h23, h24, h25, h27⟩ := id hMk
  have hR := And.intro hF.2.2.1 (And.intro h14 (And.intro h13 (And.intro h12 (And.intro h10 (And.intro h11
    (And.intro h29 (And.intro h28 (And.intro h30 (And.intro h26 (And.intro h7 (And.intro h20 (And.intro h9
    (And.intro h18 (And.intro h19 (And.intro h24 h25)))))))))))))))
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hX.win.after hcM
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hlay := X.env.layout
  have hwf := hX.win.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, hpsz, hp8, hplo, hphi, -⟩ := id hC.2.2.2.1
  have hpv : (BitVec.ofNat 64 pw.addr).toNat = pw.addr := by rw [BitVec.toNat_ofNat]; omega
  have hA0 : (BitVec.ofNat 64 (pw.addr + 16 * j)).toNat = pw.addr + 16 * j := by rw [BitVec.toNat_ofNat]; omega
  have hA1 : (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64).toNat = pw.addr + 16 * j + 8 := by
    rw [BitVec.toNat_add, hA0, BitVec.toNat_ofNat]; omega
  have g88 : ∀ v1 v2 : Word, ((M.setMem (BitVec.ofNat 64 (pw.addr + 16 * j)) v1).setMem
      (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) v2).getMem (X.sp + 88#64) = BitVec.ofNat 64 (16 * (q + 1)) := by
    intro v1 v2
    have e := at_toNat hX (o := 0x58) (by omega)
    have := (slot_sk hX (o := 0x58) (by omega)).1
    rw [get_ne (by rw [hA1]; exact fun h => by simp only [Ctx.at_] at e; omega),
      get_ne (by rw [hA0]; exact fun h => by simp only [Ctx.at_] at e; omega)]
    exact s58
  have hkA' : k + 1 < 8 → ∀ R' : Reg → Word, JR X R R' cb q → R' .x10 = BitVec.ofNat 64 (pw.addr + 16 * j) →
      R' .x11 = BitVec.ofNat 64 pw.addr → R' .x29 = BitVec.ofNat 64 (16 * j) → R' .x14 = (Model.eSquare y).1 →
      R' .x13 = (Model.eSquare y).2 → R' .x12 = BitVec.ofNat 64 (8 - k) + 18446744073709551615#64 →
      At X p i Q rest 2452 R' M := fun hk1 R' hJ a b c d e f =>
    hkI _ _ (j_sq hX hF hI hMk hq hj hk1 hC s58 s208 hEk hEp hy hJ a b c d e f)
  have hkB' : k = 7 → j + 1 < 8 → ∀ R' : Reg → Word, JR X R R' cb q →
      R' .x10 = BitVec.ofNat 64 pw.addr + (BitVec.ofNat 64 (16 * j) + 16#64) →
      R' .x11 = BitVec.ofNat 64 pw.addr → R' .x29 = BitVec.ofNat 64 (16 * j) + 16#64 → R' .x12 = 8#64 →
      R' .x14 = ((M.setMem (BitVec.ofNat 64 (pw.addr + 16 * j)) (Model.eSquare y).1).setMem
        (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) (Model.eSquare y).2).getMem
        (BitVec.ofNat 64 pw.addr + (BitVec.ofNat 64 (16 * j) + 16#64)) →
      R' .x13 = ((M.setMem (BitVec.ofNat 64 (pw.addr + 16 * j)) (Model.eSquare y).1).setMem
        (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) (Model.eSquare y).2).getMem
        (BitVec.ofNat 64 pw.addr + (BitVec.ofNat 64 (16 * j) + 16#64) + 8#64) →
      At X p i Q rest 2452 R' ((M.setMem (BitVec.ofNat 64 (pw.addr + 16 * j)) (Model.eSquare y).1).setMem
        (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) (Model.eSquare y).2) := fun hk7 hj1 R' hJ a b c d e f => by
    subst hk7; exact hkJ _ _ (j_next hX hF hI hMk hq hj1 hC s58 s208 hEk hEp hy hJ a b c d e f)
  have hkC' : k = 7 → j = 7 → q + 1 < 8 → ∀ R' : Reg → Word, JR X R R' cb q →
      R' .x12 = ((M.setMem (BitVec.ofNat 64 (pw.addr + 16 * j)) (Model.eSquare y).1).setMem
        (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) (Model.eSquare y).2).getMem (X.sp + 88#64) →
      R' .x6 = ((M.setMem (BitVec.ofNat 64 (pw.addr + 16 * j)) (Model.eSquare y).1).setMem
        (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) (Model.eSquare y).2).getMem (X.sp + 384#64) →
      R' .x13 = ((M.setMem (BitVec.ofNat 64 (pw.addr + 16 * j)) (Model.eSquare y).1).setMem
        (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) (Model.eSquare y).2).getMem (X.sp + 392#64) →
      At X p i Q rest 824 R' ((M.setMem (BitVec.ofNat 64 (pw.addr + 16 * j)) (Model.eSquare y).1).setMem
        (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) (Model.eSquare y).2) := fun hk7 hj7 hq1 R' hJ a b c => by
    subst hk7 hj7; exact hkC _ _ (j_coef hX hF hI hMk hq1 hC s58 s208 hEk hEp hy hJ a b c)
  have hkD' : k = 7 → j = 7 → q = 7 → ∀ R' : Reg → Word, JR X R R' cb q →
      R' .x11 = BitVec.ofNat 64 pw.addr →
      At X p i Q rest 2686 R' ((M.setMem (BitVec.ofNat 64 (pw.addr + 16 * j)) (Model.eSquare y).1).setMem
        (BitVec.ofNat 64 (pw.addr + 16 * j) + 8#64) (Model.eSquare y).2) := fun hk7 hj7 hq7 R' hJ a => by
    subst hk7 hj7 hq7; exact hkD _ _ (j_done hX hF hI hMk hC s208 hEk hEp hy hJ a)
  clear hkI hkJ hkC hkD hF hI hMk hC hEk hEp hy s58 s208
  unfold At
  rv_introT hR
  rv_symTH hp stop [2584] with [hn]
  have eH : (sprU (y.2 >>> 32 &&& 0xffffffff#64) ^^^ sprU (y.1 >>> 32 &&& 0xffffffff#64)) &&&
      0x5555555555555555#64 =
      (sprU (y.1 >>> 32 &&& 0xffffffff#64) ^^^ sprU (y.2 >>> 32 &&& 0xffffffff#64)) &&& 0x5555555555555555#64 := by
    ac_rfl
  refine total_upd .x15 (v := (sprU (y.1 >>> 32 &&& 0xffffffff#64) ^^^
      sprU (y.2 >>> 32 &&& 0xffffffff#64)) &&& 0x5555555555555555#64) (by rv_mem; rw [← eH]; rfl) ?_
  refine total_upd .x5 (v := ((sprU (y.1 >>> 32 &&& 0xffffffff#64) ^^^
      sprU (y.2 >>> 32 &&& 0xffffffff#64)) &&& 0x5555555555555555#64) >>> 61) (by rv_mem; rw [← eH]; rfl) ?_
  refine total_upd .x6 (v := ((sprU (y.1 >>> 32 &&& 0xffffffff#64) ^^^
      sprU (y.2 >>> 32 &&& 0xffffffff#64)) &&& 0x5555555555555555#64) >>> 60) (by rv_mem; rw [← eH]; rfl) ?_
  refine total_upd .x14 (v := sprU (y.1 &&& 0xffffffff#64)) (by rv_mem; rfl) ?_
  refine total_upd .x13 (v := sprU (y.2 &&& 0xffffffff#64)) (by rv_mem; rfl) ?_
  refine total_upd .x16 (v := sprU (y.2 >>> 32 &&& 0xffffffff#64)) (by rv_mem; rfl) ?_
  rv_symTH hp stop [2642] with [hn]
  refine total_upd .x14 (v := (Model.eSquare y).1) (by rv_mem; rw [eSquare_fst]; simp only; ac_rfl) ?_
  refine total_upd .x13 (v := (Model.eSquare y).2) (by rv_mem; rw [eSquare_snd]; simp only [aaaa_shr63]; ac_rfl) ?_
  rv_symTH hp stop [2452, 2444, 824, 2686] with [hn]
  all_goals try jw
  · -- the next squaring
    refine hkA' (by bv_omega) _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (rv_mem; rfl)
  · -- the next power: `pw[j + 1]` loaded (labels 1222 to 1225)
    have hk7 : k = 7 := by bv_omega
    have hj1 : j + 1 < 8 := by bv_omega
    have hB0 : (BitVec.ofNat 64 pw.addr + (BitVec.ofNat 64 (16 * j) + 16#64)).toNat = pw.addr + 16 * j + 16 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hB1 : (BitVec.ofNat 64 pw.addr + (BitVec.ofNat 64 (16 * j) + 16#64) + 8#64).toNat =
        pw.addr + 16 * j + 24 := by
      rw [BitVec.toNat_add, hB0, BitVec.toNat_ofNat]; omega
    rv_symTH hp stop [2452] with [hn]
    all_goals try jw
    refine hkB' hk7 hj1 _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (rv_mem; rfl)
  · -- the next row
    have hq1 : q + 1 < 8 := by rw [g88] at hc; bv_omega
    refine hkC' (by bv_omega) (by bv_omega) hq1 _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩ ?_ ?_ ?_
    all_goals (rv_mem; rfl)
  · -- the coefficients done
    have hq7 : q = 7 := by rw [g88] at hc; bv_omega
    refine hkD' (by bv_omega) (by bv_omega) hq7 _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩ ?_
    all_goals (rv_mem; rfl)

end Rv64mc.ProofF.RingSwitch2
