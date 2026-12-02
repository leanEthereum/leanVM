/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PX

  **V-X of `verify_layer`** (`GX`, labels 857 to 1092): one iteration of the embedding loop, instance weight `i` for
  `1 ≤ i < 15`. Per power `b` from 1 to 22 the code masks the power's copy with `(0 <u (1 << i & c_b)) - 1`, `c_b`
  the complement of power `b`'s column (`Consts`, or one derived by an `addi`): `mask_eq` turns each term into the
  power or `0` by bit `i` of `c_b`, and `wi_eq` gives the Model's weight in the same terms (`weight_limbs`,
  `eSum_filter_fst`, `bit_iff`; the powers 0 and 23 drop out for `1 ≤ i < 15`). The weight's two words stored, to the
  next iteration or to label 1093 (`x_mk`). The transcript is kept by T's announced `TranscriptAtH.keep` (`TrKeepT`).

  ## Main definitions

  * `WX` (the iteration's write set)

  ## Main results

  * `two_pow_and_eq_zero`, `mask_eq`, `eSum_filter_fst`, `tb0`, `tb23`, `wi_eq`, `x_mk`, `gX_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PY

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto

theorem two_pow_and_eq_zero (k c : Nat) : (2 ^ k &&& c = 0) ↔ c.testBit k = false := by
  constructor
  · intro h
    have := congrArg (Nat.testBit · k) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases e : k = j
    · subst e; simp [h]
    · simp [e]

/-- **A weight's mask term**: power `P` where bit `i` of the column's complement `c` is clear, `0` where set. -/
theorem mask_eq {c i : Nat} (hc : c < 2 ^ 16) (hi : i < 16) (P : Word) :
    (BinOp.ult.eval 0#64 (1#64 <<< (BitVec.ofNat 64 i &&& 63#64).toNat &&& BitVec.ofNat 64 c) +
      18446744073709551615#64) &&& P = if (!c.testBit i) = true then P else 0#64 := by
  have hm : (BitVec.ofNat 64 i &&& 63#64).toNat = i := by interval_cases i <;> rfl
  have hx : (1#64 <<< i &&& BitVec.ofNat 64 c).toNat = 2 ^ i &&& c := by
    rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  rw [hm]
  simp only [BinOp.eval]
  by_cases ht : c.testBit i = true
  · have hne : ¬ (2 ^ i &&& c = 0) := fun h => by
      rw [(two_pow_and_eq_zero i c).1 h] at ht; exact absurd ht (by decide)
    have hu : BitVec.ult 0#64 (1#64 <<< i &&& BitVec.ofNat 64 c) = true := by
      rw [BitVec.ult, hx]; simp; omega
    simp [hu, ht]
  · have he : 2 ^ i &&& c = 0 := (two_pow_and_eq_zero i c).2 (by simpa using ht)
    have hu : BitVec.ult 0#64 (1#64 <<< i &&& BitVec.ofNat 64 c) = false := by
      rw [BitVec.ult, hx, he]; simp
    have h1 : (18446744073709551615#64 : Word) = BitVec.allOnes 64 := by decide
    simp only [hu, Bool.false_eq_true, ite_false]
    simp [ht]
    rw [h1, BitVec.allOnes_and]

/-- An `eSum` of the selected elements' limbs, one limb: the exclusive or over the list with `0` for the others. -/
theorem eSum_filter_fst (l : List Nat) (p : Nat → Bool) (f : Nat → Model.Limbs) (acc : Model.Limbs) :
    ((l.filter p).map f).foldl Model.eAdd acc =
      (l.foldl (fun a b => a ^^^ (if p b = true then (f b).1 else 0#64)) acc.1,
        l.foldl (fun a b => a ^^^ (if p b = true then (f b).2 else 0#64)) acc.2) := by
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih =>
    by_cases hp : p x = true
    · simp only [List.filter_cons, hp, ite_true, List.map_cons, List.foldl_cons]
      rw [ih]; rfl
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false, List.foldl_cons, BitVec.xor_zero]
      exact ih acc

theorem tb0 {i : Nat} (h1 : 1 ≤ i) (h16 : i < 16) : Nat.testBit 0xfffe i = true := by
  interval_cases i <;> decide

theorem tb23 {i : Nat} (h15 : i < 15) : Nat.testBit 0x7fff i = true := by
  interval_cases i <;> decide

/-- **Instance weight `i`'s limbs** for `1 ≤ i < 15`: per power `b` from 1 to 22, the power where bit `i` of its
column's complement is clear. -/
theorem wi_eq (s : E) {i : Nat} (h1 : 1 ≤ i) (h15 : i < 15) : Model.limbs ((Model.instanceWeightsRust s).getD i 0) =
    ((if (!(Nat.testBit 0x3d08 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 1 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0x3017 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 2 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0xe482 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 3 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0x50cd i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 4 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0xd5bd i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 5 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0xc02d i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 6 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0xa6cd i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 7 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0x9fec i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 8 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0x1d2b i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 9 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0xc082 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 10 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0x6499 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 11 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0x8005 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 12 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0xa6b5 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 13 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0x8e60 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 14 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0x6dbe i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 15 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0x52c9 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 16 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0xdbe1 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 17 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0xcb9d i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 18 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0xaa59 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 19 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0x9945 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 20 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0xd775 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 21 0)).1 else 0#64) ^^^
      (if (!(Nat.testBit 0xcf60 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 22 0)).1 else 0#64),
    (if (!(Nat.testBit 0x3d08 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 1 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0x3017 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 2 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0xe482 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 3 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0x50cd i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 4 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0xd5bd i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 5 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0xc02d i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 6 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0xa6cd i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 7 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0x9fec i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 8 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0x1d2b i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 9 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0xc082 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 10 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0x6499 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 11 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0x8005 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 12 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0xa6b5 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 13 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0x8e60 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 14 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0x6dbe i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 15 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0x52c9 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 16 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0xdbe1 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 17 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0xcb9d i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 18 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0xaa59 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 19 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0x9945 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 20 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0xd775 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 21 0)).2 else 0#64) ^^^
      (if (!(Nat.testBit 0xcf60 i)) = true then (Model.limbs ((Model.instancePowersRust s).getD 22 0)).2 else 0#64))
    := by
  rw [weight_limbs s (by omega), Model.eSum, List.map_map, eSum_filter_fst]
  simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil, Model.eZero]
  simp (disch := omega) only [bit_iff]
  simp only [Function.comp_apply, embedCompTable, List.getD_cons_succ, List.getD_cons_zero, tb0 h1 (by omega),
    tb23 h15, Bool.not_true, Bool.false_eq_true, ite_false, BitVec.xor_zero, BitVec.zero_xor]

/-- The stores of one embedding iteration: the masks' spills (frame words from `sp + 0x240` below `sp + 0x268`) and
weight `i`'s two words in `mu`'s buffer. -/
def WX (V : Ent) (mptr : Word) (i : Nat) (a : Word) : Prop :=
  (V.sp.toNat + 0x240 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x268) ∨
    (mptr.toNat + 16 * i ≤ a.toNat ∧ a.toNat < mptr.toNat + 16 * i + 16)

/-- **The next embedding iteration's state, or label 1093's**, from label 857's facts at `i`, the iteration's
stores (`WX`) and weight `i`'s two words. -/
theorem x_mk (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 t2 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole}
    {s : E} {mptr : Word} {b : Hole} {r r' : Reg → Word} {M M' : MachineState} {i : Nat}
    (hB : Base V (bP ++ [b]) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) r M)
    (hTr : Tr V (bP ++ [b]) t2 M) (hPr : Prod V product t1 pcap pptr bP M) (hPC : PC V product t1)
    (hSm : Samp t1 s t2) (hMu : Mu0 V s mptr [b] M) (hba : b.addr = mptr.toNat) (hbs : b.size = alignSize 256)
    (hi : i < 15) (hEL : EListAt M mptr (((Model.instanceWeightsRust s).take i).map Model.limbs))
    (hcp : Copies V s copies857 M) (hcs : Consts V M)
    (s40 : M.getMem (V.sl 0x40) = V.tr) (s48 : M.getMem (V.sl 0x48) = V.res)
    (s60 : M.getMem (V.sl 0x60) = V.ca) (s50 : M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap)
    (s58 : M.getMem (V.sl 0x58) = pptr) (s238 : M.getMem (V.sl 0x238) = 47#64)
    (hF : FrameW (WX V mptr i) M M') (hc : M'.code = M.code)
    (w0 : M'.getMem (mptr + BitVec.ofNat 64 (16 * i)) = (Model.limbs ((Model.instanceWeightsRust s).getD i 0)).1)
    (w1 : M'.getMem (mptr + BitVec.ofNat 64 (16 * i + 8)) =
      (Model.limbs ((Model.instanceWeightsRust s).getD i 0)).2)
    (h2 : r' .x2 = V.sp) (h1 : r' .x1 = BitVec.ofNat 64 (i + 1))
    (h20 : r' .x20 = mptr + BitVec.ofNat 64 (16 * (i + 1) + 8)) :
    (i + 1 < 15 → C857 V (i + 1) r' M') ∧ (i + 1 = 15 → C1093 V r' M') := by
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hsl := hO.pre.2.stackLimit_ge
  have hbm : b ∈ bP ++ [b] := by simp
  have hob := own_block hO hB.2.2.2.2.2 hbm
  have hal := Drop.VecVecForm.le_alignSize 256
  have hmn := mptr.isLt
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have hW2 : FrameW (W2W V b) M M' := hF.mono fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (by simp only [Hole.Mem, Hole.stop]; omega)
  have hsk : ∀ off, off < 0x4e0 → (off + 8 ≤ 0x240 ∨ 0x268 ≤ off) →
      M'.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho h => by
    have t : (V.sl off).toNat = _ := sl_toNat hO ho
    exact hF _ fun hw => by
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · omega
  have hsv : Saved V M' := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega)]; exact hB.2.1 k hk
  have hwf := hO.pre.2.winFacts
  unfold WinFacts at hwf
  have hS : V.env.Static M' := EnvH.static_frameW hB.2.2.2.1 hF fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨hB', hEB⟩ := own_keep hO hB hbm hW2 hS hc hsv h2
  have hnd := hB.2.2.2.2.2.2.1
  obtain ⟨⟨s30, s28, hbuf, hm8, hmlt, s8, s10⟩, s38⟩ := hMu
  have hl16 := weights_length s
  have hTr' := tr_own hTK hO hTr hB.2.2.2.2.2 hbm hW2
  have hPr' : Prod V product t1 pcap pptr bP M' := ⟨hPr.1, hPr.2.1, hEB hPr.2.2 fun d hd =>
    ⟨List.mem_append_left _ hd, fun e => by subst e; simp [List.nodup_append] at hnd; exact hnd.2 _ hd rfl⟩⟩
  have hMu' : Mu0 V s mptr [b] M' :=
    ⟨⟨(hsk _ (by decide) (by decide)).trans s30, (hsk _ (by decide) (by decide)).trans s28, hbuf, hm8, hmlt,
      (hsk _ (by decide) (by decide)).trans s8, (hsk _ (by decide) (by decide)).trans s10⟩,
      (hsk _ (by decide) (by decide)).trans s38⟩
  have hEL' : EListAt M' mptr (((Model.instanceWeightsRust s).take (i + 1)).map Model.limbs) := by
    refine ⟨by simp only [List.length_map, List.length_take, hl16, Layouts.E.byteSize]; omega, fun k hk => ?_⟩
    simp only [List.length_map, List.length_take, hl16] at hk
    simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, List.getElem_take,
      BitVec.add_zero]
    by_cases hki : k < i
    · obtain ⟨e0, e1⟩ := hEL.2 k (by simp [hl16]; omega)
      simp only [Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, List.getElem_take,
        BitVec.add_zero] at e0 e1
      refine ⟨(hF _ fun hw => ?_).trans e0, (hF _ fun hw => ?_).trans e1⟩ <;>
      · simp only [WX, BitVec.toNat_add, BitVec.toNat_ofNat] at hw
        rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · obtain rfl : k = i := by omega
      rw [← List.getD_eq_getElem _ 0 (by omega), BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact ⟨w0, w1⟩
  have hcp' : Copies V s copies857 M' := fun q hq => by
    have := hcp q hq
    have hq1 : q.1 + 8 ≤ 0x240 := by
      revert hq; generalize q = q'; revert q'; decide
    rw [hsk _ (by omega) (.inl hq1)]; exact this
  have hcs' : Consts V M' := fun q hq => by
    have hq1 : q.1 + 8 ≤ 0x240 := by
      revert hq; generalize q = q'; revert q'; decide
    rw [hsk _ (by omega) (.inl hq1)]; exact hcs q hq
  refine ⟨fun hlt => ⟨product, t1, pcap, pptr, bP, s, t2, mptr, [b], by omega, hlt, hB', hTr', hPr', hPC, hSm, hMu',
    h1, h20, hEL', hcp', hcs', (hsk _ (by decide) (by decide)).trans s40, (hsk _ (by decide) (by decide)).trans s48,
    (hsk _ (by decide) (by decide)).trans s60, (hsk _ (by decide) (by decide)).trans s50,
    (hsk _ (by decide) (by decide)).trans s58, (hsk _ (by decide) (by decide)).trans s238⟩, fun he => ⟨product, t1,
      pcap, pptr, bP, s, t2, mptr, [b],
    hB', hTr', hPr', hPC, hSm, hMu', by rw [h20, show 16 * (i + 1) + 8 = 16 * 15 + 8 by omega],
    by rw [← he]; exact hEL', hcp', (hsk _ (by decide) (by decide)).trans s40,
      (hsk _ (by decide) (by decide)).trans s48,
    (hsk _ (by decide) (by decide)).trans s60, (hsk _ (by decide) (by decide)).trans s50,
    (hsk _ (by decide) (by decide)).trans s58, (hsk _ (by decide) (by decide)).trans s238⟩⟩

set_option hygiene false in
/-- One weight's limb: the masks' constants and the copies' words read, each mask turned into the power or `0`,
then the Model's weight (`wi_eq`) and the exclusive or reordered. -/
macro "wx_tac" : tactic => `(tactic| (
  simp only [k208, k200, k192, k184, k176, k168, k160, k152, k144, k136, k128, k120, k112, k104]
  simp only [c24, c32, c376, c384, c392, c400, c408, c416, c424, c432, c440, c448, c472, c480, c488, c496, c504, c512,
    c536, c544, c552, c560, c216, c224, c232, c240, c248, c256, c264, c272, c280, c288, c296, c304, c312, c320, c328,
    c336, c344, c352, c360, c368, c456, c464, c520, c528]
  simp only [BitVec.ofNat_add_ofNat, Nat.reduceAdd]
  simp (disch := first | decide | omega) only [mask_eq]
  rw [wi_eq s hi1 hi15]
  generalize (Model.limbs ((Model.instancePowersRust s).getD 1 0)).1 = p1_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 1 0)).2 = p1_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 2 0)).1 = p2_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 2 0)).2 = p2_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 3 0)).1 = p3_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 3 0)).2 = p3_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 4 0)).1 = p4_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 4 0)).2 = p4_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 5 0)).1 = p5_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 5 0)).2 = p5_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 6 0)).1 = p6_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 6 0)).2 = p6_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 7 0)).1 = p7_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 7 0)).2 = p7_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 8 0)).1 = p8_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 8 0)).2 = p8_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 9 0)).1 = p9_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 9 0)).2 = p9_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 10 0)).1 = p10_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 10 0)).2 = p10_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 11 0)).1 = p11_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 11 0)).2 = p11_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 12 0)).1 = p12_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 12 0)).2 = p12_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 13 0)).1 = p13_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 13 0)).2 = p13_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 14 0)).1 = p14_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 14 0)).2 = p14_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 15 0)).1 = p15_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 15 0)).2 = p15_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 16 0)).1 = p16_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 16 0)).2 = p16_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 17 0)).1 = p17_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 17 0)).2 = p17_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 18 0)).1 = p18_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 18 0)).2 = p18_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 19 0)).1 = p19_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 19 0)).2 = p19_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 20 0)).1 = p20_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 20 0)).2 = p20_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 21 0)).1 = p21_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 21 0)).2 = p21_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 22 0)).1 = p22_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 22 0)).2 = p22_2 at *
  ac_rfl))

set_option maxHeartbeats 710000 in
-- one executor run: 236 instructions on two paths, then two weight limbs of 22 masked powers each
set_option rv_sym.heap true in
/-- **V-X** (`GX`, labels 857 to 1092), from T's announced `TranscriptAtH.keep`. -/
theorem gX_of (hTK : TrKeepT) : GX := by
  intro V L need i r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, hi1, hi15, hB, hTr, hPr, hPC, hSm, hMu, h1, h20, hEL, hcp,
    hcs, s40, s48, s60, s50, s58, s238⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hMu' := hMu
  obtain ⟨⟨-, -, hbuf, hm8, hmlt, -, -⟩, -⟩ := hMu'
  obtain ⟨-, b, rfl, hba, hbs⟩ :
      0 < 256 ∧ ∃ b : Hole, bM = [b] ∧ b.addr = mptr.toNat ∧ b.size = alignSize 256 :=
    hbuf.resolve_left fun h => by simp at h
  have hob := own_block hO hB.2.2.2.2.2 (b := b) (by simp)
  have hal2 := Drop.VecVecForm.le_alignSize 256
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have hmn := mptr.isLt
  have hA0 : mptr + BitVec.ofNat 64 (16 * i + 8) + 18446744073709551608#64 = mptr + BitVec.ofNat 64 (16 * i) := by
    rw [← BitVec.ofNat_add_ofNat, BitVec.add_assoc, BitVec.add_assoc,
      show (BitVec.ofNat 64 8 + 18446744073709551608#64 : Word) = 0#64 from rfl, BitVec.add_zero]
  have e0 : (mptr + BitVec.ofNat 64 (16 * i)).toNat = mptr.toNat + 16 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : (mptr + BitVec.ofNat 64 (16 * i + 8)).toNat = mptr.toNat + 16 * i + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hR := And.intro hB.1 (And.intro h1 h20)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1714, 2186] with [hL]
  · rw [hA0]; exact hW.heap (by omega) (by omega)
  · rw [hA0]; exact hW.noCodeAt_of_code (by simp only [MachineState.code_setMem]) (hW.heap (by omega) (by omega))
      (by decide)
  · exact hW.heap (by omega) (by omega)
  · exact hW.noCodeAt_of_code (by simp only [MachineState.code_setMem]) (hW.heap (by omega) (by omega)) (by decide)
  all_goals
    have c24 : M.getMem (V.sp + 24#64) = (Model.limbs ((Model.instancePowersRust s).getD 23 0)).2 :=
      hcp (24, 23, true) (by decide)
    have c32 : M.getMem (V.sp + 32#64) = (Model.limbs ((Model.instancePowersRust s).getD 23 0)).1 :=
      hcp (32, 23, false) (by decide)
    have c376 : M.getMem (V.sp + 376#64) = (Model.limbs ((Model.instancePowersRust s).getD 22 0)).2 :=
      hcp (376, 22, true) (by decide)
    have c384 : M.getMem (V.sp + 384#64) = (Model.limbs ((Model.instancePowersRust s).getD 22 0)).1 :=
      hcp (384, 22, false) (by decide)
    have c392 : M.getMem (V.sp + 392#64) = (Model.limbs ((Model.instancePowersRust s).getD 14 0)).2 :=
      hcp (392, 14, true) (by decide)
    have c400 : M.getMem (V.sp + 400#64) = (Model.limbs ((Model.instancePowersRust s).getD 14 0)).1 :=
      hcp (400, 14, false) (by decide)
    have c408 : M.getMem (V.sp + 408#64) = (Model.limbs ((Model.instancePowersRust s).getD 10 0)).2 :=
      hcp (408, 10, true) (by decide)
    have c416 : M.getMem (V.sp + 416#64) = (Model.limbs ((Model.instancePowersRust s).getD 10 0)).1 :=
      hcp (416, 10, false) (by decide)
    have c424 : M.getMem (V.sp + 424#64) = (Model.limbs ((Model.instancePowersRust s).getD 8 0)).2 :=
      hcp (424, 8, true) (by decide)
    have c432 : M.getMem (V.sp + 432#64) = (Model.limbs ((Model.instancePowersRust s).getD 8 0)).1 :=
      hcp (432, 8, false) (by decide)
    have c440 : M.getMem (V.sp + 440#64) = (Model.limbs ((Model.instancePowersRust s).getD 3 0)).2 :=
      hcp (440, 3, true) (by decide)
    have c448 : M.getMem (V.sp + 448#64) = (Model.limbs ((Model.instancePowersRust s).getD 3 0)).1 :=
      hcp (448, 3, false) (by decide)
    have c472 : M.getMem (V.sp + 472#64) = (Model.limbs ((Model.instancePowersRust s).getD 15 0)).2 :=
      hcp (472, 15, true) (by decide)
    have c480 : M.getMem (V.sp + 480#64) = (Model.limbs ((Model.instancePowersRust s).getD 11 0)).2 :=
      hcp (480, 11, true) (by decide)
    have c488 : M.getMem (V.sp + 488#64) = (Model.limbs ((Model.instancePowersRust s).getD 15 0)).1 :=
      hcp (488, 15, false) (by decide)
    have c496 : M.getMem (V.sp + 496#64) = (Model.limbs ((Model.instancePowersRust s).getD 9 0)).2 :=
      hcp (496, 9, true) (by decide)
    have c504 : M.getMem (V.sp + 504#64) = (Model.limbs ((Model.instancePowersRust s).getD 11 0)).1 :=
      hcp (504, 11, false) (by decide)
    have c512 : M.getMem (V.sp + 512#64) = (Model.limbs ((Model.instancePowersRust s).getD 9 0)).1 :=
      hcp (512, 9, false) (by decide)
    have c536 : M.getMem (V.sp + 536#64) = (Model.limbs ((Model.instancePowersRust s).getD 2 0)).2 :=
      hcp (536, 2, true) (by decide)
    have c544 : M.getMem (V.sp + 544#64) = (Model.limbs ((Model.instancePowersRust s).getD 1 0)).2 :=
      hcp (544, 1, true) (by decide)
    have c552 : M.getMem (V.sp + 552#64) = (Model.limbs ((Model.instancePowersRust s).getD 2 0)).1 :=
      hcp (552, 2, false) (by decide)
    have c560 : M.getMem (V.sp + 560#64) = (Model.limbs ((Model.instancePowersRust s).getD 1 0)).1 :=
      hcp (560, 1, false) (by decide)
    have c216 : M.getMem (V.sp + 216#64) = (Model.limbs ((Model.instancePowersRust s).getD 21 0)).2 :=
      hcp (216, 21, true) (by decide)
    have c224 : M.getMem (V.sp + 224#64) = (Model.limbs ((Model.instancePowersRust s).getD 21 0)).1 :=
      hcp (224, 21, false) (by decide)
    have c232 : M.getMem (V.sp + 232#64) = (Model.limbs ((Model.instancePowersRust s).getD 20 0)).2 :=
      hcp (232, 20, true) (by decide)
    have c240 : M.getMem (V.sp + 240#64) = (Model.limbs ((Model.instancePowersRust s).getD 20 0)).1 :=
      hcp (240, 20, false) (by decide)
    have c248 : M.getMem (V.sp + 248#64) = (Model.limbs ((Model.instancePowersRust s).getD 19 0)).2 :=
      hcp (248, 19, true) (by decide)
    have c256 : M.getMem (V.sp + 256#64) = (Model.limbs ((Model.instancePowersRust s).getD 19 0)).1 :=
      hcp (256, 19, false) (by decide)
    have c264 : M.getMem (V.sp + 264#64) = (Model.limbs ((Model.instancePowersRust s).getD 18 0)).2 :=
      hcp (264, 18, true) (by decide)
    have c272 : M.getMem (V.sp + 272#64) = (Model.limbs ((Model.instancePowersRust s).getD 18 0)).1 :=
      hcp (272, 18, false) (by decide)
    have c280 : M.getMem (V.sp + 280#64) = (Model.limbs ((Model.instancePowersRust s).getD 17 0)).2 :=
      hcp (280, 17, true) (by decide)
    have c288 : M.getMem (V.sp + 288#64) = (Model.limbs ((Model.instancePowersRust s).getD 17 0)).1 :=
      hcp (288, 17, false) (by decide)
    have c296 : M.getMem (V.sp + 296#64) = (Model.limbs ((Model.instancePowersRust s).getD 13 0)).2 :=
      hcp (296, 13, true) (by decide)
    have c304 : M.getMem (V.sp + 304#64) = (Model.limbs ((Model.instancePowersRust s).getD 13 0)).1 :=
      hcp (304, 13, false) (by decide)
    have c312 : M.getMem (V.sp + 312#64) = (Model.limbs ((Model.instancePowersRust s).getD 12 0)).2 :=
      hcp (312, 12, true) (by decide)
    have c320 : M.getMem (V.sp + 320#64) = (Model.limbs ((Model.instancePowersRust s).getD 12 0)).1 :=
      hcp (320, 12, false) (by decide)
    have c328 : M.getMem (V.sp + 328#64) = (Model.limbs ((Model.instancePowersRust s).getD 7 0)).2 :=
      hcp (328, 7, true) (by decide)
    have c336 : M.getMem (V.sp + 336#64) = (Model.limbs ((Model.instancePowersRust s).getD 7 0)).1 :=
      hcp (336, 7, false) (by decide)
    have c344 : M.getMem (V.sp + 344#64) = (Model.limbs ((Model.instancePowersRust s).getD 6 0)).2 :=
      hcp (344, 6, true) (by decide)
    have c352 : M.getMem (V.sp + 352#64) = (Model.limbs ((Model.instancePowersRust s).getD 6 0)).1 :=
      hcp (352, 6, false) (by decide)
    have c360 : M.getMem (V.sp + 360#64) = (Model.limbs ((Model.instancePowersRust s).getD 5 0)).2 :=
      hcp (360, 5, true) (by decide)
    have c368 : M.getMem (V.sp + 368#64) = (Model.limbs ((Model.instancePowersRust s).getD 5 0)).1 :=
      hcp (368, 5, false) (by decide)
    have c456 : M.getMem (V.sp + 456#64) = (Model.limbs ((Model.instancePowersRust s).getD 4 0)).2 :=
      hcp (456, 4, true) (by decide)
    have c464 : M.getMem (V.sp + 464#64) = (Model.limbs ((Model.instancePowersRust s).getD 4 0)).1 :=
      hcp (464, 4, false) (by decide)
    have c520 : M.getMem (V.sp + 520#64) = (Model.limbs ((Model.instancePowersRust s).getD 16 0)).2 :=
      hcp (520, 16, true) (by decide)
    have c528 : M.getMem (V.sp + 528#64) = (Model.limbs ((Model.instancePowersRust s).getD 16 0)).1 :=
      hcp (528, 16, false) (by decide)
    have k208 : M.getMem (V.sp + 208#64) = BitVec.ofNat 64 54717 := hcs (208, 54717) (by decide)
    have k200 : M.getMem (V.sp + 200#64) = BitVec.ofNat 64 52125 := hcs (200, 52125) (by decide)
    have k192 : M.getMem (V.sp + 192#64) = BitVec.ofNat 64 49197 := hcs (192, 49197) (by decide)
    have k184 : M.getMem (V.sp + 184#64) = BitVec.ofNat 64 42677 := hcs (184, 42677) (by decide)
    have k176 : M.getMem (V.sp + 176#64) = BitVec.ofNat 64 39237 := hcs (176, 39237) (by decide)
    have k168 : M.getMem (V.sp + 168#64) = BitVec.ofNat 64 20685 := hcs (168, 20685) (by decide)
    have k160 : M.getMem (V.sp + 160#64) = BitVec.ofNat 64 15624 := hcs (160, 15624) (by decide)
    have k152 : M.getMem (V.sp + 152#64) = BitVec.ofNat 64 12311 := hcs (152, 12311) (by decide)
    have k144 : M.getMem (V.sp + 144#64) = BitVec.ofNat 64 58498 := hcs (144, 58498) (by decide)
    have k136 : M.getMem (V.sp + 136#64) = BitVec.ofNat 64 7467 := hcs (136, 7467) (by decide)
    have k128 : M.getMem (V.sp + 128#64) = BitVec.ofNat 64 25753 := hcs (128, 25753) (by decide)
    have k120 : M.getMem (V.sp + 120#64) = BitVec.ofNat 64 32773 := hcs (120, 32773) (by decide)
    have k112 : M.getMem (V.sp + 112#64) = BitVec.ofNat 64 36448 := hcs (112, 36448) (by decide)
    have k104 : M.getMem (V.sp + 104#64) = BitVec.ofNat 64 28094 := hcs (104, 28094) (by decide)
    have hX1 : mptr + BitVec.ofNat 64 (16 * i + 8) + 18446744073709551608#64 ≠
        mptr + BitVec.ofNat 64 (16 * i + 8) := fun e => by
      rw [hA0] at e; have := congrArg BitVec.toNat e; rw [e0, e8] at this; omega
    have hX2 : ∀ c, c < 0x4e0 → V.sp + BitVec.ofNat 64 c ≠ mptr + BitVec.ofNat 64 (16 * i + 8) := fun c hc e => by
      have t : (V.sp + BitVec.ofNat 64 c).toNat = _ := sl_toNat hO hc
      rw [e, e8] at t; omega
    have hX3 : ∀ c, c < 0x4e0 → V.sp + BitVec.ofNat 64 c ≠
        mptr + BitVec.ofNat 64 (16 * i + 8) + 18446744073709551608#64 := fun c hc e => by
      have t : (V.sp + BitVec.ofNat 64 c).toNat = _ := sl_toNat hO hc
      rw [e, hA0, e0] at t; omega
    have h1' : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := BitVec.ofNat_add_ofNat ..
    have h20' : mptr + BitVec.ofNat 64 (16 * i + 8) + 16#64 = mptr + BitVec.ofNat 64 (16 * (i + 1) + 8) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 16 * i + 8 + 16 = 16 * (i + 1) + 8 by omega]
    have hxm : ∀ M', FrameW (WX V mptr i) M M' → M'.code = M.code →
        M'.getMem (mptr + BitVec.ofNat 64 (16 * i)) = (Model.limbs ((Model.instanceWeightsRust s).getD i 0)).1 →
        M'.getMem (mptr + BitVec.ofNat 64 (16 * i + 8)) = (Model.limbs ((Model.instanceWeightsRust s).getD i 0)).2 →
        ∀ r' : Reg → Word, r' .x2 = V.sp → r' .x1 = BitVec.ofNat 64 (i + 1) →
        r' .x20 = mptr + BitVec.ofNat 64 (16 * (i + 1) + 8) →
        (i + 1 < 15 → C857 V (i + 1) r' M') ∧ (i + 1 = 15 → C1093 V r' M') := fun M' hF hc w0 w1 r' h2 h1 h20 =>
      x_mk hTK hO hB hTr hPr hPC hSm hMu hba hbs hi15 hEL hcp hcs s40 s48 s60 s50 s58 s238 hF hc w0 w1 h2 h1 h20
    first
      | (have hlt : i + 1 < 15 := by
           by_contra h; exact hc (by rw [h1', show i + 1 = 15 by omega])
         refine hk1 _ _ hlt ((hxm _ ?_ ?_ ?_ ?_ _ rfl h1' h20').1 hlt))
      | (have he : i + 1 = 15 := by
           have := congrArg BitVec.toNat hc
           rw [h1', BitVec.toNat_ofNat] at this; simp at this; omega
         refine hk2 _ _ ((hxm _ ?_ ?_ ?_ ?_ _ rfl h1' h20').2 he))
    · rv_frameTH
    · simp only [MachineState.code_setMem]
    · rw [← hA0]
      simp (disch := first | exact hX1 | exact hX1.symm | (refine hX3 _ ?_; decide)) only
        [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
      wx_tac
    · simp only [MachineState.getMem_setMem_eq]
      wx_tac

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gX_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gX_of
