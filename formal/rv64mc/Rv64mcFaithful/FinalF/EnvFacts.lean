/-
  Rv64mcFaithful.FinalF.EnvFacts

  **The static-data facts `Main.closed_image` takes, at the faithful image's environment `envF`**, each proved by the
  kernel's evaluation of a check on the image (`kernel_eq`), as `Final/EnvFacts.lean` does for the legacy image. The
  words `ws` from `a` are in `envF.data` (`DataWords`) when `wordsCheck a ws` holds: walking the image's data from the
  index of `a`, each word has the next address and the next value of `ws`, below the allocator's static
  (`dataWords_of_check`). The starting index only makes the check cheap: the lemma needs no fact about where the
  image's words lie.

  ## Main definitions

  * `walkCheck`, `wordsCheck`

  ## Main results

  * `mem_of_check`, `dataWords_of_check`
  * one theorem per static-data hypothesis of `Main.closed_image`, named as it, in `EnvFacts`
  * `mainC_envF`: `main`'s contract `MainC` at `envF`, with no hypothesis
-/

import Rv64mcFaithful.FinalF.Env
import Rv64mcFaithful.ProofF.Main.ClosedImage

namespace Rv64mc.FinalF

open RiscvZkvm.Rv64 MachineChecked.RiscV.Lift Rv64mc.ProofF Rv64mc.ProofF.Shared Tools.ToLean
open Rv64mc.ProofF.BytecodeNew (tblW)

/-! ## Words of `envF.data` -/

/-- The words `ws` from `a` are the first words of `ps`, address and value, below the allocator's static. -/
def walkCheck : List (Word × Word) → Word → List Word → Bool
  | _, _, [] => true
  | [], _, _ :: _ => false
  | p :: ps, a, w :: ws =>
    p.1.toNat == a.toNat && p.2.toNat == w.toNat && decide (a.toNat < 0xa0002008) && walkCheck ps (a + 8#64) ws

theorem mem_of_walkCheck {l : List (Word × Word)} :
    ∀ {ps : List (Word × Word)} {a : Word} {ws : List Word}, (∀ p ∈ ps, p ∈ l) → walkCheck ps a ws = true →
      ∀ k (hk : k < ws.length),
        (a + BitVec.ofNat 64 (8 * k), ws[k]) ∈ l.filter fun p => decide (p.1.toNat < 0xa0002008)
  | _, _, [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _ :: _, _, h, _, _ => absurd h Bool.false_ne_true
  | p :: ps, a, w :: ws, hl, h, k, hk => by
    simp only [walkCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    cases k with
    | zero =>
      have e : p = (a, w) := Prod.ext (BitVec.eq_of_toNat_eq h1) (BitVec.eq_of_toNat_eq h2)
      have hm := (List.mem_filter (p := fun q : Word × Word => decide (q.1.toNat < 0xa0002008))).2
        ⟨hl p (List.mem_cons_self ..), by simpa [h1] using h3⟩
      rw [e] at hm
      simpa using hm
    | succ k =>
      have := mem_of_walkCheck (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h4 k (by simpa using hk)
      have e : a + 8#64 + BitVec.ofNat 64 (8 * k) = a + BitVec.ofNat 64 (8 * (k + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      simpa [e] using this

/-- Every word of `ws` from `a` is a static word of the image, found by walking the image's data from the index of
`a`. -/
noncomputable def wordsCheck (a : Word) (ws : List Word) : Bool :=
  walkCheck (GenF.image.data.drop ((a.toNat - 0xa0000000) / 8)) a ws

theorem dataWords_of_check {a : Word} {ws : List Word} (h : wordsCheck a ws = true) : DataWords envF a ws :=
  mem_of_walkCheck (fun _ hp => List.mem_of_mem_drop hp) h

theorem mem_of_check {a w : Word} (h : wordsCheck a [w] = true) : (a, w) ∈ envF.data := by
  simpa using dataWords_of_check h 0 (by simp)

/-- A word of `tblW a ws` is one of `ws` at its address. -/
theorem of_mem_tblW {a : Word} {ws : List Word} {q : Word × Word} (h : q ∈ tblW a ws) :
    ∃ k, ∃ hk : k < ws.length, q = (a + BitVec.ofNat 64 (8 * k), ws[k]) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 h
  simp only [tblW, List.length_mapIdx] at hk
  exact ⟨k, hk, by simp [tblW]⟩

namespace EnvFacts

open GenF.Verifier.Layout.BuildLayout (d_c8_14ca7de5_words d_c96_da3654e1_words
  d_c48_a47cc263_words d_c32_26fb1651_words d_c32_20f51232_words d_c32_f1efd351_words d_c216_55964384_words)

/-! ## Single words -/

kernel_eq htag0_check : wordsCheck 0xa0000fc0#64 [0x762d6d766e61656c#64] = true

theorem htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ envF.data := mem_of_check htag0_check

kernel_eq htag1_check : wordsCheck 0xa0000fc8#64 [0x31#64] = true

theorem htag1 : (0xa0000fc8#64, 0x31#64) ∈ envF.data := mem_of_check htag1_check

kernel_eq hd2_check : wordsCheck 0xa0000330#64 [0x0249249249249249#64] = true

theorem hd2 : (0xa0000330#64, 0x0249249249249249#64) ∈ envF.data := mem_of_check hd2_check

kernel_eq hd8_check : wordsCheck 0xa0000348#64 [0x8888888888888888#64] = true

theorem hd8 : (0xa0000348#64, 0x8888888888888888#64) ∈ envF.data := mem_of_check hd8_check

kernel_eq hda_check : wordsCheck 0xa00003e0#64 [0xaaaaaaaaaaaaaaaa#64] = true

theorem hda : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ envF.data := mem_of_check hda_check

/-! ## Tables -/

kernel_eq hdata_check : (wordsCheck T.link.d_c192_f8e6964a.addr T.d_c192_f8e6964a_words &&
  (wordsCheck T.link.d_c200_f4afdee4.addr T.d_c200_f4afdee4_words &&
    wordsCheck T.link.d_c100_179d68cc.addr T.d_c100_179d68cc_words)) = true

theorem hdata : KeccakFData envF := by
  have h := hdata_check
  simp only [Bool.and_eq_true] at h
  exact ⟨dataWords_of_check h.1, dataWords_of_check h.2.1, dataWords_of_check h.2.2⟩

section
open Rv64mc.GenF.Verifier.Layout

kernel_eq hT_check : (wordsCheck Tables.link.d_c32_b0e6f25f.addr Tables.d_c32_b0e6f25f_words &&
  (wordsCheck Tables.link.d_c16_fd223b85.addr Tables.d_c16_fd223b85_words &&
  (wordsCheck Tables.link.d_c8_aae89fc0.addr Tables.d_c8_aae89fc0_words &&
  (wordsCheck Tables.link.d_c16_5ec0616d.addr Tables.d_c16_5ec0616d_words &&
  (wordsCheck Tables.link.d_c8_f13ee6ed.addr Tables.d_c8_f13ee6ed_words &&
  (wordsCheck Tables.link.d_c8_23d7f42b.addr Tables.d_c8_23d7f42b_words &&
  (wordsCheck Tables.link.d_c8_aae89fc0_1.addr Tables.d_c8_aae89fc0_1_words &&
  (wordsCheck FlushesArith.link.d_c16_493630ab.addr FlushesArith.d_c16_493630ab_words &&
  (wordsCheck FlushesArith.link.d_c16_1f281a4e.addr FlushesArith.d_c16_1f281a4e_words &&
  wordsCheck 0xa0000388#64 [0x0555555555555555#64]))))))))) = true

end

theorem hT : TablesData envF := by
  have h := hT_check
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨dataWords_of_check h1, dataWords_of_check h2, dataWords_of_check h3, dataWords_of_check h4,
    dataWords_of_check h5, dataWords_of_check h6, dataWords_of_check h7, dataWords_of_check h8,
    dataWords_of_check h9, mem_of_check h10⟩

kernel_eq dDB_check :
  wordsCheck GenF.Verifier.Layout.BuildLayout.link.d_c8_14ca7de5.addr d_c8_14ca7de5_words = true

theorem dDB : DataWords envF GenF.Verifier.Layout.BuildLayout.link.d_c8_14ca7de5.addr d_c8_14ca7de5_words :=
  dataWords_of_check dDB_check

kernel_eq dCC_check : wordsCheck GenF.Verifier.Layout.BuildLayout.link.d_c96_da3654e1.addr
  (d_c96_da3654e1_words GenF.Verifier.Layout.BuildLayout.link) = true

theorem dCC : DataWords envF GenF.Verifier.Layout.BuildLayout.link.d_c96_da3654e1.addr
    (d_c96_da3654e1_words GenF.Verifier.Layout.BuildLayout.link) :=
  dataWords_of_check dCC_check

kernel_eq dW_check :
  wordsCheck GenF.Verifier.Layout.BuildLayout.link.d_c48_a47cc263.addr d_c48_a47cc263_words = true

theorem dW : DataWords envF GenF.Verifier.Layout.BuildLayout.link.d_c48_a47cc263.addr d_c48_a47cc263_words :=
  dataWords_of_check dW_check

kernel_eq dDT_check : wordsCheck 0xa0000680#64 Layout.BuildLayout.dtW = true

theorem dDT : DataWords envF 0xa0000680#64 Layout.BuildLayout.dtW :=
  dataWords_of_check dDT_check

kernel_eq dC0_check :
  wordsCheck GenF.Verifier.Layout.BuildLayout.link.d_c32_26fb1651.addr d_c32_26fb1651_words = true

theorem dC0 : DataWords envF GenF.Verifier.Layout.BuildLayout.link.d_c32_26fb1651.addr d_c32_26fb1651_words :=
  dataWords_of_check dC0_check

kernel_eq dC3_check :
  wordsCheck GenF.Verifier.Layout.BuildLayout.link.d_c32_20f51232.addr d_c32_20f51232_words = true

theorem dC3 : DataWords envF GenF.Verifier.Layout.BuildLayout.link.d_c32_20f51232.addr d_c32_20f51232_words :=
  dataWords_of_check dC3_check

kernel_eq dC4_check :
  wordsCheck GenF.Verifier.Layout.BuildLayout.link.d_c32_f1efd351.addr d_c32_f1efd351_words = true

theorem dC4 : DataWords envF GenF.Verifier.Layout.BuildLayout.link.d_c32_f1efd351.addr d_c32_f1efd351_words :=
  dataWords_of_check dC4_check

kernel_eq dC5_check :
  wordsCheck GenF.Verifier.Layout.BuildLayout.link.d_c216_55964384.addr d_c216_55964384_words = true

theorem dC5 : DataWords envF GenF.Verifier.Layout.BuildLayout.link.d_c216_55964384.addr d_c216_55964384_words :=
  dataWords_of_check dC5_check

kernel_eq hd16_check : wordsCheck 0xa0000420#64 GenF.Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words = true

theorem hd16 : DataWords envF 0xa0000420#64 GenF.Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words :=
  dataWords_of_check hd16_check

kernel_eq hd96_check : wordsCheck 0xa00012b8#64 GenF.Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words = true

theorem hd96 : DataWords envF 0xa00012b8#64 GenF.Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words :=
  dataWords_of_check hd96_check

kernel_eq hdN_check : wordsCheck 0xa0000a08#64 GenF.Verifier.Bus.TableSumcheck.d_c48_401b839e_words = true

theorem hdN : DataWords envF 0xa0000a08#64 GenF.Verifier.Bus.TableSumcheck.d_c48_401b839e_words :=
  dataWords_of_check hdN_check

kernel_eq hlt_check :
  (wordsCheck Keccak.LinearTranspose.T.link.d_c200_f4afdee4.addr Keccak.LinearTranspose.T.d_c200_f4afdee4_words &&
  (wordsCheck Keccak.LinearTranspose.T.link.d_c100_179d68cc.addr Keccak.LinearTranspose.T.d_c100_179d68cc_words &&
  wordsCheck 0xa0000338#64 [0x3333333333333334#64])) = true

theorem hlt : Keccak.LinearTranspose.LtData envF := by
  have h := hlt_check
  simp only [Bool.and_eq_true] at h
  exact ⟨dataWords_of_check h.1, dataWords_of_check h.2.1, mem_of_check h.2.2⟩

section
open Keccak.VerifyLayer

kernel_eq hVD_check : (wordsCheck TV.link.d_c8_d403398f.addr TV.d_c8_d403398f_words &&
  (wordsCheck TV.link.d_c8_c68c9e46.addr TV.d_c8_c68c9e46_words &&
  (wordsCheck TV.link.d_c8_643ade9a.addr TV.d_c8_643ade9a_words &&
  (wordsCheck TV.link.d_c8_5a825392.addr TV.d_c8_5a825392_words &&
  (wordsCheck TV.link.d_c8_f070df58.addr TV.d_c8_f070df58_words &&
  (wordsCheck TV.link.d_c8_b6ddaff9.addr TV.d_c8_b6ddaff9_words &&
  (wordsCheck TV.link.d_c8_9f8f4f66.addr TV.d_c8_9f8f4f66_words &&
  (wordsCheck TV.link.d_c8_7de68d47.addr TV.d_c8_7de68d47_words &&
  (wordsCheck TV.link.d_c8_1367658d.addr TV.d_c8_1367658d_words &&
  (wordsCheck TV.link.d_c8_31a4ce0e.addr TV.d_c8_31a4ce0e_words &&
  (wordsCheck TV.link.d_c8_b6a62acd.addr TV.d_c8_b6a62acd_words &&
  (wordsCheck TV.link.d_c8_709dd58d.addr TV.d_c8_709dd58d_words &&
  (wordsCheck TV.link.d_c192_f8e6964a.addr TV.d_c192_f8e6964a_words &&
  (wordsCheck TV.link.d_c8_d6dfd6bc.addr TV.d_c8_d6dfd6bc_words &&
  wordsCheck TV.link.d_c264_44b8aa4d.addr TV.d_c264_44b8aa4d_words)))))))))))))) = true

theorem hVD : VlData envF := by
  have h := hVD_check
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨dataWords_of_check h1, dataWords_of_check h2, dataWords_of_check h3, dataWords_of_check h4,
    dataWords_of_check h5, dataWords_of_check h6, dataWords_of_check h7, dataWords_of_check h8,
    dataWords_of_check h9, dataWords_of_check h10, dataWords_of_check h11, dataWords_of_check h12,
    dataWords_of_check h13, dataWords_of_check h14, dataWords_of_check h15⟩

end

kernel_eq htabS_check : wordsCheck 0xa0000640#64 Whir.SampleQueries.tabW = true

theorem htabS : ∀ k (h : k < 9),
    (0xa0000640#64 + BitVec.ofNat 64 (8 * k), Whir.SampleQueries.tabW[k]) ∈ envF.data :=
  fun k h => dataWords_of_check htabS_check k h

kernel_eq htabM_check : wordsCheck 0xa0000600#64 Transcript.Merkle.tabW = true

theorem htabM : ∀ k (h : k < 9),
    (0xa0000600#64 + BitVec.ofNat 64 (8 * k), Transcript.Merkle.tabW[k]) ∈ envF.data :=
  fun k h => dataWords_of_check htabM_check k h

kernel_eq hcfg_check : (wordsCheck GenF.Verifier.Whir.DeriveConfig.link.d_c960_dba1010e.addr
  Whir.DeriveConfig.tableW && Whir.DeriveConfig.slices.all fun s => wordsCheck s.1 s.2) = true

theorem hcfg : ∀ q ∈ Whir.DeriveConfig.data, q ∈ envF.data := by
  have h := hcfg_check
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro q hq
  simp only [Whir.DeriveConfig.data, List.mem_append, List.mem_flatten, List.mem_map] at hq
  rcases hq with hq | ⟨_, ⟨s, hs, rfl⟩, hq⟩
  · obtain ⟨k, hk, rfl⟩ := of_mem_tblW hq
    exact dataWords_of_check h.1 k hk
  · obtain ⟨k, hk, rfl⟩ := of_mem_tblW hq
    exact dataWords_of_check (h.2 s hs) k hk

end EnvFacts

/-! ## `main`'s contract at `envF` -/

open EnvFacts in
/-- **`main` of the faithful image meets `MainC` at `envF`**, with the stack from `stackTopF` down to `stackLimitF`:
`Main.closed_image` with every one of its environment hypotheses proved of `envF` by a check on the image. Since
`envF` also meets `WindowsH` (`envF_windows`) and `Loaded` gives its static data (`envF_static`), this theorem having no
hypothesis is the witness that `closed_image`'s environment facts are satisfiable together. -/
theorem mainC_envF : Main.MainC envF (liftProg GenF.fns) GenF.Idx.Main needF :=
  Main.closed_image envF htag0 htag1 hdata envF_sl hd2 hd8 hda hT dDB dDT dCC dW dC0 dC3 dC4 dC5 hd16 hd96 hdN hlt
    hVD htabS htabM hcfg needF_ge

end Rv64mc.FinalF

/-- info: 'Rv64mc.FinalF.mainC_envF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.FinalF.mainC_envF
