module

public import NativeRustcVmArm.Keccak.WordsHash.Blocks
public import NativeRustcVmArm.Keccak.HashPair
public import NativeRustcVm.Keccak.Words
public import Bridge.NativeRustcVmArm.Code.Vm.Keccak256WordsOfHashWords.Names
public import Bridge.NativeRustcVmArm.Code.Vm.KeccakF.Names

/-!
# `keccak256_words::<hash_words's closure>` meets its contract

`keccak256WordsHash_spec`: given `keccak_f`'s contract, the function, specialised to 8 words,
runs `b0` (X30 and X19 saved, the padded block's state `NativeRustcVm.Keccak.eightState` laid out
in the frame, `keccak_f` called on it), then `b1` (the first four lanes stored at `out`, X30 and
X19 restored, return): `hashWords` of the words at `out` (`NativeRustcVm.Keccak.hashWords_eight`).
-/

namespace NativeRustcVmArm.WordsHash

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model LeanVM.Semantics
open NativeRustcArm.KeccakF (WordAt wordAt_write wordAt_of_eq same_region load_of_wordAt)
open NativeRustcVmArm.Keccak (load_wordAt bytesAt_of_same not_inRange_of_apart)
open NativeRustcVmArm.HashPairRun (bv_sub_toNat addr_eq)
open Vm.Keccak256WordsOfHashWords

@[expose] public section

/-- The frame's base: 224 bytes below the entry's SP. -/
def frame (m0 : MachineData) : BitVec 64 := m0.regs.SP.toBitVec - BitVec.ofNat 64 224

end

public section

/-- A model word from the arch's `WordAt` of its bits. -/
theorem wordAt_of_bits {d : DataMem} {a : BitVec 64} {x : UInt64}
    (h : WordAt d a x.toBitVec) : NativeRustcVm.WordAt d a x := by
  have := Hasher.wordBytes_ofBitVec x.toBitVec
  rw [UInt64.ofBitVec_toBitVec] at this
  unfold WordAt at h
  rw [← this] at h
  exact h

variable [Host]

/-- **`keccak256_words::<hash_words's closure>` meets its contract.** -/
theorem _root_.NativeRustcVmArm.keccak256WordsHash_spec {k : Nat}
    (hp : Placed Vm.Keccak256WordsOfHashWords.code k)
    (hkf : Spec (Labels.label NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.Keccak256WordsOfHashWords.entryLabel)
      Keccak256WordsHashPre Keccak256WordsHashPost := by
  intro m0 hpre
  obtain ⟨hstk, hrc, hmw, hnw, hmo, hno, hapw, hapo, hapor⟩ := hpre
  rw [show Labels.label NativeRustcVmArm.Vm.Keccak256WordsOfHashWords.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label entry_at]
  have hK : keccak256WordsStack = 624 := rfl
  have hK4 : keccakFStack = 400 := rfl
  obtain ⟨hal, hle, hsm⟩ := hstk
  rw [hK] at hle hsm hapw hapo
  obtain ⟨hrcw, hrcnw, hrcap⟩ := hrc
  rw [hK] at hrcap
  have hSlt := m0.regs.SP.toNat_lt
  have hle' : 624 ≤ m0.regs.SP.toBitVec.toNat := hle
  have hF : (frame m0).toNat = m0.regs.SP.toNat - 224 := bv_sub_toNat (by omega)
  have hB : (stackBelow m0 624).toNat = m0.regs.SP.toNat - 624 := bv_sub_toNat hle
  have hfm : ∀ d : DataMem, Kept m0.dmem d → Mapped d (frame m0) 224 := fun d hk i hi => by
    rw [addr_eq (b := stackBelow m0 624) (j := 400 + i) (by rw [hF, hB]; omega)
      (by rw [hF]; omega)]
    exact hk _ (hsm _ (by omega))
  have hfnw : NoWrap (frame m0) 224 := by unfold NoWrap; omega
  have hfal : (frame m0).toNat % 16 = 0 := by rw [hF]; omega
  have hwF : Apart m0.regs.X1.toBitVec 64 (frame m0) 224 := by
    unfold Apart at hapw ⊢; rw [hB] at hapw; rw [hF]; omega
  have hoF : Apart (frame m0) 224 m0.regs.X0.toBitVec 32 := by
    unfold Apart at hapo ⊢; rw [hB] at hapo; rw [hF]; omega
  have hrcF : Apart rcAddr 192 (frame m0) 224 := by
    unfold Apart at hrcap ⊢; rw [hB] at hrcap; rw [hF]; omega
  -- `b0`
  let envA := Env.ofMachine m0 [(m0.regs.X1.toBitVec, 64), (frame m0, 224)]
  have hwfA : envA.WF :=
    Env.wf_of ⟨⟨hmw, hnw⟩, ⟨hfm _ fun _ h => h, hfnw⟩, trivial⟩ (List.pairwise_pair.mpr hwF)
  have hmA : Match envA startA m0 :=
    match_ofMachine ⟨rfl, fun h => absurd h (by native_decide), rfl, fun _ => hfal, trivial⟩
      (by
        show _ = frame m0 + BitVec.ofInt 64 224
        simp only [frame]
        exact (BitVec.sub_add_cancel _ _).symm)
      ⟨by simp [Sym.eval]; rfl, trivial⟩ trivial trivial trivial
  have hb1A : envA.regions[1]? = some (frame m0, 224) := rfl
  refine exec_then (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b0 hwfA hmA
    fun st3 hm3 hpc3 => ?_
  have hsame3 : SameOutside m0.dmem st3.data.dmem (InRange (frame m0) 224) :=
    same_region hm3 hwfA hb1A (by native_decide)
  have hk3 : Kept m0.dmem st3.data.dmem := hm3.kept hwfA
  have hsp3 : st3.data.regs.SP.toBitVec = frame m0 := hm3.sp.trans (by simp [Sym.eval, envA])
  have hx0 : st3.data.regs.X0.toBitVec = frame m0 + BitVec.ofNat 64 8 :=
    (hm3.regs .X0 _ rfl).trans (by simp [Sym.eval, envA])
  have hx19 : st3.data.regs.X19 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm3.regs .X19 _ rfl)
  have hsb : st3.data.regs.SP.toBitVec - BitVec.ofNat 64 400 = stackBelow m0 624 := by
    apply BitVec.eq_of_toNat_eq
    rw [hsp3, bv_sub_toNat (by rw [hF]; omega), hF, hB]
    omega
  have hsb' : stackBelow st3.data keccakFStack = stackBelow m0 624 := hK4 ▸ hsb
  have h8 : (frame m0 + BitVec.ofNat 64 8).toNat = (frame m0).toNat + 8 :=
    toNat_add_ofNat _ _ (by omega)
  -- the round constants, untouched by `b0`
  have hrc3 : NativeRustcVm.WordsAt st3.data.dmem rcAddr LeanVM.Parameters.keccakRC :=
    bytesAt_of_same hsame3 hrcw fun i hi => not_inRange_of_apart hrcnw hfnw hrcF (by
      have : (LeanVM.Parameters.keccakRC.flatMap NativeRustcVm.wordBytes).length = 192 :=
        Keccak.length_rcBytes
      omega)
  have hpre : KeccakFPre st3.data := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨hrc3, hrcnw, ?_⟩, ?_, ?_, ?_, ?_⟩
    · show st3.data.regs.SP.toBitVec.toNat % 16 = 0
      rw [hsp3, hF]; omega
    · show keccakFStack ≤ st3.data.regs.SP.toBitVec.toNat
      rw [hsp3, hF, hK4]; omega
    · rw [hK4]
      intro i hi
      rw [hsb]
      exact hk3 _ (hsm i (by omega))
    · rw [hsb', hK4]; unfold Apart at hrcap ⊢; omega
    · rw [hx0]
      intro i hi
      rw [addr_add]
      exact hfm _ hk3 _ (by omega)
    · unfold NoWrap; rw [hx0, h8]; omega
    · rw [hx0, hsb', hK4]; unfold Apart; rw [h8, hB, hF]; omega
    · rw [hx0]; unfold Apart at hrcF ⊢; rw [h8]; omega
  refine call_then hpc3 hkf hpre fun st4 hpc4 hpost => ?_
  obtain ⟨hw4, hsame4, hsaved4⟩ := hpost
  have hsame4' : SameOutside st3.data.dmem st4.data.dmem (fun p =>
      InRange (frame m0 + BitVec.ofNat 64 8) 200 p ∨ InRange (stackBelow m0 624) 400 p) := by
    have := hsame4
    simp only [hx0, hK4] at this
    rwa [show stackBelow st3.data 400 = stackBelow m0 624 from hsb] at this
  -- the bytes `keccak_f` keeps: those of the frame from its byte 208 on, and those outside the
  -- function's stack
  have hout4 : ∀ p : BitVec 64, (frame m0).toNat + 208 ≤ p.toNat ∨ m0.regs.SP.toNat ≤ p.toNat ∨
      p.toNat < m0.regs.SP.toNat - 624 → st4.data.dmem.get? p = st3.data.dmem.get? p := by
    intro p hp
    refine hsame4' p fun h => ?_
    rcases h with h | h
    · rw [inRange_iff (by rw [h8]; omega), h8] at h
      rw [hF] at hp h
      omega
    · rw [inRange_iff (by rw [hB]; omega), hB] at h
      rw [hF] at hp
      omega
  have hk4 : Kept m0.dmem st4.data.dmem := fun p h => hsaved4.2.2 p (hk3 p h)
  -- `b1`
  let envB := Env.ofMachine st4.data [(frame m0, 224), (m0.regs.X0.toBitVec, 32)]
  have hwfB : envB.WF := Env.wf_of ⟨⟨hfm _ hk4, hfnw⟩, ⟨fun i hi => hk4 _ (hmo i hi), hno⟩,
    trivial⟩ (List.pairwise_pair.mpr hoF)
  have hsp4 : st4.data.regs.SP.toBitVec = frame m0 := by rw [hsaved4.2.1]; exact hsp3
  have hx19' : st4.data.regs.X19 = m0.regs.X0 := (hsaved4.1 .X19 rfl).trans hx19
  have hmB : Match envB startB st4.data :=
    match_ofMachine ⟨rfl, fun _ => hfal, rfl, fun h => absurd h (by native_decide), trivial⟩
      (by rw [hsp4]; simp [Sym.eval])
      ⟨by show (st4.data.regs.getXReg .X19).toBitVec = _; rw [show st4.data.regs.getXReg .X19 =
        st4.data.regs.X19 from rfl, hx19']; simp [Sym.eval], trivial⟩
      trivial trivial trivial
  have hpc4' : st4.pc = Host.addrOf (k + b1Offset) := by
    rw [hpc4, Nat.add_assoc, b0_next]
  have hb0B : envB.regions[0]? = some (frame m0, 224) := rfl
  have hb1B : envB.regions[1]? = some (m0.regs.X0.toBitVec, 32) := rfl
  -- a word of the frame from its byte 208 on, kept by `keccak_f`
  have hkeep : ∀ {o : Nat} {w : BitVec 64}, 208 ≤ o → o + 8 ≤ 224 →
      WordAt st3.data.dmem (frame m0 + BitVec.ofNat 64 o) w →
      WordAt st4.data.dmem (frame m0 + BitVec.ofNat 64 o) w := fun {o} {w} ho ho' h i hi => by
    simp only [List.length_map, List.length_range] at hi
    refine (hout4 _ (.inl ?_)).trans (h i (by simpa using hi))
    rw [addr_add, toNat_add_ofNat _ _ (by omega)]
    omega
  refine exec_at (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b1 hwfB hpc4' hmB
    fun st5 hm5 hpc5 => .done _ ⟨?_, ?_, ?_, ?_⟩
  · -- X30 restored from the frame
    have hw30 : WordAt st4.data.dmem (frame m0 + BitVec.ofNat 64 208) m0.regs.X30.toBitVec :=
      hkeep (by native_decide) (by native_decide) (wordAt_of_eq (wordAt_write hm3 hb1A (by native_decide) rfl) rfl)
    have hx30 : st5.data.regs.X30 = m0.regs.X30 := by
      apply UInt64.toBitVec_inj.mp
      rw [show st5.data.regs.X30 = st5.data.regs.getXReg .X30 from rfl, hm5.regs .X30 _ rfl]
      exact load_of_wordAt (r := 0) hw30
    simp only [PcOk] at hpc5
    rw [hpc5, retOf, retOf, hx30]
  · -- the digest
    intro w hl hW
    have hA3 : NativeRustcVm.WordsAt st3.data.dmem (frame m0 + BitVec.ofNat 64 8)
        (NativeRustcVm.Keccak.eightState w hl).toList := by
      match w, hl, hW with
      | [a0, a1, a2, a3, a4, a5, a6, a7], hl, hW =>
        refine NativeRustcVm.wordsAt_iff.mpr fun i hi => ?_
        simp only [NativeRustcVm.Keccak.eightState, NativeRustcVm.Keccak.eightLanes,
          Vector.toList_mk, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil] at hi ⊢
        refine wordAt_of_bits ?_
        rw [addr_add]
        interval_cases i
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 0) (by native_decide) rfl)
            (load_wordAt (o := 8 * 0) (hW.getElem (i := 0) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 1) (by native_decide) rfl)
            (load_wordAt (o := 8 * 1) (hW.getElem (i := 1) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 2) (by native_decide) rfl)
            (load_wordAt (o := 8 * 2) (hW.getElem (i := 2) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 3) (by native_decide) rfl)
            (load_wordAt (o := 8 * 3) (hW.getElem (i := 3) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 4) (by native_decide) rfl)
            (load_wordAt (o := 8 * 4) (hW.getElem (i := 4) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 5) (by native_decide) rfl)
            (load_wordAt (o := 8 * 5) (hW.getElem (i := 5) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 6) (by native_decide) rfl)
            (load_wordAt (o := 8 * 6) (hW.getElem (i := 6) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 7) (by native_decide) rfl)
            (load_wordAt (o := 8 * 7) (hW.getElem (i := 7) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 8) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 9) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 10) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 11) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 12) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 13) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 14) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 15) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 16) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 17) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 18) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 19) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 20) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 21) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 22) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 23) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 8 + 8 * 24) (by native_decide) rfl) rfl
    have hA4 : NativeRustcVm.WordsAt st4.data.dmem (frame m0 + BitVec.ofNat 64 8)
        (keccakF1600 (NativeRustcVm.Keccak.eightState w hl)).toList := by
      have := hw4 _ (by rw [hx0]; exact hA3)
      rwa [hx0] at this
    rw [NativeRustcVm.Keccak.hashWords_eight w hl]
    refine NativeRustcVm.wordsAt_iff.mpr fun i hi => ?_
    have hi4 : i < 4 := by simp at hi; omega
    rw [List.getElem_take]
    interval_cases i
    · have ha := hA4.getElem (i := 0) (by simp)
      rw [addr_add] at ha
      exact wordAt_of_bits (wordAt_of_eq (wordAt_write hm5 hb1B (o := 8 * 0) (by native_decide) rfl)
        (load_wordAt (env := envB) (r := 0) (o := 8 + 8 * 0) ha))
    · have ha := hA4.getElem (i := 1) (by simp)
      rw [addr_add] at ha
      exact wordAt_of_bits (wordAt_of_eq (wordAt_write hm5 hb1B (o := 8 * 1) (by native_decide) rfl)
        (load_wordAt (env := envB) (r := 0) (o := 8 + 8 * 1) ha))
    · have ha := hA4.getElem (i := 2) (by simp)
      rw [addr_add] at ha
      exact wordAt_of_bits (wordAt_of_eq (wordAt_write hm5 hb1B (o := 8 * 2) (by native_decide) rfl)
        (load_wordAt (env := envB) (r := 0) (o := 8 + 8 * 2) ha))
    · have ha := hA4.getElem (i := 3) (by simp)
      rw [addr_add] at ha
      exact wordAt_of_bits (wordAt_of_eq (wordAt_write hm5 hb1B (o := 8 * 3) (by native_decide) rfl)
        (load_wordAt (env := envB) (r := 0) (o := 8 + 8 * 3) ha))
  · intro p hp
    have hpo : ¬ InRange m0.regs.X0.toBitVec 32 p := fun h => hp (.inl h)
    have hps : ¬ InRange (stackBelow m0 keccak256WordsStack) keccak256WordsStack p :=
      fun h => hp (.inr h)
    rw [hK, inRange_iff (by rw [hB]; omega), hB] at hps
    have h5 : st5.data.dmem.get? p = st4.data.dmem.get? p :=
      same_region hm5 hwfB hb1B (by native_decide) p hpo
    refine h5.trans ((hout4 p (by omega)).trans (hsame3 p ?_))
    rw [inRange_iff hfnw, hF]
    omega
  · refine ⟨fun r hr => ?_, ?_, fun p h => hm5.kept hwfB p (hk4 p h)⟩
    · by_cases hr19 : r = .X19
      · subst hr19
        have hw19 : WordAt st4.data.dmem (frame m0 + BitVec.ofNat 64 216)
            m0.regs.X19.toBitVec :=
          hkeep (by native_decide) (by native_decide) (wordAt_of_eq (wordAt_write hm3 hb1A (by native_decide) rfl) rfl)
        apply UInt64.toBitVec_inj.mp
        rw [hm5.regs .X19 _ rfl]
        exact load_of_wordAt (r := 0) hw19
      · cases r <;> first
          | exact absurd hr (by native_decide)
          | exact absurd rfl hr19
          | exact (Match.reg_eq hmB hm5 rfl rfl).trans ((hsaved4.1 _ hr).trans
              (Match.reg_eq hmA hm3 rfl rfl))
    · apply UInt64.toBitVec_inj.mp
      rw [hm5.sp]
      show frame m0 + BitVec.ofInt 64 224 = _
      simp only [frame]
      exact BitVec.sub_add_cancel _ _

end

end NativeRustcVmArm.WordsHash
