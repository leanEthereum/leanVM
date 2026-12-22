module

public import NativeRustcVmX64.Keccak.WordsHash.Blocks
public import NativeRustcVmX64.Keccak.HashPair
public import NativeRustcVm.Keccak.Words
public import Bridge.NativeRustcVmX64.Code.Vm.Keccak256WordsOfHashWords.Names
public import Bridge.NativeRustcVmX64.Code.Vm.KeccakF.Names

/-!
# `keccak256_words::<hash_words's closure>` meets its contract (x86-64)

`keccak256WordsHash_spec`: given `keccak_f`'s contract, the function, specialised to 8 words,
runs `b0` (RBX pushed, the padded block's state `NativeRustcVm.Keccak.eightState` laid out in the
frame, `keccak_f` called on it), then `b1` (the first four lanes stored at `out`, RBX popped,
return): `hashWords` of the words at `out` (`NativeRustcVm.Keccak.hashWords_eight`).
-/

namespace NativeRustcVmX64.WordsHash

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model
open NativeRustcX64.KeccakF (wordAt_write wordAt_of_eq same_region load_of_wordAt)
open NativeRustcVmX64.Keccak (load_wordAt bytesAt_of_same not_inRange_of_apart wordAt_bits)
open NativeRustcVmX64.HashPairRun (bv_sub_toNat)
open Vm.Keccak256WordsOfHashWords

@[expose] public section

/-- The frame's base: 224 bytes below the entry's RSP. -/
def frame (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 224

end

public section

/-- A model word from the arch's `WordAt` of its bits. -/
theorem wordAt_of_bits {d : DataMem} {a : BitVec 64} {x : UInt64}
    (h : KeccakF.WordAt d a x.toBitVec) : NativeRustcVm.WordAt d a x := by
  have := Hasher.wordBytes_ofBitVec x.toBitVec
  rw [UInt64.ofBitVec_toBitVec] at this
  unfold KeccakF.WordAt at h
  rw [← this] at h
  exact h

variable [Host]

/-- **`keccak256_words::<hash_words's closure>` meets its contract.** -/
theorem keccak256WordsHash_spec {k : Nat} (hp : Placed Vm.Keccak256WordsOfHashWords.code k)
    (hkf : Spec (Labels.label NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.Keccak256WordsOfHashWords.entryLabel)
      Keccak256WordsHashPre Keccak256WordsHashPost := by
  intro m0 hpre
  obtain ⟨hstk, hrc, hmw, hnw, hmo, hno, hapw, hapo, hapor, hgot⟩ := hpre
  rw [show Labels.label NativeRustcVmX64.Vm.Keccak256WordsOfHashWords.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label entry_at]
  have hK : keccak256WordsStack = 704 := rfl
  have hK4 : keccakFStack = 480 := rfl
  obtain ⟨hle, hsnw, hsm⟩ := hstk
  rw [hK] at hle hsm hapw hapo
  obtain ⟨hrcw, hrcnw, hrcap⟩ := hrc
  rw [hK] at hrcap
  have hSlt := (rspOf m0).isLt
  have hF : (frame m0).toNat = (rspOf m0).toNat - 224 := bv_sub_toNat (by omega)
  have hB : (stackBelow m0 704).toNat = (rspOf m0).toNat - 704 := bv_sub_toNat hle
  have hFo : ∀ o, o < 232 → (frame m0 + BitVec.ofNat 64 o).toNat = (frame m0).toNat + o :=
    fun o ho => Hasher.toNat_add_ofNat' (by omega)
  have hfm : ∀ d : DataMem, Kept m0.dmem d → Mapped d (frame m0) 232 := fun d hk i hi => by
    have e : frame m0 + BitVec.ofNat 64 i = stackBelow m0 704 + BitVec.ofNat 64 (480 + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [hFo i hi, Hasher.toNat_add_ofNat' (by rw [hB]; omega), hF, hB]
      omega
    rw [e]
    exact hk _ (hsm _ (by omega))
  have hfnw : NoWrap (frame m0) 232 := by unfold NoWrap; omega
  have hapw' := hapw
  have hapo' := hapo
  have hrcap' := hrcap
  have hnw' := hnw
  have hno' := hno
  have hrcnw' := hrcnw
  simp only [Apart, NativeRustcVm.Apart, hB, NativeRustcX64.reg] at hapw' hapo' hrcap'
  simp only [NoWrap, NativeRustcVm.NoWrap, NativeRustcX64.reg] at hnw' hno' hrcnw'
  -- `b0`
  let retA := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  let envA := Env.ofMachine m0 [(reg m0 .rsi, 64), (frame m0, 232)] (fun _ => 0) retA
  have hwfA : envA.WF := Env.wf_of ⟨⟨hmw, hnw⟩, ⟨hfm _ fun _ h => h, hfnw⟩, trivial⟩ (by
    refine List.pairwise_pair.mpr ?_
    show Apart (reg m0 .rsi) 64 (frame m0) 232
    unfold Apart
    simp only [NativeRustcX64.reg]
    rw [hF]
    omega)
  have hrsp0 : rspOf m0 = frame m0 + BitVec.ofInt 64 224 := by
    unfold frame
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hmA : Match envA startA m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨(BitVec.add_zero _).symm.trans rfl, hrsp0, trivial⟩ trivial trivial trivial
  have hb0 := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hb0 run_b0 hwfA (fun _ _ => rfl) hmA fun st3 hm3 hpc3 => ?_
  have hb1A : envA.regions[1]? = some (frame m0, 232) := rfl
  have hsame3 : SameOutside m0.dmem st3.data.dmem (InRange (frame m0) 224) :=
    same_region hm3 hwfA hb1A (by native_decide) (by native_decide)
  have hk3 : Kept m0.dmem st3.data.dmem := hm3.kept hwfA
  have hrdi : st3.data.regs.get64 .rdi = frame m0 + BitVec.ofNat 64 16 := by
    rw [hm3.regs .rdi _ rfl]
    rfl
  have hrbx3 : st3.data.regs.get64 .rbx = m0.regs.get64 .rdi := hm3.regs .rbx _ rfl
  have hrsp3 : rspOf st3.data = frame m0 := by
    rw [rspOf, hm3.regs .rsp _ rfl]
    exact BitVec.add_zero _
  have hsb : stackBelow st3.data 480 = stackBelow m0 704 := by
    apply BitVec.eq_of_toNat_eq
    rw [show stackBelow st3.data 480 = rspOf st3.data - BitVec.ofNat 64 480 from rfl, hrsp3,
      bv_sub_toNat (by rw [hF]; omega), hF, hB]
    omega
  have h16 : (frame m0 + BitVec.ofNat 64 16).toNat = (frame m0).toNat + 16 := hFo 16 (by omega)
  -- the round constants, untouched by `b0`
  have hrc3 : NativeRustcVm.WordsAt st3.data.dmem rcAddr LeanVM.Parameters.keccakRC :=
    bytesAt_of_same hsame3 hrcw fun i hi => not_inRange_of_apart hrcnw
      (by unfold NoWrap at hfnw ⊢; omega) (by unfold Apart; rw [hF]; omega) (by
        have : (LeanVM.Parameters.keccakRC.flatMap NativeRustcVm.wordBytes).length = 192 :=
          Keccak.length_rcBytes
        omega)
  have hpre : KeccakFPre st3.data := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨hrc3, hrcnw, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · show 480 ≤ (rspOf st3.data).toNat
      rw [hrsp3, hF]; omega
    · rw [hrsp3, hF]; omega
    · intro i hi
      rw [hK4] at hi
      show (st3.data.dmem.get? (stackBelow st3.data 480 + BitVec.ofNat 64 i)).isSome
      rw [hsb]
      exact hk3 _ (hsm _ (by omega))
    · show NativeRustcVm.Apart rcAddr 192 (stackBelow st3.data 480) (480 + 8)
      unfold NativeRustcVm.Apart
      rw [hsb, hB]
      omega
    · show Mapped st3.data.dmem (st3.data.regs.get64 .rdi) 200
      rw [hrdi]
      intro i hi
      rw [addr_add]
      exact hfm _ hk3 _ (by omega)
    · show NoWrap (st3.data.regs.get64 .rdi) 200
      unfold NoWrap
      rw [hrdi, h16]
      omega
    · show Apart (st3.data.regs.get64 .rdi) 200 (stackBelow st3.data 480) (480 + 8)
      unfold Apart
      rw [hrdi, h16, hsb, hB, hF]
      omega
    · show Apart (st3.data.regs.get64 .rdi) 200 rcAddr 192
      unfold Apart
      rw [hrdi, h16, hF]
      omega
    · refine hgot.transport ?_ ?_ ?_
      · intro l hl i hi
        apply hsame3
        have hs := (hgot.1 l hl).2.2.1
        change Apart (gotAddr l) 8 (stackBelow m0 704) 712 at hs
        have hg : Apart (gotAddr l) 8 (frame m0) 224 := by
          unfold Apart at hs ⊢
          rw [hB] at hs
          rw [hF]
          omega
        exact hg.not_inRange ((hgot.1 l hl).2.1)
          (by unfold NoWrap at hfnw ⊢; omega) hi
      · intro l hl
        have hs := (hgot.1 l hl).2.2.1
        change Apart (gotAddr l) 8 (stackBelow m0 704) 712 at hs
        change Apart (gotAddr l) 8 (stackBelow st3.data 480) 488
        rw [hsb]
        unfold Apart at hs ⊢
        omega
      · intro l hl a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · have hs := (hgot.1 l hl).2.2.1
          change Apart (gotAddr l) 8 (stackBelow m0 704) 712 at hs
          change Apart (gotAddr l) 8 (st3.data.regs.get64 .rdi) 200
          unfold Apart at hs ⊢
          rw [hrdi, h16, hF]
          rw [hB] at hs
          omega
        · exact (hgot.1 l hl).2.2.2 (rcAddr, 192) (by simp)
  refine call_then hpc3 hkf hpre fun st4 hpc4 hrsp4 hpost => ?_
  obtain ⟨hw4, hsame4, hsaved4⟩ := hpost
  have hsame4' : SameOutside st3.data.dmem st4.data.dmem (fun p =>
      InRange (frame m0 + BitVec.ofNat 64 16) 200 p ∨
        InRange (stackBelow m0 704) 480 p) := by
    have := hsame4
    simp only [NativeRustcX64.reg, hrdi, hK4, hsb] at this
    exact this
  -- the bytes `keccak_f` keeps
  have hout4 : ∀ p : BitVec 64, (∀ q, InRange (frame m0 + BitVec.ofNat 64 16) 200 q →
      q ≠ p) → (∀ q, InRange (stackBelow m0 704) 480 q → q ≠ p) →
      st4.data.dmem.get? p = st3.data.dmem.get? p :=
    fun p h1 h2 => hsame4' p fun h => h.elim (fun h => h1 p h rfl) fun h => h2 p h rfl
  have hk4 : Kept m0.dmem st4.data.dmem := fun p h => hsaved4.2 p (hk3 p h)
  -- `b1`
  let envB := Env.ofMachine st4.data [(frame m0, 232), (reg m0 .rdi, 32)]
  have hwfB : envB.WF := Env.wf_of ⟨⟨hfm _ hk4, hfnw⟩, ⟨fun i hi => hk4 _ (hmo i hi), hno⟩,
    trivial⟩ (by
      refine List.pairwise_pair.mpr ?_
      show Apart (frame m0) 232 (reg m0 .rdi) 32
      unfold Apart
      simp only [NativeRustcX64.reg]
      rw [hF]
      omega)
  have hrbx4 : st4.data.regs.get64 .rbx = m0.regs.get64 .rdi :=
    (hsaved4.1 .rbx rfl).trans hrbx3
  have hrsp4' : rspOf st4.data = frame m0 + BitVec.ofInt 64 8 := by
    rw [hrsp4, hrsp3]
    rfl
  have hrbx4' : st4.data.regs.get64 .rbx = reg m0 .rdi + BitVec.ofInt 64 0 := by
    rw [hrbx4]
    exact (BitVec.add_zero _).symm
  have hmB : Match envB startB st4.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp4', hrbx4', trivial⟩ trivial trivial trivial
  have hpc4' : st4.pc = Host.addrOf (k + b1Offset) := hpc4
  -- the return address, as at the entry
  have hslot : ∀ i < 8, st4.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) := fun i hi => by
    have e : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i :=
      Hasher.toNat_add_ofNat' (by omega)
    refine (hout4 _ ?_ ?_).trans (hsame3 _ ?_)
    · intro q hq he
      rw [he, inRange_iff (by rw [h16]; omega), e, h16] at hq
      omega
    · intro q hq he
      rw [he, inRange_iff (by rw [hB]; omega), e, hB] at hq
      omega
    · rw [inRange_iff (by unfold NoWrap at hfnw; omega), e, hF]
      omega
  have hread := hmB.read hwfB (r := 0) (o := 224) (n := 8) rfl (by native_decide) (by native_decide)
  have hb224 : envB.base 0 + BitVec.ofNat 64 224 = rspOf m0 := by
    show frame m0 + BitVec.ofNat 64 224 = _
    exact BitVec.sub_add_cancel _ _
  rw [hb224, loadInt_congr hslot] at hread
  have hb1B : envB.regions[1]? = some (reg m0 .rdi, 32) := rfl
  refine exec_at (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b1 hwfB nofun hpc4' hmB
    fun st5 hm5 hpc5 => .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk] at hpc5
    rw [hpc5]
    exact (retOf_of_loadInt hread).symm
  · rw [rspOf, hm5.regs .rsp _ rfl]
    show frame m0 + BitVec.ofInt 64 232 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat, hF]
    omega
  · -- the digest
    intro w hl hW
    have hA3 : NativeRustcVm.WordsAt st3.data.dmem (frame m0 + BitVec.ofNat 64 16)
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
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 0) (by native_decide) rfl)
            (load_wordAt (o := 8 * 0) (hW.getElem (i := 0) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 1) (by native_decide) rfl)
            (load_wordAt (o := 8 * 1) (hW.getElem (i := 1) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 2) (by native_decide) rfl)
            (load_wordAt (o := 8 * 2) (hW.getElem (i := 2) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 3) (by native_decide) rfl)
            (load_wordAt (o := 8 * 3) (hW.getElem (i := 3) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 4) (by native_decide) rfl)
            (load_wordAt (o := 8 * 4) (hW.getElem (i := 4) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 5) (by native_decide) rfl)
            (load_wordAt (o := 8 * 5) (hW.getElem (i := 5) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 6) (by native_decide) rfl)
            (load_wordAt (o := 8 * 6) (hW.getElem (i := 6) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 7) (by native_decide) rfl)
            (load_wordAt (o := 8 * 7) (hW.getElem (i := 7) (by simp)))
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 8) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 9) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 10) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 11) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 12) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 13) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 14) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 15) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 16) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 17) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 18) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 19) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 20) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 21) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 22) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 23) (by native_decide) rfl) rfl
        · exact wordAt_of_eq (wordAt_write hm3 hb1A (o := 16 + 8 * 24) (by native_decide) rfl) rfl
    have hA4 := hw4 _ (by simp only [NativeRustcX64.reg, hrdi]; exact hA3)
    simp only [NativeRustcX64.reg, hrdi] at hA4
    rw [NativeRustcVm.Keccak.hashWords_eight w hl]
    refine NativeRustcVm.wordsAt_iff.mpr fun i hi => ?_
    have hi4 : i < 4 := by simp at hi; omega
    rw [List.getElem_take]
    interval_cases i
    · have ha := hA4.getElem (i := 0) (by simp)
      rw [addr_add] at ha
      exact wordAt_of_bits (wordAt_of_eq (wordAt_write hm5 hb1B (o := 8 * 0) (by native_decide) rfl)
        (load_wordAt (env := envB) (r := 0) (o := 16 + 8 * 0) ha))
    · have ha := hA4.getElem (i := 1) (by simp)
      rw [addr_add] at ha
      exact wordAt_of_bits (wordAt_of_eq (wordAt_write hm5 hb1B (o := 8 * 1) (by native_decide) rfl)
        (load_wordAt (env := envB) (r := 0) (o := 16 + 8 * 1) ha))
    · have ha := hA4.getElem (i := 2) (by simp)
      rw [addr_add] at ha
      exact wordAt_of_bits (wordAt_of_eq (wordAt_write hm5 hb1B (o := 8 * 2) (by native_decide) rfl)
        (load_wordAt (env := envB) (r := 0) (o := 16 + 8 * 2) ha))
    · have ha := hA4.getElem (i := 3) (by simp)
      rw [addr_add] at ha
      exact wordAt_of_bits (wordAt_of_eq (wordAt_write hm5 hb1B (o := 8 * 3) (by native_decide) rfl)
        (load_wordAt (env := envB) (r := 0) (o := 16 + 8 * 3) ha))
  · intro p hp
    have hpo : ¬ InRange (reg m0 .rdi) 32 p := fun h => hp (.inl h)
    have hps : ¬ InRange (stackBelow m0 keccak256WordsStack) keccak256WordsStack p :=
      fun h => hp (.inr h)
    rw [hK, inRange_iff (by rw [hB]; omega), hB] at hps
    have h5 : st5.data.dmem.get? p = st4.data.dmem.get? p :=
      same_region hm5 hwfB hb1B (by native_decide) (by native_decide) p hpo
    refine h5.trans ((hout4 p ?_ ?_).trans (hsame3 p ?_))
    · intro q hq he
      subst he
      rw [inRange_iff (by rw [h16]; omega), h16, hF] at hq
      omega
    · intro q hq he
      subst he
      rw [inRange_iff (by rw [hB]; omega), hB] at hq
      omega
    · rw [inRange_iff (by unfold NoWrap at hfnw; omega), hF]
      omega
  · refine ⟨fun r hr => ?_, fun p h => hm5.kept hwfB p (hk4 p h)⟩
    by_cases hrb : r = .rbx
    · subst hrb
      rw [hm5.regs .rbx _ rfl]
      have h3 : KeccakF.WordAt st3.data.dmem (frame m0 + BitVec.ofNat 64 216)
          (m0.regs.get64 .rbx) :=
        wordAt_write hm3 hb1A (o := 216) (by native_decide) rfl
      have h4 : KeccakF.WordAt st4.data.dmem (frame m0 + BitVec.ofNat 64 216)
          (m0.regs.get64 .rbx) := fun i hi => by
        simp only [List.length_map, List.length_range] at hi
        have e : (frame m0 + BitVec.ofNat 64 216 + BitVec.ofNat 64 i).toNat =
            (frame m0).toNat + (216 + i) := by
          rw [addr_add, hFo _ (by omega)]
        refine (hout4 _ ?_ ?_).trans (h3 i (by simpa using hi))
        · intro q hq he
          subst he
          rw [inRange_iff (by rw [h16]; omega), h16, e] at hq
          omega
        · intro q hq he
          subst he
          rw [inRange_iff (by rw [hB]; omega), hB, e, hF] at hq
          omega
      exact load_of_wordAt (env := envB) (r := 0) (off := 216) h4
    · cases r <;> first
        | exact absurd hr (by native_decide)
        | exact absurd rfl hrb
        | exact (Match.reg_eq hmB hm5 rfl rfl).trans ((hsaved4.1 _ hr).trans
            (Match.reg_eq hmA hm3 rfl rfl))

end

end NativeRustcVmX64.WordsHash
