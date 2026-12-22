module

public import NativeRustcVmX64.Top.Leanvm.Exit

/-!
# `leanvm_verify` from the header's test on (x86-64)

After the entry checks the frame holds the public input's words in registers (`T10`, at `b10`);
`b10` returns `0` when the program is shorter than its header (`tail`), else `b12` copies the
public input to the frame (`T12`), calls `verify` (`pre_verify`: its precondition, the proof's
area `proofArea`, the copied public input when the proof is empty) and `b13` returns its verdict
(`callV`).
-/

namespace NativeRustcVmX64.Top.Leanvm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.LeanvmVerify NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeVm NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm.Top (workAreaBytes entryRegions ApartFrom Checks)
open NativeVm.Transcript (wd)
open NativeRustcVmX64.Layout.BuildFrame (Keeps keeps_reg)

@[expose] public section

/-- **At `b10`**: the frame, the program's address and count, the proof's length, the working
area, the public input's words, the proof's address (`1` when it is empty). -/
structure T10 (a : NativeVm.Entry.Areas) (bytes : List UInt8) (words : List UInt64)
    (pub : Vector UInt64 4) (m0 d : MachineData) : Prop where
  frame : Frame m0 48 slots 8 d
  same : NativeRustcVm.SameOutside m0.dmem d.dmem (NativeRustcVm.InRange (fb m0) 48)
  rax : reg d .rax = a.program.toBitVec
  rsi : reg d .rsi = words.length.toUInt64.toBitVec
  r8 : reg d .r8 = bytes.length.toUInt64.toBitVec
  r9 : reg d .r9 = a.work.toBitVec
  rdx : reg d .rdx = pub[0].toBitVec
  r10 : reg d .r10 = pub[1].toBitVec
  r11 : reg d .r11 = pub[2].toBitVec
  rbx : reg d .rbx = pub[3].toBitVec
  rcx : reg d .rcx ≠ 0
  rcxP : 0 < bytes.length → reg d .rcx = a.proof.toBitVec

/-- **At `verify`'s call**: its arguments, the public input copied to the frame. -/
structure T12 (a : NativeVm.Entry.Areas) (bytes : List UInt8) (words : List UInt64)
    (pub : Vector UInt64 4) (m0 d : MachineData) : Prop where
  frame : Frame m0 48 slots 0 d
  same : NativeRustcVm.SameOutside m0.dmem d.dmem (NativeRustcVm.InRange (fb m0) 48)
  rdi : reg d .rdi = a.program.toBitVec
  rsi : reg d .rsi = words.length.toUInt64.toBitVec
  rdx : reg d .rdx = off (fb m0) 8
  rcx : reg d .rcx ≠ 0
  rcxP : 0 < bytes.length → reg d .rcx = a.proof.toBitVec
  r8 : reg d .r8 = bytes.length.toUInt64.toBitVec
  r9 : reg d .r9 = a.work.toBitVec
  pubw : NativeRustcVm.WordsAt d.dmem (off (fb m0) 8) pub.toList

/-- The proof's area `verify` is given: the proof's bytes, or (when there are none) an empty area
at the copied public input. -/
def proofArea (a : NativeVm.Entry.Areas) (L : Nat) (m0 : MachineData) : NativeRustcVm.Region :=
  if 0 < L then ⟨a.proof.toBitVec, L⟩ else ⟨off (fb m0) 8, 0⟩

/-- The stack's bottom: the `18768` bytes below the entry's RSP start here. -/
def lsb (m0 : MachineData) : Nat := (stackBelow m0 18768).toNat

/-- The checked areas as numbers, relative to the stack's bottom. -/
structure Geo (a : NativeVm.Entry.Areas) (L n : Nat) (m0 : MachineData) : Prop where
  R : (rspOf m0).toNat = lsb m0 + 18768
  e8 : lsb m0 + 18776 ≤ 2 ^ 64
  F : (fb m0).toNat = lsb m0 + 18720
  pN : a.program.toNat + 8 * n ≤ 2 ^ 64
  pS : a.program.toNat + 8 * n ≤ lsb m0 ∨ lsb m0 + 18776 ≤ a.program.toNat
  wN : a.work.toNat + 801568 ≤ 2 ^ 64
  wS : a.work.toNat + 801568 ≤ lsb m0 ∨ lsb m0 + 18776 ≤ a.work.toNat
  pw : a.program.toNat + 8 * n ≤ a.work.toNat ∨ a.work.toNat + 801568 ≤ a.program.toNat
  qN : a.proof.toNat + L < 2 ^ 64
  qS : 0 < L → a.proof.toNat + L ≤ lsb m0 ∨ lsb m0 + 18776 ≤ a.proof.toNat
  qw : 0 < L → a.proof.toNat + L ≤ a.work.toNat ∨ a.work.toNat + 801568 ≤ a.proof.toNat

end

public section

theorem lsb_eq (m0 : MachineData) : (stackBelow m0 18768).toNat = lsb m0 := rfl

theorem workAreaBytes_eq : workAreaBytes = 801568 := by
  rw [workAreaBytes, NativeVm.Entry.workWords_val]

theorem toNat_len {x : Nat} (h : x < 2 ^ 64) : x.toUInt64.toBitVec.toNat = x := by
  simp only [UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- The program is short of its header: the model rejects. -/
theorem verify_short {words : List UInt64} (h : words.length < 5) (pub : Vector UInt64 4)
    (bytes : List UInt8) : Model.verify words pub bytes = false := by
  simp only [Model.verify, Program.new, programHeader, List.size_toArray]
  simp only [show ¬ 5 ≤ words.length by omega, ↓reduceIte]

/-- The program holds its header: the model runs on it. -/
theorem verify_long {words : List UInt64} (h : 5 ≤ words.length) (pub : Vector UInt64 4)
    (bytes : List UInt8) : Model.verify words pub bytes = verifyProgram ⟨words.toArray⟩ pub bytes := by
  simp only [Model.verify, Program.new, programHeader, List.size_toArray, h, ↓reduceIte]

theorem geo_of [Kraken.Labels] {a : NativeVm.Entry.Areas} {bytes : List UInt8} {words : List UInt64}
    {pub : Vector UInt64 4} {m0 : MachineData} (hpre : LeanvmVerifyPre a bytes words pub m0)
    (hchk : Checks a bytes.length words.length) (hn : 0 < words.length) :
    Geo a bytes.length words.length m0 := by
  obtain ⟨hst, -, hin, hapS, -⟩ := hpre
  have hc := hin.checked hchk.1 hchk.2
  have hS := leanvmVerifyStack_eq
  have hs : 18768 ≤ (rspOf m0).toNat := by have := hst.1; omega
  have h8 := hst.2.1
  have hR : (rspOf m0).toNat = lsb m0 + 18768 := by rw [lsb, stackBelow_toNat hs]; omega
  have hF : (fb m0).toNat = lsb m0 + 18720 := by rw [stackBelow_toNat (by omega)]; omega
  have hww := NativeVm.Entry.workWords_val
  have hwc := hchk.1.2.2
  have ap : ∀ (x : UInt64) (sz : Nat),
      (⟨x.toBitVec, sz⟩ : NativeRustcVm.Region) ∈ entryRegions (ctxOf m0) a bytes.length words.length →
      0 < sz → x.toNat + sz ≤ lsb m0 ∨ lsb m0 + 18776 ≤ x.toNat := fun x sz hr hp ↦ by
    have h := hapS _ hr hp
    unfold NativeRustcVm.Apart at h
    rw [hS, lsb_eq] at h
    simp only [UInt64.toNat_toBitVec] at h
    omega
  have fp := hc.fitProgram
  have fw := hc.fitWork
  have fq := hc.fitProof
  have dpw := hc.disjProgramWork hn
  have dqw := hc.disjProofWork
  unfold NativeVm.Transcript.Fits at fp fw
  unfold NativeVm.Transcript.Disj at dpw
  unfold NativeRustcVm.Apart at dqw
  simp only [UInt64.toNat_toBitVec] at dqw
  rw [hww] at fw dpw dqw
  have a2 := ap a.program (8 * words.length) (by simp [entryRegions]) (by omega)
  have a3 := ap a.work (8 * a.workCount.toNat) (by simp [entryRegions]) (by omega)
  refine ⟨hR, by omega, hF, fp, a2, by omega, by omega, by omega, fq, fun hL ↦ ?_, dqw⟩
  exact ap a.proof bytes.length (by simp [entryRegions]) hL


/-- **`verify`'s precondition** at its call. -/
theorem pre_verify [Kraken.Labels] {a : NativeVm.Entry.Areas} {bytes : List UInt8} {words : List UInt64}
    {pub : Vector UInt64 4} {m0 d : MachineData} (hpre : LeanvmVerifyPre a bytes words pub m0)
    (hchk : Checks a bytes.length words.length) (hn5 : 5 ≤ words.length)
    (h : T12 a bytes words pub m0 d) :
    VerifyPre (proofArea a bytes.length m0) bytes d := by
  have g := geo_of hpre hchk (by omega)
  obtain ⟨hst, hrod, hin, hapS, hapR, hgot⟩ := hpre
  have hc := hin.checked hchk.1 hchk.2
  obtain ⟨hf, hsame, eRdi, eRsi, eRdx, eRcx, eRcxP, eR8, eR9, -⟩ := h
  have hR := g.R
  have h8 := g.e8
  have hF := g.F
  have gpN := g.pN
  have gpS := g.pS
  have gwN := g.wN
  have gwS := g.wS
  have gpw := g.pw
  have gqN := g.qN
  have hS := leanvmVerifyStack_eq
  have hvs : verifyStack = 18720 := rfl
  have hwab := workAreaBytes_eq
  have hsp : rspOf d = fb m0 := by rw [hf.sp, off_zero]
  have hsbv : (stackBelow d verifyStack).toNat = lsb m0 := by
    rw [hvs, stackBelow_callee hsp (by omega), lsb_eq]
  have hsbv' : (stackBelow d 18720).toNat = lsb m0 := by rw [← hvs]; exact hsbv
  have hn64 := hin.n64
  have hL64 := hin.L64
  have hP8 : (off (fb m0) 8).toNat = lsb m0 + 18728 := by rw [toNat_off (by omega), hF]
  have hfnw := frame_noWrap (F := 48) hst (by rw [hS]; omega)
  have hFm : NativeRustcVm.Mapped d.dmem (fb m0) (48 + 8) :=
    Mapped.keeps (frame_mapped hst (by rw [hS]; omega)) hf.kept
  have hstk : ∀ q, NativeRustcVm.InRange (fb m0) 48 q →
      lsb m0 + 18720 ≤ q.toNat ∧ q.toNat < lsb m0 + 18768 := by
    intro q h
    rw [inR (by unfold NativeRustcVm.NoWrap; omega), hF] at h
    omega
  have rodS : ∀ t : NativeRustcVm.Data.Item, (rodataAddr t).toNat + t.bytes.length ≤ lsb m0 ∨
      lsb m0 + 18776 ≤ (rodataAddr t).toNat := fun t ↦ by
    have h := hrod.apart t
    unfold NativeRustcVm.Apart at h
    rw [hS, lsb_eq] at h
    omega
  have stkRod : ∀ (p : BitVec 64) (sz : Nat), lsb m0 ≤ p.toNat → p.toNat + sz ≤ lsb m0 + 18776 →
      RodataApart p sz := fun p sz h1 h2 t ↦ by
    have := rodS t
    unfold NativeRustcVm.Apart
    omega
  have hgk : ∀ l ∈ ["memcpy", "memset"], ∀ i < 8,
      d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) = m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
    apply NativeRustcVmX64.GotAt.unchanged_stack hgot hst
    refine hsame.mono fun q hq ↦ ?_
    have := hstk q hq
    rw [hS]
    change NativeRustcVm.InRange (stackBelow m0 18768) 18768 q
    rw [inR (by unfold NativeRustcVm.NoWrap; rw [lsb_eq]; omega), lsb_eq]
    omega
  have hso : StackOk d verifyStack := stackOk_callee hst hf.kept hsp (by rw [hS, hvs])
  have hrd : RodataAt d verifyStack := by
    refine rodataAt_keep hrod hsame (fun p hp t ht ↦ ?_) ?_ ?_
    · have := hstk p hp
      rw [inR (hrod.noWrap t)] at ht
      have := rodS t
      omega
    · rw [hsbv, hS, lsb_eq]
    · rw [hsbv, hS, lsb_eq, hvs]; omega
  have hpM : NativeRustcVm.Region.Ok d.dmem ⟨a.program.toBitVec, 8 * words.length⟩ :=
    ⟨Mapped.keeps (NativeRustcVm.mapped_of_wordView fun k hk ↦ by
      rw [hc.programWords k hk]; rfl) hf.kept, by
      show a.program.toBitVec.toNat + 8 * words.length ≤ 2 ^ 64
      simpa using gpN⟩
  have hubOk : NativeRustcVm.Region.Ok d.dmem ⟨off (fb m0) 8, 32⟩ :=
    ⟨mapped_off (o := 8) (k := 32) hFm (by decide), by
      show (off (fb m0) 8).toNat + 32 ≤ 2 ^ 64; omega⟩
  have hwOk : NativeRustcVm.Region.Ok d.dmem ⟨a.work.toBitVec, workAreaBytes⟩ :=
    ⟨Mapped.keeps (NativeRustcVm.mapped_of_wordView hc.workSome) hf.kept, by
      show a.work.toBitVec.toNat + workAreaBytes ≤ 2 ^ 64
      simpa [hwab] using gwN⟩
  have hd2 : NativeRustcVm.Disjoint [stackR d verifyStack, ⟨a.work.toBitVec, workAreaBytes⟩,
      ⟨a.program.toBitVec, 8 * words.length⟩] := by
    simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
      false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart,
      stackR, hsbv', hvs, hwab, UInt64.toNat_toBitVec]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hrW : RodataApart a.work.toBitVec workAreaBytes := fun t ↦ by
    have h := hapR ⟨a.work.toBitVec, 8 * a.workCount.toNat⟩ (by simp [entryRegions])
      (by
        show 0 < 8 * a.workCount.toNat
        have := hchk.1.2.2; rw [NativeVm.Entry.workWords_val] at this; omega) t
    unfold NativeRustcVm.Apart at h ⊢
    have := hchk.1.2.2
    rw [NativeVm.Entry.workWords_val] at this
    rw [hwab]
    simp only [UInt64.toNat_toBitVec] at h ⊢
    omega
  have hrP : RodataApart a.program.toBitVec (8 * words.length) :=
    hapR ⟨a.program.toBitVec, 8 * words.length⟩ (by simp [entryRegions])
      (by show 0 < 8 * words.length; omega)
  have hrU : RodataApart (off (fb m0) 8) 32 := stkRod _ _ (by omega) (by omega)
  have hcover : ∀ (x : BitVec 64) (sz : Nat), lsb m0 ≤ x.toNat → x.toNat + sz ≤ lsb m0 + 18776 →
      ∃ b ∈ (stackBelow m0 leanvmVerifyStack, leanvmVerifyStack + 8) ::
        ((entryRegions (ctxOf m0) a bytes.length words.length).map (fun r => (r.addr, r.size)) ++
          rodataAreas), b.1.toNat ≤ x.toNat ∧ x.toNat + sz ≤ b.1.toNat + b.2 :=
    fun x sz h1 h2 ↦ ⟨_, List.mem_cons_self, by rw [hS]; exact h1, by rw [hS]; exact h2⟩
  have hgot' : ∀ A : NativeRustcVm.Region, (∃ b ∈ (stackBelow m0 leanvmVerifyStack,
        leanvmVerifyStack + 8) :: ((entryRegions (ctxOf m0) a bytes.length words.length).map
          (fun r => (r.addr, r.size)) ++ rodataAreas),
        b.1.toNat ≤ A.addr.toNat ∧ A.addr.toNat + A.size ≤ b.1.toNat + b.2) →
      NativeRustcX64.GotAt d verifyStack
        ([(A.addr, A.size), (off (fb m0) 8, 32), (a.work.toBitVec, workAreaBytes),
          (a.program.toBitVec, 8 * words.length)] ++ rodataAreas) ["memcpy", "memset"] := by
    intro A hA
    apply NativeRustcVmX64.GotAt.callee hgot hgk
    · rw [hsbv, hS, lsb_eq]
    · rw [hsbv, hS, lsb_eq, hvs]; omega
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hA
        · exact hcover _ _ (by dsimp only; omega) (by dsimp only; omega)
        · refine ⟨(a.work.toBitVec, 8 * a.workCount.toNat), ?_, Nat.le_refl _, ?_⟩
          · exact List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_map.mpr ⟨⟨a.work.toBitVec, 8 * a.workCount.toNat⟩, by simp [entryRegions],
                rfl⟩))
          · have := hchk.1.2.2
            rw [NativeVm.Entry.workWords_val] at this
            dsimp only
            rw [hwab]
            omega
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_map.mpr ⟨⟨a.program.toBitVec, 8 * words.length⟩, by simp [entryRegions],
              rfl⟩)), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_right _ hp), Nat.le_refl _,
          Nat.le_refl _⟩
  unfold VerifyPre
  simp only [eRdi, eRsi, eRdx, eR8, eR9, toNat_len hn64, toNat_len hL64]
  rcases Nat.eq_zero_or_pos bytes.length with hL | hL
  · have hA : proofArea a bytes.length m0 = ⟨off (fb m0) 8, 0⟩ := by simp [proofArea, hL]
    have hb : bytes = [] := List.length_eq_zero_iff.mp hL
    rw [hA]
    refine ⟨hso, hrd, hn5, hchk.1.2.1, eRcx, trivial, by rw [hb]; intro i hi; simp at hi,
      fun h ↦ absurd h (by omega), by dsimp only; omega,
      ⟨fun i hi ↦ absurd hi (by simp), by show (off (fb m0) 8).toNat + 0 ≤ 2 ^ 64; omega⟩,
      hpM, hubOk, hwOk, ?_, hd2, ?_, hgot' _ (hcover _ _ (by dsimp only; omega)
        (by dsimp only; omega))⟩
    · simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
        false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart,
        stackR, hsbv', hvs, hwab, hP8, UInt64.toNat_toBitVec]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact stkRod _ _ (by dsimp only; omega) (by dsimp only; omega)
      · exact hrU
      · exact hrW
      · exact hrP
  · have hA : proofArea a bytes.length m0 = ⟨a.proof.toBitVec, bytes.length⟩ := by
      simp [proofArea, hL]
    have gqS := g.qS hL
    have gqw := g.qw hL
    rw [hA, eRcxP hL]
    have hqb : NativeRustcVm.BytesAt d.dmem a.proof.toBitVec bytes :=
      hin.proofBytes.of_sameOutside hsame fun i hi hq ↦ by
        have := hstk _ hq
        rw [NativeRustcVm.toNat_add_ofNat (by simp; omega)] at this
        simp only [UInt64.toNat_toBitVec] at this
        omega
    refine ⟨hso, hrd, hn5, hchk.1.2.1, ?_, trivial, hqb, fun _ ↦ ⟨Nat.le_refl _, Nat.le_refl _⟩,
      by simpa using gqN, ⟨hqb.mapped, by
        show a.proof.toBitVec.toNat + bytes.length ≤ 2 ^ 64
        simp only [UInt64.toNat_toBitVec]; omega⟩,
      hpM, hubOk, hwOk, ?_, hd2, ?_, hgot' _ ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨⟨a.proof.toBitVec, bytes.length⟩, by simp [entryRegions], rfl⟩)),
        Nat.le_refl _, Nat.le_refl _⟩⟩
    · rw [← eRcxP hL]; exact eRcx
    · simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
        false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart,
        stackR, hsbv', hvs, hwab, hP8, UInt64.toNat_toBitVec]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hapR ⟨a.proof.toBitVec, bytes.length⟩ (by simp [entryRegions]) hL
      · exact hrU
      · exact hrW
      · exact hrP

end

end NativeRustcVmX64.Top.Leanvm
