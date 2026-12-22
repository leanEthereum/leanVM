module

public import NativeRustcVmX64.Tables.PublicInputPhase.Steps

namespace NativeRustcVmX64.Tables.PublicInputPhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Tables
open NativeRustcVm (EWAt EWsAt WordAt wordOf ewsOf)

@[expose] public section

/-- The sampled cubic challenge followed by the zero coordinates, as words in the frame. -/
def pointWord (ch : EW) : Nat → UInt64
  | 0 => ch.c0
  | 1 => ch.c1
  | 2 => ch.c2
  | _ => 0

def PtW (m0 : MachineData) (d : DataMem) (ch : EW) (lo : Nat) : Prop :=
  ∀ i, lo ≤ i → i < 93 → WordAt d (off (fb m0) (112 + 8 * i)) (pointWord ch i)

end

public section

variable {m0 : MachineData}

theorem size_pt (ch : EW) (n : Nat) : (pt ch n).size = 1 + (n - 1) := by simp [pt]

theorem ewsAt_pt {d : DataMem} {ch : EW} (h : PtW m0 d ch 0) {n : Nat} (hn : n ≤ 31) :
    EWsAt d (off (fb m0) 112) (pt ch n).toList := by
  rw [NativeRustcVm.Transcript.ewsAt_iff]
  intro i hi
  have hl : (pt ch n).toList.length = 1 + (n - 1) := by simp [pt, Nat.add_comm]
  rw [hl] at hi
  rw [NativeRustcVm.Transcript.ewAt_iff, off_off, off_off, off_off]
  rcases i with _ | i
  · have hx : (pt ch n).toList[0] = ch := by simp [pt]
    rw [hx]
    exact ⟨h 0 (by omega) (by omega), h 1 (by omega) (by omega), h 2 (by omega) (by omega)⟩
  · have hx : (pt ch n).toList[i + 1] = 0 := by simp [pt]
    rw [hx]
    refine ⟨?_, ?_, ?_⟩
    · have h0 := h (3 * i + 3) (by omega) (by omega)
      change WordAt d _ 0
      simpa only [pointWord, show 112 + 8 * (3 * i + 3) = 112 + 24 * (i + 1) by omega] using h0
    · have h1 := h (3 * i + 4) (by omega) (by omega)
      change WordAt d _ 0
      simpa only [pointWord, show 112 + 8 * (3 * i + 4) = 112 + 24 * (i + 1) + 8 by omega] using h1
    · have h2 := h (3 * i + 5) (by omega) (by omega)
      change WordAt d _ 0
      simpa only [pointWord, show 112 + 8 * (3 * i + 5) = 112 + 24 * (i + 1) + 16 by omega] using h2

theorem slice_pt {m : MachineData} {ch : EW} (h : PtW m0 m.dmem ch 0) {n : Nat} (h1 : 1 ≤ n)
    (hn : n ≤ 31) : slice m (off (fb m0) 112) (BitVec.ofNat 64 n) = pt ch n := by
  unfold slice
  have e := NativeRustcVm.ewsOf_of_ewsAt (ewsAt_pt h hn)
  have hl : (pt ch n).toList.length = n := by simp [pt]; omega
  rw [hl] at e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e]

theorem PtW.keep {d d' : DataMem} {ch : EW} {lo : Nat} (h : PtW m0 d ch lo)
    (hs : ∀ j, 112 + 8 * lo ≤ j → j < 856 → d'.get? (off (fb m0) j) = d.get? (off (fb m0) j)) :
    PtW m0 d' ch lo := fun i hi hi' j hj ↦ by
  have hj' : j < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hj
  rw [off_add, hs _ (by omega) (by omega), ← off_add]
  exact h i hi hi' j hj

theorem word_of_zero_fill {d : DataMem} {b : BitVec 64} {n o : Nat}
    (h : NativeRustcVm.BytesAt d b (List.replicate n 0)) (ho : o + 8 ≤ n) :
    WordAt d (off b o) 0 := by
  intro j hj
  have hz : NativeRustcVm.wordBytes 0 = List.replicate 8 (0 : UInt8) := by decide
  have hj' : j < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hj
  have hbyte := h (o + j) (by simpa only [List.length_replicate] using (show o + j < n by omega))
  rw [off_add]
  simpa only [hz, List.getElem_replicate] using hbyte

theorem ewAt_words {d : DataMem} {b : BitVec 64} {x : EW}
    (h0 : WordAt d b x.c0) (h1 : WordAt d (off b 8) x.c1) (h2 : WordAt d (off b 16) x.c2) :
    EWAt d b x := by
  rw [NativeRustcVm.Transcript.ewAt_iff]
  exact ⟨h0, h1, h2⟩

theorem ewAt_slice_one {m : MachineData} {b : BitVec 64} {x : EW} (h : EWAt m.dmem b x) :
    slice m b 1#64 = #[x] := by
  unfold slice
  have he : EWsAt m.dmem b [x] := by
    rw [NativeRustcVm.Transcript.ewsAt_iff]
    intro i hi
    have : i = 0 := by simpa using hi
    subst i
    rwa [Nat.mul_zero, off_zero]
  exact congrArg List.toArray (NativeRustcVm.ewsOf_of_ewsAt he)

theorem ewAt_slice_two {m : MachineData} {b : BitVec 64} {x y : EW}
    (hx : EWAt m.dmem b x) (hy : EWAt m.dmem (off b 24) y) : slice m b 2#64 = #[x, y] := by
  unfold slice
  have he : EWsAt m.dmem b [x, y] := by
    rw [NativeRustcVm.Transcript.ewsAt_iff]
    intro i hi
    match i, hi with
    | 0, _ => rwa [Nat.mul_zero, off_zero]
    | 1, _ => exact hy
  exact congrArg List.toArray (NativeRustcVm.ewsOf_of_ewsAt he)

section
variable [Kraken.Labels]

theorem wordW {rest : List (BitVec 64 × Nat)} {d d' : MachineData} {S : SState} {ret : BitVec 64}
    (hm : Match (frameEnv m0 d F rest (fun _ ↦ 0) ret) S d') {o : Nat} (ho : o + 8 ≤ F + 8)
    {v : Sym} (hw : ∀ t < 8, findWrite 0 (o + t) S.mem = some (v, t)) :
    WordAt d'.dmem (off (fb m0) o) (UInt64.ofBitVec (v.eval (frameEnv m0 d F rest (fun _ ↦ 0) ret))) :=
  wordAt_write hm (r := 0) rfl ho hw

omit [Kraken.Labels] in
theorem load_frame_word {rest : List (BitVec 64 × Nat)} {d : MachineData} {ret : BitVec 64}
    {o : Nat} {x : UInt64} (h : WordAt d.dmem (off (fb m0) o) x) :
    UInt64.ofBitVec ((frameEnv m0 d F rest (fun _ ↦ 0) ret).load 0 o 8) = x := by
  rw [NativeRustcVmX64.Arrays.load8_eq, Env.base_eq (b := fb m0) (n := F + 8) rfl,
    Env.ofMachine_mem0, UInt64.ofBitVec_toBitVec, NativeRustcVm.wordOf_of_wordAt h]

theorem word_block_keep {rest : List (BitVec 64 × Nat)} {d d' : MachineData} {S : SState} {ret : BitVec 64}
    (hwf : (frameEnv m0 d F rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d F rest (fun _ ↦ 0) ret) S d') (hin : writesIn S = true)
    {j : Nat} (hj : j < F + 8)
    (hw : ∀ w ∈ S.mem, w.off + w.n ≤ j ∨ j < w.off) :
    d'.dmem.get? (off (fb m0) j) = d.dmem.get? (off (fb m0) j) :=
  hm.get?_mem0 hwf (not_written0 hwf hm hin hj fun w hw' _ ↦ hw w hw')

end
end

end NativeRustcVmX64.Tables.PublicInputPhase
