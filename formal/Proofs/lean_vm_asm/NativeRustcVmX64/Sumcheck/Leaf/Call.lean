module

public import NativeRustcVmX64.Sumcheck.Leaf.Word
public import Bridge.Elf.X64.Spec.Mem

/-!
# `keccak256_words::<query_openings's closure>` on x86-64: its calls

At a call RSP is the frame's base (`Cm m0 0`); the callee's stack lies below it, within the stack
the function uses. `keccak_f` on the lanes (`callKf`) permutes them and keeps the frame, its other
bytes and the callee-saved registers; `memset` on the lanes (`callMemset`) zeroes them.
-/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics

public section

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}

/-- The lanes as a state's words. -/
theorem lanes_wordsAt {d : Mem 64} {b : BitVec 64} {f : Nat → UInt64} (h : LanesAt d b f) :
    NativeRustcVm.WordsAt d (off b 88) (Vector.ofFn fun i : Fin 25 ↦ f i).toList :=
  wordsAt_iff.mpr fun i hi ↦ by
    simp only [Vector.toList_ofFn, List.length_ofFn] at hi
    simp only [Vector.toList_ofFn, List.getElem_ofFn, off_off]
    exact h i hi

/-- A state's words as the lanes. -/
theorem lanesAt_of {d : Mem 64} {b : BitVec 64} {A : KeccakState}
    (h : NativeRustcVm.WordsAt d (off b 88) A.toList) : LanesAt d b (Keccak.lane A) :=
  fun i hi ↦ by
    have := wordsAt_iff.mp h i (by simp; omega)
    rw [off_off] at this
    convert this using 1
    simp [Keccak.lane, Array.getD_eq_getD_getElem?, hi]

theorem ofFn_lane (A : KeccakState) : (Vector.ofFn fun i : Fin 25 ↦ Keccak.lane A i) = A := by
  ext i hi
  simp [Keccak.lane, Array.getD_eq_getD_getElem?]

theorem notLanes {j : Nat} (hj : j < 88 ∨ 288 ≤ j) (hj' : j < 344) :
    ¬ NativeRustcVm.InRange (off (fb m0) 88) 200 (off (fb m0) j) := by
  rw [off, inRange_off_iff (by omega) (by omega)]
  omega

section
variable [Labels]

/-- A callee's stack, below the frame: in the stack the function uses, apart from the lanes,
the slots, the pushed registers and the return address. -/
theorem Geo.callee (g : Geo a rows m0 P) {d : MachineData} (hsp : rspOf d = fb m0) {n : Nat}
    (hn : n ≤ 480) {q : BitVec 64} (hq : NativeRustcVm.InRange (stackBelow d n) n q) :
    Stk m0 q ∧ ∀ j, j < 344 → q ≠ off (fb m0) j := by
  have h1 := g.fb_toNat
  have h2 := g.sb_toNat
  have := g.rsp
  have hs : (stackBelow d n).toNat = (fb m0).toNat - n := by
    rw [stackBelow_toNat (by rw [hsp]; omega), hsp]
  rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; omega), hs] at hq
  refine ⟨?_, fun j hj he ↦ ?_⟩
  · show NativeRustcVm.InRange _ _ _
    rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; omega)]
    omega
  · have := g.off_toNat (j := j) hj
    rw [he] at hq
    omega

end

variable [Host] {c0 : Nat}

/-- **`keccak_f` on the lanes**, from a call with RSP at the frame's base. -/
theorem callKf (g : Geo a rows m0 P)
    (hkf : Spec (Labels.label NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} {env : Env} {next : Int64}
    (hpc : PcOk env (.call NativeRustcVmX64.Vm.KeccakF.entryLabel) next st)
    (hc : Cm m0 0 st.data) (hrdi : reg st.data .rdi = off (fb m0) 88) {f : Nat → UInt64}
    (hl : LanesAt st.data.dmem (fb m0) f) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = next → Cm m0 8 st'.data →
      LanesAt st'.data.dmem (fb m0) (Keccak.lane (keccakF1600 (Vector.ofFn fun i : Fin 25 ↦ f i))) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      (∀ j, 8 ≤ j → j < 88 → st'.data.dmem.get? (off (fb m0) j) =
        st.data.dmem.get? (off (fb m0) j)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hsp : rspOf st.data = fb m0 := by rw [hc.fr.sp, off_zero]
  have h1 := g.fb_toNat
  have h2 := g.sb_toNat
  have hr := g.rsp
  have hnwL := g.lanes_nw
  have hL88 := g.off_toNat (j := 88) (by omega)
  have hrc := g.rc
  have hrcA : NativeRustcVm.Apart rcAddr 192 (stackBelow m0 816) 824 := hrc.2.2
  have hrcN : NativeRustcVm.NoWrap rcAddr 192 := hrc.2.1
  have hg := g.got.symbols (symbols' := ["memcpy"]) (by simp)
  have hpre : KeccakFPre st.data := by
    unfold KeccakFPre
    rw [hrdi]
    refine ⟨stackOk_callee g.stk hc.fr.kept hsp (by native_decide),
      RcAt.callee hrc (fun i hi ↦ hc.so _ (g.notStk hrcN hrcA hi)) hsp g.stk.1 (by native_decide),
      mapped_off (Mapped.keeps (frame_mapped g.stk (by native_decide)) hc.fr.kept) (by omega), hnwL,
      ?_, ?_, ?_⟩
    · show NativeRustcVm.Apart _ _ (stackBelow st.data 480) (480 + 8)
      rw [stackBelow_callee hsp (by omega)]
      have := stackBelow_toNat (m := m0) (n := 336 + 480) (by omega)
      unfold NativeRustcVm.Apart; omega
    · show NativeRustcVm.Apart _ _ _ _
      unfold NativeRustcVm.Apart at hrcA ⊢; omega
    · refine got_callee hg (fun l hl i hi ↦ hc.so _ ?_) hsp g.stk.1 (by native_decide) ?_
      · have hs := hg.1 l hl
        exact g.notStk hs.2.1 hs.2.2.1 hi
      · intro l hl b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact got_apart_frame hg g.stk hl (F := 336) (ob := 88) (len := 200) (by native_decide)
            (by native_decide)
        · exact (hg.1 l hl).2.2.2 (rcAddr, 192) (by simp)
  refine call_then hpc hkf hpre fun st' hpc' hrsp' ⟨hkw, hso', hsv'⟩ ↦ ?_
  rw [hrdi] at hkw hso'
  have hR : ∀ q, (NativeRustcVm.InRange (off (fb m0) 88) 200 q ∨
      NativeRustcVm.InRange (stackBelow st.data keccakFStack) keccakFStack q) →
      Stk m0 q ∧ (∀ j, (j < 88 ∨ 288 ≤ j) → j < 344 → q ≠ off (fb m0) j) := by
    rintro q (hq | hq)
    · refine ⟨stk_lanes g hq, fun j hj hj' he ↦ ?_⟩
      rw [he] at hq
      exact notLanes hj hj' hq
    · obtain ⟨h1, h2⟩ := g.callee hsp (by native_decide) hq
      exact ⟨h1, fun j _ hj' ↦ h2 j hj'⟩
  have hfr : Frame m0 336 slots 8 st'.data :=
    Frame.call_slots hc.fr hsv' hrsp' hso'
      (fun p hp i hi h ↦ (hR _ h).2 (p.1 + i) (Or.inr (by have := slots_ge p hp; omega))
        (by have := slots_le p hp; omega) rfl)
      (fun j hj h ↦ (hR _ h).2 (336 + j) (Or.inr (by omega)) (by omega) rfl)
  refine cont st' hpc' ⟨hfr, fun q hq ↦ ?_⟩ ?_ hsv'.1 fun j hj1 hj2 ↦ hso' _ fun h ↦
    (hR _ h).2 j (Or.inl hj2) (by omega) rfl
  · rw [hso' q fun h ↦ hq (hR q h).1]
    exact hc.so q hq
  · exact lanesAt_of (hkw _ (lanes_wordsAt hl))

end

end NativeRustcVmX64.Sumcheck.Leaf
