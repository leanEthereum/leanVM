module

public import ProverAsm.Witness.X64.Tramp.Slice.Body

/-!
# The slice's loops

`word_iter`: a word of the loops, from the word loop's head (`126`, `WordInv`) through
`word_mid` and the scatter, to the next word's head, the next lane's head (`119`, `LaneInv`) or the
loops' end (`507`), one more state word done. `lane_step` and `pre_step` reach the word loop's head
from the lane loop's head and from the loops' start (`98`). `loops_spec` composes them: from the
start the machine reaches `507` with every word done.
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Witness.X64.Transpose (FrameRange)

public section

variable {m0 : MachineData}

theorem sub_192 (x : BitVec 64) (y : Nat) :
    x + BitVec.ofNat 64 (192 + y) - 192#64 = x + BitVec.ofNat 64 y := by
  rw [show 192 + y = y + 192 by omega, ← add_ofNat_add, BitVec.add_sub_cancel]

theorem ofNat_ne_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this
  · rintro rfl; rfl

/-- The lane's words of the state from `base`. -/
theorem lane_base [Kraken.Labels] (hp : Pre m0) {l w : Nat} (hl : l < 25) (hw : w < 8) :
    let base := reg m0 .r13 + BitVec.ofNat 64 (4096 * l + 8 * w)
    base.toNat = (reg m0 .r13).toNat + (4096 * l + 8 * w) := by
  have := hp.stateNoWrap
  simp only [NoWrap, stateBytes] at this
  exact toNat_add_ofNat' (by omega)

end

section
variable [Host] {m0 : MachineData}

/-- **A word of the loops.** -/
public theorem word_iter {k : Nat} (hp : Placed runCode k) (hpre : Pre m0) {l w : Nat} (hl : l < 25)
    (hw : w < 8) {m : MachineData} (h : WordInv m0 l w m) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 126) ∧ w + 1 < 8 ∧ WordInv m0 l (w + 1) st.data) ∨
      (st.pc = Host.addrOf (k + 119) ∧ w + 1 = 8 ∧ l + 1 < 25 ∧ LaneInv m0 (l + 1) st.data) ∨
      (st.pc = Host.addrOf (k + 507) ∧ w + 1 = 8 ∧ l + 1 = 25 ∧ Base m0 st.data ∧
        Done m0 200 st.data)) ⟨m, Host.addrOf (k + 126)⟩ := by
  refine (word_mid hp hpre hl hw h).bind fun st3 h3 ↦ ?_
  obtain ⟨d3, pc3⟩ := st3
  obtain ⟨hpc3, hB3, hrcx3, hrax3, hr14_3, hrdx3, hrsi3, hr8_3, hr9_3, hdone3, hwords⟩ := h3
  simp only at hpc3 hB3 hrcx3 hrax3 hr14_3 hrdx3 hrsi3 hr8_3 hr9_3 hdone3 hwords
  subst hpc3
  have hst := hpre.stateNoWrap
  have hsf := hpre.stFrame
  have hF := hpre.frameNoWrap
  simp only [NoWrap, Apart, stateBytes, frameBytes] at hst hsf hF
  have hbase : reg d3 .rdx - 192#64 = reg m0 .r13 + BitVec.ofNat 64 (4096 * l + 8 * w) := by
    rw [hrdx3, h.rdx, show 192 + 4096 * l + 8 * w = 192 + (4096 * l + 8 * w) by omega, sub_192]
  have hbn : (reg m0 .r13 + BitVec.ofNat 64 (4096 * l + 8 * w)).toNat =
      (reg m0 .r13).toNat + (4096 * l + 8 * w) := toNat_add_ofNat' (by omega)
  have hsc : ScatterPre d3 :=
    { frame := by rw [hB3.rsp]; exact hpre.frame.of_kept hB3.mem
      frameNoWrap := by rw [hB3.rsp]; exact hpre.frameNoWrap
      lane := by
        rw [hbase]
        refine fun i hi ↦ ?_
        rw [add_ofNat_add]
        exact hB3.mem _ (hpre.state _ (by simp only [stateBytes]; omega))
      laneNoWrap := by rw [hbase]; simp only [NoWrap]; omega
      apart := by rw [hbase, hB3.rsp]; simp only [Apart, frameBytes]; omega }
  refine (scatter_spec hp hsc).mono fun st4 h4 ↦ ?_
  obtain ⟨hcase, hrdx4, hrsi4, hr8_4, hrsp4, hrcx4, hr9_4, hk4, hdf4, hw4, hkm4, hs4⟩ := h4
  rw [hbase] at hw4 hs4
  rw [hB3.rsp] at hw4
  have hB4 : Base m0 st4.data := hB3.step hrsp4 (hk4 .rbx (by simp [scatterKept]))
    (hk4 .rbp (by simp [scatterKept])) (hk4 .r13 (by simp [scatterKept])) hdf4 hkm4 hs4
    fun p ⟨z, hz, hp⟩ ↦ by
      have := inRange_toNat (by rw [toNat_add_ofNat' (by omega), hbn]; omega) hp
      rw [toNat_add_ofNat' (by omega), hbn] at this
      exact .inl (inRange_of_toNat (by omega) (by simp only [stateBytes]; omega))
  -- the words done, this one too
  have hdone : Done m0 (8 * l + w + 1) st4.data := by
    intro l' w' z hlt hw' hz
    by_cases he : 8 * l' + w' = 8 * l + w
    · obtain ⟨h1, h2⟩ : l' = l ∧ w' = w := by omega
      rw [h1, h2]
      rw [show slot m0 l w z = reg m0 .r13 + BitVec.ofNat 64 (4096 * l + 8 * w) +
        BitVec.ofNat 64 (64 * z) by rw [slot, add_ofNat_add]; congr 2; omega, hw4 z hz]
      exact hwords z hz
    · rw [word_same hs4 fun i hi ⟨z2, hz2, hin⟩ ↦ by
        have := inRange_toNat (by rw [toNat_add_ofNat' (by omega), hbn]; omega) hin
        rw [toNat_add_ofNat' (by omega), hbn, slot, add_ofNat_add,
          toNat_add_ofNat' (by omega)] at this
        omega]
      exact hdone3 l' w' z (by omega) hw' hz
  have hr9 : reg d3 .r9 = 8#64 ↔ w + 1 = 8 := by
    rw [hr9_3, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_ne_lit (by omega) (by omega)]
  have hrcx : reg d3 .rcx = 25#64 ↔ l + 1 = 25 := by
    rw [hrcx3, h.rcx, show (25#64 : BitVec 64) = BitVec.ofNat 64 25 from rfl,
      ofNat_ne_lit (by omega) (by omega)]
  rcases hcase with ⟨hpc, hne, hrax, hr14⟩ | ⟨hpc, he, hne, hrax, hr14⟩ | ⟨hpc, he, hrc, -, -⟩
  · have hw1 : w + 1 < 8 := by have := mt hr9.mpr hne; omega
    refine .inl ⟨hpc, hw1, ⟨hB4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hrcx4, hrcx3, h.rcx]
    · rw [hrax, hrax3, h.rax]
    · rw [hr14, hr14_3, h.r14]
    · rw [hrdx4, hrdx3, h.rdx, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add,
        show 192 + 4096 * l + 8 * w + 8 = 192 + 4096 * l + 8 * (w + 1) by omega]
    · rw [hrsi4, hrsi3, h.rsi, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ofNat_add_lit,
        show 64 * w + 64 = 64 * (w + 1) by omega]
    · rw [hr8_4, hr8_3, h.r8, show (12800#64 : BitVec 64) = BitVec.ofNat 64 12800 from rfl,
        add_ofNat_add, show 8 * l + 12800 * w + 12800 = 8 * l + 12800 * (w + 1) by omega]
    · rw [hr9_4, hr9_3]
    · rw [show 8 * l + (w + 1) = 8 * l + w + 1 by omega]; exact hdone
  · have hw1 := hr9.mp he
    have hl1 : l + 1 < 25 := by have := mt hrcx.mpr hne; omega
    refine .inr (.inl ⟨hpc, hw1, hl1, ⟨hB4, ?_, ?_, ?_, ?_⟩⟩)
    · rw [hrcx4, hrcx3, h.rcx]
    · rw [hrax, hrax3, h.rax, show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl,
        add_ofNat_add, show 192 + 4096 * l + 4096 = 192 + 4096 * (l + 1) by omega]
    · rw [hr14, hr14_3, h.r14, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        add_ofNat_add, show 8 * l + 8 = 8 * (l + 1) by omega]
    · rw [show 8 * (l + 1) = 8 * l + w + 1 by omega]; exact hdone
  · have hw1 := hr9.mp he
    have hl1 := hrcx.mp hrc
    exact .inr (.inr ⟨hpc, hw1, hl1, hB4, by rw [show 200 = 8 * l + w + 1 by omega]; exact hdone⟩)

/-- **A lane's start**: from the lane loop's head to the word loop's head of its first word. -/
public theorem lane_step {k : Nat} (hp : Placed runCode k) {l : Nat}
    {m : MachineData} (h : LaneInv m0 l m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 126) ∧ WordInv m0 l 0 st.data)
      ⟨m, Host.addrOf (k + 119)⟩ := by
  refine (lane_spec hp m).mono fun st h1 ↦ ?_
  obtain ⟨hpc, hrcx, hrdx, hrsi, hr8, hr9, hk, hdf, hkm, hs⟩ := h1
  have hB : Base m0 st.data := h.toBase.step (hk .rsp (by simp [laneKept]))
    (hk .rbx (by simp [laneKept])) (hk .rbp (by simp [laneKept])) (hk .r13 (by simp [laneKept]))
    hdf hkm hs fun _ h ↦ h.elim
  refine ⟨hpc, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun l' w z ht hw hz ↦ ?_⟩
  · rw [hrcx, h.rcx, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat_add_lit]
  · rw [hk .rax (by simp [laneKept]), h.rax]
  · rw [hk .r14 (by simp [laneKept]), h.r14]
  · rw [hrdx, h.rax, Nat.mul_zero, Nat.add_zero]
  · rw [hrsi]
  · rw [hr8, h.r14, Nat.mul_zero, Nat.add_zero]
  · rw [hr9]
  · rw [word_same hs fun _ _ h ↦ h]
    exact h.done l' w z (by omega) hw hz

/-- **The loops' start**: from directive `98` to the lane loop's head of lane `0`. -/
public theorem pre_step {k : Nat} (hp : Placed runCode k) (hpre : Pre m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 119) ∧ LaneInv m0 0 st.data)
      ⟨m0, Host.addrOf (k + 98)⟩ := by
  refine (pre_spec hp ⟨hpre.align, hpre.frame, hpre.frameNoWrap⟩).mono fun st h1 ↦ ?_
  obtain ⟨hpc, hr14, hrax, hrcx, hrsp, hk, hdf, hkm, hs⟩ := h1
  have hB : Base m0 st.data := (⟨rfl, rfl, rfl, rfl, rfl, Kept.refl _, SameOutside.refl _ _⟩ :
    Base m0 m0).step hrsp (hk .rbx (by simp [preKept])) (hk .rbp (by simp [preKept]))
    (hk .r13 (by simp [preKept])) hdf hkm hs fun _ ↦ frameRange_written (lo := 256) (hi := 768)
      (by decide) (by decide)
  refine ⟨hpc, hB, ?_, ?_, ?_, fun l w z ht ↦ absurd ht (by omega)⟩
  · rw [hrcx]
  · rw [hrax]
  · rw [hr14, sliceInputs, frameWord, BitVec.add_comm, ← word_eq_wordOf
      (hpre.frame.shift (o := 104) (n' := 8) (by simp only [frameBytes]; omega)), Nat.mul_zero]
    exact (BitVec.add_zero _).symm

/-- The loops from a word loop's head, `n` words before the last. -/
theorem loops_from {k : Nat} (hp : Placed runCode k) (hpre : Pre m0) :
    ∀ n l w m, 8 * l + w + n = 199 → w < 8 → WordInv m0 l w m →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 507) ∧ Base m0 st.data ∧
        Done m0 200 st.data) ⟨m, Host.addrOf (k + 126)⟩ := by
  intro n
  induction n with
  | zero =>
    intro l w m hn hw h
    refine (word_iter hp hpre (by omega) hw h).mono fun st hst ↦ ?_
    rcases hst with ⟨-, hw1, -⟩ | ⟨-, -, hl1, -⟩ | ⟨hpc, -, -, hB, hD⟩
    · omega
    · omega
    · exact ⟨hpc, hB, hD⟩
  | succ n ih =>
    intro l w m hn hw h
    refine (word_iter hp hpre (by omega) hw h).bind fun st hst ↦ ?_
    obtain ⟨d, pc⟩ := st
    rcases hst with ⟨hpc, hw1, h'⟩ | ⟨hpc, hw1, hl1, h'⟩ | ⟨-, hw1, hl1, -⟩
    · simp only at hpc; subst hpc
      exact ih l (w + 1) d (by omega) hw1 h'
    · simp only at hpc; subst hpc
      refine (lane_step hp h').bind fun st2 ⟨hpc2, h2⟩ ↦ ?_
      obtain ⟨d2, pc2⟩ := st2
      simp only at hpc2; subst hpc2
      exact ih (l + 1) 0 d2 (by omega) (by omega) h2
    · omega

/-- **The loops**: from directive `98`, the machine reaches `507` with every word of the state the
model's. -/
public theorem loops_spec {k : Nat} (hp : Placed runCode k) (hpre : Pre m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 507) ∧ Base m0 st.data ∧
      Done m0 200 st.data) ⟨m0, Host.addrOf (k + 98)⟩ := by
  refine (pre_step hp hpre).bind fun st1 ⟨hpc1, h1⟩ ↦ ?_
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1; subst hpc1
  refine (lane_step hp h1).bind fun st2 ⟨hpc2, h2⟩ ↦ ?_
  obtain ⟨d2, pc2⟩ := st2
  simp only at hpc2; subst hpc2
  exact loops_from hp hpre 199 0 0 d2 rfl (by decide) h2

end

end ProverAsm.Witness.X64.Tramp.Slice
