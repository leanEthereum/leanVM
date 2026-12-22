module

public import ProverX64V3Clmul.Ntt.Replicate.Facts
public import ProverX64V3Clmul.Ntt.Replicate.Exec
public import Elf.X64.Got
public import NativeRustcX64.KeccakF.Inv

/-!
# `replicate`'s task loop: its head, in the executor's terms

`Head t d`: the machine `d` at the task loop's head (`.L…_2`) for task `t`: R14 `t`, RBX `hi`, R15 the
closure, R12 `replicas`' address, R13 the chunk, RBP `memcpy`, RSP the frame's offset 8, the pushed
registers in the frame, memory as after the tasks `[lo, t)` (`MemInv`), the direction flag clear.

`env t d`: its environment, the frame and the captures' words (read-only) as regions, the variables
`0` and `1` the quotient and the remainder of `t` by `replicas` (what `div` gives), the return
address `.L…_9`'s. `wf_env`, `match_headS`: the machine at the head is `headS`'s.
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0

@[expose] public section

namespace Run

variable (R : Run)

/-- The pushed registers' slots in the frame: RBX at 16, R12 to R15 at 24 to 48, RBP at 56. -/
def pushedSlots : List (Nat × Reg64) :=
  [(16, .rbx), (24, .r12), (32, .r13), (40, .r14), (48, .r15), (56, .rbp)]

theorem pushed_range : ∀ q ∈ pushedSlots, 8 ≤ q.1 ∧ q.1 + 8 ≤ 72 := by decide

/-- The regions at the head: the frame, the closure, the five captured values. -/
def regionsH : List (BitVec 64 × Nat) :=
  [(R.F, 72), (R.c.cl, 40), (R.c.pR, 8), (R.c.pI, 1), (R.c.pL, 8), (R.c.pD, 8), (R.c.pM, 8)]

/-- The head's environment for task `t` at `d`. -/
def env [Host] (k t : Nat) (d : MachineData) : Env :=
  { Env.ofMachine d R.regionsH (fun i ↦ if i = 0 then BitVec.ofNat 64 (t / R.c.replicas)
      else BitVec.ofNat 64 (t % R.c.replicas)) (Host.addrOf (k + b4Offset)).toBitVec with
    roRegions := [1, 2, 3, 4, 5, 6] }

/-- **The task loop's head**, task `t`. -/
structure Head [Kraken.Labels] (t : Nat) (d : MachineData) : Prop where
  lo_le : R.lo ≤ t
  lt_hi : t < R.hi
  r14 : reg d .r14 = BitVec.ofNat 64 t
  rbx : reg d .rbx = BitVec.ofNat 64 R.hi
  r15 : reg d .r15 = R.c.cl
  r12 : reg d .r12 = R.c.pR
  r13 : reg d .r13 = BitVec.ofNat 64 16384
  rbp : reg d .rbp = (Kraken.Labels.label! "memcpy").toBitVec
  rsp : reg d .rsp = R.F + 8#64
  pushed : ∀ q ∈ pushedSlots, KeccakF.WordAt d.dmem (R.F + BitVec.ofNat 64 q.1) (reg R.m0 q.2)
  mem : R.MemInv t d.dmem
  df : d.df = false

end Run

end

namespace Run

variable {R : Run}

public section

variable [Kraken.Labels] (h : R.Pre)
include h

theorem capture : CaptureAt R.m0.dmem (reg R.m0 .rdi) R.c := h.2.2.1

theorem stack_ok : StackOk R.m0 R.n := h.1

theorem rspOf_eq : (rspOf R.m0).toNat = R.F.toNat + 64 := by
  have h1 := (stack_ok h).1
  simp only [n, replStack, replFrame] at h1
  rw [F, stackBelow_toNat (by simp only [replFrame]; omega)]
  simp only [replFrame]
  omega

theorem F_noWrap : R.F.toNat + 72 ≤ 2 ^ 64 := by
  have := (stack_ok h).2.1
  have := rspOf_eq h
  omega

/-- The stack the call uses, as an interval: from `F - S` to the return address. -/
theorem stk_toNat : (stackBelow R.m0 R.n).toNat + (R.n + 8) = R.F.toNat + 72 ∧
    (stackBelow R.m0 R.n).toNat + R.S = R.F.toNat := by
  have h1 := (stack_ok h).1
  have := rspOf_eq h
  rw [stackBelow_toNat h1]
  simp only [n, replStack, replFrame] at h1 ⊢
  omega

/-- What the closure reads is apart from the stack and the window. -/
theorem reads_apart : ∀ r ∈ reads (reg R.m0 .rdi) R.c,
    Apart r.1 r.2 R.c.dst R.c.winBytes ∧ Apart r.1 r.2 (stackBelow R.m0 R.n) (R.n + 8) :=
  h.2.2.2.2.2.2.2.2.2.2

theorem reads_noWrap : ∀ r ∈ reads (reg R.m0 .rdi) R.c, NoWrap r.1 r.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6, h7⟩ := capture h
  simp only [reads, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption

theorem win_noWrap : R.c.dst.toNat + R.c.winBytes ≤ 2 ^ 64 := h.2.2.2.2.2.2.1

theorem tasks_lt {t : Nat} (ht : t < R.hi) (hlt : R.lo < R.hi) : t < R.c.chunks * R.c.replicas :=
  Nat.lt_of_lt_of_le ht (h.2.2.2.2.1 hlt)

theorem replicas_pos : 0 < R.c.replicas := h.2.2.2.1

/-- Task `t`'s destination's bytes. -/
theorem copyDst_toNat {t : Nat} (ht : t < R.c.chunks * R.c.replicas) :
    (R.c.copyDst t).toNat = R.c.dst.toNat + 8 * R.off t ∧
      R.c.dst.toNat + 8 * R.off t + 8 * R.c.len t ≤ R.c.dst.toNat + R.c.winBytes := by
  have hw := win_noWrap h
  have := off_add_len_le_win ht (replicas_pos h)
  have hwin : 8 * (R.off t + R.c.len t) ≤ R.c.winBytes := by
    unfold Capture.winBytes
    omega
  have hoff : R.off t = t % R.c.replicas * R.c.msgLen + R.c.start t := rfl
  have hlen : 0 < R.c.len t :=
    Nat.lt_min.mpr ⟨by decide, Nat.sub_pos_of_lt (start_lt ht (replicas_pos h))⟩
  refine ⟨?_, by omega⟩
  unfold Capture.copyDst
  rw [toNat_add_ofNat _ _ (by omega), ← hoff]

/-- A byte a task copies is in the window. -/
theorem copied_win {t : Nat} {a : BitVec 64} (ht : t < R.hi) (hlt : R.lo < R.hi) (hc : R.Copied t a) :
    R.c.dst.toNat ≤ a.toNat ∧ a.toNat < R.c.dst.toNat + R.c.winBytes := by
  have hd := copyDst_toNat h (tasks_lt h ht hlt)
  have hw := win_noWrap h
  have := hc.2
  rw [inRange_iff (by omega), hd.1] at this
  omega

/-- **What the closure reads is as at the entry**, after the tasks `[lo, t)`. -/
theorem read_same {t : Nat} (ht : t ≤ R.hi) {d : DataMem} (hmem : R.MemInv t d) {r : BitVec 64 × Nat}
    (hr : r ∈ reads (reg R.m0 .rdi) R.c) {i : Nat} (hi : i < r.2) :
    d.get? (r.1 + BitVec.ofNat 64 i) = R.m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hw, hs⟩ := reads_apart h r hr
  have hnw := reads_noWrap h r hr
  have hto : (r.1 + BitVec.ofNat 64 i).toNat = r.1.toNat + i := toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)
  have hwn := win_noWrap h
  have hst := stk_toNat h
  have hn : R.n = R.S + 64 := by unfold n replStack replFrame; omega
  have hF := F_noWrap h
  refine hmem.same _ fun hin ↦ ?_
  unfold Apart at hw hs
  rcases hin with ⟨t', h1, h2, hc⟩ | hin
  · have := copied_win h (Nat.lt_of_lt_of_le h2 ht) (by omega) hc
    omega
  · rw [inRange_iff (by omega)] at hin
    omega

/-- A word the closure reads, after the tasks `[lo, t)`. -/
theorem read_word {t : Nat} (ht : t ≤ R.hi) {d : DataMem} (hmem : R.MemInv t d) {a v : BitVec 64} {r : BitVec 64 × Nat}
    (hr : r ∈ reads (reg R.m0 .rdi) R.c) {o : Nat} (ho : o + 8 ≤ r.2) (ha : a = r.1 + BitVec.ofNat 64 o)
    (hv : KeccakF.WordAt R.m0.dmem a v) : KeccakF.WordAt d a v := by
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  rw [ha, addr_add, read_same h ht hmem hr (by omega), ← addr_add, ← ha]
  exact hv i (by simp; omega)

omit h [Kraken.Labels] in
theorem mapped_of_wordAt {d : DataMem} {a v : BitVec 64} (hw : KeccakF.WordAt d a v) : Mapped d a 8 := by
  intro i hi
  rw [hw i (by simp; omega)]
  rfl

/-- What the closure reads is mapped at the entry. -/
theorem reads_mapped : ∀ r ∈ reads (reg R.m0 .rdi) R.c, Mapped R.m0.dmem r.1 r.2 := by
  obtain ⟨ha, h0, h8, h16, h24, h32, hR, hI, hL, hD, hM, -⟩ := capture h
  simp only [reads, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact mapped_of_wordAt ha
  · intro i hi
    have hw : ∀ j < 5, ∃ v, KeccakF.WordAt R.m0.dmem (R.c.cl + BitVec.ofNat 64 (8 * j)) v := by
      intro j hj
      match j, hj with
      | 0, _ => exact ⟨_, by rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; exact h0⟩
      | 1, _ => exact ⟨_, h8⟩
      | 2, _ => exact ⟨_, h16⟩
      | 3, _ => exact ⟨_, h24⟩
      | 4, _ => exact ⟨_, h32⟩
    obtain ⟨v, hv⟩ := hw (i / 8) (by simp only at hi; omega)
    have := mapped_of_wordAt hv (i % 8) (by omega)
    rwa [addr_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  · exact mapped_of_wordAt hR
  · intro i hi
    simp only at hi
    rw [show i = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hI]
    rfl
  · exact mapped_of_wordAt hL
  · exact mapped_of_wordAt hD
  · exact mapped_of_wordAt hM

/-- **The head's regions are well formed**: mapped, not wrapping around, the frame apart from the
captures. -/
theorem wf_env [Host] {k t : Nat} (ht : t ≤ R.hi) {d : MachineData} (hmem : R.MemInv t d.dmem) :
    (R.env k t d).WFRo := by
  have hF := F_noWrap h
  have hst := stk_toNat h
  have hn : R.n = R.S + 64 := by unfold n replStack replFrame; omega
  have hrd : ∀ r ∈ reads (reg R.m0 .rdi) R.c, Mapped d.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := fun r hr ↦
    ⟨fun i hi ↦ by rw [read_same h ht hmem hr hi]; exact reads_mapped h r hr i hi, reads_noWrap h r hr⟩
  have hfr : Mapped d.dmem R.F 72 := fun i hi ↦ by
    refine hmem.kept _ ?_
    have := (stack_ok h).2.2 (R.S + i) (by unfold n replStack replFrame at *; omega)
    rwa [show rspOf R.m0 - BitVec.ofNat 64 R.n = stackBelow R.m0 R.n from rfl, ← addr_add,
      show stackBelow R.m0 R.n + BitVec.ofNat 64 R.S = R.F by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega)]
        omega] at this
  have mem : ∀ {a : BitVec 64} {m : Nat}, (a, m) ∈ reads (reg R.m0 .rdi) R.c → Mapped d.dmem a m ∧ NoWrap a m :=
    fun hr ↦ hrd _ hr
  refine Env.wf_of_ro ⟨⟨hfr, hF⟩, mem (by simp [reads]), mem (by simp [reads]), mem (by simp [reads]),
    mem (by simp [reads]), mem (by simp [reads]), mem (by simp [reads]), trivial⟩ ?_
  intro r r' b b' m m' hr hne hb hb'
  have hr0 : r = 0 := by
    have : r < 7 := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simpa [env, regionsH] using this
    simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  subst hr0
  have h0 : (b, m) = (R.F, 72) := by simpa [env, regionsH] using hb.symm
  simp only [Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  have hr' : (b', m') ∈ reads (reg R.m0 .rdi) R.c := by
    have hlt := (List.getElem?_eq_some_iff.mp hb').1
    simp only [env, regionsH] at hlt
    match r', hlt, hne with
    | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ =>
      simp only [env, regionsH] at hb'
      simp_all [reads]
  have := (reads_apart h _ hr').2
  simp only at this
  unfold Apart at this ⊢
  omega

/-- The closure's words at the head, after the tasks `[lo, t)`. -/
theorem cl_word [Host] {k t : Nat} (ht : t ≤ R.hi) {d : MachineData} (hmem : R.MemInv t d.dmem) {o : Nat}
    (ho : o + 8 ≤ 40) {v : BitVec 64} (hv : KeccakF.WordAt R.m0.dmem (R.c.cl + BitVec.ofNat 64 o) v) :
    (R.env k t d).load 1 o 8 = v :=
  KeccakF.load_of_wordAt (read_word h ht hmem (r := (R.c.cl, 40)) (by simp [reads]) ho rfl hv)

/-- **The machine at the head is `headS`'s.** -/
theorem match_headS [Host] {k t : Nat} {d : MachineData} (hd : R.Head t d) :
    Match (R.env k t d) headS d := by
  have ht := Nat.le_of_lt hd.lt_hi
  obtain ⟨-, h0, h8, h16, h24, h32, -⟩ := capture h
  have hz : BitVec.ofInt 64 0 = 0#64 := rfl
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, ?_, ?_, trivial⟩
  · show reg d .rsp = R.F + BitVec.ofInt 64 8
    rw [hd.rsp]
    rfl
  · show reg d .r15 = R.c.cl + BitVec.ofInt 64 0
    rw [hd.r15, hz, BitVec.add_zero]
  · show reg d .r12 = R.c.pR + BitVec.ofInt 64 0
    rw [hd.r12, hz, BitVec.add_zero]
  · exact hd.rbp
  · exact hd.r13
  · show (R.env k t d).load 1 8 8 = R.c.pI + BitVec.ofInt 64 0
    rw [hz, BitVec.add_zero]
    exact cl_word h ht hd.mem (by decide) h8
  · show (R.env k t d).load 1 16 8 = R.c.pL + BitVec.ofInt 64 0
    rw [hz, BitVec.add_zero]
    exact cl_word h ht hd.mem (by decide) h16
  · show (R.env k t d).load 1 24 8 = R.c.pD + BitVec.ofInt 64 0
    rw [hz, BitVec.add_zero]
    exact cl_word h ht hd.mem (by decide) h24
  · show (R.env k t d).load 1 32 8 = R.c.pM + BitVec.ofInt 64 0
    rw [hz, BitVec.add_zero]
    exact cl_word h ht hd.mem (by decide) h32

end

end Run

end ProverX64V3Clmul.Ntt.Replicate
