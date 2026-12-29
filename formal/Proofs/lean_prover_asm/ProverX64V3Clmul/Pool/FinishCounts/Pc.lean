module

public import ProverX64V3Clmul.Pool.FinishCounts.Step

/-!
# A pc of the count pass (x86-64)

`pc_spec`: from `L14` (`b14`) at pc `j` of the run's counts, with `K ≥ 1` segments, the trampoline
makes pc `j`'s counts serial as `slotScan` does and reaches `L11` (`b24`), the registers of
`pcKept` and the direction flag unchanged.

It reads the total into EBP (`b14`), runs `K mod 4` segments in the remainder loop (`L17`, `b16`,
`loop1`) and the rest four at a time in the unrolled loop (`L20`, `b22`, `loop4`), then writes the
total back (`L10`, `b23`). After `s` segments, their counts hold the totals before them
(`SegsAt`): segment `q - 1`'s count, word `q` of the pc, holds `pre d0 (q - 1)`, the total plus the
counts before it in the memory `d0` the pass starts from, every other byte `d0`'s.
-/

namespace ProverX64V3Clmul.Pool.FinishCounts

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverAsm.Runtime (EnvIn exec_atIn roIn rwIn bytes_words inRange_add_ofNat)
open ProverX64V3Clmul.Execute.FinishClosure2Closure0
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll run_none add_ofNat_eq_iff
  lastS_apply remS_apply ult24_ofNat eq32_ofNat shl3_apply end_apply noneS_reg)
open ProverAsm.Runtime (WordAt wordOf u32Byte u32Byte_mod countAddr slotNew countSlotVals slotScan
  slotReg scanCounts scanCounts_fst scanCounts_cons CountsApart get?_slotScan slots_taskRegions wordOf_congr)

@[expose] public section

/-- The total and the first `s` segments' counts of pc `j`, summed, in `d`. -/
def pre (tot : BitVec 64) (seg : Nat → BitVec 64) (j : Nat) (d : DataMem) (s : Nat) : Nat :=
  wordOf d (countAddr tot seg j 0) 4 + csum (fun q ↦ wordOf d (countAddr tot seg j (q + 1)) 4) s

/-- What a pc's pass needs of the memory `d0` it starts from: the counts apart from each other
and from the segments' arrays' addresses, mapped and not wrapping around, the arrays' addresses
from `sp`. -/
structure PcAt (tot : BitVec 64) (seg : Nat → BitVec 64) (K P j : Nat) (cell sp : BitVec 64)
    (d0 : DataMem) : Prop where
  apart : CountsApart tot seg K P cell
  lt : j < P
  spNW : sp.toNat + 8 * K < 2 ^ 64
  segw : ∀ s < K, WordAt d0 (sp + BitVec.ofNat 64 (8 * s)) 8 (seg s).toNat
  cntM : ∀ q < K + 1, Mapped d0 (countAddr tot seg j q) 4
  cntNW : ∀ q < K + 1, (countAddr tot seg j q).toNat + 4 ≤ 2 ^ 64
  segApart : ∀ q < K + 1, ∀ s < K, ∀ p, InRange (countAddr tot seg j q) 4 p →
    ¬ InRange (sp + BitVec.ofNat 64 (8 * s)) 8 p

/-- The memory after `s` segments of pc `j`'s pass from `d0`: their counts (words `1` to `s`) the
totals before them, every other byte `d0`'s. -/
def SegsAt (tot : BitVec 64) (seg : Nat → BitVec 64) (j : Nat) (d0 d : DataMem) (s : Nat) : Prop :=
  (∀ q, 1 ≤ q → q ≤ s → ∀ p, InRange (countAddr tot seg j q) 4 p →
    d.get? p = some (u32Byte (pre tot seg j d0 (q - 1)) (p - countAddr tot seg j q).toNat)) ∧
  ∀ p, (∀ q, 1 ≤ q → q ≤ s → ¬ InRange (countAddr tot seg j q) 4 p) → d.get? p = d0.get? p

/-- The registers a pc's pass keeps. -/
def pcKept : List Reg64 := [.rax, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r10]

end

public section

/-! ## The model's serial counts -/

theorem scanCounts_getD : ∀ (tot : Nat) (cs : List Nat) (q : Nat), q < cs.length →
    (scanCounts tot cs).2.getD q 0 = tot + (cs.take q).sum
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | tot, c :: cs, 0, _ => by simp [scanCounts_cons]
  | tot, c :: cs, q + 1, h => by
    simp only [scanCounts_cons, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
    rw [scanCounts_getD (tot + c) cs q (by simp at h; omega)]
    omega

theorem csum_eq (c : Nat → Nat) (s : Nat) : csum c s = (((List.range s).map c)).sum := rfl

theorem slotNew_zero (tot : BitVec 64) (seg : Nat → BitVec 64) (K j : Nat) (d : DataMem) :
    (slotNew tot seg K j d).getD 0 0 = pre tot seg j d K := by
  simp [slotNew, countSlotVals, scanCounts_fst, pre, csum]

theorem slotNew_succ (tot : BitVec 64) (seg : Nat → BitVec 64) {K q : Nat} (j : Nat) (d : DataMem)
    (hq : q < K) : (slotNew tot seg K j d).getD (q + 1) 0 = pre tot seg j d q := by
  simp only [slotNew, countSlotVals, List.getD_cons_succ]
  rw [scanCounts_getD _ _ _ (by simp; exact hq), pre, csum, ← List.map_take, List.take_range,
    Nat.min_eq_left (Nat.le_of_lt hq)]

theorem csum_add (c : Nat → Nat) (s : Nat) :
    ∀ m, csum c (s + m) = csum c s + csum (fun i ↦ c (s + i)) m
  | 0 => by simp [csum]
  | m + 1 => by rw [← Nat.add_assoc, csum_succ, csum_succ, csum_add c s m]; omega

theorem pre_add (tot : BitVec 64) (seg : Nat → BitVec 64) (j : Nat) (d : DataMem) (s m : Nat) :
    pre tot seg j d (s + m) =
      pre tot seg j d s + csum (fun m ↦ wordOf d (countAddr tot seg j (s + 1 + m)) 4) m := by
  unfold pre
  rw [csum_add, Nat.add_assoc]
  simp only [Nat.add_right_comm s _ 1]

theorem u32Byte_mod_add (a b : Nat) {i : Nat} (hi : i < 4) :
    u32Byte (a % 2 ^ 32 + b) i = u32Byte (a + b) i := by
  rw [u32Byte_mod _ _ hi, u32Byte_mod _ _ hi, Nat.mod_add_mod]

/-! ## The memory during a pc's pass -/

section
variable {tot sp : BitVec 64} {seg : Nat → BitVec 64} {K P j : Nat} {cell : BitVec 64}
  {d0 d : DataMem}

theorem PcAt.dist (h : PcAt tot seg K P j cell sp d0) {q q' : Nat} (hq : q < K + 1)
    (hq' : q' < K + 1) (hne : q ≠ q') {p : BitVec 64} (hp : InRange (countAddr tot seg j q) 4 p) :
    ¬ InRange (countAddr tot seg j q') 4 p :=
  h.apart.apart j j q q' h.lt h.lt hq hq' (by simp [hne]) p hp

theorem segsAt_zero (tot : BitVec 64) (seg : Nat → BitVec 64) (j : Nat) (d0 : DataMem) :
    SegsAt tot seg j d0 d0 0 :=
  ⟨fun _ h1 h2 ↦ absurd h2 (by omega), fun _ _ ↦ rfl⟩

/-- A count past the first `s` (or the total) is `d0`'s. -/
theorem SegsAt.get?_cnt (hP : PcAt tot seg K P j cell sp d0) {s : Nat} (h : SegsAt tot seg j d0 d s)
    (hs : s ≤ K) {q : Nat} (hq : q < K + 1) (hqs : q = 0 ∨ s < q) {p : BitVec 64}
    (hp : InRange (countAddr tot seg j q) 4 p) : d.get? p = d0.get? p :=
  h.2 p fun q' h1 h2 ↦ hP.dist hq (by omega) (by omega) hp

theorem SegsAt.mapped (hP : PcAt tot seg K P j cell sp d0) {s : Nat} (h : SegsAt tot seg j d0 d s)
    (hs : s ≤ K) {q : Nat} (hq : q < K + 1) (hqs : q = 0 ∨ s < q) :
    Mapped d (countAddr tot seg j q) 4 := fun i hi ↦ by
  rw [h.get?_cnt hP hs hq hqs (p := countAddr tot seg j q + BitVec.ofNat 64 i)
    (by simp only [InRange]; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega)]
  exact hP.cntM q hq i hi

theorem SegsAt.wordOf_eq (hP : PcAt tot seg K P j cell sp d0) {s : Nat} (h : SegsAt tot seg j d0 d s)
    (hs : s ≤ K) {q : Nat} (hq : q < K + 1) (hqs : q = 0 ∨ s < q) :
    wordOf d (countAddr tot seg j q) 4 = wordOf d0 (countAddr tot seg j q) 4 :=
  wordOf_congr fun i hi ↦ h.get?_cnt hP hs hq hqs
    (by simp only [InRange]; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega)

/-- The segments' arrays' addresses are as in `d0`. -/
theorem SegsAt.segw (hP : PcAt tot seg K P j cell sp d0) {s : Nat} (h : SegsAt tot seg j d0 d s)
    (hs : s ≤ K) {s' : Nat} (hs' : s' < K) :
    WordAt d (sp + BitVec.ofNat 64 (8 * s')) 8 (seg s').toNat :=
  (hP.segw s' hs').of_agree fun i hi ↦ h.2 _ fun q h1 h2 hin ↦
    hP.segApart q (by omega) s' hs' _ hin (by
      simp only [InRange]; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega)

/-- **`n` more segments**: their counts written with the totals before them. -/
theorem SegsAt.step (hP : PcAt tot seg K P j cell sp d0) {s n : Nat} (h : SegsAt tot seg j d0 d s)
    (hsn : s + n ≤ K) {d' : DataMem}
    (hin : ∀ m < n, ∀ p, InRange (countAddr tot seg j (s + 1 + m)) 4 p → d'.get? p =
      some (u32Byte (pre tot seg j d0 s +
        csum (fun m ↦ wordOf d0 (countAddr tot seg j (s + 1 + m)) 4) m)
        (p - countAddr tot seg j (s + 1 + m)).toNat))
    (hout : ∀ p, (∀ m < n, ¬ InRange (countAddr tot seg j (s + 1 + m)) 4 p) →
      d'.get? p = d.get? p) :
    SegsAt tot seg j d0 d' (s + n) := by
  refine ⟨fun q h1 h2 p hp ↦ ?_, fun p hp ↦ ?_⟩
  · by_cases hqs : q ≤ s
    · rw [hout p fun m hm hin ↦ hP.dist (by omega) (by omega) (show q ≠ s + 1 + m by omega) hp hin]
      exact h.1 q h1 hqs p hp
    · have hq : q = s + 1 + (q - s - 1) := by omega
      rw [hq] at hp ⊢
      rw [hin (q - s - 1) (by omega) p hp, ← pre_add, show s + 1 + (q - s - 1) - 1 = s + (q - s - 1)
        by omega]
  · rw [hout p fun m hm ↦ hp (s + 1 + m) (by omega) (by omega)]
    exact h.2 p fun q h1 h2 ↦ hp q h1 (by omega)

/-- **The pass's memory**: after the `K` segments and the total, `slotScan`'s. -/
theorem SegsAt.eq_slotScan (hP : PcAt tot seg K P j cell sp d0) (h : SegsAt tot seg j d0 d K)
    {d' : DataMem}
    (hin : ∀ p, InRange (countAddr tot seg j 0) 4 p →
      d'.get? p = some (u32Byte (pre tot seg j d0 K) (p - countAddr tot seg j 0).toNat))
    (hout : ∀ p, ¬ InRange (countAddr tot seg j 0) 4 p → d'.get? p = d.get? p) (p : BitVec 64) :
    d'.get? p = (slotScan tot seg K j d0).get? p := by
  by_cases hw : ∃ q < K + 1, InRange (countAddr tot seg j q) 4 p
  · obtain ⟨q, hq, hp⟩ := hw
    rw [get?_slotScan hP.apart hP.lt d0 hq hp]
    rcases q with _ | q
    · rw [hin p hp, slotNew_zero]
    · rw [hout p (hP.dist (by omega) (by omega) (by omega) hp), h.1 (q + 1) (by omega) (by omega) p hp,
        slotNew_succ tot seg j d0 (by omega)]
      rfl
  · have hn : ¬ slotReg tot seg K j p := fun ⟨q, _, hq, _, hr⟩ ↦ hw ⟨q, by omega, hr⟩
    rw [(slots_taskRegions hP.apart).writes j hP.lt d0 p hn,
      hout p fun hp ↦ hw ⟨0, by omega, hp⟩]
    exact h.2 p fun q h1 h2 hp ↦ hw ⟨q, by omega, hp⟩

end

/-! ## The loops -/

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

section
variable {tot sp R9 R10 : BitVec 64} {seg : Nat → BitVec 64} {K P j : Nat} {cell : BitVec 64}
  {d0 : DataMem}

/-- **The remainder loop**: from `s` segments with `8 n` in R12, `n < 4`, the segments to
`s + n`. -/
theorem loop1 (hp : Placed code k) (hP : PcAt tot seg K P j cell sp d0)
    (hAddr : ∀ s < K, R9 + seg s + R10 * BitVec.ofNat 64 4 = countAddr tot seg j (s + 1))
    (hrs : ∀ s < K, ∀ i < 8, Rd (sp + BitVec.ofNat 64 (8 * s) + BitVec.ofNat 64 i))
    (hwc : ∀ q < K + 1, ∀ i < 4, Rd (countAddr tot seg j q + BitVec.ofNat 64 i) ∧
      Wr (countAddr tot seg j q + BitVec.ofNat 64 i))
    {R : MachineState → Prop} :
    ∀ n s, 0 < n → n < 4 → s + n ≤ K → ∀ st : MachineState,
      st.pc = Host.addrOf (k + b16Offset) → SegsAt tot seg j d0 st.data.dmem s →
      reg st.data .rbx = sp + BitVec.ofNat 64 (8 * s) →
      reg st.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 s % 2 ^ 32) →
      reg st.data .r12 = BitVec.ofNat 64 (8 * n) → reg st.data .r9 = R9 → reg st.data .r10 = R10 →
      (∀ st', SegsAt tot seg j d0 st'.data.dmem (s + n) →
        reg st'.data .rbx = sp + BitVec.ofNat 64 (8 * (s + n)) →
        reg st'.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 (s + n) % 2 ^ 32) →
        (∀ r ∈ seg1Kept, reg st'.data r = reg st.data r) → st'.data.df = st.data.df →
        st'.pc = Host.addrOf (k + b17Offset) → Eventually (step1Acc Rd Wr Host.exe) R st') →
      Eventually (step1Acc Rd Wr Host.exe) R st
  | 0, _, h, _, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | n + 1, s, _, hn4, hsn, st, hpc, hsg, hrbx, hrbp, hr12, hr9, hr10, cont => by
    have hs : s < K := by omega
    have hA := hP.cntNW (s + 1) (by omega)
    refine seg1_spec hp hpc hrbx (hsg.segw hP (by omega) hs)
      (by have := hP.spNW; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [hr9, hr10]; exact hAddr s hs) (hsg.mapped hP (by omega) (by omega) (by omega)) hA
      (apart_of_inRange (by decide) (by decide) hA
        (by have := hP.spNW; rw [toNat_add_ofNat _ _ (by omega)]; omega)
        fun p h ↦ hP.segApart (s + 1) (by omega) s hs p h) (hrs s hs) (hwc (s + 1) (by omega)) hrbp
      fun st1 hrbx1 hrbp1 hr121 hk1 hin1 hout1 hdf1 hpc1 ↦ ?_
    rw [hsg.wordOf_eq hP (by omega) (by omega) (by omega)] at hrbp1
    have hsg1 : SegsAt tot seg j d0 st1.data.dmem (s + 1) :=
      hsg.step hP (n := 1) (by omega)
        (fun m hm p hp ↦ by
          obtain rfl : m = 0 := by omega
          rw [hin1 p hp, u32Byte_mod32 _ (by exact hp), csum_zero]
          simp only [Nat.add_zero])
        fun p hp ↦ hout1 p (hp 0 (by decide))
    have hrbx1' : reg st1.data .rbx = sp + BitVec.ofNat 64 (8 * (s + 1)) := by
      rw [hrbx1, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, Nat.mul_succ]
    have hrbp1' : reg st1.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 (s + 1) % 2 ^ 32) := by
      rw [hrbp1, Nat.mod_add_mod, pre_add tot seg j d0 s 1, csum_succ, csum_zero, Nat.zero_add,
        Nat.add_zero]
    have hsub : reg st.data .r12 - 8#64 = BitVec.ofNat 64 (8 * n) := by
      rw [hr12]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    by_cases h0 : n = 0
    · subst h0
      rw [ite_eq_left (by rw [hsub]; rfl)] at hpc1
      exact cont st1 hsg1 hrbx1' hrbp1' hk1 hdf1 hpc1
    · rw [ite_eq_right (by
        rw [hsub]
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
        omega)] at hpc1
      have hk : ∀ r ∈ seg1Kept, reg st1.data r = reg st.data r := hk1
      refine loop1 hp hP hAddr hrs hwc n (s + 1) (by omega) (by omega) (by omega) st1 hpc1 hsg1 hrbx1'
        hrbp1' (hr121.trans hsub) ((hk .r9 (by simp [seg1Kept, segKept])).trans hr9)
        ((hk .r10 (by simp [seg1Kept, segKept])).trans hr10) fun st' h1 h2 h3 h4 h5 h6 ↦ ?_
      rw [show s + 1 + n = s + (n + 1) by omega] at h1 h2 h3
      exact cont st' h1 h2 h3 (fun r hr ↦ (h4 r hr).trans (hk r hr)) (h5.trans hdf1) h6

/-- **The unrolled loop**: from `s` segments, `K - s` a positive multiple of `4`, the segments to
`K`. -/
theorem loop4 (hp : Placed code k) (hP : PcAt tot seg K P j cell sp d0)
    (hAddr : ∀ s < K, R9 + seg s + R10 * BitVec.ofNat 64 4 = countAddr tot seg j (s + 1))
    (hrs : ∀ s < K, ∀ i < 8, Rd (sp + BitVec.ofNat 64 (8 * s) + BitVec.ofNat 64 i))
    (hwc : ∀ q < K + 1, ∀ i < 4, Rd (countAddr tot seg j q + BitVec.ofNat 64 i) ∧
      Wr (countAddr tot seg j q + BitVec.ofNat 64 i))
    {R : MachineState → Prop} :
    ∀ n s, 0 < n → s + 4 * n = K → ∀ st : MachineState,
      st.pc = Host.addrOf (k + b22Offset) → SegsAt tot seg j d0 st.data.dmem s →
      reg st.data .rbx = sp + BitVec.ofNat 64 (8 * s) →
      reg st.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 s % 2 ^ 32) →
      reg st.data .r11 = sp + BitVec.ofNat 64 (8 * K) → reg st.data .r9 = R9 →
      reg st.data .r10 = R10 →
      (∀ st', SegsAt tot seg j d0 st'.data.dmem K →
        reg st'.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 K % 2 ^ 32) →
        (∀ r ∈ segKept, reg st'.data r = reg st.data r) → st'.data.df = st.data.df →
        st'.pc = Host.addrOf (k + b23Offset) → Eventually (step1Acc Rd Wr Host.exe) R st') →
      Eventually (step1Acc Rd Wr Host.exe) R st
  | 0, _, h, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | n + 1, s, _, hsn, st, hpc, hsg, hrbx, hrbp, hr11, hr9, hr10, cont => by
    have hsp := hP.spNW
    have ha : ∀ m < 4, sp + BitVec.ofNat 64 (8 * s) + BitVec.ofNat 64 (8 * m) =
        sp + BitVec.ofNat 64 (8 * (s + m)) := fun m _ ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
    refine seg4_spec hp hpc (sg := fun m ↦ seg (s + m))
      (A := fun m ↦ countAddr tot seg j (s + 1 + m)) hrbx
      (fun m hm ↦ by rw [ha m hm]; exact hsg.segw hP (by omega) (by omega))
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (fun m hm ↦ by rw [hr9, hr10, hAddr (s + m) (by omega), Nat.add_right_comm])
      (fun m hm ↦ hsg.mapped hP (by omega) (by omega) (by omega))
      (fun m hm ↦ hP.cntNW _ (by omega))
      (fun m hm ↦ apart_of_inRange (by decide) (by decide) (hP.cntNW _ (by omega))
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p h hin ↦ by
          rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
            toNat_add_ofNat _ _ (by omega)] at hin
          refine hP.segApart _ (by omega) (s + (p.toNat - sp.toNat - 8 * s) / 8) (by omega) p h ?_
          rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
            toNat_add_ofNat _ _ (by omega)]
          omega)
      (bytes_words (w := 4) fun m hm ↦ by rw [ha m hm]; exact hrs (s + m) (by omega))
      (fun m hm ↦ hwc (s + 1 + m) (by omega))
      (fun m m' hm hm' hne ↦ apart_of_inRange (by decide) (by decide) (hP.cntNW _ (by omega))
        (hP.cntNW _ (by omega)) fun p h ↦ hP.dist (by omega) (by omega) (by omega) h)
      hrbp fun st1 hrbx1 hrbp1 hk1 hin1 hout1 hdf1 hpc1 ↦ ?_
    have hc : ∀ m, m ≤ 4 → csum (fun m ↦ wordOf st.data.dmem (countAddr tot seg j (s + 1 + m)) 4) m =
        csum (fun m ↦ wordOf d0 (countAddr tot seg j (s + 1 + m)) 4) m := by
      intro m hm
      simp only [csum]
      congr 1
      refine List.map_congr_left fun m' hm' ↦ ?_
      rw [List.mem_range] at hm'
      exact hsg.wordOf_eq hP (by omega) (by omega) (by omega)
    rw [hc 4 le_rfl] at hrbp1
    have hsg1 : SegsAt tot seg j d0 st1.data.dmem (s + 4) :=
      hsg.step hP (n := 4) (by omega)
        (fun m hm p hp ↦ by
          rw [hin1 m hm p hp, hc m (by omega), u32Byte_mod_add _ _ (by exact hp)])
        hout1
    have hrbp1' : reg st1.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 (s + 4) % 2 ^ 32) := by
      rw [hrbp1, Nat.mod_add_mod, pre_add tot seg j d0 s 4]
    have heq : sp + BitVec.ofNat 64 (8 * s) + 32#64 = sp + BitVec.ofNat 64 (8 * (s + 4)) := by
      rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, Nat.mul_add]
    rw [hr11, heq] at hpc1
    have hk : ∀ r ∈ segKept, reg st1.data r = reg st.data r := hk1
    by_cases h0 : n = 0
    · subst h0
      have hK : s + 4 = K := by omega
      rw [ite_eq_left (by rw [hK])] at hpc1
      rw [hK] at hsg1 hrbp1'
      exact cont st1 hsg1 hrbp1' hk hdf1 hpc1
    · rw [ite_eq_right (fun h ↦ absurd ((add_ofNat_eq_iff (by omega) (by omega)).mp h)
        (by omega))] at hpc1
      refine loop4 hp hP hAddr hrs hwc n (s + 4) (by omega) (by omega) st1 hpc1 hsg1
        (by rw [hrbx1, heq]) hrbp1' ((hk .r11 (by simp [segKept])).trans hr11)
        ((hk .r9 (by simp [segKept])).trans hr9) ((hk .r10 (by simp [segKept])).trans hr10)
        fun st' h1 h2 h3 h4 h5 ↦
          cont st' h1 h2 (fun r hr ↦ (h3 r hr).trans (hk r hr)) (h4.trans hdf1) h5

end

/-! ## A pc -/

/-- **`L10`** (`b23`): the total `x` written back to word `0`, at `A`, then `L11`. -/
theorem tot_spec (hp : Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b23Offset)) {A : BitVec 64} {x : Nat}
    (hrax : reg st.data .rax = A) (hmA : Mapped st.data.dmem A 4) (hnA : A.toNat + 4 ≤ 2 ^ 64)
    (hwr : ∀ i < 4, Rd (A + BitVec.ofNat 64 i) ∧ Wr (A + BitVec.ofNat 64 i))
    (hrbp : reg st.data .rbp = BitVec.ofNat 64 x) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b24Offset) ∧
      (∀ r ∈ pcKept, reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df ∧
      (∀ p, InRange A 4 p → st'.data.dmem.get? p = some (u32Byte x (p - A).toNat)) ∧
      ∀ p, ¬ InRange A 4 p → st'.data.dmem.get? p = st.data.dmem.get? p) st := by
  let env : Env := Env.ofMachine st.data [(A, 4)]
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨hmA, hnA⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm : Match env totS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show reg st.data .rax = A + BitVec.ofInt 64 0
      rw [hrax]
      exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hx23, hrax', hkeep, hmem⟩ := p23_out
  refine exec_atIn (at_code hp b23_in_code (by decide)) p23.run hwf (EnvIn.of ⟨rwIn hwr, trivial⟩)
    (fun _ h ↦ by rw [hx23] at h; cases h) hpc hm fun st' hm' hp' ↦ .done _ ⟨?_, ?_, hm'.df, ?_, ?_⟩
  · rw [hx23] at hp'
    simp only [PcOk] at hp'
    rw [hp', Nat.add_assoc, b23_next]
  · intro r hr
    by_cases hra : r = .rax
    · subst hra
      exact ((hm'.regs .rax _ hrax').trans (BitVec.add_zero _)).trans hrax.symm
    · exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep
        (by revert hr hra; cases r <;> simp [pcKept])
  · intro p hp
    have hval : (Sym.un .trunc .W32 (.reg .rbp)).eval env = BitVec.ofNat 64 (x % 2 ^ 32) := by
      show UnOp.apply .trunc .W32 (reg st.data .rbp) = _
      rw [hrbp, trunc32_ofNat]
    rw [get?_written hm' (r := 0) (v := .un .trunc .W32 (.reg .rbp)) rfl
      (by rw [hmem]; intro i hi; simp [findWrite, hi]) hp, hval, byteOf_mod32 _ hp]
  · intro p hp
    refine hm'.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ hp ?_
    rw [hmem, List.mem_singleton] at hw'
    subst hw'
    simp only [env, Env.ofMachine] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact (inRange_iff hnA).mpr ⟨by omega, by omega⟩

section
variable {tot sp vp R9 R10 : BitVec 64} {seg : Nat → BitVec 64} {K P j : Nat} {cell : BitVec 64}

/-- **A pc's pass** (`L14` to `L11`): with `K ≥ 1` segments, pc `j`'s counts made serial. -/
theorem pc_spec (hp : Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b14Offset)) (hP : PcAt tot seg K P j cell sp st.data.dmem)
    (hK : 1 ≤ K) (hrax : reg st.data .rax = countAddr tot seg j 0) (hrdx : reg st.data .rdx = vp)
    (hr9 : reg st.data .r9 = R9) (hr10 : reg st.data .r10 = R10)
    (hr11 : reg st.data .r11 = BitVec.ofNat 64 K)
    (hAddr : ∀ s < K, R9 + seg s + R10 * BitVec.ofNat 64 4 = countAddr tot seg j (s + 1))
    (hvsp : WordAt st.data.dmem (vp + 8#64) 8 sp.toNat) (hvK : WordAt st.data.dmem (vp + 16#64) 8 K)
    (hvnw : (vp + 8#64).toNat + 16 ≤ 2 ^ 64)
    (hrv : ∀ i < 16, Rd (vp + 8#64 + BitVec.ofNat 64 i))
    (hrs : ∀ s < K, ∀ i < 8, Rd (sp + BitVec.ofNat 64 (8 * s) + BitVec.ofNat 64 i))
    (hwc : ∀ q < K + 1, ∀ i < 4, Rd (countAddr tot seg j q + BitVec.ofNat 64 i) ∧
      Wr (countAddr tot seg j q + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b24Offset) ∧
      (∀ r ∈ pcKept, reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df ∧
      ∀ p, st'.data.dmem.get? p = (slotScan tot seg K j st.data.dmem).get? p) st := by
  obtain ⟨d0, hd0⟩ : ∃ d0, st.data.dmem = d0 := ⟨_, rfl⟩
  rw [hd0] at hP hvsp hvK ⊢
  have hsp := hP.spNW
  have hK64 : 8 * K < 2 ^ 64 := by omega
  -- `b14`: the total, `sp`, `8 K - 8` and `K mod 4`.
  let env : Env := { Env.ofMachine st.data [(vp + 8#64, 16), (countAddr tot seg j 0, 4)] with
    roRegions := [0, 1] }
  have hmv : Mapped d0 (vp + 8#64) 16 := fun i hi ↦ by
    by_cases h8 : i < 8
    · exact hvsp.1 i h8
    · have := hvK.1 (i - 8) (by omega)
      rwa [show vp + 16#64 + BitVec.ofNat 64 (i - 8) = vp + 8#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega] at this
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨by rw [← hd0] at hmv; exact hmv, hvnw⟩,
      ⟨by have := hP.cntM 0 (by omega); rw [← hd0] at this; exact this, hP.cntNW 0 (by omega)⟩,
      trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r ∈ [0, 1] by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp) hr
  have hm : Match env pcS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rdx = vp + 8#64 + BitVec.ofInt 64 (-8)
      rw [hrdx, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
    · show reg st.data .rax = countAddr tot seg j 0 + BitVec.ofInt 64 0
      rw [hrax]
      exact (BitVec.add_zero _).symm
  obtain ⟨hx14, hrbp14, hr1214, hr1414, hr1514, hrax14, hrdx14, hk14, hmem14⟩ := p14_out
  refine exec_atIn (at_code hp b14_in_code (by decide)) p14.run hwf
    (EnvIn.of ⟨roIn (ro := [0, 1]) (by decide) hrv, roIn (ro := [0, 1]) (by decide)
      fun i hi ↦ (hwc 0 (by omega) i hi).1, trivial⟩)
    (fun _ h ↦ by rw [hx14] at h; cases h) hpc hm fun st1 hm1 hp1 ↦ ?_
  rw [hx14] at hp1
  have hd1 : st1.data.dmem = d0 := (hm1.dmem_eq_ro hwf hmem14).trans hd0
  have hr11e : env.regs .r11 = BitVec.ofNat 64 K := hr11
  have hlast : lastS.eval env = BitVec.ofNat 64 (8 * K - 8) := by
    simp only [lastS, Sym.eval, hr11e]
    exact lastS_apply hK hK64
  have hrem : remS.eval env = BitVec.ofNat 64 (K % 4) := by
    simp only [remS, Sym.eval, hlast]
    exact remS_apply hK hK64
  have hk1 : ∀ r ∈ pcKept, reg st1.data r = reg st.data r := by
    intro r hr
    by_cases hra : r = .rax
    · subst hra
      exact ((hm1.regs .rax _ hrax14).trans (BitVec.add_zero _)).trans hrax.symm
    by_cases hrd : r = .rdx
    · subst hrd
      refine (hm1.regs .rdx _ hrdx14).trans ?_
      show vp + 8#64 + BitVec.ofInt 64 (-8) = reg st.data .rdx
      rw [hrdx, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
    exact reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk14
      (by revert hr hra hrd; cases r <;> simp [pcKept])
  have hr11_1 : reg st1.data .r11 = BitVec.ofNat 64 K :=
    (reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk14 (by simp)).trans hr11
  have hr14_1 : reg st1.data .r14 = sp := by
    refine (hm1.regs .r14 _ hr1414).trans ?_
    show env.load 0 0 8 = sp
    rw [load_eq_wordOf, show env.base 0 + BitVec.ofNat 64 0 = vp + 8#64 from BitVec.add_zero _]
    show BitVec.ofNat 64 (wordOf st.data.dmem (vp + 8#64) 8) = sp
    rw [hd0, hvsp.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr15_1 : reg st1.data .r15 = BitVec.ofNat 64 (8 * K - 8) := (hm1.regs .r15 _ hr1514).trans hlast
  have hrbp_1 : reg st1.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 0 % 2 ^ 32) := by
    refine (hm1.regs .rbp _ hrbp14).trans ?_
    show env.load 1 0 4 = _
    rw [load_eq_wordOf, show env.base 1 + BitVec.ofNat 64 0 = countAddr tot seg j 0 from
      BitVec.add_zero _]
    show BitVec.ofNat 64 (wordOf st.data.dmem (countAddr tot seg j 0) 4) = _
    rw [hd0, pre, show csum (fun q ↦ wordOf d0 (countAddr tot seg j (q + 1)) 4) 0 = 0 from rfl,
      Nat.add_zero, Nat.mod_eq_of_lt (wordOf_lt32 _ _)]
  have hrem1 : reg st1.data .r12 = BitVec.ofNat 64 (K % 4) := (hm1.regs .r12 _ hr1214).trans hrem
  have hc24 : ∀ st' : MachineState, reg st'.data .r15 = BitVec.ofNat 64 (8 * K - 8) →
      (SBool.cmp .ult .W64 (.reg .r15) (.lit 24)).eval (Env.ofMachine st'.data []) =
        decide (K < 4) := fun st' h ↦ by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
    rw [show st'.data.regs.get64 .r15 = _ from h]
    exact ult24_ofNat hK hK64
  have hP1 : PcAt tot seg K P j cell sp st1.data.dmem := hd1 ▸ hP
  have hseg0 : SegsAt tot seg j d0 st1.data.dmem 0 := hd1 ▸ segsAt_zero tot seg j d0
  -- The total written back, at `L10`.
  have tail : ∀ st5 : MachineState, st5.pc = Host.addrOf (k + b23Offset) →
      SegsAt tot seg j d0 st5.data.dmem K →
      reg st5.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 K % 2 ^ 32) →
      (∀ r ∈ pcKept, reg st5.data r = reg st.data r) → st5.data.df = st.data.df →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b24Offset) ∧
        (∀ r ∈ pcKept, reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df ∧
        ∀ p, st'.data.dmem.get? p = (slotScan tot seg K j d0).get? p) st5 := by
    intro st5 hpc5 hs5 hrbp5 hk5 hdf5
    refine (tot_spec hp hpc5 ((hk5 .rax (by simp [pcKept])).trans hrax)
      (hs5.mapped hP (le_refl K) (by omega) (Or.inl rfl)) (hP.cntNW 0 (by omega)) (hwc 0 (by omega)) hrbp5).monoR
      fun st6 ⟨hpc6, hk6, hdf6, hin6, hout6⟩ ↦ ⟨hpc6, fun r hr ↦ (hk6 r hr).trans (hk5 r hr),
        hdf6.trans hdf5, hs5.eq_slotScan hP
          (fun p hp ↦ by rw [hin6 p hp, u32Byte_mod32 _ (by exact hp)]) hout6⟩
  -- The unrolled loop from `s` segments, `K - s` a positive multiple of `4`, at `L19`.
  have from19 : ∀ (s : Nat) (st4 : MachineState), st4.pc = Host.addrOf (k + b21Offset) →
      s + 4 ≤ K → (K - s) % 4 = 0 → SegsAt tot seg j d0 st4.data.dmem s →
      reg st4.data .r14 = sp → reg st4.data .rbx = sp + BitVec.ofNat 64 (8 * s) →
      reg st4.data .rbp = BitVec.ofNat 64 (pre tot seg j d0 s % 2 ^ 32) →
      reg st4.data .r11 = BitVec.ofNat 64 K →
      (∀ r ∈ pcKept, reg st4.data r = reg st.data r) → st4.data.df = st.data.df →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b24Offset) ∧
        (∀ r ∈ pcKept, reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df ∧
        ∀ p, st'.data.dmem.get? p = (slotScan tot seg K j d0).get? p) st4 := by
    intro s st4 hpc4 hs4 hK4 hsg4 hr14 hrbx4 hrbp4 hr114 hk4 hdf4
    refine run_free (at_code hp b21_in_code (by decide)) p21.run
      (fun _ h ↦ by rw [p21_out.1] at h; cases h) p21_out.2.2.2 hpc4 fun st5 hr5 hd5 hdf5 hp5 ↦ ?_
    obtain ⟨hx21, hr1121, hk21, -⟩ := p21_out
    rw [hx21] at hp5
    simp only [PcOk] at hp5
    rw [Nat.add_assoc, b21_next] at hp5
    have hk5 : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r12,
        .r13, .r14, .r15], reg st5.data r = reg st4.data r := fun r hr ↦ reg_of_keepsAll hr5 hk21 hr
    have hr115 : reg st5.data .r11 = sp + BitVec.ofNat 64 (8 * K) := by
      refine (hr5 _ _ hr1121).trans ?_
      simp only [Sym.eval, Env.ofMachine_regs]
      rw [show st4.data.regs.get64 .r14 = sp from hr14, show st4.data.regs.get64 .r11 = _ from hr114]
      exact end_apply sp K
    refine loop4 hp hP hAddr hrs hwc ((K - s) / 4) s (by omega) (by omega) st5 hp5 (hd5 ▸ hsg4)
      ((hk5 .rbx (by simp)).trans hrbx4) ((hk5 .rbp (by simp)).trans hrbp4) hr115
      ((hk5 .r9 (by simp)).trans ((hk4 .r9 (by simp [pcKept])).trans hr9))
      ((hk5 .r10 (by simp)).trans ((hk4 .r10 (by simp [pcKept])).trans hr10))
      fun st6 hs6 hrbp6 hk6 hdf6 hpc6 ↦ tail st6 hpc6 hs6 hrbp6
        (fun r hr ↦ (hk6 r (by revert hr; cases r <;> simp [pcKept, segKept])).trans
          ((hk5 r (by revert hr; cases r <;> simp [pcKept])).trans (hk4 r hr)))
        (hdf6.trans (hdf5.trans hdf4))
  by_cases h4 : K % 4 = 0
  · -- `L15` (`b20`): no remainder.
    have hp1' := pc_cond_true hp1 (by
      simp only [SBool.eval, Sym.eval, hrem]
      rw [eq32_ofNat (Nat.mod_lt _ (by decide))]
      exact decide_eq_true h4)
    rw [show Kraken.label! label_15 = Host.addrOf (k + b20Offset) from hp.label label_15_at] at hp1'
    refine run_free (at_code hp b20_in_code (by decide)) p20.run
      (fun _ h ↦ by rw [p20_out.1] at h; cases h) p20_out.2.2.2 hp1' fun st2 hr2 hd2 hdf2 hp2 ↦ ?_
    obtain ⟨hx20, hrbx20, hk20, -⟩ := p20_out
    rw [hx20] at hp2
    have hp2' := pc_cond_false hp2 (by rw [hc24 _ hr15_1]; exact decide_eq_false (by omega))
    rw [Nat.add_assoc, b20_next] at hp2'
    have hk2 : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12,
        .r13, .r14, .r15], reg st2.data r = reg st1.data r := fun r hr ↦ reg_of_keepsAll hr2 hk20 hr
    refine from19 0 st2 hp2' (by omega) (by omega) (hd2 ▸ hseg0)
      ((hk2 .r14 (by simp)).trans hr14_1) ?_ ((hk2 .rbp (by simp)).trans hrbp_1)
      ((hk2 .r11 (by simp)).trans hr11_1)
      (fun r hr ↦ (hk2 r (by revert hr; cases r <;> simp [pcKept])).trans (hk1 r hr))
      (hdf2.trans hm1.df)
    refine (hr2 _ _ hrbx20).trans ?_
    show reg st1.data .r14 = _
    rw [hr14_1, Nat.mul_zero, BitVec.add_zero]
  · -- `b15`, then the remainder loop (`L17`).
    have hp1' := pc_cond_false hp1 (by
      simp only [SBool.eval, Sym.eval, hrem]
      rw [eq32_ofNat (Nat.mod_lt _ (by decide))]
      exact decide_eq_false h4)
    rw [Nat.add_assoc, b14_next] at hp1'
    refine run_free (at_code hp b15_in_code (by decide)) p15.run
      (fun _ h ↦ by rw [p15_out.1] at h; cases h) p15_out.2.2.2.2 hp1' fun st2 hr2 hd2 hdf2 hp2 ↦ ?_
    obtain ⟨hx15, hr1215, hrbx15, hk15, -⟩ := p15_out
    rw [hx15] at hp2
    simp only [PcOk] at hp2
    rw [Nat.add_assoc, b15_next] at hp2
    have hk2 : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r13,
        .r14, .r15], reg st2.data r = reg st1.data r := fun r hr ↦ reg_of_keepsAll hr2 hk15 hr
    have hr122 : reg st2.data .r12 = BitVec.ofNat 64 (8 * (K % 4)) := by
      refine (hr2 _ _ hr1215).trans ?_
      simp only [Sym.eval, Env.ofMachine_regs]
      rw [show st1.data.regs.get64 .r12 = _ from hrem1]
      exact shl3_apply (Nat.mod_lt _ (by decide))
    have hrbx2 : reg st2.data .rbx = sp + BitVec.ofNat 64 (8 * 0) := by
      refine (hr2 _ _ hrbx15).trans ?_
      show reg st1.data .r14 = _
      rw [hr14_1, Nat.mul_zero, BitVec.add_zero]
    refine loop1 hp hP hAddr hrs hwc (K % 4) 0 (by omega) (Nat.mod_lt _ (by decide)) (by omega) st2 hp2
      (hd2 ▸ hseg0) hrbx2 ((hk2 .rbp (by simp)).trans hrbp_1) hr122
      ((hk2 .r9 (by simp)).trans ((hk1 .r9 (by simp [pcKept])).trans hr9))
      ((hk2 .r10 (by simp)).trans ((hk1 .r10 (by simp [pcKept])).trans hr10))
      fun st3 hs3 hrbx3 hrbp3 hk3 hdf3 hpc3 ↦ ?_
    rw [Nat.zero_add] at hs3 hrbx3 hrbp3
    have hk32 : ∀ r ∈ pcKept, reg st3.data r = reg st.data r := fun r hr ↦
      (hk3 r (by revert hr; cases r <;> simp [pcKept, seg1Kept, segKept])).trans
        ((hk2 r (by revert hr; cases r <;> simp [pcKept])).trans (hk1 r hr))
    have hdf32 : st3.data.df = st.data.df := hdf3.trans (hdf2.trans hm1.df)
    -- `b17`: `K < 4`, or the unrolled loop.
    refine run_free (at_code hp b17_in_code (by decide)) p17.run
      (fun _ h ↦ by rw [p17_out.1] at h; cases h) p17_out.2.2 hpc3 fun st4 hr4 hd4 hdf4' hp4 ↦ ?_
    rw [p17_out.1] at hp4
    have h4' : ∀ r, reg st4.data r = reg st3.data r :=
      fun r ↦ reg_of_keepsAll hr4 p17_out.2.1 (mem_allRegs r)
    have hr15_3 : reg st3.data .r15 = BitVec.ofNat 64 (8 * K - 8) :=
      (hk3 .r15 (by simp [seg1Kept, segKept])).trans ((hk2 .r15 (by simp)).trans hr15_1)
    by_cases hlt : K < 4
    · have hp4' := pc_cond_false hp4 (by
        show (!(SBool.cmp .ult .W64 (.reg .r15) (.lit 24)).eval (Env.ofMachine st3.data [])) = _
        rw [hc24 _ hr15_3]
        simp [hlt])
      rw [Nat.add_assoc, b17_next] at hp4'
      refine run_free (at_code hp b18_in_code (by decide)) p18.run
        (fun _ h ↦ by rw [p18_out.1] at h; cases h) (by rw [p18_out.2]; rfl) hp4'
        fun st5 hr5 hd5 hdf5 hp5 ↦ ?_
      rw [p18_out.1] at hp5
      simp only [PcOk] at hp5
      rw [show Kraken.label! label_10 = Host.addrOf (k + b23Offset) from hp.label label_10_at]
        at hp5
      have h5 : ∀ r, reg st5.data r = reg st4.data r :=
        fun r ↦ hr5 r (.reg r) (by rw [p18_out.2]; exact noneS_reg r)
      rw [Nat.mod_eq_of_lt hlt] at hs3 hrbp3
      exact tail st5 hp5 (hd5 ▸ hd4 ▸ hs3) ((h5 _).trans ((h4' _).trans hrbp3))
        (fun r hr ↦ (h5 r).trans ((h4' r).trans (hk32 r hr)))
        (hdf5.trans (hdf4'.trans hdf32))
    · have hp4' := pc_cond_true hp4 (by
        show (!(SBool.cmp .ult .W64 (.reg .r15) (.lit 24)).eval (Env.ofMachine st3.data [])) = _
        rw [hc24 _ hr15_3]
        simp [hlt])
      rw [show Kraken.label! label_19 = Host.addrOf (k + b21Offset) from hp.label label_19_at]
        at hp4'
      exact from19 (K % 4) st4 hp4' (by omega) (by omega) (hd4 ▸ hs3)
        ((h4' _).trans ((hk3 .r14 (by simp [seg1Kept])).trans ((hk2 .r14 (by simp)).trans hr14_1)))
        ((h4' _).trans hrbx3) ((h4' _).trans hrbp3)
        ((h4' _).trans ((hk3 .r11 (by simp [seg1Kept, segKept])).trans
          ((hk2 .r11 (by simp)).trans hr11_1)))
        (fun r hr ↦ (h4' r).trans (hk32 r hr))
        (hdf4'.trans hdf32)

end

end

end ProverX64V3Clmul.Pool.FinishCounts
