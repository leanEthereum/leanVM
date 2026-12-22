module

public import ProverX64V3Clmul.Mle.FillDbl.Block
public import ProverX64V3Clmul.Mle.FillDbl.Contract
public import ProverAsm.Mle.Eq
public import ProverAsm.Runtime.Bytes

/-!
# `fill_eq_doubling`'s block loop on x86-64

**`block_loop`**: from the block loop's head (directive 64) after `q < B` blocks of a level of
`half = 4 B` entries, the machine reaches the tail (directive 160) after all `B`, with `out[..2 half]`
the level's (`levelPartial old rk half half`, `ProverAsm.Mle.doublingLevel_eq`'s form), the general
registers of `blockKept`, the table and `rk`'s registers as they were, and every byte outside
`out[..2 half]` too. Each turn is `block_step`; `BlockInv` is the invariant.
-/

namespace ProverX64V3Clmul.Mle.FillDbl

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Mle ProverX64V3Clmul.Field.MultilinearFillEqDoubling
open ProverX64V3Clmul.Mle.EqEval (EAt)

public section

/-! ## Addresses and words -/

theorem addr_ofNat_add (a : BitVec 64) (c i : Nat) :
    a + BitVec.ofNat 64 c + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (c + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- An address `c` bytes above `a` that does not wrap around. -/
theorem toNat_add_ofNat {a : BitVec 64} {c : Nat} (h : a.toNat + c < 2 ^ 64) :
    (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
    Nat.mod_eq_of_lt h]

/-- An element survives a change of memory that keeps its 24 bytes. -/
theorem eAt_of_agree {d d' : DataMem} {a : BitVec 64} {x : E} (h : EAt d a x)
    (he : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    EAt d' a x := by
  refine ⟨h.1.of_agree fun i hi ↦ he i (by omega), h.2.1.of_agree fun i hi ↦ ?_,
    h.2.2.of_agree fun i hi ↦ ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_ofNat_add]
    exact he _ (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_ofNat_add]
    exact he _ (by omega)

/-- The addresses of `out[x]`'s bytes. -/
theorem out_addr (O : BitVec 64) (x i : Nat) :
    O + BitVec.ofNat 64 (24 * x) + BitVec.ofNat 64 i = O + BitVec.ofNat 64 (24 * x + i) :=
  addr_ofNat_add O _ _

/-! ## The invariant -/

/-- `levelPartial` after `k` elements, between the elements it changes. -/
theorem levelPartial_lo (old : Buf E) (rk : E) {half k x : Nat} (hx : x < k) :
    levelPartial old rk half k x = old x + old x * rk := by
  simp [levelPartial, hx]

theorem levelPartial_hi (old : Buf E) (rk : E) {half k x : Nat} (hk : k ≤ half)
    (hx : half ≤ x ∧ x < half + k) : levelPartial old rk half k x = old (x - half) * rk := by
  simp only [levelPartial, show ¬ x < k by omega, hx, and_self, ↓reduceIte]

theorem levelPartial_step (old : Buf E) (rk : E) {half k x : Nat} (hk : k + 4 ≤ half)
    (hx : ¬ (k ≤ x ∧ x < k + 4)) (hx' : ¬ (half + k ≤ x ∧ x < half + k + 4)) :
    levelPartial old rk half (k + 4) x = levelPartial old rk half k x := by
  simp only [levelPartial]
  split_ifs <;> first | rfl | omega

end

@[expose] public section

/-- At the block loop's head after `q` of `B` blocks of a level of `half` entries: `out[..2 half]`
is `levelPartial old rk half (4 q)` where it is set, the rest as at the loop's start `d0`. -/
structure BlockInv (old : Buf E) (rk : E) (O : BitVec 64) (half B q : Nat)
    (d0 d : MachineData) : Prop where
  r9 : reg d .r9 = O + BitVec.ofNat 64 (96 * q + 64)
  rbp : reg d .rbp = BitVec.ofNat 64 (24 * half)
  r13 : reg d .r13 = BitVec.ofNat 64 (B - q)
  kept : ∀ q' ∈ blockKept, reg d q' = reg d0 q'
  tab : TableReg d.zmms
  rkr : RkRegs (ProverAsm.Mle.F192.ofE rk) d.zmms
  part : ∀ x, x < half ∨ (half ≤ x ∧ x < half + 4 * q) →
    EAt d.dmem (O + BitVec.ofNat 64 (24 * x)) (levelPartial old rk half (4 * q) x)
  mapped : Mapped d.dmem O (48 * half)
  same : ∀ p, ¬ InRange O (48 * half) p → d.dmem.get? p = d0.dmem.get? p
  keptMem : Kept d0.dmem d.dmem

end

public section

variable [Host] {k : Nat}

/-- **One turn of the block loop.** -/
theorem block_turn (hp : Placed code k) {old : Buf E} {rk : E} {O : BitVec 64} {half B q : Nat}
    (hB : half = 4 * B) (hq : q < B) (hnw : NoWrap O (48 * half)) {d0 : MachineData}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 64))
    (hI : BlockInv old rk O half B q d0 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + 64) ∧ q + 1 < B ∨ st'.pc = Host.addrOf (k + 160) ∧ q + 1 = B) ∧
      BlockInv old rk O half B (q + 1) d0 st'.data) st := by
  have hnw' : O.toNat + 48 * half ≤ 2 ^ 64 := hnw
  have hB64 : B < 2 ^ 64 := by omega
  let lo := O + BitVec.ofNat 64 (96 * q)
  let hi := O + BitVec.ofNat 64 (24 * half + 96 * q)
  have hlo : lo.toNat = O.toNat + 96 * q := toNat_add_ofNat (by omega)
  have hhi : hi.toNat = O.toNat + (24 * half + 96 * q) := toNat_add_ofNat (by omega)
  have hloe : ∀ e, lo + BitVec.ofNat 64 (24 * e) = O + BitVec.ofNat 64 (24 * (4 * q + e)) :=
    fun e ↦ by rw [addr_ofNat_add]; congr 2; omega
  have hhie : ∀ e, hi + BitVec.ofNat 64 (24 * e) =
      O + BitVec.ofNat 64 (24 * (half + 4 * q + e)) :=
    fun e ↦ by rw [addr_ofNat_add]; congr 2; omega
  have hr9 : reg st.data .r9 = lo + 64#64 := by
    rw [hI.r9, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
      addr_ofNat_add]
  have hrbp : reg st.data .r9 + reg st.data .rbp = hi + 64#64 := by
    rw [hI.r9, hI.rbp, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
      addr_ofNat_add, addr_ofNat_add]
    congr 2
    omega
  have hL : ∀ e < 4, EAt st.data.dmem (lo + BitVec.ofNat 64 (24 * e)) (old (4 * q + e)) :=
    fun e he ↦ by
      rw [hloe]
      have := hI.part (4 * q + e) (.inl (by omega))
      simp only [levelPartial, show ¬ 4 * q + e < 4 * q by omega,
        show ¬ (half ≤ 4 * q + e ∧ 4 * q + e < half + 4 * q) by omega, ↓reduceIte] at this
      exact this
  have hmhi : Mapped st.data.dmem hi 96 := fun j hj ↦ by
    have := hI.mapped (24 * half + 96 * q + j) (by omega)
    rw [addr_ofNat_add]
    exact this
  have hap : Apart lo 96 hi 96 := by
    unfold Apart
    rw [hlo, hhi]
    omega
  refine (block_step hp hpc hr9 hrbp hI.tab hI.rkr hL hmhi (by unfold NoWrap; omega)
    (by unfold NoWrap; omega) hap).mono fun st' ⟨hbr, hkp, h9, h13, htab, hrk, hlo', hhi', hout⟩ ↦ ?_
  -- Bytes of `out` outside the block's 192 are as they were.
  have hsame : ∀ x i, i < 24 → ¬ (4 * q ≤ x ∧ x < 4 * q + 4) →
      ¬ (half + 4 * q ≤ x ∧ x < half + 4 * q + 4) → x < 2 * half →
      st'.data.dmem.get? (O + BitVec.ofNat 64 (24 * x) + BitVec.ofNat 64 i) =
        st.data.dmem.get? (O + BitVec.ofNat 64 (24 * x) + BitVec.ofNat 64 i) := by
    intro x i hi h1 h2 hx
    rw [out_addr]
    have hp : (O + BitVec.ofNat 64 (24 * x + i)).toNat = O.toNat + (24 * x + i) :=
      toNat_add_ofNat (by omega)
    refine hout _ (fun h ↦ ?_) (fun h ↦ ?_)
    · rw [inRange_iff (by unfold NoWrap at *; omega), hp, hlo] at h
      omega
    · rw [inRange_iff (by unfold NoWrap at *; omega), hp, hhi] at h
      omega
  have h13' : reg st.data .r13 - 1#64 = BitVec.ofNat 64 (B - (q + 1)) := by
    rw [hI.r13, show B - q = B - (q + 1) + 1 by omega, BitVec.ofNat_add,
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_sub_cancel]
  have hmap' : Mapped st'.data.dmem O (48 * half) := by
    intro j hj
    obtain ⟨x, i, hi, rfl⟩ : ∃ x i, i < 24 ∧ j = 24 * x + i := ⟨j / 24, j % 24, by omega, by omega⟩
    rw [← out_addr]
    by_cases hb : 4 * q ≤ x ∧ x < 4 * q + 4
    · obtain ⟨e, rfl⟩ : ∃ e, x = 4 * q + e := ⟨x - 4 * q, by omega⟩
      have := (hlo' e (by omega)).mapped i hi
      rwa [hloe] at this
    by_cases hb' : half + 4 * q ≤ x ∧ x < half + 4 * q + 4
    · obtain ⟨e, rfl⟩ : ∃ e, x = half + 4 * q + e := ⟨x - (half + 4 * q), by omega⟩
      have := (hhi' e (by omega)).mapped i hi
      rwa [hhie] at this
    · rw [hsame x i hi hb hb' (by omega), out_addr]
      exact hI.mapped _ hj
  refine ⟨?_, ⟨?_, ?_, ?_, fun q' hq' ↦ (hkp q' hq').trans (hI.kept q' hq'), htab, hrk, ?_, ?_, ?_, ?_⟩⟩
  · rw [h13'] at hbr
    rcases hbr with ⟨hpc', hne⟩ | ⟨hpc', heq⟩
    · refine .inl ⟨hpc', ?_⟩
      by_contra hc
      exact hne (by rw [show B - (q + 1) = 0 by omega])
    · refine .inr ⟨hpc', ?_⟩
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega
  · rw [h9, hI.r9, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
      addr_ofNat_add]
    congr 2
  · exact (hkp .rbp (by simp [blockKept])).trans hI.rbp
  · rw [h13, h13']
  · intro x hx
    by_cases hb : 4 * q ≤ x ∧ x < 4 * q + 4
    · obtain ⟨e, rfl⟩ : ∃ e, x = 4 * q + e := ⟨x - 4 * q, by omega⟩
      have := hlo' e (by omega)
      rw [hloe] at this
      rw [show 4 * (q + 1) = 4 * q + 4 by omega, levelPartial_lo _ _ (by omega), mul_comm (old _)]
      exact this
    by_cases hb' : half + 4 * q ≤ x ∧ x < half + 4 * q + 4
    · obtain ⟨e, rfl⟩ : ∃ e, x = half + 4 * q + e := ⟨x - (half + 4 * q), by omega⟩
      have := hhi' e (by omega)
      rw [hhie] at this
      rw [show 4 * (q + 1) = 4 * q + 4 by omega, levelPartial_hi _ _ (by omega) (by omega),
        show half + 4 * q + e - half = 4 * q + e by omega, mul_comm (old (4 * q + e)) rk]
      exact this
    · rw [show 4 * (q + 1) = 4 * q + 4 by omega, levelPartial_step _ _ (by omega) hb hb']
      exact eAt_of_agree (hI.part x (by omega)) fun i hi ↦ hsame x i hi hb hb' (by omega)
  · exact hmap'
  · intro p hp
    refine (hout p (fun h ↦ hp ?_) (fun h ↦ hp ?_)).trans (hI.same p hp)
    · rw [inRange_iff (by unfold NoWrap at *; omega), hlo] at h
      rw [inRange_iff hnw]
      omega
    · rw [inRange_iff (by unfold NoWrap at *; omega), hhi] at h
      rw [inRange_iff hnw]
      omega
  · intro p hpm
    by_cases hin : InRange O (48 * half) p
    · rw [inRange_iff hnw] at hin
      obtain ⟨j, hj, rfl⟩ : ∃ j, j < 48 * half ∧ p = O + BitVec.ofNat 64 j :=
        ⟨p.toNat - O.toNat, by omega, by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat (by omega)]
          omega⟩
      exact hmap' j hj
    · rw [hout p (fun h ↦ hin ?_) (fun h ↦ hin ?_)]
      · exact hI.keptMem p hpm
      · rw [inRange_iff (by unfold NoWrap at *; omega), hlo] at h
        rw [inRange_iff hnw]
        omega
      · rw [inRange_iff (by unfold NoWrap at *; omega), hhi] at h
        rw [inRange_iff hnw]
        omega

/-- **The block loop**: from block `q < B`, all `B`. -/
theorem block_loop (hp : Placed code k) {old : Buf E} {rk : E} {O : BitVec 64} {half B : Nat}
    (hB : half = 4 * B) (hnw : NoWrap O (48 * half)) {d0 : MachineData} :
    ∀ (e q : Nat) (st : MachineState), e = B - q → q < B → st.pc = Host.addrOf (k + 64) →
      BlockInv old rk O half B q d0 st.data →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 160) ∧
        BlockInv old rk O half B B d0 st'.data) st := by
  intro e
  induction e with
  | zero => intro q st he hq; omega
  | succ e ih =>
    intro q st he hq hpc hI
    refine Eventually.bind (block_turn hp hB hq hnw hpc hI) fun st' ⟨hbr, hI'⟩ ↦ ?_
    rcases hbr with ⟨hpc', hq'⟩ | ⟨hpc', hq'⟩
    · exact ih (q + 1) st' (by omega) hq' hpc' hI'
    · exact .done _ ⟨hpc', hq' ▸ hI'⟩

end

end ProverX64V3Clmul.Mle.FillDbl
