/-
  Rv64mc.Proof.Transcript.MerkleP.Leaves

  The leaves of `Transcript::merkle`, once every check passed: the capacity's check and `alloc` of `16 n` bytes
  (`coll_ok`, instruction 204), the copy of each path's leaf slice (its pointer and length) into the buffer
  (`loop4`, head at instruction 274, by induction on the paths left), and the exit's stores of the vector into the
  slot (`fin_ok`, instruction 288), where the slot is a `Vec` of slices each the leaf of its path and the
  transcript the Model's next state (`TranscriptAt.bump`: the opening offset one more).

  ## Main definitions

  * `L4Inv`, `FInv`

  ## Main results

  * `baseP_fresh2`, `coll_ok`, `loop4`, `TranscriptAt.bump`, `fin_ok`
-/

import Rv64mc.Proof.Transcript.MerkleP.Roots

namespace Rv64mc.Proof.Transcript.MerkleP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.MerkleT (BaseR OffOut add_ofNat_add shl8 shl56 cap_ok copy_step)
open Rv64mc.Gen.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

set_option hygiene false in
/-- `BaseR` and the slot's register at a stop, the memory's `BaseP` given. -/
local macro "base_regs" hm:term : term =>
  `(⟨⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
    by rv_close⟩, $hm, by rv_close⟩)

/-- The leaf slices of the opening's first `j` paths (at `P`) copied into the buffer at `buf`. -/
def Copied (m M : MachineState) (P buf : Word) (j : Nat) : Prop :=
  ∀ k < j, M.getMem (buf + BitVec.ofNat 64 (16 * k)) = m.getMem (P + BitVec.ofNat 64 (56 * k + 8)) ∧
    M.getMem (buf + BitVec.ofNat 64 (16 * k + 8)) = m.getMem (P + BitVec.ofNat 64 (56 * k + 16))

/-- The fourth loop's head (instruction 274), `k` of the `n` leaves left to copy into the buffer `buf` allocated
    since the entry. -/
def L4Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (o : Word) (n k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  BaseO env ret top regs m R M ∧ R .x13 = BitVec.ofNat 64 n ∧ R .x15 = BitVec.ofNat 64 n ∧
    1 ≤ k ∧ k ≤ n ∧ 16 * n < 2 ^ 63 ∧
    (env.next m).toNat ≤ (R .x12).toNat ∧ (R .x12).toNat + 16 * n ≤ (env.next M).toNat ∧
    (R .x12).toNat % 8 = 0 ∧
    (R .x8).toNat = (R .x12).toNat + 8 + 16 * n ∧
    R .x14 = R .x12 + BitVec.ofNat 64 (8 + 16 * (n - k)) ∧
    R .x11 = m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * (n - k)) ∧
    Copied m M (m.getMem (o + 8#64)) (R .x12) (n - k)

/-- The exit's stores (instruction 288): the vector's capacity and length `n` in `x13`, `x15`, its buffer in `x12`,
    allocated since the entry unless empty, each slice copied. -/
def FInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (o : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  BaseO env ret top regs m R M ∧ R .x13 = BitVec.ofNat 64 n ∧ R .x15 = BitVec.ofNat 64 n ∧ 16 * n < 2 ^ 63 ∧
    (n = 0 ∨ ((env.next m).toNat ≤ (R .x12).toNat ∧ (R .x12).toNat + 16 * n ≤ (env.next M).toNat)) ∧
    Copied m M (m.getMem (o + 8#64)) (R .x12) n

set_option rv_sym.heap true in
/-- The leaves' collection: the capacity's check, `alloc`, on to the copy or the exit. -/
theorem coll_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needA needH : Nat} (hnA : 80 + needA ≤ need)
    (hnH : 80 + needH ≤ need) (hac : AllocSpec env p L.alloc.idx needA)
    (hhe : NoReturn env p L.handleError.idx needH) {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {o : Word} {ph : List Opening}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTl : (regs .x11).toNat + 360 < 2 ^ 64) (hP : PCtx env m o ph)
    (hL4 : ∀ R M, L4Inv env ret top regs m o ph.length ph.length R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 274, ret, top⟩ :: rest, R, M⟩)
    (hF : ∀ R M, FInv env ret top regs m o ph.length R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, DInv env ret top regs m o R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 204, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨⟨⟨hBR, hBM, h10⟩, hOV⟩, h11, h15⟩ := id hI
  have hlen := hP.len
  have hb56 := hP.live
  unfold Env.Live at hb56
  have hnl : ph.length < 2 ^ 64 := by have := (env.next m).isLt; omega
  rw [hlen] at h15
  rv_intro hI
  have hlen' : (m.getMem (o + 16#64)).toNat = ph.length := by rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
  rv_sym hp stop [274, 288] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)] using [hac, hhe]
  -- no paths: the empty vector
  · have h0 : ph.length = 0 := by rw [← hlen', hc]; rfl
    refine hF _ _ ⟨⟨base_regs hBM, by rv_close⟩, ?_, ?_, by omega, Or.inl h0, fun k hk => absurd hk (by omega)⟩
    · simp only [Tactic.rf]; rw [h0]
    · simp only [Tactic.rf]; rw [hlen]
  · exact absurd (cap_ok hc_1).1 (by rw [hc_2]; have := (BitVec.toNat_ne_iff_ne).2 hc; simp at this ⊢; omega)
  · have := (cap_ok hc_1).2; rw [(cap_ok hc_1).1]; omega
  · exact absurd (by rw [hc]; rfl) hc_2
  -- the buffer allocated: on to the copy
  · obtain ⟨e16, hle⟩ := cap_ok hc_1
    rw [hlen'] at e16 hle
    obtain ⟨hB1, hOV1⟩ := baseP_call hBM (by omega) hret1_14 (fun b h => h.elim) hret1_15 hT hTl
    have hn1 : 1 ≤ ph.length := Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hlen', h0]; rfl))
    have hnM := hBM.1.1
    have hm1 := (env.next m1).isLt
    rw [e16] at hret1_18
    refine hL4 _ _ ⟨⟨base_regs hB1, hOV1.trans hOV⟩, ?_, ?_, hn1, Nat.le_refl _, by omega, ?_, ?_, ?_, ?_, ?_, ?_,
      fun j hj => absurd hj (by omega)⟩
    · simp only [Tactic.rf]; exact hlen
    · simp only [Tactic.rf]; exact hlen
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; exact hret1_17
    · have := hret1_14.2.1
      have := env.layout
      simp only [Tactic.rf]; rw [BitVec.toNat_add, BitVec.toNat_add, e16]; simp; omega
    · simp only [Tactic.rf, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    · simp only [Tactic.rf, Nat.sub_self, Nat.mul_zero, Nat.add_zero]

/-- Two stores into the buffer, allocated since the entry, keep `BaseP` and the opening offset. -/
theorem baseP_fresh2 {ret top : Word} {regs : Reg → Word} {m M : MachineState} {a1 a2 v1 v2 : Word}
    (hB : BaseP env ret top regs m M) (hlim : env.stackLimit.toNat + 48 ≤ top.toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTl : (regs .x11).toNat + 360 < 2 ^ 64)
    (h1 : (env.next m).toNat ≤ a1.toNat) (h1' : a1.toNat < (env.next M).toNat)
    (h2 : (env.next m).toNat ≤ a2.toNat) (h2' : a2.toNat < (env.next M).toNat) :
    BaseP env ret top regs m ((M.setMem a1 v1).setMem a2 v2) ∧
      ((M.setMem a1 v1).setMem a2 v2).getMem (regs .x11 + 344#64) = M.getMem (regs .x11 + 344#64) := by
  have := env.layout
  have hnx := hB.1.2.1
  have n1 : a1 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
  have e1 : env.next (M.setMem a1 v1) = env.next M := Tactic.next_setMem n1
  obtain ⟨hF, hs, s1, s2, s3, s4, s5, s6⟩ := hB
  have hk : ∀ c : Nat, 0 < c → c ≤ 48 →
      ((M.setMem a1 v1).setMem a2 v2).getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) =
        M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) := fun c hc0 hc1 => by
    have e : (top + BitVec.ofNat 64 (2 ^ 64 - c)).toNat = top.toNat - c := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; omega))]
  have e344 : (regs .x11 + 344#64).toNat = (regs .x11).toNat + 344 := toNat_add_ofNat (by omega)
  refine ⟨⟨Tactic.frame_fresh (Tactic.frame_fresh hF rfl h1 h1') e1 h2 h2',
    Tactic.static_store (Tactic.static_store hs (Or.inl (by omega))) (Or.inl (by omega)), ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · exact (hk 8 (by omega) (by omega)).trans s1
  · exact (hk 16 (by omega) (by omega)).trans s2
  · exact (hk 24 (by omega) (by omega)).trans s3
  · exact (hk 32 (by omega) (by omega)).trans s4
  · exact (hk 40 (by omega) (by omega)).trans s5
  · exact (hk 48 (by omega) (by omega)).trans s6
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e344]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e344]; omega))]

set_option rv_sym.heap true in
/-- **The leaves' copy**: each path's leaf slice into the buffer, then the exit. -/
theorem loop4 (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {o : Word} {ph : List Opening}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hTl : (regs .x11).toNat + 360 < 2 ^ 64) (hP : PCtx env m o ph)
    (hF : ∀ R M, FInv env ret top regs m o ph.length R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L4Inv env ret top regs m o ph.length k R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 274, ret, top⟩ :: rest, R, M⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro R M hI
  obtain ⟨⟨⟨hBR, hBM, h10⟩, hOV⟩, h13, h15, hk1, hkn, h16n, hfr, hfr2, hba, h8, h14, h11, hcp⟩ := id hI
  have := env.layout
  have hb56 := hP.live
  unfold Env.Live at hb56
  have hnM := hBM.1.2.1
  have hmn := hBM.1.1
  have hx11 : (m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * (ph.length - k))).toNat =
      (m.getMem (o + 8#64)).toNat + 16 + 56 * (ph.length - k) := by
    rw [toNat_add_ofNat (by have := (env.next m).isLt; omega)]; omega
  have hx14 : (R .x12 + BitVec.ofNat 64 (8 + 16 * (ph.length - k))).toNat =
      (R .x12).toNat + 8 + 16 * (ph.length - k) := by
    rw [toNat_add_ofNat (by omega)]; omega
  rv_intro hI
  rv_sym hp stop [274, 288] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  all_goals
    have ea1 : (R .x12 + BitVec.ofNat 64 (8 + 16 * (ph.length - k)) +
        18446744073709551608#64).toNat = (R .x12).toNat + 16 * (ph.length - k) := by
      rw [BitVec.toNat_add, hx14]; simp; omega
    have hB2 := baseP_fresh2 (v1 := M.getMem (m.getMem (o + 8#64) +
        BitVec.ofNat 64 (16 + 56 * (ph.length - k)) + 18446744073709551608#64))
      (v2 := M.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * (ph.length - k))))
      hBM (by omega) hT hTl (by rw [ea1]; omega) (by rw [ea1]; omega) (by rw [hx14]; omega) (by rw [hx14]; omega)
    have hcp2 := copy_step (M := M) (buf := R .x12) (j := ph.length - k)
      (A := fun j => m.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j + 8)))
      (B := fun j => m.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j + 16)))
      (v1 := M.getMem (m.getMem (o + 8#64) +
        BitVec.ofNat 64 (16 + 56 * (ph.length - k)) + 18446744073709551608#64))
      (v2 := M.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * (ph.length - k))))
      (by omega) hcp
      (by
        have e : m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * (ph.length - k)) +
            18446744073709551608#64 =
            m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * (ph.length - k) + 8) :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, hx11, toNat_add_ofNat (by omega)]; simp; omega)
        rw [e]
        exact keepLow hBM hnx hT hTl (by omega) (by rw [toNat_add_ofNat (by omega)]; omega))
      (by
        have e : m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * (ph.length - k)) =
            m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * (ph.length - k) + 16) :=
          BitVec.eq_of_toNat_eq (by rw [hx11, toNat_add_ofNat (by omega)]; omega)
        rw [e]
        exact keepLow hBM hnx hT hTl (by omega) (by rw [toNat_add_ofNat (by omega)]; omega))
    have hnn : env.next ((M.setMem (R .x12 + BitVec.ofNat 64 (8 + 16 * (ph.length - k)) +
        18446744073709551608#64) (M.getMem (m.getMem (o + 8#64) +
        BitVec.ofNat 64 (16 + 56 * (ph.length - k)) + 18446744073709551608#64))).setMem
        (R .x12 + BitVec.ofNat 64 (8 + 16 * (ph.length - k)))
        (M.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * (ph.length - k))))) =
        env.next M := by
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by rw [hx14]; omega)),
        Tactic.next_setMem (Tactic.ne_of_toNat (by rw [ea1]; omega))]
  -- the next path
  · have hk2 : 2 ≤ k := by
      by_contra h
      apply hc
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hx14, h8]
      simp
      omega
    refine ih (k - 1) (by omega) _ _ ⟨⟨base_regs hB2.1, hB2.2.trans hOV⟩, by rv_close, by rv_close, by omega,
      by omega, h16n, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => hcp2 j (by omega)⟩
    all_goals simp only [Tactic.rf]
    · exact hfr
    · rw [hnn]; omega
    · exact hba
    · exact h8
    · rw [add_ofNat_add, show 8 + 16 * (ph.length - k) + 16 = 8 + 16 * (ph.length - (k - 1)) by omega]
    · rw [add_ofNat_add, show 16 + 56 * (ph.length - k) + 56 = 16 + 56 * (ph.length - (k - 1)) by omega]
  -- every leaf copied
  · have hk1' : k = 1 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, hx14, h8] at this
      simp at this
      omega
    subst hk1'
    refine hF _ _ ⟨⟨base_regs hB2.1, hB2.2.trans hOV⟩, by rv_close, by rv_close, h16n, ?_,
      fun j hj => hcp2 j (by omega)⟩
    simp only [Tactic.rf]
    exact .inr ⟨hfr, by rw [hnn]; omega⟩

/-- **The transcript with its opening offset one more**, every other word of it, its proof's words and the heap
    below `NEXT` kept. -/
theorem TranscriptAt.bump {m M : MachineState} {a : Word} {t : Model.TState} (ht : TranscriptAt env m a t)
    (hoff : t.openingOffset < t.proof.openings.length) (ha : a.toNat + 360 < 2 ^ 64)
    (hk : ∀ b, InRange a 360 b → b ≠ a + 344#64 → M.getMem b = m.getMem b)
    (hv : M.getMem (a + 344#64) = BitVec.ofNat 64 (t.openingOffset + 1))
    (hq : Keeps m M (m.getMem (a + 328#64)) 48) (hh : HeapKept env m M) :
    TranscriptAt env M a { t with openingOffset := t.openingOffset + 1 } := by
  obtain ⟨hb1, hb2, hs, hp, hap, h1, h2, h3⟩ := ht
  simp only [Layouts.Transcript.sponge, Layouts.Transcript.proof, Layouts.Transcript.stream_offset,
    Layouts.Transcript.opening_offset, Layouts.Transcript.checked, Layouts.Transcript.byteSize] at *
  have hal : a.toNat % 8 = 0 := by simpa using hs.aligned
  have get : ∀ k, k + 8 ≤ 360 → k ≠ 344 →
      M.getMem (a + BitVec.ofNat 64 k) = m.getMem (a + BitVec.ofNat 64 k) :=
    fun k hk1 hk2 => hk _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
      fun he => by
        have := congrArg BitVec.toNat he
        rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
        omega
  refine ⟨hb1, by simp only; omega, hs.keep (by simp [Layouts.Sponge.byteSize]; omega) fun b hb => hk b ?_ ?_, ?_,
    ?_, ?_, hv, ?_⟩
  · simp only [InRange, BitVec.add_zero, Layouts.Sponge.byteSize] at hb ⊢; omega
  · intro he
    rw [he] at hb
    simp only [InRange, BitVec.add_zero, Layouts.Sponge.byteSize] at hb
    rw [toNat_add_ofNat (by omega)] at hb
    omega
  · rw [get 328 (by omega) (by omega)]; exact hp.keep hh hq
  · rw [get 328 (by omega) (by omega)]; exact hap
  · rw [get 336 (by omega) (by omega)]; exact h1
  · have e : (a + BitVec.ofNat 64 352).toNat = a.toNat + 352 := toNat_add_ofNat (by omega)
    rw [getByte_congr]; exact h3
    refine hk _ ⟨by rw [toNat_alignToDword, e]; omega, by rw [toNat_alignToDword, e]; omega⟩ fun he => ?_
    have := congrArg BitVec.toNat he
    rw [toNat_alignToDword, e, toNat_add_ofNat (by omega)] at this
    omega

/-- The slot's three stores keep every word outside the slot. -/
theorem slot3 {M : MachineState} {s v0 v1 v2 b : Word} (hs : s.toNat + 24 < 2 ^ 64)
    (hb : b.toNat < s.toNat ∨ s.toNat + 24 ≤ b.toNat) :
    (((M.setMem s v0).setMem (s + 8#64) v1).setMem (s + 16#64) v2).getMem b = M.getMem b := by
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

set_option rv_sym.heap true in
/-- From the exit: `Ok` of the vector into the slot, the return; the Model's leaves and next transcript. -/
theorem fin_ok (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {root : List (BitVec 8)} {qs : List Word} {o : Word} {ph : List Opening}
    (hk : ∀ r' m', Holds.post env (Merkle.Post env t root qs) Merkle.Out ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hTl : (regs .x11).toNat + 360 < 2 ^ 64) (hP : PCtx env m o ph)
    (hS : top.toNat ≤ (regs .x10).toNat) (hSn : (regs .x10).toNat + 24 < 2 ^ 64)
    (hST : Apart (regs .x10) 24 (regs .x11) 360)
    (hSP : Apart (regs .x10) 24 (m.getMem (regs .x11 + 328#64)) 48)
    (hTr : TranscriptAt env m (regs .x11) t) (hoff : t.openingOffset < t.proof.openings.length)
    (hPS : env.Live m (m.getMem (regs .x11 + 328#64)) 48 ∨ top.toNat ≤ (m.getMem (regs .x11 + 328#64)).toNat)
    (hM : (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t =
      some ((paths ph).map (·.leaf), { t with openingOffset := t.openingOffset + 1 })) :
    ∀ R M, FInv env ret top regs m o ph.length R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨⟨⟨hBR, hBM, h10⟩, hOV⟩, h13, h15, h16n, hfr, hcp⟩ := id hI
  have hF := MerkleT.frame_widen hBM.1 MerkleT.offOut_out
  rv_intro hI
  rv_sym hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  rv_sym hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  all_goals
    have hlay := env.layout
    have hnM := hBM.1.2.1
    have hmM := hBM.1.1
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  · have o0 : Merkle.Out regs m (regs .x10) :=
      Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩
    have o8 : Merkle.Out regs m (regs .x10 + 8#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [e8]; omega)
    have o16 : Merkle.Out regs m (regs .x10 + 16#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [e16]; omega)
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF o0 (Tactic.ne_of_toNat (by omega)))
      o8 (Tactic.ne_of_toNat (by rw [e8]; omega))) o16 (Tactic.ne_of_toNat (by rw [e16]; omega))
  · rw [hM]
    have hK : ∀ b : Word, b.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ b.toNat →
        (((M.setMem (regs .x10) (BitVec.ofNat 64 ph.length)).setMem (regs .x10 + 8#64) (R .x12)).setMem
          (regs .x10 + 16#64) (BitVec.ofNat 64 ph.length)).getMem b = M.getMem b := fun b hb => slot3 hSn hb
    have hnn : env.next (((M.setMem (regs .x10) (BitVec.ofNat 64 ph.length)).setMem (regs .x10 + 8#64)
        (R .x12)).setMem (regs .x10 + 16#64) (BitVec.ofNat 64 ph.length)) = env.next M :=
      hK _ (Or.inl (by omega))
    have hHK : HeapKept env m (((M.setMem (regs .x10) (BitVec.ofNat 64 ph.length)).setMem (regs .x10 + 8#64)
        (R .x12)).setMem (regs .x10 + 16#64) (BitVec.ofNat 64 ph.length)) :=
      ⟨by rw [hnn]; exact hmM, fun b hb => (hK b (Or.inl (by omega))).trans
        (keepLow hBM hnx hT hTl (by omega) hb)⟩
    have hb56 := hP.live
    unfold Env.Live at hb56
    refine ⟨⟨R .x12, ph.length, ⟨?_, ?_, ?_, by simp, by omega, fun j hj => ?_⟩, ?_⟩, ?_⟩
    · simp only [vecPtr, Layouts.Vec.ptr]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8, e16]; omega)),
        MachineState.getMem_setMem_eq]
    · simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)), MachineState.getMem_setMem_eq]
    · simp only [vecLen, Layouts.Vec.len, List.length_map]
      exact MachineState.getMem_setMem_eq
    · simp only [List.length_map] at hj
      have hn0 : ph.length ≠ 0 := by omega
      have hfr' := hfr.resolve_left hn0
      obtain ⟨eP, hPn⟩ := hP.addr hj
      obtain ⟨⟨lp, lc, hv, hlv⟩, -, -⟩ := hP.path j hj
      have hlp : m.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j + 8)) = lp := by
        rw [← add_ofNat_add]; simpa [vecPtr, Layouts.Vec.ptr, Layouts.MerklePath.leaf] using hv.ptr_eq
      have hll : m.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j + 16)) =
          BitVec.ofNat 64 (Model.MerklePathRust.ofOpening ph[j]).leaf.length := by
        rw [← add_ofNat_add]; exact (PathAt.words (hP.path j hj)).1
      obtain ⟨c0, c8⟩ := hcp j hj
      have eb : (R .x12 + BitVec.ofNat 64 (16 * j)).toNat = (R .x12).toNat + 16 * j := toNat_add_ofNat (by omega)
      have eb8 : (R .x12 + BitVec.ofNat 64 (16 * j + 8)).toNat = (R .x12).toNat + 16 * j + 8 :=
        toNat_add_ofNat (by omega)
      simp only [Merkle.SliceWordsAt, Layouts.SliceE.ptr, Layouts.SliceE.len, Layouts.SliceE.byteSize,
        BitVec.add_zero, List.getElem_map]
      rw [add_ofNat_add, hK _ (Or.inl (by rw [eb]; omega)), hK _ (Or.inl (by rw [eb8]; omega)), c0, c8, hlp, hll]
      exact ⟨keepWords hHK hv.elems hlv, rfl⟩
    · rcases Nat.eq_zero_or_pos ph.length with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨(hfr.resolve_left (by omega)).1, by
          rw [hnn]; simp only [Layouts.SliceE.byteSize]; have := (hfr.resolve_left (by omega)).2; omega⟩
    · refine TranscriptAt.bump hTr hoff hTl (fun b hb hb' => ?_) ?_ (fun b hb => ?_) hHK
      · unfold InRange at hb
        unfold Apart at hST
        rw [hK b (by omega)]
        refine hBM.1.getMem_above (by omega) (by omega) hb'
      · have h344 : (regs .x11 + 344#64).toNat = (regs .x11).toNat + 344 := toNat_add_ofNat (by omega)
        rw [hK _ (by unfold Apart at hST; rw [h344]; omega), hOV]
        have := hTr.openingOffset
        simp only [Layouts.Transcript.opening_offset] at this
        rw [show (344#64 : Word) = BitVec.ofNat 64 344 from rfl, this]
        exact (BitVec.ofNat_add _ _).symm
      · unfold InRange at hb
        unfold Apart at hSP
        rw [hK b (by omega)]
        rcases hPS with hl | hl
        · unfold Env.Live at hl
          exact keepLow hBM hnx hT hTl (by omega) (by omega)
        · have hpa := hTr.proof_apart
          simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize, Layouts.Transcript.byteSize] at hpa
          unfold Apart at hpa
          refine hBM.1.getMem_above (by omega) (by omega) fun he => ?_
          unfold OffOut at he
          have := congrArg BitVec.toNat he
          rw [toNat_add_ofNat (by omega)] at this
          omega

end Rv64mc.Proof.Transcript.MerkleP
