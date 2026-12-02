/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Tail

  **The binary search's tail and the equality test** (labels 148 to 166, 112 and 113): the index `idx` (the base
  plus the last comparison), stored with `self`'s length at `sp + 0x38`; where `idx < len` and the monomials there
  have the same length, `memcmp` of their words (`MemcmpH`). Out at label 167 (insert) where `idx = len` or
  `ms[idx] ≠ b`, at label 233 (update) where `ms[idx] = b`.

  ## Main definitions

  * `SMem`, `KeepT`

  ## Main results

  * `memcmp_zero_iff`, `tail`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Last
import Rv64mc.Proof.Layout.AddScaledVals

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {top : Word} {m0 : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **The memory after the search**: `sp + 0x38` holds `self`'s length, every other word outside the callee's stacks
below `sp` kept; static data and code kept. -/
def SMem (env : EnvH) (sp : Word) (len : Nat) (M M' : MachineState) : Prop :=
  M'.getMem (sp + 0x38#64) = BitVec.ofNat 64 len ∧
    (∀ a : Word, a ≠ sp + 0x38#64 → ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) →
      M'.getMem a = M.getMem a) ∧ env.Static M' ∧ M'.code = M.code

/-- **The registers the search's tail keeps**: `sp`, `self`'s buffer `x8`, `other`'s term `x23`, and `x22`, `x25`,
`x27`. -/
def KeepT (r r' : Reg → Word) : Prop :=
  r' .x2 = r .x2 ∧ r' .x8 = r .x8 ∧ r' .x22 = r .x22 ∧ r' .x23 = r .x23 ∧ r' .x25 = r .x25 ∧ r' .x27 = r .x27

/-- **`memcmp` of two monomials of one length is zero, sign-extended, exactly when they are equal.** -/
theorem memcmp_zero_iff {M : MachineState} {a b : List Nat} {pa pb : Nat} (hl : a.length = b.length)
    (ha : a = [] ∨ UsizesAt M pa a) (hb : b = [] ∨ UsizesAt M pb b) :
    UnOp.eval (.sext .b4) (memcmpVal (bytesFrom M (BitVec.ofNat 64 pa) (8 * a.length))
        (bytesFrom M (BitVec.ofNat 64 pb) (8 * a.length))) = 0#64 ↔ a = b := by
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · have ea : a = [] := List.eq_nil_of_length_eq_zero h0
    have eb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ea eb
    simp [bytesFrom, memcmpVal, UnOp.eval]
    rfl
  have ha' : UsizesAt M pa a := ha.resolve_left fun e => by simp [e] at hpos
  have hb' : UsizesAt M pb b := hb.resolve_left fun e => by rw [e, List.length_nil] at hl; omega
  obtain ⟨a0, a1, a2, a3⟩ := ha'
  obtain ⟨b0, b1, b2, b3⟩ := hb'
  have key := Proof.Layout.AddScaledVals.bytes_iff (M := M) (q1 := BitVec.ofNat 64 pa) (q2 := BitVec.ofNat 64 pb)
    hl (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
    (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
    (fun x hx => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact (a3 k hk).1)
    (fun x hx => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact (b3 k hk).1)
    (fun k hk => by rw [BitVec.ofNat_add_ofNat]; exact (a3 k hk).2)
    (fun k hk => by rw [BitVec.ofNat_add_ofNat]; exact (b3 k hk).2)
  constructor
  · intro h
    by_contra hne
    exact Proof.Layout.AddScaledVals.memcmpVal_ne _ _ (by simp [bytesFrom]) (fun e => hne (key.1 e)) h
  · intro e
    rw [key.2 e, Proof.Layout.AddScaledVals.memcmpVal_self]
    rfl

/-- A store at or above `0x78000000` keeps every word below it. -/
theorem getMem_setMem_below {M : MachineState} {x a v : Word} (h : a.toNat < x.toNat) :
    (M.setMem x v).getMem a = M.getMem a :=
  MachineState.getMem_setMem_ne fun e => by rw [e] at h; omega

theorem UsizesAt.setMem {M : MachineState} {pa : Nat} {xs : List Nat} {x v : Word} (h : UsizesAt M pa xs)
    (hx : 0x78000000 ≤ x.toNat) : UsizesAt (M.setMem x v) pa xs := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, h2, fun j hj => ⟨(h3 j hj).1, ?_⟩⟩
  rw [getMem_setMem_below (by rw [BitVec.toNat_ofNat]; omega), (h3 j hj).2]

theorem MonosAt.setMem {M : MachineState} {ptr : Nat} {ms : List (List Nat)} {x v : Word} (h : MonosAt M ptr ms)
    (hx : 0x78000000 ≤ x.toNat) : MonosAt (M.setMem x v) ptr ms := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, h2, fun j hj => ?_⟩
  obtain ⟨hl, q, hq, hm⟩ := h3 j hj
  refine ⟨by rw [getMem_setMem_below (by rw [BitVec.toNat_ofNat]; omega), hl], q,
    by rw [getMem_setMem_below (by rw [BitVec.toNat_ofNat]; omega), hq], hm.imp_right fun h => h.setMem hx⟩

/-- **A monomial's words are readable** by a callee whose stack is above the heap. -/
theorem readOk_usizes {env : EnvH} {sp : Word} {M : MachineState} {pa : Nat} {xs : List Nat}
    (h : xs = [] ∨ UsizesAt M pa xs) (hsl : 0x78000000 ≤ env.stackLimit.toNat) :
    BytecodeNew.ReadOk env sp (BitVec.ofNat 64 pa) (8 * xs.length) := by
  rcases h with rfl | ⟨h0, h1, h2, -⟩
  · exact .inl rfl
  · right
    have hp : (BitVec.ofNat 64 pa).toNat = pa := by rw [BitVec.toNat_ofNat]; omega
    rw [hp, inWindow_iff, BitVec.toNat_ofNat]
    refine ⟨.inl ⟨by omega, by omega⟩, .inl (by omega)⟩

theorem shl3_ofNat {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 64 n <<< 3).toNat = 8 * n := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **The tail** (label 148): the index `idx = base + d`, then the equality test; out at label 167 (insert, `idx`
past the end or the monomial there not `b`) or 233 (update, `ms[idx] = b`). -/
theorem tail (F : Fx env p i L top m0) (hM : Hyp.MemcmpH env p L.memcmp.idx 0) {M : MachineState}
    {ms : List (List Nat)} {b : List Nat} {ptr pb base d : Nat} (hm : MonosAt M ptr ms)
    (hb : b = [] ∨ UsizesAt M pb b) {r : Reg → Word} (hd : d ≤ 1) (hidx : base + d ≤ ms.length)
    (h2 : r .x2 = top + 0xffffffffffffff40#64) (hS : env.Static M) (hcode : M.code = m0.code)
    (h8 : r .x8 = BitVec.ofNat 64 ptr) (h19 : r .x19 = BitVec.ofNat 64 base) (h10 : r .x10 = BitVec.ofNat 64 d)
    (h28 : r .x28 = BitVec.ofNat 64 ms.length) (hgp : M.getMem (r .x23 + 8#64) = BitVec.ofNat 64 pb)
    (hgl : M.getMem (r .x23 + 16#64) = BitVec.ofNat 64 b.length) (hgt : (r .x23).toNat + 40 ≤ 0x78000000)
    (hgt0 : 0x10000000 ≤ (r .x23).toNat) (hgt8 : (r .x23).toNat % 8 = 0)
    (hins : ∀ r' M', SMem env (r .x2) ms.length M M' → KeepT r r' → r' .x19 = BitVec.ofNat 64 (base + d) →
      r' .x24 = r .x23 + 40#64 → r' .x20 = BitVec.ofNat 64 (8 * (base + d)) →
      r' .x9 = BitVec.ofNat 64 (32 * (base + d)) → r' .x18 = BitVec.ofNat 64 b.length →
      (∀ h : base + d < ms.length, ms[base + d] ≠ b) → At p i Q ret top rest 334 r' M')
    (hupd : ∀ r' M', SMem env (r .x2) ms.length M M' → KeepT r r' → r' .x19 = BitVec.ofNat 64 (base + d) →
      r' .x24 = r .x23 + 40#64 → r' .x20 = BitVec.ofNat 64 (8 * (base + d)) →
      r' .x9 = BitVec.ofNat 64 (32 * (base + d)) → r' .x26 = BitVec.ofNat 64 (ptr + 40 * (base + d)) →
      (∃ h : base + d < ms.length, ms[base + d] = b) → At p i Q ret top rest 466 r' M') :
    At p i Q ret top rest 296 r M := by
  have hp := F.hp
  have hL := F.hL
  have hwf := F.win.winFacts
  have hroom := F.room
  obtain ⟨wf1, -, -, -, -, -, -, wf8, -⟩ := hwf
  have hsp : (r .x2).toNat = top.toNat - 192 := by rw [h2]; exact Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have hs56 : (r .x2 + 56#64).toNat = top.toNat - 192 + 56 := by
    rw [BitVec.toNat_add, hsp]; have : (56#64 : Word).toNat = 56 := rfl; omega
  have hhi : 0x78000000 ≤ (r .x2 + 56#64).toNat := by omega
  obtain ⟨hp0, hp1, hp2, hp3⟩ := id hm
  have hl : ms.length < 2 ^ 32 := by omega
  have hlb : b.length < 2 ^ 32 := by
    rcases hb with rfl | ⟨-, -, h, -⟩
    · simp
    · omega
  have e19 : r .x19 + r .x10 = BitVec.ofNat 64 (base + d) := by rw [h19, h10, BitVec.ofNat_add_ofNat]
  have eK : r .x8 + (BitVec.ofNat 64 (base + d) <<< 5 + BitVec.ofNat 64 (base + d) <<< 3) =
      BitVec.ofNat 64 (ptr + 40 * (base + d)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, sh53 (by rw [BitVec.toNat_ofNat]; omega), h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  have e5 : BitVec.ofNat 64 (base + d) <<< 5 = BitVec.ofNat 64 (32 * (base + d)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e3 : BitVec.ofNat 64 (base + d) <<< 3 = BitVec.ofNat 64 (8 * (base + d)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hm1 := hm.setMem (x := r .x2 + 56#64) (v := r .x28) hhi
  have hb1 : b = [] ∨ UsizesAt (M.setMem (r .x2 + 56#64) (r .x28)) pb b := hb.imp_right fun h => h.setMem hhi
  have hgp1 : (M.setMem (r .x2 + 56#64) (r .x28)).getMem (r .x23 + 8#64) = BitVec.ofNat 64 pb := by
    rw [getMem_setMem_below (by rw [BitVec.toNat_add]; have : (8#64 : Word).toNat = 8 := rfl; omega), hgp]
  have hgl1 : (M.setMem (r .x2 + 56#64) (r .x28)).getMem (r .x23 + 16#64) = BitVec.ofNat 64 b.length := by
    rw [getMem_setMem_below (by rw [BitVec.toNat_add]; have : (16#64 : Word).toNat = 16 := rfl; omega), hgl]
  have hlt : r .x28 ≤ r .x19 + r .x10 ↔ ms.length ≤ base + d := by
    rw [h28, e19]; exact le_ofNat (by omega) (by omega)
  have hS1 : env.Static (M.setMem (r .x2 + 56#64) (r .x28)) := env.static_setMem_stack hS (by omega)
  have hSM : SMem env (r .x2) ms.length M (M.setMem (r .x2 + 56#64) (r .x28)) :=
    ⟨by rw [MachineState.getMem_setMem_eq, h28], fun a ha _ => MachineState.getMem_setMem_ne ha, hS1,
      MachineState.code_setMem⟩
  unfold At
  rv_symT hp stop [334, 466] with [hL] using [hM]
  all_goals try (exact (F.win.after hcode).noCodeAt (by rw [inWindow_iff, hs56]; omega) (by decide))
  · -- `idx` past the end: label 112, then 167
    have hge := hlt.1 hc
    rv_symT hp stop [334]
    refine hins _ _ hSM ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ rfl ?_ ?_ ?_ fun h => absurd h (by omega)
    all_goals simp only [updReg, reduceCtorEq, ↓reduceIte, e19, e3, e5]
    exact hgl1
  all_goals
    have hlt' : base + d < ms.length := by
      by_contra hn; exact absurd (hlt.2 (by omega)) (by simp only [BitVec.not_le]; assumption)
    obtain ⟨hL1, q, hq1, hmq1⟩ := hm1.2.2.2 _ hlt'
    have hla : ms[base + d].length < 2 ^ 32 := by
      rcases hmq1 with e | ⟨-, -, h, -⟩
      · rw [e]; simp
      · omega
    have eL : r .x8 + ((r .x19 + r .x10) <<< 5 + (r .x19 + r .x10) <<< 3) + 16#64 =
        BitVec.ofNat 64 (ptr + 40 * (base + d) + 16) := by rw [e19, eK, BitVec.ofNat_add_ofNat]
    have eP : r .x8 + ((r .x19 + r .x10) <<< 5 + (r .x19 + r .x10) <<< 3) + 8#64 =
        BitVec.ofNat 64 (ptr + 40 * (base + d) + 8) := by rw [e19, eK, BitVec.ofNat_add_ofNat]
  · rw [eL, inWindow_iff, BitVec.toNat_ofNat]; omega
  · rw [eL, BitVec.toNat_ofNat]; omega
  · -- the lengths differ
    rw [eL, hL1, hgl1] at hc
    have hne : ms[base + d] ≠ b := fun e => hc (by rw [e])
    refine hins _ _ hSM ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ rfl ?_ ?_ ?_ fun _ => hne
    all_goals simp only [updReg, reduceCtorEq, ↓reduceIte, e19, e3, e5]
    exact hgl1
  · rw [eP, inWindow_iff, BitVec.toNat_ofNat]; omega
  · rw [eP, BitVec.toNat_ofNat]; omega
  · omega
  · exact hS1
  · have := readOk_usizes (env := env) (sp := r .x2) hmq1 (by omega)
    rw [eP, hq1, eL, hL1, shl3_ofNat hla]; exact this
  · rw [eL, hL1, hgl1] at hc
    have hlen : ms[base + d].length = b.length := (ofNat_inj (by omega) (by omega)).1 hc
    have := readOk_usizes (env := env) (sp := r .x2) hb1 (by omega)
    rw [hgp1, eL, hL1, shl3_ofNat hla, hlen]; exact this
  · have := F.al; omega
  · exact (F.win.callee (by omega)).after (by rw [MachineState.code_setMem, hcode])
  all_goals
    rw [eL, hL1, hgl1] at hc_2
    have hlen : ms[base + d].length = b.length := (ofNat_inj (by omega) (by omega)).1 hc_2
    rw [eP, hq1, hgp1, eL, hL1, shl3_ofNat hla] at hc
    have hiff := memcmp_zero_iff (M := M.setMem (r .x2 + 56#64) (r .x28)) hlen hmq1 hb1
    have hSM' : SMem env (r .x2) ms.length M m1 := by
      refine ⟨?_, fun a ha hs => ?_, hret1_15, by rw [hret1_17, MachineState.code_setMem]⟩
      · rw [hret1_14 _ (fun h => by rcases h with ⟨-, h⟩ | h <;> [omega; exact h]),
          MachineState.getMem_setMem_eq, h28]
      · rw [hret1_14 _ (fun h => by rcases h with h | h <;> [exact hs h; exact h]),
          MachineState.getMem_setMem_ne ha]
  · -- equal: update
    refine hupd _ _ hSM' ?_ ?_ ?_ ?_ ?_ ?_ ⟨hlt', hiff.1 hc⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals dsimp only [Tactic.rf]
    all_goals first | (rw [e19, eK]; done) | (rw [e19, e3]; done) | (rw [e19, e5]; done) | (rw [e19]; done)
  · -- different: insert
    refine hins _ _ hSM' ?_ ?_ ?_ ?_ ?_ ?_ fun _ e => hc (hiff.2 e)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals dsimp only [Tactic.rf]
    all_goals first | (rw [e19, e3]; done) | (rw [e19, e5]; done) | (rw [e19]; done) | (rw [eL, hL1, hlen]; done)

end Rv64mc.ProofF.Layout.AddScaled
