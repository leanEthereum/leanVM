/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecPairs

  **`drop_glue::<Vec<(Vec<E>, Vec<E>)>>` is total** (`VecPairsDropT`, `DropGlueVecPairsDefs.lean`) over any program
  holding its template, from `HoleList::deallocate`'s contract (`DeallocSpecTC`) as a hypothesis.

  The template: a prologue (labels 0 to 20) reading the length and the buffer `P`; a loop over the pairs (the cursor
  `s4` the pair's address plus 32, `s5` its end), whose body frees the pair's first buffer (`free0`, label 23 to 34)
  and its second (`free1`, label 34 to 21), then steps the cursor (`next`, label 21); the outer buffer's free
  (`outer`, label 46); the epilogue (label 59). The heap's state between the parts is `Drop.VecVecForm.HS`, a part
  closes a free with `Claim.site_gen`; each pair's header is read from the outer buffer, still in use until the end
  (`VecVecForm.rd`), and the vector's header from where `HdrAtN` puts it (`Claim.hdr_keptN`).

  ## Main definitions

  * `Fx`, `St`, `Lp`, `Slots`

  ## Main results

  * `free0`, `free1`, `next`, `loop`, `outer`, `total`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecPairsDefs
import Rv64mcFaithful.ProofF.Drop.DropGlueClaim
import Rv64mc.GenF.Tmpl.Core.Ptr.DropGlueVecTVecEVecEE

namespace Rv64mc.ProofF.Drop.VecPairs

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap LeanVM.Parameters
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Drop.VecVecForm (Wr HS hs_post FreePre freePre_intro free_contract allocA allocAt_above
  le_alignSize toNat_addc word_eq ne_of_toNat_ne rd At)
open Rv64mc.ProofF.Drop.Claim (HdrAtN site_gen hdr_keptN vec_site shl4)
open Rv64mc.ProofF.BytecodeNew.Front (toNat_ofNat_lt)
open Rv64mc.ProofF.Shared (EVecPairsAtH EPairAtH EVecAtH VecAtH BufH)
open Rv64mc.GenF.Core.Ptr.DropGlueVecTVecEVecEE (Link tmpl)

/-- An outer capacity's byte size, `cap << 5 + cap << 4`, below `2^64`. -/
theorem sh54 {w : Word} {n : Nat} (hw : w.toNat = n) (h : 48 * n < 2 ^ 64) :
    (w <<< 5 + w <<< 4).toNat = 48 * n := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hw]
  omega

/-- The drop's fixed facts: the template, its links, `deallocate`'s contract, the image's allocator, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needD : Nat) (top : Word)
    (m0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hD : DeallocSpecTC env p L.deallocate.idx needD
  hae : env.alloc = AllocEnv.image
  room : env.stackLimit.toNat + 64 + needD ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

/-- The state between the parts: `sp`, the buffer `PW` in `s0`, the vector's address in `s1`, the allocator's static
in `s3`, the other callee-saved registers as at the entry, the frame's words as after the prologue (`M1`), the memory
outside the write set as at the entry, the static data, the code. -/
def St (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (regs : Reg → Word) (PW : Word)
    (r : Reg → Word) (M : MachineState) : Prop :=
  (r .x2 = top + 0xffffffffffffffc0#64 ∧ r .x8 = PW ∧ r .x9 = regs .x10 ∧ r .x19 = 0xa0002008#64 ∧
    r .x22 = regs .x22 ∧ r .x23 = regs .x23 ∧ r .x24 = regs .x24 ∧ r .x25 = regs .x25 ∧ r .x26 = regs .x26 ∧
    r .x27 = regs .x27) ∧
    (∀ w : Word, top.toNat - 64 ≤ w.toNat → w.toNat < top.toNat → M.getMem w = M1.getMem w) ∧
    FrameW (Wr env top live own) m0 M ∧ env.Static M ∧ M.code = m0.code

/-- The loop's registers at pair `k` of `len`, the buffer at `P`: `deallocate`'s `self` in `s2`, the cursor `s4`
(the pair plus 32) and its end `s5`. -/
def Lp (P len k : Nat) (r : Reg → Word) : Prop :=
  r .x18 = 0xa0002010#64 ∧ (r .x20).toNat = P + 32 + 48 * k ∧ (r .x21).toNat = P + 32 + 48 * len

/-- **A pair's `Vec<E>` at `e`** (`e` the pair's address plus `0` or `24`), as the entry's memory holds it: its
capacity and pointer, and its blocks `b` (none, or the buffer). -/
def VecOk (m0 : MachineState) (e : Nat) (b : List Hole) : Prop :=
  ∃ (c : Nat) (q : Word), m0.getMem (BitVec.ofNat 64 e) = BitVec.ofNat 64 c ∧
    m0.getMem (BitVec.ofNat 64 (e + 8)) = q ∧ c < 2 ^ 64 ∧ q.toNat + 16 * c < 2 ^ 64 ∧
    ((c = 0 ∧ b = []) ∨ (c ≠ 0 ∧ b = [⟨q.toNat, alignSize (16 * c)⟩]))

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {top : Word}
  {m0 M1 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
  {regs : Reg → Word} {PW : Word}

set_option rv_sym.heap true in
/-- **A pair's first buffer** (label 23 to 34): freed where its capacity is not zero. -/
theorem free0 (F : Fx env p i L needD top m0) {P len k : Nat} {B : Hole} {b0 later fin : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : St env top live own m0 M1 regs PW r M) (hl : Lp P len k r)
    (hv : VecOk m0 (P + 48 * k) b0) (hP8 : P % 8 = 0) (hB : B ∈ later) (hBa : B.addr ≤ P + 48 * k)
    (hBs : P + 48 * k + 48 ≤ B.addr + B.size) (hHS : HS env live own m0 M (b0 ++ later) fin)
    (hk : ∀ r' M', St env top live own m0 M1 regs PW r' M' → Lp P len k r' → HS env live own m0 M' later fin →
      At p i Q ret top rest 68 r' M') :
    At p i Q ret top rest 46 r M := by
  obtain ⟨hR, hfr, hF, hSt, hcode⟩ := hS
  obtain ⟨c, q, hc0, hq0, hcl, hov, hb⟩ := hv
  obtain ⟨h18, h20, h21⟩ := hl
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hsp64 : (top + 0xffffffffffffffc0#64).toNat = top.toNat - 64 := toNat_neg (by decide) (by omega)
  have hal := F.al
  have ha0 : (r .x20 + 0xffffffffffffffe0#64).toNat = P + 48 * k := by
    rw [toNat_neg (k := 32) (by decide) (by omega), h20]; omega
  have ha8 : (r .x20 + 0xffffffffffffffe8#64).toNat = P + 48 * k + 8 := by
    rw [toNat_neg (k := 24) (by decide) (by omega), h20]; omega
  have hBb := VecVecForm.hs_block F.hae hHS (List.mem_append_right _ hB)
  have hm0 : M.getMem (r .x20 + 0xffffffffffffffe0#64) = BitVec.ofNat 64 c := by
    rw [rd hHS (List.mem_append_right _ hB) ha0 hBa (by omega), hc0]
  have hm8 : M.getMem (r .x20 + 0xffffffffffffffe8#64) = q := by
    rw [rd hHS (List.mem_append_right _ hB) ha8 (by omega) (by omega), hq0]
  have hR' := And.intro hR (And.intro h18 (And.intro h20 h21))
  unfold At
  rv_introT hR
  rv_symT hp stop [68] with [F.hL] using [free_contract F.hae F.hD h lv ⟨q.toNat, alignSize (16 * c)⟩]
  all_goals try first
    | (rw [inWindow_iff, ha0]; omega)
    | (rw [inWindow_iff, ha8]; omega)
    | exact hSt
  · -- no buffer
    have h0 : c = 0 := by
      have hc' : BitVec.ofNat 64 c = 0#64 := by rwa [hm0] at hc
      have := congrArg BitVec.toNat hc'; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl] at this
      simpa using this
    have hb0 : b0 = [] := by rcases hb with ⟨-, h⟩ | ⟨h, -⟩; exact h; omega
    subst hb0
    refine hk _ _ ?_ ?_ hHS
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩
    · exact ⟨h18, h20, h21⟩
  all_goals
    have hne : c ≠ 0 := by
      rintro rfl
      exact hc (by rw [hm0])
    have hb1 : b0 = [⟨q.toNat, alignSize (16 * c)⟩] := by
      rcases hb with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h hne; exact h
    subst hb1
    simp only [List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have h13 : alignSize (M.getMem (r .x20 + 0xffffffffffffffe0#64) <<< 4).toNat = alignSize (16 * c) := by
      rw [shl4 (n := c) (by rw [hm0, toNat_ofNat_lt hcl]) (by omega)]
    have h11 : (M.getMem (r .x20 + 0xffffffffffffffe8#64)).toNat = q.toNat := by rw [hm8]
  · exact freePre_intro hat hbl h18 h11 rfl h13
  · exact (F.win.callee (by rw [hsp64]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen F.hae F.room hfr hF hcode hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp64)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact h18)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    refine hk _ _ ?_ ?_ hHS'
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩
    · exact ⟨h18, h20, h21⟩

set_option rv_sym.heap true in
/-- **A pair's second buffer** (label 34 to 21): freed where its capacity is not zero. -/
theorem free1 (F : Fx env p i L needD top m0) {P len k : Nat} {B : Hole} {b0 later fin : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : St env top live own m0 M1 regs PW r M) (hl : Lp P len k r)
    (hv : VecOk m0 (P + 48 * k + 24) b0) (hP8 : P % 8 = 0) (hB : B ∈ later) (hBa : B.addr ≤ P + 48 * k)
    (hBs : P + 48 * k + 48 ≤ B.addr + B.size) (hHS : HS env live own m0 M (b0 ++ later) fin)
    (hk : ∀ r' M', St env top live own m0 M1 regs PW r' M' → Lp P len k r' → HS env live own m0 M' later fin →
      At p i Q ret top rest 42 r' M') :
    At p i Q ret top rest 68 r M := by
  obtain ⟨hR, hfr, hF, hSt, hcode⟩ := hS
  obtain ⟨c, q, hc0, hq0, hcl, hov, hb⟩ := hv
  obtain ⟨h18, h20, h21⟩ := hl
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hsp64 : (top + 0xffffffffffffffc0#64).toNat = top.toNat - 64 := toNat_neg (by decide) (by omega)
  have hal := F.al
  have ha0 : (r .x20 + 0xfffffffffffffff8#64).toNat = P + 48 * k + 24 := by
    rw [toNat_neg (k := 8) (by decide) (by omega), h20]; omega
  have ha8 : (r .x20).toNat = P + 48 * k + 24 + 8 := by rw [h20]; omega
  have hBb := VecVecForm.hs_block F.hae hHS (List.mem_append_right _ hB)
  have hm0 : M.getMem (r .x20 + 0xfffffffffffffff8#64) = BitVec.ofNat 64 c := by
    rw [rd hHS (List.mem_append_right _ hB) ha0 (by omega) (by omega), hc0]
  have hm8 : M.getMem (r .x20) = q := by
    rw [rd hHS (List.mem_append_right _ hB) ha8 (by omega) (by omega), hq0]
  have hR' := And.intro hR (And.intro h18 (And.intro h20 h21))
  unfold At
  rv_introT hR
  rv_symT hp stop [42] with [F.hL] using [free_contract F.hae F.hD h lv ⟨q.toNat, alignSize (16 * c)⟩]
  all_goals try first
    | (rw [inWindow_iff, ha0]; omega)
    | (rw [inWindow_iff, ha8]; omega)
    | exact hSt
  · -- no buffer
    have h0 : c = 0 := by
      have hc' : BitVec.ofNat 64 c = 0#64 := by rwa [hm0] at hc
      have := congrArg BitVec.toNat hc'; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl] at this
      simpa using this
    have hb0 : b0 = [] := by rcases hb with ⟨-, h⟩ | ⟨h, -⟩; exact h; omega
    subst hb0
    refine hk _ _ ?_ ?_ hHS
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩
    · exact ⟨h18, h20, h21⟩
  all_goals
    have hne : c ≠ 0 := by
      rintro rfl
      exact hc (by rw [hm0])
    have hb1 : b0 = [⟨q.toNat, alignSize (16 * c)⟩] := by
      rcases hb with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h hne; exact h
    subst hb1
    simp only [List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have h13 : alignSize (M.getMem (r .x20 + 0xfffffffffffffff8#64) <<< 4).toNat = alignSize (16 * c) := by
      rw [shl4 (n := c) (by rw [hm0, toNat_ofNat_lt hcl]) (by omega)]
    have h11 : (M.getMem (r .x20)).toNat = q.toNat := by rw [hm8]
  · exact freePre_intro hat hbl h18 h11 rfl h13
  · exact (F.win.callee (by rw [hsp64]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen F.hae F.room hfr hF hcode hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp64)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact h18)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    refine hk _ _ ?_ ?_ hHS'
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩
    · exact ⟨h18, h20, h21⟩

/-- **The cursor** (label 21): to the next pair (label 23) or out to the outer buffer (label 46). -/
theorem next (F : Fx env p i L needD top m0) {P len k : Nat} {r : Reg → Word} {M : MachineState}
    (hS : St env top live own m0 M1 regs PW r M) (hl : Lp P len k r) (hk : k < len)
    (hov : P + 32 + 48 * len < 2 ^ 64)
    (hb : ∀ r', k + 1 < len → St env top live own m0 M1 regs PW r' M → Lp P len (k + 1) r' →
      At p i Q ret top rest 46 r' M)
    (hx : ∀ r', k + 1 = len → St env top live own m0 M1 regs PW r' M → At p i Q ret top rest 92 r' M) :
    At p i Q ret top rest 42 r M := by
  obtain ⟨hR, hfr, hF, hSt, hcode⟩ := hS
  obtain ⟨h18, h20, h21⟩ := hl
  have hp := F.hp
  have he : (r .x20 + 48#64).toNat = P + 32 + 48 * (k + 1) := by
    rw [toNat_addc h20 (by omega)]; ring
  unfold At
  rv_introT hR
  rv_symT hp stop [46, 92]
  · refine hx _ ?_ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩
    have := congrArg BitVec.toNat hc
    rw [he, h21] at this; omega
  · refine hb _ ?_ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩ ⟨h18, he, h21⟩
    by_contra hge
    exact hc (BitVec.eq_of_toNat_eq (by rw [he, h21]; omega))

/-- **The loop**: from label 23 at pair `k` with `cnt` pairs left, every pair's buffers freed, out at label 46
with only the outer buffer `B` left to free. -/
theorem loop (F : Fx env p i L needD top m0) {P len : Nat} {B : Hole} {ebs : List (List Hole)} {fin : List Hole}
    (hel : ∀ j (hj : j < ebs.length), ∃ b0 b1, ebs[j] = b0 ++ b1 ∧ VecOk m0 (P + 48 * j) b0 ∧
      VecOk m0 (P + 48 * j + 24) b1)
    (hlen : ebs.length = len) (hP8 : P % 8 = 0) (hBa : B.addr ≤ P) (hBs : P + 48 * len ≤ B.addr + B.size)
    (hov : P + 32 + 48 * len < 2 ^ 64)
    (hx : ∀ r' M', St env top live own m0 M1 regs PW r' M' → HS env live own m0 M' [B] fin →
      At p i Q ret top rest 92 r' M') :
    ∀ cnt k (r : Reg → Word) (M : MachineState), k + cnt = len → 0 < cnt → St env top live own m0 M1 regs PW r M →
      Lp P len k r → HS env live own m0 M ((ebs.drop k).flatten ++ [B]) fin → At p i Q ret top rest 46 r M
  | 0, _, _, _, _, h0, _, _, _ => absurd h0 (by omega)
  | cnt + 1, k, r, M, hkc, _, hS, hl, hHS => by
    have hk : k < ebs.length := by omega
    obtain ⟨b0, b1, he, hv0, hv1⟩ := hel k hk
    rw [List.drop_eq_getElem_cons hk, List.flatten_cons, he] at hHS
    simp only [List.append_assoc] at hHS
    have hB : B ∈ (ebs.drop (k + 1)).flatten ++ [B] := by simp
    refine free0 (later := b1 ++ ((ebs.drop (k + 1)).flatten ++ [B])) (fin := fin) F hS hl hv0 hP8
      (List.mem_append_right _ hB) (by omega) (by omega)
      hHS fun r₁ M₁ hS₁ hl₁ hHS₁ => free1 F hS₁ hl₁ hv1 hP8 hB (by omega) (by omega) hHS₁
      fun r₂ M₂ hS₂ hl₂ hHS₂ => next F hS₂ hl₂ (by omega) hov
        (fun r₃ hlt hS₃ hl₃ => loop F hel hlen hP8 hBa hBs hov hx cnt (k + 1) r₃ M₂ (by omega) (by omega) hS₃ hl₃
          hHS₂)
        fun r₃ he₃ hS₃ => hx r₃ M₂ hS₃ (by rw [List.drop_eq_nil_of_le (by omega)] at hHS₂; simpa using hHS₂)

set_option rv_sym.heap true in
/-- **The outer buffer** (label 46): freed where the vector's capacity is not zero. -/
theorem outer (F : Fx env p i L needD top m0) {cap : Nat} {rem fin : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : St env top live own m0 M1 regs PW r M)
    (hcap : M.getMem (regs .x10) = BitVec.ofNat 64 cap) (hw0 : inWindow (regs .x10) 8 = true)
    (ha0 : (regs .x10).toNat % 8 = 0) (hcl : cap < 2 ^ 64) (hov : 48 * cap < 2 ^ 64)
    (hb : (cap = 0 ∧ rem = []) ∨ (cap ≠ 0 ∧ rem = [⟨PW.toNat, alignSize (48 * cap)⟩]))
    (hHS : HS env live own m0 M rem fin)
    (hk : ∀ r' M', St env top live own m0 M1 regs PW r' M' → HS env live own m0 M' [] fin →
      At p i Q ret top rest 118 r' M') :
    At p i Q ret top rest 92 r M := by
  obtain ⟨hR, hfr, hF, hSt, hcode⟩ := hS
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hroom := F.room
  have hal := F.al
  have hlim := F.win.stackLimit_ge
  have hsp64 : (top + 0xffffffffffffffc0#64).toNat = top.toNat - 64 := toNat_neg (by decide) (by omega)
  unfold At
  rv_introT hR
  rv_symT hp stop [118] with [F.hL] using [free_contract F.hae F.hD h lv ⟨PW.toNat, alignSize (48 * cap)⟩]
  all_goals try first | exact hw0 | exact hSt
  · -- no buffer
    have h0 : cap = 0 := by
      have hc' : BitVec.ofNat 64 cap = 0#64 := by rwa [hcap] at hc
      have := congrArg BitVec.toNat hc'; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl] at this
      simpa using this
    have hr0 : rem = [] := by rcases hb with ⟨-, h⟩ | ⟨h, -⟩; exact h; omega
    subst hr0
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩ hHS
  all_goals
    have hne : cap ≠ 0 := by
      rintro rfl
      exact hc (by rw [hcap])
    have hr1 : rem = [⟨PW.toNat, alignSize (48 * cap)⟩] := by
      rcases hb with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h hne; exact h
    subst hr1
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have h13 : alignSize (M.getMem (regs .x10) <<< 5 + M.getMem (regs .x10) <<< 4).toNat =
        alignSize (48 * cap) := by
      rw [sh54 (n := cap) (by rw [hcap, toNat_ofNat_lt hcl]) hov]
  · exact freePre_intro hat hbl rfl rfl rfl h13
  · exact (F.win.callee (by rw [hsp64]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen F.hae F.room hfr hF hcode hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp64)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩ hHS'

/-- **A pair's `Vec<E>` as its representation gives it**, at the address `e` it is at. -/
theorem vecOk_of {m : MachineState} {v : Word} {xs : List (Word × Word)} {b : List Hole} {e : Nat}
    (h : EVecAtH m v xs b) (hv : v.toNat = e) (he : e + 8 < 2 ^ 64) : VecOk m e b := by
  obtain ⟨c, q, hc, hq, hcl, hov, hb⟩ := vec_site h
  refine ⟨c, q, ?_, ?_, hcl, hov, hb⟩
  · rw [show BitVec.ofNat 64 e = v + 0#64 from (word_eq (toNat_addc hv (o := 0) (by omega))).symm, hc]
  · rw [show BitVec.ofNat 64 (e + 8) = v + 8#64 from (word_eq (toNat_addc hv (o := 8) (by omega))).symm, hq]

/-- The frame's words after the prologue: the return address and the six saved registers. -/
def Slots (top ret : Word) (regs : Reg → Word) (M1 : MachineState) : Prop :=
  M1.getMem (top + 0xfffffffffffffff8#64) = ret ∧ M1.getMem (top + 0xfffffffffffffff0#64) = regs .x8 ∧
    M1.getMem (top + 0xffffffffffffffe8#64) = regs .x9 ∧ M1.getMem (top + 0xffffffffffffffe0#64) = regs .x18 ∧
    M1.getMem (top + 0xffffffffffffffd8#64) = regs .x19 ∧ M1.getMem (top + 0xffffffffffffffd0#64) = regs .x20 ∧
    M1.getMem (top + 0xffffffffffffffc8#64) = regs .x21

/-- The memory after the prologue: the seven saved registers. -/
def pro (m : MachineState) (top : Word) (regs : Reg → Word) : MachineState :=
  ((((((m.setMem (top + 18446744073709551608#64) (regs .x1)).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)

/-- **The prologue's stores lie in the frame**: a word at or above `top`, or below `top - 64`, is kept. -/
theorem pro_keep {m : MachineState} {top : Word} {regs : Reg → Word} (ht : 64 ≤ top.toNat) {w : Word}
    (hw : top.toNat ≤ w.toNat ∨ w.toNat < top.toNat - 64) : (pro m top regs).getMem w = m.getMem w := by
  unfold pro
  simp (disch := (apply ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only
    [MachineState.getMem_setMem_ne]

theorem pro_slots {m : MachineState} {top : Word} {regs : Reg → Word} :
    Slots top (regs .x1) regs (pro m top regs) := by
  unfold pro Slots
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp (disch := (apply ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]; omega)) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

set_option rv_sym.heap true in
/-- **`drop_glue::<Vec<(Vec<E>, Vec<E>)>>` is total**, over any program holding its template, on the image's
allocator, from `deallocate`'s contract with `needD` bytes of stack. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64) (hD : DeallocSpecTC env p L.deallocate.idx needD) :
    VecPairsDropT env p i (64 + needD) := by
  intro ps bs live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  have F : Fx env p i L needD top m := ⟨hp, hL, hA, hD, hae, by omega, hal, hW⟩
  have hlive : live.Nodup := by obtain ⟨_, hat, -⟩ := hH; exact canon_nodup hat.1.2.2.1
  have hlim := hW.stackLimit_ge
  have hlay := env.layout
  have hsst := env.stat_le_stack
  obtain ⟨hR0, hhdr, hnd, hown⟩ := hP
  rw [hsp] at hhdr
  replace hhdr : HdrAtN live bs top (regs .x10).toNat 24 := hhdr
  -- the header's 24 bytes: on the caller's stack, or in the heap
  have hloc : top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∨
      0x20000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0x78000000 := by
    rcases hhdr.2 with h | ⟨b, hb, -, h1, h2⟩
    · exact .inl h
    · obtain ⟨_, hat, -⟩ := hH
      have hk := hat.1.2.2.1.block b hb
      have e1 := hat.1.1
      have e2 := hat.1.2.1
      rw [hae] at e1 e2
      simp only [AllocEnv.image, Hole.stop] at e1 e2 hk h2
      exact .inr ⟨by omega, by omega⟩
  -- the epilogue
  have hepi : ∀ M1 PW r M, Slots top ret regs M1 → St env top live own m M1 regs PW r M →
      HS env live own m M [] (live.diff bs) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, r, M⟩ := by
    intro M1 PW r M hsl hX hHS
    obtain ⟨hR, hfr, hF, hS, hcode⟩ := hX
    rv_introT hR
    rv_symT hp
    · exact fun a ha => hF a (by unfold HeapW at ha; rw [hsp] at ha; exact ha)
    · exact hS
    · exact hs_post hlive hHS
  -- the vector
  obtain ⟨cap, PW, buf, ebs, hcapW, hptrW, hlenW, hle, hcl, hov, hbuf, hebs, hel, rfl⟩ := hR0
  simp only [GenF.Layouts.VecEVecE.byteSize] at hov hbuf
  have hc0 : m.getMem (regs .x10) = BitVec.ofNat 64 cap := by rw [← hcapW]; simp
  have hp0 : m.getMem (regs .x10 + 8#64) = PW := by rw [← hptrW]
  have hl0 : m.getMem (regs .x10 + 16#64) = BitVec.ofNat 64 ps.length := by rw [← hlenW]
  -- the prologue's memory
  have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg (by decide) (by omega)
  have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg (by decide) (by omega)
  have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg (by decide) (by omega)
  have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg (by decide) (by omega)
  have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg (by decide) (by omega)
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg (by decide) (by omega)
  have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg (by decide) (by omega)
  have hsp64 : (top + 0xffffffffffffffc0#64).toNat = top.toNat - 64 := toNat_neg (by decide) (by omega)
  have ht64 : 64 ≤ top.toNat := by omega
  have hbelow : ∀ w : Word, w.toNat < env.stackLimit.toNat → (pro m top regs).getMem w = m.getMem w :=
    fun w hw => pro_keep ht64 (.inr (by omega))
  have hFr : FrameW (Wr env top live own) m (pro m top regs) := fun w hw => pro_keep ht64 (by
    by_contra hc
    exact hw (Or.inl ⟨by omega, by omega⟩))
  have hSt : env.Static (pro m top regs) := env.static_frame m _ (fun w _ h2 => hbelow w (by omega)) hst
  have hcd : (pro m top regs).code = m.code := by simp only [pro, MachineState.code_setMem]
  obtain ⟨h, hat, hown', -⟩ := hH
  have hat' := allocAt_above hat hbelow
  have hkp0 : ∀ c ∈ live, ∀ a : Word, c.Mem a.toNat → (pro m top regs).getMem a = m.getMem a := fun c hc a ha => by
    have hk := hat.1.2.2.1.block c hc
    have := hat.1.2.1
    simp only [Hole.Mem, Hole.stop] at ha hk
    exact hbelow a (by omega)
  have hperm : (buf ++ ebs.flatten).Perm (ebs.flatten ++ buf) := List.perm_append_comm
  have hHS0 : HS env live own m (pro m top regs) (ebs.flatten ++ buf) (live.diff (buf ++ ebs.flatten)) :=
    ⟨h, live, hat', hperm.nodup_iff.1 hnd, fun c hc => ⟨hown' c (hown c (hperm.mem_iff.2 hc)),
      hown c (hperm.mem_iff.2 hc)⟩, (List.Perm.diff_left live hperm).symm, fun c hc _ => hc, hkp0⟩
  -- the vector's header, kept by the frees
  have hcapM : ∀ (M : MachineState) (lv rem : List Hole), FrameW (Wr env top live own) m M →
      lv.diff rem = live.diff (buf ++ ebs.flatten) →
      (∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m.getMem a) →
      M.getMem (regs .x10) = BitVec.ofNat 64 cap := fun M lv rem hF hd hkp => by
    rw [hdr_keptN hlive hhdr hF hd hkp (by omega) (by omega) le_rfl (by omega), hc0]
  have hw0 : inWindow (regs .x10) 8 = true := by rw [inWindow_iff]; omega
  have hov48 : 48 * cap < 2 ^ 64 := by omega
  have hbB : (cap = 0 ∧ buf = []) ∨ (cap ≠ 0 ∧ buf = [⟨PW.toNat, alignSize (48 * cap)⟩]) := by
    rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, ha, hs⟩
    · exact .inl ⟨by omega, rfl⟩
    · refine .inr ⟨by omega, ?_⟩
      cases b; simp only at ha hs; subst ha hs; rfl
  have hout : ∀ r M, St env top live own m (pro m top regs) regs PW r M →
      HS env live own m M buf (live.diff (buf ++ ebs.flatten)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, r, M⟩ := fun r M hS hHS => by
    obtain ⟨_, lv, -, -, -, hd, -, hkp⟩ := id hHS
    exact outer F hS (hcapM M lv buf hS.2.2.1 hd hkp) hw0 hhdr.1 hcl hov48 hbB hHS
      fun r' M' hS' hHS' => hepi _ PW r' M' (hra ▸ pro_slots) hS' hHS'
  rv_introT hsp
  rv_symT hp stop [46, 92] with [hL, hA]
  repeat (on_goal 1 => dg_nc hW)
  · -- no pairs: the outer buffer
    have hl : ps = [] := by
      rw [hl0] at hc
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact List.eq_nil_of_length_eq_zero (by simpa using this)
    subst hl
    have he : ebs = [] := List.eq_nil_of_length_eq_zero (by simpa using hebs)
    subst he
    rw [hp0, hA]
    simp only [List.flatten_nil, List.append_nil, List.nil_append] at hHS0
    exact hout _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, hFr, hSt, hcd⟩
      (by simp only [List.flatten_nil, List.append_nil]; exact hHS0)
  · -- the pairs
    have hn : ps.length ≠ 0 := fun h0 => hc (by rw [hl0, h0])
    have hc0' : cap ≠ 0 := by omega
    have hbuf1 : buf = [⟨PW.toNat, alignSize (48 * cap)⟩] := by
      rcases hbB with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h hc0'; exact h
    subst hbuf1
    have hBb := VecVecForm.hs_block hae hHS0 (b := ⟨PW.toNat, alignSize (48 * cap)⟩) (by simp)
    simp only at hBb
    have hal48 := le_alignSize (48 * cap)
    have hel' : ∀ j (hj : j < ebs.length), ∃ b0 b1, ebs[j] = b0 ++ b1 ∧ VecOk m (PW.toNat + 48 * j) b0 ∧
        VecOk m (PW.toNat + 48 * j + 24) b1 := fun j hj => by
      obtain ⟨b0, b1, hv0, hv1, he⟩ := hel j (by omega) hj
      have hPj : PW.toNat + 48 * j + 48 ≤ 0x78000000 := by have := hBb.2.1; omega
      have hx : (PW + BitVec.ofNat 64 (GenF.Layouts.VecEVecE.byteSize * j)).toNat = PW.toNat + 48 * j :=
        toNat_addc (n := PW.toNat) (o := 48 * j) rfl (by omega)
      have h0 := toNat_addc hx (o := 0) (by omega : PW.toNat + 48 * j + 0 < 2 ^ 64)
      have h24 := toNat_addc hx (o := 24) (by omega : PW.toNat + 48 * j + 24 < 2 ^ 64)
      exact ⟨b0, b1, he, vecOk_of hv0 h0 (by omega), vecOk_of hv1 h24 (by omega)⟩
    rw [hp0, hA, hl0]
    have hP8 : PW.toNat % 8 = 0 := hBb.2.2.2
    have hBs : PW.toNat + 48 * ps.length ≤ PW.toNat + alignSize (48 * cap) := by omega
    have hov' : PW.toNat + 32 + 48 * ps.length < 2 ^ 64 := by omega
    have hHS1 : HS env live own m (pro m top regs) ((ebs.drop 0).flatten ++ [⟨PW.toNat, alignSize (48 * cap)⟩])
        (live.diff ([⟨PW.toNat, alignSize (48 * cap)⟩] ++ ebs.flatten)) := by
      simp only [List.drop_zero]; exact hHS0
    refine loop F hel' hebs hP8 le_rfl hBs hov' (fun r' M' hS' hHS' => hout r' M' hS' hHS') ps.length 0 _ _
      (Nat.zero_add _) (Nat.pos_of_ne_zero hn) ?_ ⟨rfl, ?_, ?_⟩ hHS1
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, hFr, hSt, hcd⟩
    · simp only [Tactic.rf_get_x20]; rw [toNat_addc rfl (by omega)]
    · simp only [Tactic.rf_get_x21]
      rw [BitVec.toNat_add, toNat_addc rfl (by omega), sh54 (n := ps.length) (toNat_ofNat_lt (by omega)) (by omega)]
      omega

end Rv64mc.ProofF.Drop.VecPairs

/-- info: 'Rv64mc.ProofF.Drop.VecPairs.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Drop.VecPairs.total
