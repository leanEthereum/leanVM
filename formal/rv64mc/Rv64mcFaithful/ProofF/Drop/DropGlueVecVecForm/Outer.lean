/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Outer

  The outer loop of the drop of `Vec<Vec<Form>>` and of `Vec<BusBlock>`: its `Vec<Form>`s, `os k` bytes apart (24 for
  `k = 3`; 48 for `k = 4`, a `BusBlock`'s coordinates at its offset 0) (labels 24 to 92; `s7` the index,
  `s6` the length, the buffer's pointer in the frame at `sp + 16`). `outer_head` reads a `Vec<Form>` (label 26) and
  runs the middle loop over its `Form`s, `outer_free` frees its buffer (label 79), `outer_next` steps the index
  (label 24), and `outer_loop` is the loop by induction on the `Vec<Form>`s left.

  ## Main definitions

  * `os`, `St0`, `Cur1`, `H1`, `H79`, `N1`, `X1`

  ## Main results

  * `shK`: the stride the template computes by two shifts
  * `outer_head`, `outer_free`, `outer_next`, `outer_loop`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Mid

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.GenF.Core.Ptr.DropGlueVecVecForm (Link tmpl)
open Rv64mc.ProofF.Shared (allocA Wr HS hs_read hs_post hs_block freePre_intro free_contract le_alignSize)

/-- **The outer stride**, `2^(k+1) + 2^k`. -/
def os (k : Nat) : Nat := 3 * 2 ^ k

theorem sh54 {w : Word} (h : w.toNat < 2 ^ 40) : (w <<< 5 + w <<< 4).toNat = 48 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

/-- **The stride the template computes**: `w <<< (k + 1) + w <<< k`. -/
theorem shK {k : Nat} (hk : k = 3 ∨ k = 4) {w : Word} (h : w.toNat < 2 ^ 40) :
    (w <<< (BitVec.ofNat 64 (k + 1)).toNat + w <<< (BitVec.ofNat 64 k).toNat).toNat = os k * w.toNat := by
  rcases hk with rfl | rfl
  · exact sh43 h
  · exact sh54 h

theorem os_bd {k : Nat} (hk : k = 3 ∨ k = 4) : 24 ≤ os k ∧ os k ≤ 48 ∧ os k % 8 = 0 := by
  rcases hk with rfl | rfl <;> decide

/-- `os k * n` is `os k` more than `os k * (n - 1)` for `n` positive. -/
theorem os_pred {k n : Nat} (hn : 0 < n) : os k * n = os k + os k * (n - 1) := by
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]; omega

theorem le_os_mul {k n : Nat} (hk : k = 3 ∨ k = 4) : n ≤ os k * n :=
  Nat.le_mul_of_pos_left n (by have := os_bd hk; omega)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {k : Nat} {needD : Nat} {top : Word}
  {m0 M1 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- `St` without the `HoleList` in `s2`, which an empty vector never sets. -/
def St0 (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  r .x2 = top + 0xffffffffffffff80#64 ∧ r .x21 = 0xa0002008#64 ∧
    (∀ a : Word, top.toNat - 128 ≤ a.toNat → a.toNat < top.toNat → M.getMem a = M1.getMem a) ∧
    FrameW (Wr env top live own) m0 M ∧ env.Static M ∧ M.code = m0.code

theorem St.st0 {r : Reg → Word} {M : MachineState} (h : St env top live own m0 M1 r M) :
    St0 env top live own m0 M1 r M :=
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- The `Vec<Form>`s' cursor: `cnt` left from `e` (`P + os k s7`, `s6` the length), inside the buffer `B`, freed
later; each a `Vec<Form>` as `formsOk` says. -/
def Cur1 (k : Nat) (m0 : MachineState) (P : Nat) (B : Hole) (later : List Hole) (e cnt : Nat) (r : Reg → Word) :
    Prop :=
  P + os k * (r .x23).toNat = e ∧ (r .x23).toNat + cnt = (r .x22).toNat ∧ e % 8 = 0 ∧ B ∈ later ∧
    B.addr ≤ e ∧ e + os k * cnt ≤ B.stop ∧ ∀ j < cnt, formsOk m0 (e + os k * j)

/-- The outer loop's head, label 26. -/
def H1 (env : EnvH) (k : Nat) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (P : Nat) (B : Hole)
    (later fin : List Hole) (e cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 r M ∧ Cur1 k m0 P B later e cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (seqB (formsB m0) e (os k) cnt ++ later) fin

/-- A `Vec<Form>`'s `Form`s freed, its buffer left, label 79. -/
def H79 (env : EnvH) (k : Nat) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (P : Nat) (B : Hole)
    (later fin : List Hole) (e cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 r M ∧ Cur1 k m0 P B later e cnt r ∧ 0 < cnt ∧ (r .x24).toNat = e ∧
    (r .x19).toNat = hptr m0 e ∧
    HS env live own m0 M (oldBlocks (hcap m0 e) (hptr m0 e) 24 ++ (seqB (formsB m0) (e + os k) (os k) (cnt - 1) ++
        later))
      fin

/-- A `Vec<Form>` freed, label 24. -/
def N1 (env : EnvH) (k : Nat) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (P : Nat) (B : Hole)
    (later fin : List Hole) (e cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 r M ∧ Cur1 k m0 P B later e cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (seqB (formsB m0) (e + os k) (os k) (cnt - 1) ++ later) fin

/-- Every `Vec<Form>` freed, label 93. -/
def X1 (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (later fin : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  St0 env top live own m0 M1 r M ∧ HS env live own m0 M later fin

theorem Cur1.congr {P : Nat} {B : Hole} {later : List Hole} {e cnt : Nat} {r r' : Reg → Word}
    (h : Cur1 k m0 P B later e cnt r) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) :
    Cur1 k m0 P B later e cnt r' := by
  unfold Cur1; rw [h22, h23]; exact h

/-- A `Vec<Form>`'s blocks, its length not zero: its `Form`s', then its buffer, one block. -/
theorem formsB_pos {m0 : MachineState} {e : Nat} (hok : formsOk m0 e) (hl : 0 < hlen m0 e) :
    formsB m0 e = seqB (formB m0) (hptr m0 e) 24 (hlen m0 e) ++ [⟨hptr m0 e, alignSize (24 * hcap m0 e)⟩] := by
  have := hok.1
  simp only [formsB, vecB, oldBlocks, show hcap m0 e ≠ 0 by omega, ite_false]

set_option rv_sym.heap true in
/-- **A `Vec<Form>`** (label 26): its header read, its `Form`s freed by the middle loop, to label 79. -/
theorem outer_head (F : Fx env p i L k needD top m0) {P : Nat}
    (hPW : (M1.getMem (top + 18446744073709551504#64)).toNat = P) {B : Hole} {later fin : List Hole}
    {e cnt : Nat} {r : Reg → Word} {M : MachineState} (hH : H1 env k top live own m0 M1 P B later fin e cnt r M)
    (hk : ∀ r' M', H79 env k top live own m0 M1 P B later fin e cnt r' M' → At p i Q ret top rest 158 r' M') :
    At p i Q ret top rest 52 r M := by
  obtain ⟨⟨h2, h21, h18, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hH
  have hp := F.hp
  have hlim := F.win.stackLimit_ge
  have hroom := F.room
  have hsl : True → M.getMem (top + 18446744073709551504#64) = M1.getMem (top + 18446744073709551504#64) :=
    fun _ => hfr _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hR := And.intro h2 (And.intro h21 h18)
  have hC' : True → Cur1 k m0 P B later e cnt r := fun _ => hC
  clear hC
  unfold At
  rv_introT hR
  rv_symT hp stop [76, 158]
  all_goals
    obtain ⟨hc23, hc22, he8, hB, hBa, hBs, hok⟩ := hC' trivial
    have hBb := hs_block F.hae hHS (List.mem_append_right _ hB)
    simp only [Hole.stop] at hBs
    have hob := os_bd F.hk
    have hle := le_os_mul (n := (r .x23).toNat) F.hk
    have hsc := os_pred (k := k) hcnt
    have h23 : (r .x23).toNat < 2 ^ 40 := by omega
    have hX : (M1.getMem (top + 18446744073709551504#64) + (r .x23 <<< (BitVec.ofNat 64 (k + 1)).toNat + r .x23 <<<
        (BitVec.ofNat 64 k).toNat)).toNat = e := by
      rw [BitVec.toNat_add, shK F.hk h23, hPW]; omega
  · exact win8 (toNat_addc hX (by omega)) (by omega) (by omega)
  · rw [toNat_addc hX (by omega)]; omega
  · exact win8 (toNat_addc hX (by omega)) (by omega) (by omega)
  · rw [toNat_addc hX (by omega)]; omega
  all_goals
    have hL : M.getMem (M1.getMem (top + 18446744073709551504#64) + (r .x23 <<< (BitVec.ofNat 64 (k + 1)).toNat + r
        .x23 <<< (BitVec.ofNat 64 k).toNat) + 16#64) =
        m0.getMem (BitVec.ofNat 64 (e + 16)) :=
      rd hHS (List.mem_append_right _ hB) (toNat_addc hX (by omega)) (by omega) (by omega)
    have hP : M.getMem (M1.getMem (top + 18446744073709551504#64) + (r .x23 <<< (BitVec.ofNat 64 (k + 1)).toNat + r
        .x23 <<< (BitVec.ofNat 64 k).toNat) + 8#64) =
        m0.getMem (BitVec.ofNat 64 (e + 8)) :=
      rd hHS (List.mem_append_right _ hB) (toNat_addc hX (by omega)) (by omega) (by omega)
    have hP' : (M.getMem (M1.getMem (top + 18446744073709551504#64) + (r .x23 <<< (BitVec.ofNat 64 (k + 1)).toNat +
        r .x23 <<< (BitVec.ofNat 64 k).toNat) + 8#64)).toNat =
        hptr m0 e := by rw [hP]; rfl
    rw [seqB_pos hcnt] at hHS
    have hok0 := hok 0 hcnt
    simp only [Nat.mul_zero, Nat.add_zero] at hok0
  · -- no `Form`s: to the buffer
    have hl : hlen m0 e = 0 := by
      show (m0.getMem (BitVec.ofNat 64 (e + 16))).toNat = 0; rw [← hL, hc]; rfl
    clear hc
    have e' : formsB m0 e = oldBlocks (hcap m0 e) (hptr m0 e) 24 := by simp [formsB, vecB, hl, seqB]
    rw [e', List.append_assoc] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, hfr, hF, hS, hcode⟩, hC' trivial, hcnt, hX, hP', hHS⟩
  · -- the `Form`s, by the middle loop
    have hl : 0 < hlen m0 e := by
      have : m0.getMem (BitVec.ofNat 64 (e + 16)) ≠ 0#64 := by rw [← hL]; exact hc
      exact Nat.pos_of_ne_zero fun h => this (BitVec.eq_of_toNat_eq h)
    clear hc
    have hL' : (M.getMem (M1.getMem (top + 18446744073709551504#64) + (r .x23 <<< (BitVec.ofNat 64 (k + 1)).toNat +
        r .x23 <<< (BitVec.ofNat 64 k).toNat) + 16#64)).toNat =
        hlen m0 e := by rw [hL]; rfl
    rw [formsB_pos hok0 hl] at hHS
    simp only [List.append_assoc, List.singleton_append] at hHS
    have hT := hs_block F.hae hHS (b := ⟨hptr m0 e, alignSize (24 * hcap m0 e)⟩) (by simp)
    simp only at hT
    have hal := le_alignSize (24 * hcap m0 e)
    have hok1 := hok0.1
    refine mid_loop F (hlen m0 e) (hptr m0 e) _ _ ⟨⟨rfl, rfl, rfl, hfr, hF, hS, hcode⟩,
      ⟨?_, ?_, by omega, List.mem_cons_self .., le_refl _, by simp only [Hole.stop]; omega, fun j hj => ?_⟩,
      hl, hHS⟩ fun r' M' hX2 hs => ?_
    · show (M.getMem _).toNat + 24 * (0#64 : Word).toNat = _; rw [hP']; rfl
    · show (0#64 : Word).toNat + _ = (M.getMem _).toNat; rw [hL']; simp
    · exact hok0.2 j hj
    · obtain ⟨s19, s22, s23, s24⟩ := hs
      refine hk r' M' ⟨hX2.1, (hC' trivial).congr s22 s23, hcnt, by rw [s24]; exact hX, by rw [s19]; exact hP', ?_⟩
      have e' : oldBlocks (hcap m0 e) (hptr m0 e) 24 = [⟨hptr m0 e, alignSize (24 * hcap m0 e)⟩] := by
        simp [oldBlocks, show hcap m0 e ≠ 0 by omega]
      rw [e']
      exact hX2.2

set_option rv_sym.heap true in
/-- **A `Vec<Form>`'s buffer** (label 79), freed where its capacity is not zero, to label 24. -/
theorem outer_free (F : Fx env p i L k needD top m0) {P : Nat} {B : Hole} {later fin : List Hole} {e cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hH : H79 env k top live own m0 M1 P B later fin e cnt r M)
    (hk : ∀ r' M', N1 env k top live own m0 M1 P B later fin e cnt r' M' →
      At p i Q ret top rest 48 r' M') :
    At p i Q ret top rest 158 r M := by
  obtain ⟨⟨h2, h21, h18, hfr, hF, hS, hcode⟩, hC, hcnt, h24, h19, hHS⟩ := hH
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hL := F.hL
  have hlim := F.win.stackLimit_ge
  have hroom := F.room
  have hk0 : True → M.getMem (r .x24) = m0.getMem (BitVec.ofNat 64 e) := fun _ => by
    obtain ⟨-, -, -, hB, hBa, hBs, -⟩ := hC
    simp only [Hole.stop] at hBs
    have hob := os_bd F.hk
    have hsc := os_pred (k := k) hcnt
    exact rd hHS (List.mem_append_right _ (List.mem_append_right _ hB)) h24 hBa (by omega)
  have hC' : True → Cur1 k m0 P B later e cnt r := fun _ => hC
  have h24' : True → (r .x24).toNat = e := fun _ => h24
  have h19' : True → (r .x19).toNat = hptr m0 e := fun _ => h19
  clear hC h24 h19
  have hR := And.intro h2 (And.intro h21 h18)
  unfold At
  rv_introT hR
  rv_symT hp stop [48] with [hL] using [free_contract F.hae F.hD h lv ⟨hptr m0 e, alignSize (24 * hcap m0 e)⟩]
  all_goals
    obtain ⟨hc23, hc22, he8, hB, hBa, hBs, hok⟩ := hC' trivial
    have hBb := hs_block F.hae hHS (List.mem_append_right _ (List.mem_append_right _ hB))
    simp only [Hole.stop] at hBs
    have hob := os_bd F.hk
    have hsc := os_pred (k := k) hcnt
    have h24 := h24' trivial
  · exact win8 h24 (by omega) (by omega)
  · rw [h24]; exact he8
  · -- no buffer: nothing freed
    have hz : hcap m0 e = 0 := by
      show (m0.getMem (BitVec.ofNat 64 e)).toNat = 0; rw [← hk0 trivial, hc]; rfl
    rw [show oldBlocks (hcap m0 e) (hptr m0 e) 24 = [] by simp [oldBlocks, hz], List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, hfr, hF, hS, hcode⟩, hC' trivial, hcnt, hHS⟩
  · exact hS
  all_goals
    have hz : hcap m0 e ≠ 0 := fun h => hc (by
      apply BitVec.eq_of_toNat_eq; rw [hk0 trivial]; exact h)
    rw [show oldBlocks (hcap m0 e) (hptr m0 e) 24 = [⟨hptr m0 e, alignSize (24 * hcap m0 e)⟩] by
      simp [oldBlocks, hz], List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hbk := hat.1.2.2.1.block _ hbl
    have hbt := hat.1.2.1
    rw [F.hae] at hbt
    simp only [AllocEnv.image, Hole.stop] at hbk hbt
    have hsz := le_alignSize (24 * hcap m0 e)
    have hsh : (M.getMem (r .x24) <<< 4 + M.getMem (r .x24) <<< 3).toNat = 24 * hcap m0 e := by
      rw [sh43 (by rw [hk0 trivial]; show hcap m0 e < _; omega), hk0 trivial]; rfl
    have h13 : alignSize (M.getMem (r .x24) <<< 4 + M.getMem (r .x24) <<< 3).toNat = alignSize (24 * hcap m0 e) := by
      rw [hsh]
  · exact freePre_intro hat hbl rfl (h19' trivial) rfl h13
  · exact (F.win.callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hSt, hHS'⟩ := site_step F ⟨h2, h21, h18, hfr, hF, hS, hcode⟩ hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h19' trivial)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl, hC' trivial, hcnt, hHS'⟩

/-- **The `Vec<Form>`s' index** (label 24): to the next `Vec<Form>` (label 26) or out (label 93). -/
theorem outer_next (F : Fx env p i L k needD top m0) {P : Nat} {B : Hole} {later fin : List Hole} {e cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hN : N1 env k top live own m0 M1 P B later fin e cnt r M)
    (hb : ∀ r' M', H1 env k top live own m0 M1 P B later fin (e + os k) (cnt - 1) r' M' →
      At p i Q ret top rest 52 r' M')
    (hx : ∀ r' M', X1 env top live own m0 M1 later fin r' M' → At p i Q ret top rest 186 r' M') :
    At p i Q ret top rest 48 r M := by
  obtain ⟨⟨h2, h21, h18, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hN
  have hp := F.hp
  have hR := And.intro h2 (And.intro h21 h18)
  have he : True → (r .x23 + 1#64).toNat = (r .x23).toNat + 1 := fun _ => by
    obtain ⟨-, h23, -, -, -, -, -⟩ := hC
    have := (r .x22).isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hC' : True → Cur1 k m0 P B later e cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  clear hC hcnt
  unfold At
  rv_introT hR
  rv_symT hp stop [52, 186]
  · -- the last `Form`: out
    obtain ⟨h23, h22, he8, hB, hBa, hBs, hok⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have ee := congrArg BitVec.toNat hc
    rw [he trivial] at ee
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨rfl, rfl, hfr, hF, hS, hcode⟩, hHS⟩
  · -- the next `Form`
    obtain ⟨h23, h22, he8, hB, hBa, hBs, hok⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have ee := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [ee]; omega))
    clear hc
    simp only [Hole.stop] at hBs
    have hob := os_bd F.hk
    have hsc := os_pred (k := k) hcnt
    refine hb _ _ ⟨⟨rfl, rfl, rfl, hfr, hF, hS, hcode⟩, ⟨?_, ?_, by omega, hB, by omega,
      by simp only [Hole.stop]; omega, fun j hj => ?_⟩, by omega, hHS⟩
    · show P + os k * (r .x23 + 1#64).toNat = _; rw [ee, Nat.mul_add, Nat.mul_one]; omega
    · show (r .x23 + 1#64).toNat + _ = (r .x22).toNat; rw [ee]; omega
    · have := hok (j + 1) (by omega)
      rwa [show e + os k * (j + 1) = e + os k + os k * j by ring] at this

/-- **The outer loop**: from label 26 with `cnt` `Vec<Form>`s left, every one freed, out at label 93. -/
theorem outer_loop (F : Fx env p i L k needD top m0) {P : Nat}
    (hPW : (M1.getMem (top + 18446744073709551504#64)).toNat = P) {B : Hole} {later fin : List Hole} :
    ∀ (cnt e : Nat) (r : Reg → Word) (M : MachineState), H1 env k top live own m0 M1 P B later fin e cnt r M →
      (∀ r' M', X1 env top live own m0 M1 later fin r' M' → At p i Q ret top rest 186 r' M') →
      At p i Q ret top rest 52 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.1 (by omega)
  | cnt + 1, e, r, M, hH, hx =>
    outer_head F hPW hH fun _ _ h79 => outer_free F h79 fun _ _ hN => outer_next F hN
      (fun r₃ M₃ hH₃ => outer_loop F hPW cnt (e + os k) r₃ M₃ hH₃ hx) hx

end Rv64mc.ProofF.Drop.VecVecForm
