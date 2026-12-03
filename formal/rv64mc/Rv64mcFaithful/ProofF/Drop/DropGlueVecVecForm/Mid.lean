/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Mid

  The middle loop of the drop of `Vec<Vec<Form>>`: a `Vec<Form>`'s `Form`s, 24 bytes each (labels 36 to 78; `s10`
  the index, `s9` the length, `s3` the buffer). `mid_head` reads a `Form` (label 38) and runs the inner loop over its
  terms, `mid_free` frees its terms' buffer (label 65), `mid_next` steps the index (label 36), and `mid_loop` is the
  loop by induction on the `Form`s left.

  ## Main definitions

  * `Same2`, `Cur2`, `H2`, `H65`, `N2`, `X2`

  ## Main results

  * `toNat_addc`, `word_eq`, `win8`, `rd`, `sh43`, `sh53`
  * `mid_head`, `mid_free`, `mid_next`, `mid_loop`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Inner

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.GenF.Core.Ptr.DropGlueVecVecForm (Link tmpl)
open Rv64mc.ProofF.Shared (allocA Wr HS hs_read hs_post hs_block freePre_intro free_contract le_alignSize)

/-! ## Words and reads -/

theorem toNat_addc {x : Word} {n o : Nat} (hx : x.toNat = n) (h : n + o < 2 ^ 64) :
    (x + BitVec.ofNat 64 o).toNat = n + o := by
  rw [BitVec.toNat_add, hx, BitVec.toNat_ofNat]; omega

theorem word_eq {x : Word} {n : Nat} (hx : x.toNat = n) : x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [hx, BitVec.toNat_ofNat]; have := x.isLt; omega

theorem win8 {a : Word} {n : Nat} (h : a.toNat = n) (lo : 0x10000000 ≤ n) (hi : n + 8 ≤ 0x78000000) :
    inWindow a 8 = true := by
  rw [inWindow_iff, h]; omega

theorem sh43 {w : Word} (h : w.toNat < 2 ^ 40) : (w <<< 4 + w <<< 3).toNat = 24 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

theorem sh53 {w : Word} (h : w.toNat < 2 ^ 40) : (w <<< 5 + w <<< 3).toNat = 40 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {k : Nat} {needD : Nat} {top : Word}
  {m0 M1 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **A word of a block still to free reads as at the entry.** -/
theorem rd {M : MachineState} {rem fin : List Hole} (hH : HS env live own m0 M rem fin) {B : Hole} (hB : B ∈ rem)
    {x : Word} {n : Nat} (hx : x.toNat = n) (h1 : B.addr ≤ n) (h2 : n < B.addr + B.size) :
    M.getMem x = m0.getMem (BitVec.ofNat 64 n) := by
  rw [word_eq hx]
  exact hs_read hH hB (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)

/-! ## States -/

/-- The registers of the outer loop, kept by the middle one. -/
def Same2 (r r' : Reg → Word) : Prop := r' .x19 = r .x19 ∧ r' .x22 = r .x22 ∧ r' .x23 = r .x23 ∧ r' .x24 = r .x24

theorem Same2.refl (r : Reg → Word) : Same2 r r := ⟨rfl, rfl, rfl, rfl⟩

theorem Same2.trans {r r' r'' : Reg → Word} (h : Same2 r r') (h' : Same2 r' r'') : Same2 r r'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

/-- The `Form`s' cursor: `cnt` left from `f` (`s3 + 24 s10`, `s9` the length), inside the buffer `B`, freed later;
each a `Form` whose length is within its capacity. -/
def Cur2 (m0 : MachineState) (B : Hole) (later : List Hole) (f cnt : Nat) (r : Reg → Word) : Prop :=
  (r .x19).toNat + 24 * (r .x26).toNat = f ∧ (r .x26).toNat + cnt = (r .x25).toNat ∧ f % 8 = 0 ∧ B ∈ later ∧
    B.addr ≤ f ∧ f + 24 * cnt ≤ B.stop ∧ ∀ j < cnt, formOk m0 (f + 24 * j)

/-- The middle loop's head, label 38. -/
def H2 (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (B : Hole) (later fin : List Hole)
    (f cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 r M ∧ Cur2 m0 B later f cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (seqB (formB m0) f 24 cnt ++ later) fin

/-- A `Form`'s terms freed, its buffer left, label 65. -/
def H65 (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (B : Hole) (later fin : List Hole)
    (f cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 r M ∧ Cur2 m0 B later f cnt r ∧ 0 < cnt ∧ (r .x27).toNat = f ∧
    (r .x9).toNat = hptr m0 f ∧
    HS env live own m0 M (oldBlocks (hcap m0 f) (hptr m0 f) 40 ++ (seqB (formB m0) (f + 24) 24 (cnt - 1) ++ later))
      fin

/-- A `Form` freed, label 36. -/
def N2 (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (B : Hole) (later fin : List Hole)
    (f cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 r M ∧ Cur2 m0 B later f cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (seqB (formB m0) (f + 24) 24 (cnt - 1) ++ later) fin

/-- Every `Form` freed, label 79. -/
def X2 (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (later fin : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 r M ∧ HS env live own m0 M later fin

theorem Cur2.congr {m0 : MachineState} {B : Hole} {later : List Hole} {f cnt : Nat} {r r' : Reg → Word}
    (h : Cur2 m0 B later f cnt r) (h19 : r' .x19 = r .x19) (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26) :
    Cur2 m0 B later f cnt r' := by
  unfold Cur2; rw [h19, h25, h26]; exact h

/-- A `Form`'s blocks, its terms' length not zero: the monomials', then the terms' buffer, one block. -/
theorem formB_pos {m0 : MachineState} {f : Nat} (hok : formOk m0 f) (hl : 0 < hlen m0 f) :
    formB m0 f = seqB (usizeB m0) (hptr m0 f) 40 (hlen m0 f) ++ [⟨hptr m0 f, alignSize (40 * hcap m0 f)⟩] := by
  unfold formOk at hok
  simp only [formB, vecB, oldBlocks, show hcap m0 f ≠ 0 by omega, ite_false]

set_option rv_sym.heap true in
/-- **A `Form`** (label 38): its header read, its terms freed by the inner loop, to label 65. -/
theorem mid_head (F : Fx env p i L k needD top m0) {B : Hole} {later fin : List Hole} {f cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hH : H2 env top live own m0 M1 B later fin f cnt r M)
    (hk : ∀ r' M', H65 env top live own m0 M1 B later fin f cnt r' M' → Same2 r r' →
      At p i Q ret top rest 130 r' M') :
    At p i Q ret top rest 76 r M := by
  obtain ⟨⟨h2, h21, h18, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hH
  have hp := F.hp
  have hR := And.intro h2 (And.intro h21 h18)
  have hC' : True → Cur2 m0 B later f cnt r := fun _ => hC
  clear hC
  unfold At
  rv_introT hR
  rv_symT hp stop [106, 130]
  all_goals
    obtain ⟨hc19, hc26, hf8, hB, hBa, hBs, hok⟩ := hC' trivial
    have hBb := hs_block F.hae hHS (List.mem_append_right _ hB)
    simp only [Hole.stop] at hBs
    have h26 : (r .x26).toNat < 2 ^ 40 := by omega
    have hX : (r .x19 + (r .x26 <<< 4 + r .x26 <<< 3)).toNat = f := by
      rw [BitVec.toNat_add, sh43 h26]; omega
  · exact win8 (toNat_addc hX (by omega)) (by omega) (by omega)
  · rw [toNat_addc hX (by omega)]; omega
  · exact win8 (toNat_addc hX (by omega)) (by omega) (by omega)
  · rw [toNat_addc hX (by omega)]; omega
  all_goals
    have hL : M.getMem (r .x19 + (r .x26 <<< 4 + r .x26 <<< 3) + 16#64) = m0.getMem (BitVec.ofNat 64 (f + 16)) :=
      rd hHS (List.mem_append_right _ hB) (toNat_addc hX (by omega)) (by omega) (by omega)
    have hP : M.getMem (r .x19 + (r .x26 <<< 4 + r .x26 <<< 3) + 8#64) = m0.getMem (BitVec.ofNat 64 (f + 8)) :=
      rd hHS (List.mem_append_right _ hB) (toNat_addc hX (by omega)) (by omega) (by omega)
  all_goals rw [seqB_pos hcnt] at hHS
  all_goals
    have hok0 := hok 0 hcnt
    simp only [Nat.mul_zero, Nat.add_zero] at hok0
  · -- no terms: to the terms' buffer
    have hl : hlen m0 f = 0 := by
      show (m0.getMem (BitVec.ofNat 64 (f + 16))).toNat = 0; rw [← hL, hc]; rfl
    clear hc
    have e : formB m0 f = oldBlocks (hcap m0 f) (hptr m0 f) 40 := by simp [formB, vecB, hl, seqB]
    rw [e, List.append_assoc] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, hfr, hF, hS, hcode⟩, hC' trivial, hcnt, hX,
      by show (M.getMem _).toNat = _; rw [hP]; rfl,
      hHS⟩ ⟨rfl, rfl, rfl, rfl⟩
  · -- the terms, by the inner loop
    have hl : 0 < hlen m0 f := by
      have : m0.getMem (BitVec.ofNat 64 (f + 16)) ≠ 0#64 := by rw [← hL]; exact hc
      exact Nat.pos_of_ne_zero fun h => this (BitVec.eq_of_toNat_eq h)
    clear hc
    have hL' : (M.getMem (r .x19 + (r .x26 <<< 4 + r .x26 <<< 3) + 16#64)).toNat = hlen m0 f := by rw [hL]; rfl
    have hP' : (M.getMem (r .x19 + (r .x26 <<< 4 + r .x26 <<< 3) + 8#64)).toNat = hptr m0 f := by rw [hP]; rfl
    rw [formB_pos hok0 hl] at hHS
    simp only [List.append_assoc, List.singleton_append] at hHS
    have hT := hs_block F.hae hHS (b := ⟨hptr m0 f, alignSize (40 * hcap m0 f)⟩) (by simp)
    simp only at hT
    have hal := le_alignSize (40 * hcap m0 f)
    unfold formOk at hok0
    refine inner_loop F (hlen m0 f) (hptr m0 f) _ _ ⟨⟨rfl, rfl, rfl, hfr, hF, hS, hcode⟩,
      ⟨toNat_addc hP' (by omega), ?_, by omega, List.mem_cons_self .., le_refl _, by simp only [Hole.stop]; omega⟩,
      hl, hHS⟩ fun r' M' hX3 hs => ?_
    · show ((_ : Word) + 8#64 + ((_ : Word) <<< 5 + (_ : Word) <<< 3)).toNat = _
      rw [BitVec.toNat_add, toNat_addc hP' (by omega), sh53 (by rw [hL']; omega), hL']; omega
    · obtain ⟨s9, s19, s22, s23, s24, s25, s26, s27⟩ := hs
      refine hk r' M' ⟨hX3.1, (hC' trivial).congr s19 s25 s26, hcnt, by rw [s27]; exact hX, by rw [s9]; exact hP',
        ?_⟩ ⟨s19, s22, s23, s24⟩
      have e : oldBlocks (hcap m0 f) (hptr m0 f) 40 = [⟨hptr m0 f, alignSize (40 * hcap m0 f)⟩] := by
        simp [oldBlocks, show hcap m0 f ≠ 0 by omega]
      rw [e]
      exact hX3.2

set_option rv_sym.heap true in
/-- **A `Form`'s terms' buffer** (label 65), freed where its capacity is not zero, to label 36. -/
theorem mid_free (F : Fx env p i L k needD top m0) {B : Hole} {later fin : List Hole} {f cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hH : H65 env top live own m0 M1 B later fin f cnt r M)
    (hk : ∀ r' M', N2 env top live own m0 M1 B later fin f cnt r' M' → Same2 r r' →
      At p i Q ret top rest 72 r' M') :
    At p i Q ret top rest 130 r M := by
  obtain ⟨⟨h2, h21, h18, hfr, hF, hS, hcode⟩, hC, hcnt, h27, h9, hHS⟩ := hH
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hL := F.hL
  have hlim := F.win.stackLimit_ge
  have hroom := F.room
  have hk0 : True → M.getMem (r .x27) = m0.getMem (BitVec.ofNat 64 f) := fun _ => by
    obtain ⟨-, -, -, hB, hBa, hBs, -⟩ := hC
    simp only [Hole.stop] at hBs
    exact rd hHS (List.mem_append_right _ (List.mem_append_right _ hB)) h27 hBa (by omega)
  have hC' : True → Cur2 m0 B later f cnt r := fun _ => hC
  have h27' : True → (r .x27).toNat = f := fun _ => h27
  have h9' : True → (r .x9).toNat = hptr m0 f := fun _ => h9
  clear hC h27 h9
  have hR := And.intro h2 (And.intro h21 h18)
  unfold At
  rv_introT hR
  rv_symT hp stop [72] with [hL] using [free_contract F.hae F.hD h lv ⟨hptr m0 f, alignSize (40 * hcap m0 f)⟩]
  all_goals
    obtain ⟨hc19, hc26, hf8, hB, hBa, hBs, hok⟩ := hC' trivial
    have hBb := hs_block F.hae hHS (List.mem_append_right _ (List.mem_append_right _ hB))
    simp only [Hole.stop] at hBs
    have h27 := h27' trivial
  · exact win8 h27 (by omega) (by omega)
  · rw [h27]; exact hf8
  · -- no buffer: nothing freed
    have hz : hcap m0 f = 0 := by
      show (m0.getMem (BitVec.ofNat 64 f)).toNat = 0; rw [← hk0 trivial, hc]; rfl
    rw [show oldBlocks (hcap m0 f) (hptr m0 f) 40 = [] by simp [oldBlocks, hz], List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, hfr, hF, hS, hcode⟩, hC' trivial, hcnt, hHS⟩ ⟨rfl, rfl, rfl, rfl⟩
  · exact hS
  all_goals
    have hz : hcap m0 f ≠ 0 := fun h => hc (by
      apply BitVec.eq_of_toNat_eq; rw [hk0 trivial]; exact h)
    rw [show oldBlocks (hcap m0 f) (hptr m0 f) 40 = [⟨hptr m0 f, alignSize (40 * hcap m0 f)⟩] by
      simp [oldBlocks, hz], List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hbk := hat.1.2.2.1.block _ hbl
    have hbt := hat.1.2.1
    rw [F.hae] at hbt
    simp only [AllocEnv.image, Hole.stop] at hbk hbt
    have hsz := le_alignSize (40 * hcap m0 f)
    have hsh : (M.getMem (r .x27) <<< 5 + M.getMem (r .x27) <<< 3).toNat = 40 * hcap m0 f := by
      rw [sh53 (by rw [hk0 trivial]; show hcap m0 f < _; omega), hk0 trivial]; rfl
    have h13 : alignSize (M.getMem (r .x27) <<< 5 + M.getMem (r .x27) <<< 3).toNat = alignSize (40 * hcap m0 f) := by
      rw [hsh]
  · exact freePre_intro hat hbl rfl (h9' trivial) rfl h13
  · exact (F.win.callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hSt, hHS'⟩ := site_step F ⟨h2, h21, h18, hfr, hF, hS, hcode⟩ hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h9' trivial)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl, hC' trivial, hcnt, hHS'⟩ ⟨rfl, rfl, rfl, rfl⟩

/-- **The `Form`s' index** (label 36): to the next `Form` (label 38) or out (label 79). -/
theorem mid_next (F : Fx env p i L k needD top m0) {B : Hole} {later fin : List Hole} {f cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hN : N2 env top live own m0 M1 B later fin f cnt r M)
    (hb : ∀ r' M', H2 env top live own m0 M1 B later fin (f + 24) (cnt - 1) r' M' → Same2 r r' →
      At p i Q ret top rest 76 r' M')
    (hx : ∀ r' M', X2 env top live own m0 M1 later fin r' M' → Same2 r r' → At p i Q ret top rest 158 r' M') :
    At p i Q ret top rest 72 r M := by
  obtain ⟨⟨h2, h21, h18, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hN
  have hp := F.hp
  have hR := And.intro h2 (And.intro h21 h18)
  have he : True → (r .x26 + 1#64).toNat = (r .x26).toNat + 1 := fun _ => by
    obtain ⟨-, h26, -, -, -, -, -⟩ := hC
    have := (r .x25).isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hC' : True → Cur2 m0 B later f cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  clear hC hcnt
  unfold At
  rv_introT hR
  rv_symT hp stop [76, 158]
  · -- the last `Form`: out
    obtain ⟨h19, h26, hf8, hB, hBa, hBs, hok⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨rfl, rfl, rfl, hfr, hF, hS, hcode⟩, hHS⟩ ⟨rfl, rfl, rfl, rfl⟩
  · -- the next `Form`
    obtain ⟨h19, h26, hf8, hB, hBa, hBs, hok⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e]; omega))
    clear hc
    simp only [Hole.stop] at hBs
    refine hb _ _ ⟨⟨rfl, rfl, rfl, hfr, hF, hS, hcode⟩, ⟨?_, ?_, by omega, hB, by omega,
      by simp only [Hole.stop]; omega, fun j hj => ?_⟩, by omega, hHS⟩ ⟨rfl, rfl, rfl, rfl⟩
    · show (r .x19).toNat + 24 * (r .x26 + 1#64).toNat = _; rw [e]; omega
    · show (r .x26 + 1#64).toNat + _ = (r .x25).toNat; rw [e]; omega
    · have := hok (j + 1) (by omega)
      rwa [show f + 24 * (j + 1) = f + 24 + 24 * j by ring] at this

/-- **The middle loop**: from label 38 with `cnt` `Form`s left, every `Form` freed, out at label 79. -/
theorem mid_loop (F : Fx env p i L k needD top m0) {B : Hole} {later fin : List Hole} :
    ∀ (cnt f : Nat) (r : Reg → Word) (M : MachineState), H2 env top live own m0 M1 B later fin f cnt r M →
      (∀ r' M', X2 env top live own m0 M1 later fin r' M' → Same2 r r' → At p i Q ret top rest 158 r' M') →
      At p i Q ret top rest 76 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.1 (by omega)
  | cnt + 1, f, r, M, hH, hx =>
    mid_head F hH fun r₁ M₁ h65 hs₁ => mid_free F h65 fun r₂ M₂ hN hs₂ => mid_next F hN
      (fun r₃ M₃ hH₃ hs₃ => mid_loop F cnt (f + 24) r₃ M₃ hH₃ fun r₄ M₄ hX hs₄ =>
        hx r₄ M₄ hX (((hs₁.trans hs₂).trans hs₃).trans hs₄))
      fun r₃ M₃ hX hs₃ => hx r₃ M₃ hX ((hs₁.trans hs₂).trans hs₃)

end Rv64mc.ProofF.Drop.VecVecForm
