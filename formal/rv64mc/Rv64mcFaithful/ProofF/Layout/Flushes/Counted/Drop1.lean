/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Drop1

  **`counter`'s drop** (labels 36 to 74, pc 72 to 149): `counter`, moved into the frame at `sp + 0x60` and cloned by
  the first `concat`, is consumed: each term's monomial freed where its capacity is not zero (labels 48 to 61, the
  cursor `s8` the term's address plus 8, `s9` the end), then its terms' buffer (labels 62 to 74). The heap's state is
  `HS` over the snapshot `M3` after `concat`, the blocks to free `formB M3 (sp + 0x60)` in the order the code frees
  them.

  ## Main definitions

  * `St1`, `Cur1`, `H1`, `N1`, `X1`

  ## Main results

  * `sh53C`, `hs_rem`, `seqB_pos`, `site_free`, `inner_free1`, `inner_next1`, `inner_loop1`, `tail1`, `cut_free`,
    `drop1`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Calls
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free
import Rv64mcFaithful.ProofF.Shared.Lemmas.DropBridge

namespace Rv64mc.ProofF.Layout.Counted

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB vecB hcap hptr hlen)
open Rv64mc.ProofF.Layout.StateDerived (Ent At)
open Rv64mc.GenF.Verifier.Layout.Flushes.Counted (Link tmpl)

/-- **Every state of the first drop**: `sp`, the allocator's static in `s7`, the terms' pointer `w21` in `s5`, the
registers the rest of `counted` reads (`s0` to `s4`), the callee-saved `s10`, `s11`, the words at and above `sp` as
at `M3`, the memory written only where a free may write (`Wr` from `sp`, over the blocks in use `L3` with `own3` to
free), the static data, the code. -/
def St1 (V : Ent) (M3 : MachineState) (L3 own3 : List Hole) (w21 : Word) (r : Reg → Word) (M : MachineState) :
    Prop :=
  r .x2 = spC V ∧ r .x23 = 0xa0002008#64 ∧ r .x21 = w21 ∧ r .x8 = V.R0 .x10 ∧ r .x9 = V.R0 .x15 ∧
    r .x18 = V.R0 .x14 ∧ r .x19 = V.R0 .x11 ∧ r .x20 = V.R0 .x13 ∧ r .x26 = V.R0 .x26 ∧ r .x27 = V.R0 .x27 ∧
    (∀ a : Word, spC V ≤ a → M.getMem a = M3.getMem a) ∧ FrameW (Wr V.env (spC V) L3 own3) M3 M ∧
    V.env.Static M ∧ M.code = V.m0.code

/-- The terms' cursor: `cnt` terms left from `c`, inside the terms' buffer `T`, which is freed later; `s6` the
allocator's `HoleList`. -/
def Cur1 (T : Hole) (later : List Hole) (c cnt : Nat) (r : Reg → Word) : Prop :=
  (r .x24).toNat = c + 8 ∧ (r .x25).toNat = c + 8 + 40 * cnt ∧ c % 8 = 0 ∧ T ∈ later ∧ T.addr ≤ c ∧
    c + 40 * cnt ≤ T.stop ∧ r .x22 = 0xa0002010#64

/-- The loop at label 50: the term at `c` and `cnt - 1` after it left. -/
def H1 (V : Ent) (M3 : MachineState) (L3 own3 : List Hole) (w21 : Word) (T : Hole) (later fin : List Hole)
    (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St1 V M3 L3 own3 w21 r M ∧ Cur1 T later c cnt r ∧ 0 < cnt ∧
    HS V.env L3 own3 M3 M (seqB (usizeB M3) c 40 cnt ++ later) fin

/-- The term at `c` freed, label 48. -/
def N1 (V : Ent) (M3 : MachineState) (L3 own3 : List Hole) (w21 : Word) (T : Hole) (later fin : List Hole)
    (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St1 V M3 L3 own3 w21 r M ∧ Cur1 T later c cnt r ∧ 0 < cnt ∧
    HS V.env L3 own3 M3 M (seqB (usizeB M3) (c + 40) 40 (cnt - 1) ++ later) fin

/-- Every term freed, label 62. -/
def X1 (V : Ent) (M3 : MachineState) (L3 own3 : List Hole) (w21 : Word) (later fin : List Hole) (r : Reg → Word)
    (M : MachineState) : Prop :=
  St1 V M3 L3 own3 w21 r M ∧ HS V.env L3 own3 M3 M later fin

variable {V : Ent} {L : Link} {nK nD nC nG : Nat} {A : Args} {M3 : MachineState} {L3 own3 : List Hole} {w21 : Word}

theorem sh53C {w : Word} (h : w.toNat < 2 ^ 40) : (w <<< 5 + w <<< 3).toNat = 40 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

theorem hs_rem {M : MachineState} {rem rem' fin : List Hole} (e : rem = rem')
    (h : HS V.env L3 own3 M3 M rem fin) : HS V.env L3 own3 M3 M rem' fin :=
  e ▸ h

theorem seqB_pos {g : Nat → List Hole} {c sz n : Nat} (hn : 0 < n) :
    seqB g c sz n = g c ++ seqB g (c + sz) sz (n - 1) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

/-- **A free site closes a step**: after the call and the `used` update, the frame's facts and the heap's state
without the freed block, every word at and above `sp` kept. -/
theorem site_free (hO : Ok V L nK nD nC nG A) {regsC r1 : Reg → Word} {M m1 : MachineState} {h : LHeap}
    {lv : List Hole} {b : Hole} {rem fin : List Hole}
    (hfr : ∀ a : Word, spC V ≤ a → M.getMem a = M3.getMem a) (hF : FrameW (Wr V.env (spC V) L3 own3) M3 M)
    (hcode : M.code = V.m0.code)
    (hat : AllocAt V.env.alloc M h lv) (hn : (b :: rem).Nodup)
    (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own3) (hd : lv.diff (b :: rem) = fin)
    (hlo : ∀ c ∈ L3, c ∉ own3 → c ∈ lv) (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = M3.getMem a)
    (hC2 : regsC .x2 = spC V) (h10 : regsC .x10 = 0xa0002010#64) (h11 : (regsC .x11).toNat = b.addr)
    (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW V.env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : V.env.Static m1) (hc1 : m1.code = M.code) :
    (∀ a : Word, spC V ≤ a → (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a = M3.getMem a) ∧
      FrameW (Wr V.env (spC V) L3 own3) M3 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      V.env.Static (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      (m1.setMem allocA (m1.getMem allocA - r1 .x11)).code = V.m0.code ∧
      HS V.env L3 own3 M3 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin := by
  have hf0 := hO.fr
  obtain ⟨hHS, hWr, hab, hS', hc'⟩ := free_site hO.hae (top := spC V) hC2 (by omega) le_rfl
    hat hn hin hd hlo hkp h10 h11 h13 hf hpost hS1 hc1
  exact ⟨fun a ha => (hab a ha).trans (hfr a ha), FrameW.trans hF hWr fun _ h => h, hS', hc'.trans hcode, hHS⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **One term** (label 50 to 48): its monomial's buffer freed where its capacity is not zero. -/
theorem inner_free1 (hO : Ok V L nK nD nC nG A) {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word}
    {M : MachineState} (hH : H1 V M3 L3 own3 w21 T later fin c cnt r M)
    (hk : ∀ r' M', N1 V M3 L3 own3 w21 T later fin c cnt r' M' → r' .x25 = r .x25 → At V 96 r' M') :
    At V 100 r M := by
  obtain ⟨⟨h2, h23, h21, h8, h9, h18, h19, h20, h26, h27, hfr, hF, hS, hcode⟩,
    ⟨h24, h25, hc8, hT, hTa, hTs, h22⟩, hcnt, hHS⟩ := hH
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hTb := hat.1.2.2.1.block T (hin T (by simp [hT])).1
  have hbot := hat.1.1
  have htp := hat.1.2.1
  have hae := hO.hae
  rw [hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop] at hbot htp hTb hTs
  obtain ⟨-, -, -, hTlo, hThi⟩ := hTb
  rw [hbot] at hTlo
  rw [htp] at hThi
  have hL := hO.hL
  have hf0 := hO.fr
  have hstk := hO.stkD
  have hp := hO.hp
  have he0 : True → r .x24 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 c := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h24, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have he8 : True → r .x24 = BitVec.ofNat 64 (c + 8) := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [h24, BitVec.toNat_ofNat]; omega
  have hkp' : True → M.getMem (BitVec.ofNat 64 c) = M3.getMem (BitVec.ofNat 64 c) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hkp8 : True → M.getMem (BitVec.ofNat 64 (c + 8)) = M3.getMem (BitVec.ofNat 64 (c + 8)) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hR := And.intro h2 (And.intro h23 h22)
  unfold At
  rv_introT hR
  rv_symTH hp stop [96] with [hL] using [free_contract hO.hae hO.hdea h lv
    ⟨(M3.getMem (BitVec.ofNat 64 (c + 8))).toNat, alignSize (8 * (M3.getMem (BitVec.ofNat 64 c)).toNat)⟩]
  · rw [he0 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · -- no buffer: nothing freed
    have hz : M3.getMem (BitVec.ofNat 64 c) = 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB M3 c = [] := by simp [usizeB, oldBlocks, hcap, memNat, hz]
    rw [seqB_pos hcnt, hu, List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, h21, h8, h9, h18, h19, h20, h26, h27, hfr, hF, hS, hcode⟩,
      ⟨h24, h25, hc8, hT, hTa, hTs, rfl⟩, hcnt, hHS⟩ rfl
  · rw [he8 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  all_goals
    have hz : M3.getMem (BitVec.ofNat 64 c) ≠ 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB M3 c = [⟨(M3.getMem (BitVec.ofNat 64 (c + 8))).toNat,
        alignSize (8 * (M3.getMem (BitVec.ofNat 64 c)).toNat)⟩] := by
      have : (M3.getMem (BitVec.ofNat 64 c)).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
      simp only [usizeB, oldBlocks, hcap, hptr, memNat, this, ite_false]
    rw [seqB_pos hcnt, hu, List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hsh : (M3.getMem (BitVec.ofNat 64 c) <<< 3).toNat = 8 * (M3.getMem (BitVec.ofNat 64 c)).toNat := by
      have hbk := hat.1.2.2.1.block _ hbl
      have hbt := hat.1.2.1
      rw [hO.hae] at hbt
      simp only [AllocEnv.image, Hole.stop] at hbk hbt
      have hsz := le_alignSize (8 * (M3.getMem (BitVec.ofNat 64 c)).toNat)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h11 : (M.getMem (r .x24)).toNat = (M3.getMem (BitVec.ofNat 64 (c + 8))).toNat := by
      rw [he8 trivial, hkp8 trivial]
    have h13 : alignSize (M.getMem (r .x24 + 0xfffffffffffffff8#64) <<< 3).toNat =
        alignSize (8 * (M3.getMem (BitVec.ofNat 64 c)).toNat) := by
      rw [he0 trivial, hkp' trivial, hsh]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · exact (hO.win.after hcode).callee (by omega)
  · exact (hO.win.after (by rw [hret1_17, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨k1, k2, k3, k4, hHS'⟩ := site_free hO hfr hF hcode hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨⟨rfl, rfl, h21, h8, h9, h18, h19, h20, h26, h27, k1, k2, k3, k4⟩,
      ⟨h24, h25, hc8, hT, hTa, hTs, rfl⟩, hcnt, hHS'⟩ rfl

set_option rv_sym.heap true in
/-- **The terms' cursor** (label 48): to the next term (label 50) or out (label 62). -/
theorem inner_next1 (hO : Ok V L nK nD nC nG A) {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word}
    {M : MachineState} (hN : N1 V M3 L3 own3 w21 T later fin c cnt r M)
    (hb : ∀ r' M', H1 V M3 L3 own3 w21 T later fin (c + 40) (cnt - 1) r' M' → At V 100 r' M')
    (hx : ∀ r' M', X1 V M3 L3 own3 w21 later fin r' M' → At V 124 r' M') :
    At V 96 r M := by
  obtain ⟨⟨h2, h23, h21, h8, h9, h18, h19, h20, h26, h27, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hN
  have hp := hO.hp
  have hR := And.intro h2 h23
  have hC' : True → Cur1 T later c cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  have he : True → (r .x24 + 40#64).toNat = c + 40 + 8 := fun _ => by
    obtain ⟨h24, h25, -⟩ := hC
    have := (r .x25).isLt
    rw [BitVec.toNat_add, h24, BitVec.toNat_ofNat]; omega
  clear hC hcnt
  unfold At
  rv_introT hR
  rv_symTH hp stop [100, 124]
  · -- the last term: out
    obtain ⟨h24, h25, hc8, hT, hTa, hTs, h22⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h25] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨rfl, rfl, h21, h8, h9, h18, h19, h20, h26, h27, hfr, hF, hS, hcode⟩, hHS⟩
  · -- the next term
    obtain ⟨h24, h25, hc8, hT, hTa, hTs, h22⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e, h25, h1]))
    clear hc
    exact hb _ _ ⟨⟨rfl, rfl, h21, h8, h9, h18, h19, h20, h26, h27, hfr, hF, hS, hcode⟩,
      ⟨e, by show (r .x25).toNat = _; rw [h25]; omega, by omega, hT, by omega, by omega, h22⟩, by omega, hHS⟩

/-- **The terms' loop**: from label 50 with `cnt` terms left, every monomial freed, out at label 62. -/
theorem inner_loop1 (hO : Ok V L nK nD nC nG A) {T : Hole} {later fin : List Hole} :
    ∀ (cnt c : Nat) (r : Reg → Word) (M : MachineState), H1 V M3 L3 own3 w21 T later fin c cnt r M →
      (∀ r' M', X1 V M3 L3 own3 w21 later fin r' M' → At V 124 r' M') → At V 100 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.1 (by omega)
  | cnt + 1, c, r, M, hH, hx =>
    inner_free1 hO hH fun r₁ M₁ hN _ => inner_next1 hO hN
      (fun r₂ M₂ hH₂ => inner_loop1 hO cnt (c + 40) r₂ M₂ hH₂ hx) hx

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The terms' buffer freed** (labels 62 to 74): where its capacity is not zero, then label 75. -/
theorem tail1 (hO : Ok V L nK nD nC nG A) {fin : List Hole} {r : Reg → Word} {M : MachineState}
    (hX : X1 V M3 L3 own3 w21 (oldBlocks (hcap M3 (spC V + 96#64).toNat) (hptr M3 (spC V + 96#64).toNat) 40) fin r M)
    (hw : w21 = M3.getMem (spC V + 104#64))
    (hk : ∀ r' M', St1 V M3 L3 own3 w21 r' M' → HS V.env L3 own3 M3 M' [] fin → At V 150 r' M') :
    At V 124 r M := by
  obtain ⟨⟨h2, h23, h21, h8, h9, h18, h19, h20, h26, h27, hfr, hF, hS, hcode⟩, hHS⟩ := hX
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hstk := hO.stkD
  have e96 := slC_toNat hO (o := 96) (by omega)
  have ec : hcap M3 (spC V + 96#64).toNat = (M3.getMem (spC V + 96#64)).toNat := by
    rw [DropBridge.hcap_eq (DropBridge.ofNat_toNat _), show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl,
      BitVec.add_zero]
  have ep : hptr M3 (spC V + 96#64).toNat = w21.toNat := by
    rw [DropBridge.hptr_eq (DropBridge.ofNat_toNat _), hw, BitVec.add_assoc]; rfl
  rw [ec, ep] at hHS
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hR := And.intro h2 (And.intro h23 h21)
  unfold At
  rv_introT hR
  rv_symTH hp stop [150] with [hL] using [free_contract hO.hae hO.hdea h lv
    ⟨w21.toNat, alignSize (40 * (M3.getMem (spC V + 96#64)).toNat)⟩]
  all_goals try with_reducible first | exact slC_win hO (by omega) | exact slC_al hO (by omega) (by omega)
  · -- no buffer: nothing freed
    rw [hc] at hHS
    exact hk _ _ ⟨rfl, rfl, rfl, h8, h9, h18, h19, h20, h26, h27, hfr, hF, hS, hcode⟩ hHS
  all_goals
    have hc0 : (M3.getMem (spC V + 96#64)).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    have eO : oldBlocks (M3.getMem (spC V + 96#64)).toNat w21.toNat 40 =
        [⟨w21.toNat, alignSize (40 * (M3.getMem (spC V + 96#64)).toNat)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    rw [eO] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have h13 : alignSize (M3.getMem (spC V + 96#64) <<< 5 + M3.getMem (spC V + 96#64) <<< 3).toNat =
        alignSize (40 * (M3.getMem (spC V + 96#64)).toNat) := by
      have hbk := hat.1.2.2.1.block _ hbl
      have hbt := hat.1.2.1
      rw [hO.hae] at hbt
      simp only [AllocEnv.image, Hole.stop] at hbk hbt
      have hsz := le_alignSize (40 * (M3.getMem (spC V + 96#64)).toNat)
      rw [sh53C (by omega)]
  · exact freePre_intro hat hbl rfl rfl rfl h13
  · exact (hO.win.after hcode).callee (by omega)
  · exact (hO.win.after (by rw [hret1_17, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨k1, k2, k3, k4, hHS'⟩ := site_free hO hfr hF hcode hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨rfl, rfl, rfl, h8, h9, h18, h19, h20, h26, h27, k1, k2, k3, k4⟩ hHS'

/-- **A drop's end as a cut**: from `Cut` before the drop, whose blocks `B` are `B1` and the blocks `rem` the drop
frees, and the drop's last state (nothing left to free), `Cut` with `B1`, the entry's blocks in use but `counter`'s
still in use, every word at and above `sp` and of the blocks in use kept. -/
theorem cut_free (hO : Ok V L nK nD nC nG A) {D : Nat} {B B1 rem : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g : LHeap} {lv : List Hole} (hB : Cut V A.cbs D B r M g lv) (hBp : B.Perm (B1 ++ rem))
    (hlv : ∀ b ∈ V.live, b ∉ A.cbs → b ∈ lv) (hrl : ∀ c ∈ V.live, c ∉ A.cbs → c ∉ rem)
    (h2 : r' .x2 = spC V) (hks : KS V r') (hab : ∀ a : Word, spC V ≤ a → M'.getMem a = M.getMem a)
    (hF : FrameW (Wr V.env (spC V) lv rem) M M') (hS : V.env.Static M') (hc : M'.code = V.m0.code)
    (hHS : HS V.env lv rem M M' [] (lv.diff rem)) :
    ∃ g' lv', Cut V A.cbs D B1 r' M' g' lv' ∧ (∀ b ∈ V.live, b ∉ A.cbs → b ∈ lv') ∧
      ∀ c ∈ lv', ∀ a : Word, c.Mem a.toNat → M'.getMem a = M.getMem a := by
  obtain ⟨-, hsv, -, ⟨hA, hp, hbs, -⟩, hF0, -, -⟩ := hB
  obtain ⟨g', lv', hA', -, -, hd, hlo, hkp⟩ := hHS
  rw [List.diff_nil] at hd
  subst hd
  have hfr0 := hO.fr
  have hnd := Rv64mc.ProofF.Heap.canon_nodup hA.1.2.2.1
  have hp2 : lv.Perm (B1 ++ rem ++ V.live.diff V.own) := hp.trans (hBp.append_right _)
  have hnd2 := hp2.nodup_iff.1 hnd
  have hnd3 : (B1 ++ V.live.diff V.own).Nodup :=
    (List.Sublist.append (List.sublist_append_left _ _) (List.Sublist.refl _)).nodup hnd2
  have hmem : ∀ c, c ∈ lv.diff rem ↔ c ∈ B1 ∨ c ∈ V.live.diff V.own := fun c => by
    rw [hnd.mem_sdiff_iff, hp2.mem_iff]
    simp only [List.mem_append]
    have h3 := List.nodup_append.1 hnd2
    have h4 := List.nodup_append.1 h3.1
    constructor
    · rintro ⟨(h | h) | h, hr⟩
      · exact .inl h
      · exact absurd h hr
      · exact .inr h
    · rintro (h | h)
      · exact ⟨.inl (.inl h), fun hr => h4.2.2 c h c hr rfl⟩
      · exact ⟨.inr h, fun hr => h3.2.2 c (List.mem_append_right _ hr) c h rfl⟩
  have hp' : (lv.diff rem).Perm (B1 ++ V.live.diff V.own) :=
    (List.perm_ext_iff_of_nodup (hnd.diff) hnd3).2 fun c => (hmem c).trans List.mem_append.symm
  obtain ⟨h0, hA0, -, hτ0⟩ := hO.hheap
  have hB1 : ∀ b ∈ B1, b ∈ B := fun b hb => hBp.symm.subset (List.mem_append_left _ hb)
  have hnew : ∀ b ∈ lv.diff rem, b ∉ V.live → b.stop ≤ V.τ + D := fun b hb hbl => by
    rcases (hmem b).1 hb with h | h
    · rcases hbs b (hB1 b h) with h' | ⟨-, h'⟩
      · exact absurd (hO.hheap.choose_spec.2.1 b h') hbl
      · exact h'
    · exact absurd (List.diff_subset _ _ h) hbl
  have hlv' : ∀ b ∈ V.live, b ∉ A.cbs → b ∈ lv.diff rem := fun b hb hbc => hlo b (hlv b hb hbc) (hrl b hb hbc)
  refine ⟨g', _, ⟨h2, savedC_slots hsv fun o' h1 h3 => hab _ ?_, hks,
    ⟨hA', hp', fun b hb => hbs b (hB1 b hb), Concat.hi_le_new V.env.alloc_ok.2.1 hA0 hτ0 hA' hnew
      fun b _ hbl => hA0.1.2.2.1.stop_le_hi hbl |>.trans hτ0⟩,
    FrameW.trans hF0 hF fun a hw => ?_, hS, hc⟩, hlv', hkp⟩
  · rw [BitVec.le_def, slC_toNat hO (by omega)]; omega
  · rcases hw with h | h | h | ⟨h1, h3, h4⟩
    · exact .inl ⟨h.1, by omega⟩
    · exact absurd h id
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, hbc, hm⟩ => h4 ⟨b, hlv b hb hbc, hrl b hb hbc, hm⟩⟩))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **`counter`'s drop** (labels 36 to 74): from `Cut` with `counter` at `sp + 0x60` and its blocks in `B`, every
block of `counter` freed (`inner_loop1`, `tail1`), then label 75 with `Cut` without them (`cut_free`). -/
theorem drop1 (hO : Ok V L nK nD nC nG A) {D : Nat} {B B1 : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Cut V A.cbs D B r M g lv) (hBp : B.Perm (B1 ++ A.cbs))
    (hlv : ∀ b ∈ V.live, b ∉ A.cbs → b ∈ lv) (hf : FormAtH M (spC V + 96#64) A.counter A.cbs)
    (h8 : r .x8 = V.R0 .x10) (h9 : r .x9 = V.R0 .x15) (h18 : r .x18 = V.R0 .x14) (h19 : r .x19 = V.R0 .x11)
    (h20 : r .x20 = V.R0 .x13)
    (hk : ∀ r' M' g' lv', Cut V A.cbs D B1 r' M' g' lv' → (∀ b ∈ V.live, b ∉ A.cbs → b ∈ lv') →
      (∀ c ∈ lv', ∀ a : Word, c.Mem a.toNat → M'.getMem a = M.getMem a) →
      (∀ a : Word, spC V ≤ a → M'.getMem a = M.getMem a) → r' .x8 = V.R0 .x10 → r' .x9 = V.R0 .x15 →
      r' .x18 = V.R0 .x14 → r' .x19 = V.R0 .x11 → r' .x20 = V.R0 .x13 → r' .x23 = 0xa0002008#64 →
      At V 150 r' M') :
    At V 72 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hae := hO.hae
  have hrp : (formB M (spC V + 96#64).toNat).Perm A.cbs := DropBridge.formB_perm (DropBridge.ofNat_toNat _) hf
  have hnd := Rv64mc.ProofF.Heap.canon_nodup hB.heap.1.1.2.2.1
  have hndB := (List.nodup_append.1 (hB.heap.2.1.nodup_iff.1 hnd)).1
  have hndC := (List.nodup_append.1 (hBp.nodup_iff.1 hndB)).2.1
  have hcl : ∀ b ∈ formB M (spC V + 96#64).toNat, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (hBp.symm.subset (List.mem_append_right _ (hrp.subset hb))))
  have hH0 : HS V.env lv (formB M (spC V + 96#64).toNat) M M (formB M (spC V + 96#64).toNat)
      (lv.diff (formB M (spC V + 96#64).toNat)) :=
    ⟨g, lv, hB.heap.1, hrp.nodup_iff.2 hndC, fun c hc => ⟨hcl c hc, hc⟩, rfl, fun c hc _ => hc, fun _ _ _ _ => rfl⟩
  have kf : ∀ r' M', St1 V M lv (formB M (spC V + 96#64).toNat) (M.getMem (spC V + 104#64)) r' M' →
      HS V.env lv (formB M (spC V + 96#64).toNat) M M' [] (lv.diff (formB M (spC V + 96#64).toNat)) →
      At V 150 r' M' := fun r' M' hSt hHS => by
    obtain ⟨h2, h23, -, h8', h9', h18', h19', h20', h26, h27, hfr, hF, hS, hcode⟩ := hSt
    obtain ⟨g', lv', hC, hlv', hkp⟩ := cut_free hO hB (hBp.trans (List.perm_append_left_iff _ |>.2 hrp.symm)) hlv
      (fun c _ hcb hr => hcb (hrp.subset hr)) h2 ⟨h26, h27⟩ hfr hF hS hcode hHS
    exact hk _ _ _ _ hC hlv' hkp hfr h8' h9' h18' h19' h20' h23
  have ep : hptr M (spC V + 96#64).toNat = (M.getMem (spC V + 104#64)).toNat := by
    rw [DropBridge.hptr_eq (DropBridge.ofNat_toNat _), BitVec.add_assoc]; rfl
  have el : hlen M (spC V + 96#64).toNat = (M.getMem (spC V + 112#64)).toNat := by
    rw [DropBridge.hlen_eq (DropBridge.ofNat_toNat _), BitVec.add_assoc]; rfl
  have hle := DropBridge.formOk_of (DropBridge.ofNat_toNat _) hf
  have hR := And.intro hB.hsp (And.intro h8 (And.intro h9 (And.intro h18 (And.intro h19 h20))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [100, 124]
  all_goals try with_reducible first | exact slC_win hO (by omega) | exact slC_al hO (by omega) (by omega)
  · -- no term
    have e0 : hlen M (spC V + 96#64).toNat = 0 := by rw [el, hc]; rfl
    have eB : formB M (spC V + 96#64).toNat =
        oldBlocks (hcap M (spC V + 96#64).toNat) (hptr M (spC V + 96#64).toNat) 40 := by
      unfold formB Drop.VecVecForm.vecB; rw [e0]; rfl
    exact tail1 hO ⟨⟨rfl, hO.hA, rfl, rfl, rfl, rfl, rfl, rfl, hB.ks.1, hB.ks.2, fun _ _ => rfl, FrameW.refl _ _,
      hB.static, hB.code⟩, hs_rem eB hH0⟩ rfl kf
  · have hl0 : hlen M (spC V + 96#64).toNat ≠ 0 := by
      rw [el]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    have hc0 : hcap M (spC V + 96#64).toNat ≠ 0 := by unfold Drop.VecVecForm.formOk at hle; omega
    have eO : oldBlocks (hcap M (spC V + 96#64).toNat) (hptr M (spC V + 96#64).toNat) 40 =
        [⟨hptr M (spC V + 96#64).toNat, alignSize (40 * hcap M (spC V + 96#64).toNat)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    have eB : formB M (spC V + 96#64).toNat = seqB (usizeB M) (hptr M (spC V + 96#64).toNat) 40
        (hlen M (spC V + 96#64).toNat) ++
        oldBlocks (hcap M (spC V + 96#64).toNat) (hptr M (spC V + 96#64).toNat) 40 := rfl
    have hTm : (⟨hptr M (spC V + 96#64).toNat, alignSize (40 * hcap M (spC V + 96#64).toNat)⟩ : Hole) ∈
        formB M (spC V + 96#64).toNat := by
      rw [eB, eO]; exact List.mem_append_right _ (List.mem_singleton_self _)
    obtain ⟨hTa, hTb, -, hT8⟩ := hs_block hae hH0 hTm
    simp only at hTa hTb hT8
    have hsz := le_alignSize (40 * hcap M (spC V + 96#64).toNat)
    unfold Drop.VecVecForm.formOk at hle
    refine inner_loop1 hO (hlen M (spC V + 96#64).toNat) (hptr M (spC V + 96#64).toNat) _ M
      ⟨⟨rfl, hO.hA, rfl, rfl, rfl, rfl, rfl, rfl, hB.ks.1, hB.ks.2, fun _ _ => rfl, FrameW.refl _ _, hB.static,
        hB.code⟩, ⟨?_, ?_, hT8, by rw [eO]; exact List.mem_singleton_self _, le_refl _,
        by simp only [Hole.stop]; omega, by rw [hO.hA]; rfl⟩, by omega, hs_rem eB hH0⟩
      fun r' M' hX => tail1 hO hX rfl kf
    · show (M.getMem (spC V + 104#64) + 8#64).toNat = _
      rw [BitVec.toNat_add, ← ep, BitVec.toNat_ofNat]; omega
    · show (M.getMem (spC V + 104#64) + 8#64 +
        (M.getMem (spC V + 112#64) <<< 5 + M.getMem (spC V + 112#64) <<< 3)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_add, sh53C (by rw [← el]; omega), ← ep, ← el, BitVec.toNat_ofNat]
      omega

end Rv64mc.ProofF.Layout.Counted
