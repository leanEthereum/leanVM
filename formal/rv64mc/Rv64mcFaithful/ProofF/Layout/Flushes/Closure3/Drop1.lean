/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Drop1

  **The first summand's drop** (labels 126 to 162, pc 252 to 325): the summand, copied into the frame at `sp + 0x30`
  and borrowed by `add_scaled`, is consumed: each term's monomial freed where its capacity is not zero (labels 136 to
  149, the cursor `s7` the term's address plus 8, `s8` the end), then its terms' buffer (labels 150 to 162). `s1`,
  `s5`, `s6`, `s9` and `s10` are kept (`q`'s). `Drop3.lean`'s proof for these registers and labels.

  ## Main definitions

  * `St1`, `Cur1`, `H1`, `N1`, `X1`

  ## Main results

  * `inner_free1`, `inner_next1`, `inner_loop1`, `tail1`, `drop1`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Exit

namespace Rv64mc.ProofF.Layout.Closure3

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB vecB hcap hptr hlen)
open Rv64mc.ProofF.Layout.StateDerived (Ent At)
open Rv64mc.ProofF.Layout.Counted (sh53C hs_rem seqB_pos)
open Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3 (Link tmpl)

/-- **Every state of the third drop**: `sp`, the allocator's static in `s4`, the terms' pointer `w` in `s1`, the
result's slot in `s0`, the words at and above `sp` as at `M3`, the memory written only where a free may write (`Wr`
from `sp`, over the blocks in use `L3` with `own3` to free), the static data, the code. -/
def St1 (V : Ent) (M3 : MachineState) (L3 own3 : List Hole) (w : Word) (q : Reg → Word)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = spX V ∧ r .x20 = 0xa0002008#64 ∧ r .x18 = w ∧ r .x8 = V.R0 .x10 ∧
    (r .x9 = q .x9 ∧ r .x21 = q .x21 ∧ r .x22 = q .x22 ∧ r .x25 = q .x25 ∧ r .x26 = q .x26) ∧
    (∀ a : Word, spX V ≤ a → M.getMem a = M3.getMem a) ∧ FrameW (Wr V.env (spX V) L3 own3) M3 M ∧
    V.env.Static M ∧ M.code = V.m0.code

/-- The terms' cursor: `cnt` terms left from `c`, inside the terms' buffer `T`, which is freed later; `s2` the
allocator's `HoleList`. -/
def Cur1 (T : Hole) (later : List Hole) (c cnt : Nat) (r : Reg → Word) : Prop :=
  (r .x23).toNat = c + 8 ∧ (r .x24).toNat = c + 8 + 40 * cnt ∧ c % 8 = 0 ∧ T ∈ later ∧ T.addr ≤ c ∧
    c + 40 * cnt ≤ T.stop ∧ r .x19 = 0xa0002010#64

/-- The loop at label 248: the term at `c` and `cnt - 1` after it left. -/
def H1 (V : Ent) (M3 : MachineState) (L3 own3 : List Hole) (w : Word) (q : Reg → Word) (T : Hole)
    (later fin : List Hole)     (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St1 V M3 L3 own3 w q r M ∧ Cur1 T later c cnt r ∧ 0 < cnt ∧
    HS V.env L3 own3 M3 M (seqB (usizeB M3) c 40 cnt ++ later) fin

/-- The term at `c` freed, label 246. -/
def N1 (V : Ent) (M3 : MachineState) (L3 own3 : List Hole) (w : Word) (q : Reg → Word) (T : Hole)
    (later fin : List Hole)     (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St1 V M3 L3 own3 w q r M ∧ Cur1 T later c cnt r ∧ 0 < cnt ∧
    HS V.env L3 own3 M3 M (seqB (usizeB M3) (c + 40) 40 (cnt - 1) ++ later) fin

/-- Every term freed, label 260. -/
def X1 (V : Ent) (M3 : MachineState) (L3 own3 : List Hole) (w : Word) (q : Reg → Word)
    (later fin : List Hole) (r : Reg → Word)     (M : MachineState) : Prop :=
  St1 V M3 L3 own3 w q r M ∧ HS V.env L3 own3 M3 M later fin

variable {V : Ent} {L : Link} {nC nP nS nD : Nat} {A : Args} {M3 : MachineState} {L3 own3 : List Hole} {w : Word}
  {q : Reg → Word}

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **One term** (label 248 to 246): its monomial's buffer freed where its capacity is not zero. -/
theorem inner_free1 (hO : Ok V L nC nP nS nD A) {T : Hole} {later fin : List Hole} {c cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hH : H1 V M3 L3 own3 w q T later fin c cnt r M)
    (hk : ∀ r' M', N1 V M3 L3 own3 w q T later fin c cnt r' M' → r' .x24 = r .x24 → At V 272 r' M') :
    At V 276 r M := by
  obtain ⟨⟨h2, h20, h9, h8, hq, hfr, hF, hS, hcode⟩, ⟨h19, h21, hc8, hT, hTa, hTs, h18⟩, hcnt, hHS⟩ := hH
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
  have he0 : True → r .x23 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 c := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h19, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have he8 : True → r .x23 = BitVec.ofNat 64 (c + 8) := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [h19, BitVec.toNat_ofNat]; omega
  have hkp' : True → M.getMem (BitVec.ofNat 64 c) = M3.getMem (BitVec.ofNat 64 c) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hkp8 : True → M.getMem (BitVec.ofNat 64 (c + 8)) = M3.getMem (BitVec.ofNat 64 (c + 8)) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hR := And.intro h2 (And.intro h20 h18)
  unfold At
  rv_introT hR
  rv_symTH hp stop [272] with [hL] using [free_contract hO.hae hO.hdea h lv
    ⟨(M3.getMem (BitVec.ofNat 64 (c + 8))).toNat, alignSize (8 * (M3.getMem (BitVec.ofNat 64 c)).toNat)⟩]
  · rw [he0 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · -- no buffer: nothing freed
    have hz : M3.getMem (BitVec.ofNat 64 c) = 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB M3 c = [] := by simp [usizeB, oldBlocks, hcap, memNat, hz]
    rw [seqB_pos hcnt, hu, List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, h9, h8, hq, hfr, hF, hS, hcode⟩, ⟨h19, h21, hc8, hT, hTa, hTs, rfl⟩,
      hcnt, hHS⟩ rfl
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
    have h11 : (M.getMem (r .x23)).toNat = (M3.getMem (BitVec.ofNat 64 (c + 8))).toNat := by
      rw [he8 trivial, hkp8 trivial]
    have h13 : alignSize (M.getMem (r .x23 + 0xfffffffffffffff8#64) <<< 3).toNat =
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
    exact hk _ _ ⟨⟨rfl, rfl, h9, h8, hq, k1, k2, k3, k4⟩, ⟨h19, h21, hc8, hT, hTa, hTs, rfl⟩,
      hcnt, hHS'⟩ rfl

set_option rv_sym.heap true in
/-- **The terms' cursor** (label 246): to the next term (label 248) or out (label 260). -/
theorem inner_next1 (hO : Ok V L nC nP nS nD A) {T : Hole} {later fin : List Hole} {c cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hN : N1 V M3 L3 own3 w q T later fin c cnt r M)
    (hb : ∀ r' M', H1 V M3 L3 own3 w q T later fin (c + 40) (cnt - 1) r' M' → At V 276 r' M')
    (hx : ∀ r' M', X1 V M3 L3 own3 w q later fin r' M' → At V 300 r' M') :
    At V 272 r M := by
  obtain ⟨⟨h2, h20, h9, h8, hq, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hN
  have hp := hO.hp
  have hR := And.intro h2 h20
  have hC' : True → Cur1 T later c cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  have he : True → (r .x23 + 40#64).toNat = c + 40 + 8 := fun _ => by
    obtain ⟨h19, h21, -⟩ := hC
    have := (r .x24).isLt
    rw [BitVec.toNat_add, h19, BitVec.toNat_ofNat]; omega
  clear hC hcnt
  unfold At
  rv_introT hR
  rv_symTH hp stop [276, 300]
  · -- the last term: out
    obtain ⟨h19, h21, hc8, hT, hTa, hTs, h18⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h21] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨rfl, rfl, h9, h8, hq, hfr, hF, hS, hcode⟩, hHS⟩
  · -- the next term
    obtain ⟨h19, h21, hc8, hT, hTa, hTs, h18⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e, h21, h1]))
    clear hc
    exact hb _ _ ⟨⟨rfl, rfl, h9, h8, hq, hfr, hF, hS, hcode⟩,
      ⟨e, by show (r .x24).toNat = _; rw [h21]; omega, by omega, hT, by omega, by omega, h18⟩, by omega, hHS⟩

/-- **The terms' loop**: from label 248 with `cnt` terms left, every monomial freed, out at label 260. -/
theorem inner_loop1 (hO : Ok V L nC nP nS nD A) {T : Hole} {later fin : List Hole} :
    ∀ (cnt c : Nat) (r : Reg → Word) (M : MachineState), H1 V M3 L3 own3 w q T later fin c cnt r M →
      (∀ r' M', X1 V M3 L3 own3 w q later fin r' M' → At V 300 r' M') → At V 276 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.1 (by omega)
  | cnt + 1, c, r, M, hH, hx =>
    inner_free1 hO hH fun r₁ M₁ hN _ => inner_next1 hO hN
      (fun r₂ M₂ hH₂ => inner_loop1 hO cnt (c + 40) r₂ M₂ hH₂ hx) hx

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The terms' buffer freed** (labels 260 to 272): where its capacity is not zero, then label 273. -/
theorem tail1 (hO : Ok V L nC nP nS nD A) {fin : List Hole} {r : Reg → Word} {M : MachineState}
    (hX : X1 V M3 L3 own3 w q (oldBlocks (hcap M3 (spX V + 48#64).toNat) (hptr M3 (spX V + 48#64).toNat) 40) fin r M)
    (hw : w = M3.getMem (spX V + 56#64))
    (hk : ∀ r' M', St1 V M3 L3 own3 w q r' M' → HS V.env L3 own3 M3 M' [] fin → At V 326 r' M') :
    At V 300 r M := by
  obtain ⟨⟨h2, h20, h9, h8, hq, hfr, hF, hS, hcode⟩, hHS⟩ := hX
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hstk := hO.stkD
  have ec : hcap M3 (spX V + 48#64).toNat = (M3.getMem (spX V + 48#64)).toNat := by
    rw [DropBridge.hcap_eq (DropBridge.ofNat_toNat _), show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl,
      BitVec.add_zero]
  have ep : hptr M3 (spX V + 48#64).toNat = w.toNat := by
    rw [DropBridge.hptr_eq (DropBridge.ofNat_toNat _), hw, BitVec.add_assoc]; rfl
  rw [ec, ep] at hHS
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hR := And.intro h2 (And.intro h20 h9)
  unfold At
  rv_introT hR
  rv_symTH hp stop [326] with [hL] using [free_contract hO.hae hO.hdea h lv
    ⟨w.toNat, alignSize (40 * (M3.getMem (spX V + 48#64)).toNat)⟩]
  all_goals try with_reducible first | exact slX_win hO (by omega) | exact slX_al hO (by omega) (by omega)
  · -- no buffer: nothing freed
    rw [hc] at hHS
    exact hk _ _ ⟨rfl, rfl, rfl, h8, hq, hfr, hF, hS, hcode⟩ hHS
  all_goals
    have hc0 : (M3.getMem (spX V + 48#64)).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    have eO : oldBlocks (M3.getMem (spX V + 48#64)).toNat w.toNat 40 =
        [⟨w.toNat, alignSize (40 * (M3.getMem (spX V + 48#64)).toNat)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    rw [eO] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have h13 : alignSize (M3.getMem (spX V + 48#64) <<< 5 + M3.getMem (spX V + 48#64) <<< 3).toNat =
        alignSize (40 * (M3.getMem (spX V + 48#64)).toNat) := by
      have hbk := hat.1.2.2.1.block _ hbl
      have hbt := hat.1.2.1
      rw [hO.hae] at hbt
      simp only [AllocEnv.image, Hole.stop] at hbk hbt
      have hsz := le_alignSize (40 * (M3.getMem (spX V + 48#64)).toNat)
      rw [sh53C (by omega)]
  · exact freePre_intro hat hbl rfl rfl rfl h13
  · exact (hO.win.after hcode).callee (by omega)
  · exact (hO.win.after (by rw [hret1_17, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨k1, k2, k3, k4, hHS'⟩ := site_free hO hfr hF hcode hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨rfl, rfl, rfl, h8, hq, k1, k2, k3, k4⟩ hHS'

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The third summand's drop** (labels 236 to 272): from `Cut` with the summand at `sp + 0x30` and its blocks in
`B`, every block of it freed (`inner_loop1`, `tail1`), then label 273 with `Cut` without them (`cut_free`). -/
theorem drop1 (hO : Ok V L nC nP nS nD A) {D : Nat} {B B1 Tb : List Hole} {f : Form} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Cut V D B r M g lv) (hBp : B.Perm (B1 ++ Tb))
    (hf : FormAtH M (spX V + 48#64) f Tb) (h8 : r .x8 = V.R0 .x10) (h20 : r .x20 = 0xa0002008#64)
    (hk : ∀ r' M' g' lv', Cut V D B1 r' M' g' lv' →
      (∀ c ∈ lv', ∀ a : Word, c.Mem a.toNat → M'.getMem a = M.getMem a) →
      (∀ a : Word, spX V ≤ a → M'.getMem a = M.getMem a) → r' .x8 = V.R0 .x10 → r' .x20 = 0xa0002008#64 →
      (r' .x9 = r .x9 ∧ r' .x21 = r .x21 ∧ r' .x22 = r .x22 ∧ r' .x25 = r .x25 ∧ r' .x26 = r .x26) →
      At V 326 r' M') :
    At V 252 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hae := hO.hae
  have hrp : (formB M (spX V + 48#64).toNat).Perm Tb := DropBridge.formB_perm (DropBridge.ofNat_toNat _) hf
  have hnd := Rv64mc.ProofF.Heap.canon_nodup hB.heap.1.1.2.2.1
  have hndB := (List.nodup_append.1 (hB.heap.2.1.nodup_iff.1 hnd)).1
  have hndC := (List.nodup_append.1 (hBp.nodup_iff.1 hndB)).2.1
  have hcl : ∀ b ∈ formB M (spX V + 48#64).toNat, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (hBp.symm.subset (List.mem_append_right _ (hrp.subset hb))))
  have hH0 : HS V.env lv (formB M (spX V + 48#64).toNat) M M (formB M (spX V + 48#64).toNat)
      (lv.diff (formB M (spX V + 48#64).toNat)) :=
    ⟨g, lv, hB.heap.1, hrp.nodup_iff.2 hndC, fun c hc => ⟨hcl c hc, hc⟩, rfl, fun c hc _ => hc,
      fun _ _ _ _ => rfl⟩
  have kf : ∀ r' M', St1 V M lv (formB M (spX V + 48#64).toNat) (M.getMem (spX V + 56#64)) r r' M' →
      HS V.env lv (formB M (spX V + 48#64).toNat) M M' [] (lv.diff (formB M (spX V + 48#64).toNat)) →
      At V 326 r' M' := fun r' M' hSt hHS => by
    obtain ⟨h2, h20', -, h8', hq', hfr, hF, hS, hcode⟩ := hSt
    obtain ⟨g', lv', hC, hkp⟩ := cut_free hO hB (hBp.trans (List.perm_append_left_iff _ |>.2 hrp.symm)) h2 hfr hF
      hS hcode hHS
    exact hk _ _ _ _ hC hkp hfr h8' h20' hq'
  have ep : hptr M (spX V + 48#64).toNat = (M.getMem (spX V + 56#64)).toNat := by
    rw [DropBridge.hptr_eq (DropBridge.ofNat_toNat _), BitVec.add_assoc]; rfl
  have el : hlen M (spX V + 48#64).toNat = (M.getMem (spX V + 64#64)).toNat := by
    rw [DropBridge.hlen_eq (DropBridge.ofNat_toNat _), BitVec.add_assoc]; rfl
  have hle := DropBridge.formOk_of (DropBridge.ofNat_toNat _) hf
  have hR := And.intro hB.hsp (And.intro h8 h20)
  unfold At
  rv_introT hR
  rv_symTH hp stop [276, 300]
  all_goals try with_reducible first | exact slX_win hO (by omega) | exact slX_al hO (by omega) (by omega)
  · -- no term
    have e0 : hlen M (spX V + 48#64).toNat = 0 := by rw [el, hc]; rfl
    have eB : formB M (spX V + 48#64).toNat =
        oldBlocks (hcap M (spX V + 48#64).toNat) (hptr M (spX V + 48#64).toNat) 40 := by
      unfold formB Drop.VecVecForm.vecB; rw [e0]; rfl
    exact tail1 hO ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl,
      FrameW.refl _ _, hB.static, hB.code⟩, hs_rem eB hH0⟩ rfl kf
  · have hl0 : hlen M (spX V + 48#64).toNat ≠ 0 := by
      rw [el]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    have hc0 : hcap M (spX V + 48#64).toNat ≠ 0 := by unfold Drop.VecVecForm.formOk at hle; omega
    have eO : oldBlocks (hcap M (spX V + 48#64).toNat) (hptr M (spX V + 48#64).toNat) 40 =
        [⟨hptr M (spX V + 48#64).toNat, alignSize (40 * hcap M (spX V + 48#64).toNat)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    have eB : formB M (spX V + 48#64).toNat = seqB (usizeB M) (hptr M (spX V + 48#64).toNat) 40
        (hlen M (spX V + 48#64).toNat) ++
        oldBlocks (hcap M (spX V + 48#64).toNat) (hptr M (spX V + 48#64).toNat) 40 := rfl
    have hTm : (⟨hptr M (spX V + 48#64).toNat, alignSize (40 * hcap M (spX V + 48#64).toNat)⟩ : Hole) ∈
        formB M (spX V + 48#64).toNat := by
      rw [eB, eO]; exact List.mem_append_right _ (List.mem_singleton_self _)
    obtain ⟨hTa, hTb, -, hT8⟩ := hs_block hae hH0 hTm
    simp only at hTa hTb hT8
    have hsz := le_alignSize (40 * hcap M (spX V + 48#64).toNat)
    unfold Drop.VecVecForm.formOk at hle
    refine inner_loop1 hO (hlen M (spX V + 48#64).toNat) (hptr M (spX V + 48#64).toNat) _ M
      ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, FrameW.refl _ _, hB.static, hB.code⟩,
        ⟨?_, ?_, hT8, by rw [eO]; exact List.mem_singleton_self _, le_refl _,
        by simp only [Hole.stop]; omega, rfl⟩, by omega, hs_rem eB hH0⟩
      fun r' M' hX => tail1 hO hX rfl kf
    · show (M.getMem (spX V + 56#64) + 8#64).toNat = _
      rw [BitVec.toNat_add, ← ep, BitVec.toNat_ofNat]; omega
    · show (M.getMem (spX V + 56#64) + 8#64 +
        (M.getMem (spX V + 64#64) <<< 5 + M.getMem (spX V + 64#64) <<< 3)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_add, sh53C (by rw [← el]; omega), ← ep, ← el, BitVec.toNat_ofNat]
      omega

end Rv64mc.ProofF.Layout.Closure3

/--
info: 'Rv64mc.ProofF.Layout.Closure3.drop1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.drop1
