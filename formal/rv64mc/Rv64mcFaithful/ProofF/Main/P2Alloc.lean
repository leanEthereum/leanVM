/-
  Rv64mcFaithful.ProofF.Main.P2Alloc

  **The stream's count and buffer** (labels 72 to 122): from `X72`, the count `ns` read at the reader's fifth word;
  a count of `2^59` or more fails the capacity test (73 to 80) and aborts in `capacity_overflow` (141, 142), an
  input stop (the count exceeds the words left). An empty stream goes on to `X136` (115 to 119). Otherwise the
  inlined `allocate_first_fit` of `16 ns` bytes into `sp + 0xe8` (86); its `Err` halts at 88, an input stop on an
  input that does not decode and else a heap stop (`StreamFits`); its `Ok` raises `used` (89 to 93) and enters the
  loop at `M2` with no scalar read (120 to 122).

  ## Main results

  * `ovf_iff`: the capacity test passes exactly below `2^59`
  * `seg72`: `K72` from `K123` and `K136`, under `StreamFits`
-/

import Rv64mcFaithful.ProofF.Main.P2Head
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The capacity test** (labels 73 to 80, `Layout::array::<E>(ns)`): it passes exactly when `ns < 2^59`. -/
theorem ovf_iff (n : Word) :
    (BinOp.ult.eval 0#64 (n >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (n <<< 4)) = 0#64 ↔
      n.toNat < 2 ^ 59 := by
  have hs : (n >>> 60).toNat = n.toNat / 2 ^ 60 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hl : (n <<< 4).toNat = n.toNat * 16 % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h0 : (0#64 : Word).toNat = 0 := rfl
  have hc : (9223372036854775800#64 : Word).toNat = 9223372036854775800 := rfl
  have hn := n.isLt
  unfold BinOp.eval
  by_cases h1 : (0#64 : Word).ult (n >>> 60) <;> by_cases h2 : (9223372036854775800#64 : Word).ult (n <<< 4) <;>
    simp only [h1, h2, ite_true] <;>
    simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt, hs, hl, h0, hc] at h1 h2
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => by decide⟩

/-- **The allocation's `Ok`** (labels 89 to 122): `used` raised by the block's size, the buffer's block in use and
held, the reader past the count, on to `M2` with no scalar read and `ns` left. -/
theorem ok86 (hO : Ok V L need) (h123 : K123 V) {bc : List K} {pi : Digest} {b : Model.BytecodeRust}
    {bbs lv : List Hole} {r : Reg → Word} {M m1 : MachineState} {pos : Nat} {ns : Word} {g g' : LHeap}
    {τc q : Nat} (hd : Hd V.env V.words V.R0 V.m0 r M bc pi b bbs)
    (hheap : HeapM V.env lv M bbs (newSpent bc.length)) (hτb : τc ≤ V.env.alloc.bottom + newSpent bc.length)
    (hp5 : pos + 5 ≤ V.words.length) (hTn : Tracks V.words (.stream bc pi ns.toNat []) (V.words.drop (pos + 5)))
    (hns0 : ns ≠ 0#64) (hns : ns.toNat < 2 ^ 59)
    (hN : AffNew V.env g lv τc (16 * ns.toNat) 8 q g' (V.sp.toNat + 232) (allocW V.env) m1)
    (hf : ∀ a, ¬(StepW V.env lv V.sp a ∨ a = V.sp + 232#64 ∨ a = V.sp + 232#64 + 8 ∨ a = V.sp + 232#64 + 16) →
      m1.getMem a = M.getMem a)
    (hcode : m1.code = M.code) (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = allocW V.env)
    (h24' : r' .x24 = ns) (h25' : r' .x25 = ns) (h12' : r' .x12 = ns) (h11' : r' .x11 = 1#64)
    (h22' : r' .x22 = m1.getMem (V.sp + 232#64)) (h10' : r' .x10 = m1.getMem (V.sp + 232#64) + 8#64)
    (h23' : r' .x23 = inputBase + BitVec.ofNat 64 (8 * pos) + 40#64)
    (h18' : r' .x18 = BitVec.ofNat 64 (V.words.length - pos) + 18446744073709551611#64) :
    At V 246 r' (m1.setMem (allocW V.env) (m1.getMem (allocW V.env) + m1.getMem (V.sp + 248#64))) := by
  have hfr := hd.fr
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  have hi := hO.img
  unfold ImgFacts at hi
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have eA : (allocW V.env).toNat = V.env.alloc.heap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e232 : (V.sp + 232#64).toNat = V.sp.toNat + 232 := hO.sl_toNat (by decide)
  have e248 : (V.sp + 248#64).toNat = V.sp.toNat + 232 + 16 := hO.sl_toNat (by decide)
  have hNw := hN.done (V.sp + 248#64) e248
  have hptr : (m1.getMem (V.sp + 232#64)).toNat = q := hN.ptr _ e232
  obtain ⟨hlo, hhi, hal⟩ := hNw.inHeap (le_refl _)
  have hsz := le_alignSize (16 * ns.toNat)
  have hns0' : ns.toNat ≠ 0 := fun h => hns0 (BitVec.eq_of_toNat_eq h)
  set blk : Hole := ⟨q, alignSize (16 * ns.toNat)⟩ with hblk
  have hnb : blk ∉ bbs := fun h => hNw.fresh (hheap.perm.mem_iff.2 h)
  have hbbs : ∀ x ∈ bbs, x ∈ lv := fun x hx => hheap.perm.mem_iff.2 hx
  -- the write set
  have hfw : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 232#64 ∨ a = V.sp + 232#64 + 8 ∨
      a = V.sp + 232#64 + 16 ∨ a = allocW V.env) M
      (m1.setMem (allocW V.env) (m1.getMem (allocW V.env) + m1.getMem (V.sp + 248#64))) := by
    intro a ha
    rw [MachineState.getMem_setMem_ne fun h => ha (.inr (.inr (.inr (.inr h))))]
    exact hf a fun h => ha (by rcases h with h | h | h | h <;> simp only [h, true_or, or_true])
  have hd' := hO.hd_keep (regs' := r') hd (fun x hx => hheap.heap x hx) hfw (fun a ha => by
      have hs1 : (V.sp + 232#64 + 8).toNat = V.sp.toNat + 240 := by
        rw [BitVec.toNat_add, e232, show (8 : Word).toNat = 8 from rfl]; omega
      have hs2 : (V.sp + 232#64 + 16).toNat = V.sp.toNat + 248 := by
        rw [BitVec.toNat_add, e232, show (16 : Word).toNat = 16 from rfl]; omega
      rcases ha with ha | rfl | rfl | rfl | rfl
      · rcases ha with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact ⟨.inl ⟨h1, by omega⟩, by omega, fun x hx hm => by
            have := hheap.heap x hx; unfold InHeapB at this; unfold Hole.Mem Hole.stop at hm; omega⟩
        · exact h.elim
        · exact ⟨.inr (.inl ⟨h1, h2⟩), by omega, fun x hx hm => by
            have := hheap.heap x hx; unfold InHeapB at this; unfold Hole.Mem Hole.stop at hm; omega⟩
        · exact ⟨.inr (.inr ⟨h1, h2⟩), by omega, fun x hx hm => h3 ⟨x, hbbs x hx, by simp, hm⟩⟩
      all_goals first
        | (rw [e232]; exact ⟨.inl ⟨by omega, by omega⟩, by omega, fun x hx hm => by
            have := hheap.heap x hx; unfold InHeapB at this; unfold Hole.Mem Hole.stop at hm; omega⟩)
        | (rw [hs1]; exact ⟨.inl ⟨by omega, by omega⟩, by omega, fun x hx hm => by
            have := hheap.heap x hx; unfold InHeapB at this; unfold Hole.Mem Hole.stop at hm; omega⟩)
        | (rw [hs2]; exact ⟨.inl ⟨by omega, by omega⟩, by omega, fun x hx hm => by
            have := hheap.heap x hx; unfold InHeapB at this; unfold Hole.Mem Hole.stop at hm; omega⟩)
        | (exact ⟨.inr (.inl ⟨by omega, by omega⟩), by omega, fun x hx hm => by
            have := hheap.heap x hx; unfold InHeapB at this; unfold Hole.Mem Hole.stop at hm; omega⟩))
    (by simp only [MachineState.code_setMem]; exact hcode) (h2'.trans hfr.sp.symm) (h20'.trans hfr.alloc.symm)
  have hl64 : V.words.length - pos < 2 ^ 64 := by omega
  refine h123 bc pi b bbs [blk] [] ns.toNat _ r' _ ⟨hd', ⟨?_, h25'.trans h24'.symm, Nat.pos_of_ne_zero hns0', ?_,
    h11'⟩, ⟨⟨[blk], [], by simp, by simp; omega, ?_, .inr ⟨by simp [GenF.Layouts.E.byteSize]; omega, blk, rfl, ?_, ?_⟩,
      fun h => absurd h (by simp; omega), rfl, fun k hk => absurd hk (by simp), by simp⟩, ?_⟩,
    ⟨pos + 5, ?_, ?_, hp5, hTn⟩, ⟨?_, ?_, ?_, τc + alignSize (16 * ns.toNat), ⟨g', hNw.mem, by simp, hNw.top⟩, ?_⟩⟩
  · rw [h24']; apply BitVec.eq_of_toNat_eq; simp
  · rw [h12']; apply BitVec.eq_of_toNat_eq; simp
  · rw [h22', hptr]; simp [GenF.Layouts.E.byteSize]; omega
  · rw [h22', hptr]
  · simp [GenF.Layouts.E.byteSize, hblk]
  · rw [h10', h22']; simp
  · rw [h23']; exact inputAddr_add pos 5
  · rw [h18']
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_lit (k := 5) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact (hheap.perm.cons blk).trans (List.perm_append_singleton _ _).symm
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hheap.heap x hx
    · rw [List.mem_singleton.1 hx]; exact ⟨hlo, hhi, hal⟩
  · exact List.nodup_append.2 ⟨hheap.nodup, List.nodup_singleton _, fun x hx y hy he => by
      rw [List.mem_singleton.1 hy] at he; exact hnb (he ▸ hx)⟩
  · have hv : vecBytes (([] : List E).length + ns.toNat) 16 = alignSize (16 * ns.toNat) := by
      simp [vecBytes, hns0']
    rw [hv]; omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **Labels 72 to 122** from `X72`: the capacity test's abort, the empty stream to `X136`, else the buffer's
allocation (its `Err` a stop) and on to `M2`. -/
theorem seg72 (hO : Ok V L need) (hSF : StreamFits) (h123 : K123 V) (h136 : K136 V) : K72 V := by
  intro bc pi b bbs lv r M hC
  obtain ⟨hd, ⟨pos, h9, h18, hp5, hT⟩, hheap⟩ := hC
  have hfr := hd.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have h20 := hfr.alloc
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hH := hO.callees.halt
  have hCO := hO.callees.capOvf
  have hae := hO.fx.hae
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  have hi := hO.img
  unfold ImgFacts at hi
  obtain ⟨τc, ⟨g, hA, -, hτ⟩, hbud⟩ := hheap.budget
  have eA : (allocW V.env).toNat = V.env.alloc.heap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hτ eA
  have hA' := AllocAtS.intro hA
  -- the count
  obtain ⟨hw4, eI4, hwin4⟩ := hO.input hfr (i := pos + 4) (by omega)
  have e4 : inputBase + BitVec.ofNat 64 (8 * pos) + 32#64 = inputBase + BitVec.ofNat 64 (8 * (pos + 4)) :=
    inputAddr_add pos 4
  have hm4 : M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 32#64) = V.words[pos + 4] := by rw [e4, hw4]
  rw [drop_cons (i := pos + 4) (by omega)] at hT
  have hTn : Tracks V.words (.stream bc pi V.words[pos + 4].toNat []) (V.words.drop (pos + 5)) := hT.next rfl
  have hR := And.intro h2 (And.intro h20 (And.intro h9 h18))
  unfold At
  rv_introT hR
  rv_symTH hp stop [246, 272, 282] with [hL] using [ha, hH]
  all_goals first
    | exact hfr.static
    | (rw [e4]; exact hwin4)
    | (rw [e4, eI4]; omega)
    | skip
  · -- 141: the capacity test failed, `capacity_overflow`
    rw [hm4] at hc
    have hge : 2 ^ 59 ≤ V.words[pos + 4].toNat := Nat.le_of_not_lt fun h => hc ((ovf_iff _).2 h)
    rv_symTH hp stop [] with [hL] using [hCO]
    all_goals first
      | exact hfr.static
      | (with_reducible show WindowsH _ _ _
         exact (hO.fx.win.after hfr.code).callee (by omega))
      | skip
    intro fr st r' m' h10 hacc
    refine hO.stop_input ?_ h10 hacc
    by_contra hne
    have := Tracks.stream_le hTn hne
    simp only [List.length_drop] at this
    omega
  -- the count's bound and the shifted size, from the capacity test's pass
  all_goals
    have hlt : V.words[pos + 4].toNat < 2 ^ 59 := by rw [hm4] at hc_1; exact (ovf_iff _).1 hc_1
    have hshl : (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 32#64) <<< 4).toNat =
        16 * V.words[pos + 4].toNat := by
      rw [hm4, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hz : M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 32#64) = 0#64 ↔
        M.getMem (inputBase + BitVec.ofNat 64 (8 * pos) + 32#64) <<< 4 = 0#64 := by
      refine ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq ?_⟩
      have := congrArg BitVec.toNat h
      rw [hshl] at this
      rw [hm4]
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this ⊢
      omega
  · -- 115 to 119: the empty stream, to `X136`
    have h0 : V.words[pos + 4] = 0#64 := hm4 ▸ hc
    rw [h0] at hTn
    have hl64 : V.words.length - pos < 2 ^ 64 := by omega
    refine h136 bc pi b bbs [] [] lv _ M ⟨⟨hO.fr_keep hfr (FrameW.refl _ _) rfl
      (by rw [Tactic.rf_get_x2]; exact h2.symm) (by rw [Tactic.rf_get_x20]; exact h20.symm), hd.bytecode, hd.pub⟩,
      ⟨?_, ?_, [], [], le_refl _, by simp, ?_, .inl ⟨by simp, rfl⟩, fun _ => ?_, rfl,
        fun k hk => absurd hk (by simp), rfl⟩, ⟨pos + 5, ?_, ?_, hp5, hTn.next rfl⟩, ?_⟩
    · rw [Tactic.rf_get_x24, hm4, h0]; rfl
    · rw [Tactic.rf_get_x25, Tactic.rf_get_x24, hm4, h0]
    · rw [Tactic.rf_get_x22]; simp
    · rw [Tactic.rf_get_x22]
    · rw [Tactic.rf_get_x23]; exact inputAddr_add pos 5
    · rw [Tactic.rf_get_x18]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_lit (k := 5) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64, Nat.mod_eq_of_lt (by omega)]
      omega
    · simpa [vecBytes] using hheap
  · -- 119 to 123 with a count whose size is `0`: none
    exact absurd (hz.2 hc_2) hc
  · -- the size's bound, the site's precondition
    rw [hshl, show (8#64 : Word).toNat = 8 from rfl]; omega
  · -- 88: `allocate_first_fit`'s `Err`, `halt`
    intro fr st r' m' h10 hacc
    by_cases hdn : decodeInput V.words = none
    · exact hO.stop_input hdn h10 hacc
    refine hO.stop_heap ?_ h10 hacc
    have hn := AffErr.of_eq hret1_16 (w := V.sp + 240#64)
      (by rw [hO.sl_toNat (by decide), hO.sl_toNat (by decide)]) hc
    have hnr := galloc_none_not_room hA.1 hτ (by decide) hn
    rw [hshl] at hnr
    have hns0 : V.words[pos + 4].toNat ≠ 0 := fun h => hc_2 (hz.1 (by rw [hm4]; exact BitVec.eq_of_toNat_eq h))
    have hb := hSF _ _ _ _ _ _ hTn hd.bytecode.1 hdn
    simp only [vecBytes, hns0, ite_false] at hb
    exact fun hr => hnr (by unfold Room at hr ⊢; omega)
  · -- 89 to 122: the allocation's `Ok`, to `M2`
    simp only [hshl, show (8#64 : Word).toNat = 8 from rfl, hO.sl_toNat (o := 232) (by decide)] at hret1_16
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := V.sp + 240#64) (by rw [hO.sl_toNat (by decide)]) hc_3
    exact ok86 hO h123 hd hheap hbud hp5 hTn (fun h => hc (hm4.trans h)) hlt hN hret1_14 hret1_17 _
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) ((Tactic.rf_get_x24 ..).trans hm4)
      ((Tactic.rf_get_x25 ..).trans hm4) ((Tactic.rf_get_x12 ..).trans hm4) (Tactic.rf_get_x11 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x18 ..)
  · -- 97 to 136 with a count `0` after a nonzero size: none
    exact absurd (hz.1 hc) hc_2

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.seg72' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg72

end Rv64mc.ProofF.Main
