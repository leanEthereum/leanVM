/-
  Rv64mcFaithful.ProofF.Main.P3Head

  **The phases' count and the outer vector** (labels 136 to 172): from `X136`, no word left halts at 136 (an input
  stop); the count `nph` read, above the static bound `0x0555555555555555` it aborts in `capacity_overflow` (141,
  142, an input stop: the count exceeds the words left). No phase goes on to `X400` (163 to 166). Otherwise the
  inlined `allocate_first_fit` of `24 nph` bytes into `sp + 0xe8` (151); its `Err` halts at 153, an input stop on an
  input that does not decode and else a heap stop (`PhasesFits`); its `Ok` raises `used` (154 to 158), loads the
  paths' bound and stores `nph` at `0x50` (159 to 172), to `M3P` with no phase built.

  ## Main results

  * `seg136`: `K136` from `K173` and `K400`, under `PhasesFits`
-/

import Rv64mcFaithful.ProofF.Main.P3Common
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The allocation's `Ok`** (labels 154 to 172): `used` raised by the block's size, the outer buffer's block in
use and held, the paths' bound loaded, `nph` stored at `0x50`, the reader past the count, on to `M3P` with no phase
built. -/
theorem ok151 (hO : Ok V L need) (h173 : K173 V) {bc : List K} {pi : Digest} {st : List E}
    {b : Model.BytecodeRust} {bbs bst lv : List Hole} {r : Reg → Word} {M m1 : MachineState} {pos : Nat}
    {nph : Word} {g g' : LHeap} {τc q : Nat} (hd : Hd V.env V.words V.R0 V.m0 r M bc pi b bbs)
    (hs : StreamAt r M ⟨bc, pi, st⟩ bst)
    (hheap : HeapM V.env lv M (bbs ++ bst) (newSpent bc.length + vecBytes st.length 16))
    (hτb : τc ≤ V.env.alloc.bottom + (newSpent bc.length + vecBytes st.length 16))
    (hp1 : pos + 1 ≤ V.words.length)
    (hTn : Tracks V.words (.phase ⟨bc, pi, st⟩ nph.toNat []) (V.words.drop (pos + 1)))
    (hns0 : nph ≠ 0#64) (hns : nph.toNat ≤ 0x0555555555555555)
    (hN : AffNew V.env g lv τc (24 * nph.toNat) 8 q g' (V.sp.toNat + 232) (allocW V.env) m1)
    (hf : ∀ a, ¬(StepW V.env lv V.sp a ∨ a = V.sp + 232#64 ∨ a = V.sp + 232#64 + 8 ∨ a = V.sp + 232#64 + 16) →
      m1.getMem a = M.getMem a)
    (hcode : m1.code = M.code) (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = allocW V.env)
    (h22' : r' .x22 = r .x22) (h24' : r' .x24 = r .x24) (h25' : r' .x25 = r .x25)
    (h8' : r' .x8 = m1.getMem (V.sp + 232#64)) (h27' : r' .x27 = nph) (h21' : r' .x21 = nph)
    (h12' : r' .x12 = 0#64) (h19' : r' .x19 = 1#64)
    (h9' : r' .x9 = (m1.setMem (allocW V.env) (m1.getMem (allocW V.env) + m1.getMem (V.sp + 248#64))).getMem
      (L.d_c8_b47f51f3.hi + L.d_c8_b47f51f3.lo))
    (h23' : r' .x23 = inputBase + BitVec.ofNat 64 (8 * pos) + 8#64)
    (h26' : r' .x26 = BitVec.ofNat 64 (V.words.length - pos) + 18446744073709551615#64) :
    At V 346 r' ((m1.setMem (allocW V.env) (m1.getMem (allocW V.env) + m1.getMem (V.sp + 248#64))).setMem
      (V.sp + 80#64) nph) := by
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
  have e80 : (V.sp + 80#64).toNat = V.sp.toNat + 80 := hO.sl_toNat (by decide)
  have hs1 : (V.sp + 232#64 + 8).toNat = V.sp.toNat + 240 := by
    rw [BitVec.toNat_add, e232, show (8 : Word).toNat = 8 from rfl]; omega
  have hs2 : (V.sp + 232#64 + 16).toNat = V.sp.toNat + 248 := by
    rw [BitVec.toNat_add, e232, show (16 : Word).toNat = 16 from rfl]; omega
  have hNw := hN.done (V.sp + 248#64) e248
  have hptr : (m1.getMem (V.sp + 232#64)).toNat = q := hN.ptr _ e232
  obtain ⟨hlo, hhi, hal⟩ := hNw.inHeap (le_refl _)
  have hsz := le_alignSize (24 * nph.toNat)
  have hns0' : nph.toNat ≠ 0 := fun h => hns0 (BitVec.eq_of_toNat_eq h)
  set blk : Hole := ⟨q, alignSize (24 * nph.toNat)⟩ with hblk
  have hlvs : ∀ x ∈ bbs ++ bst, x ∈ lv := fun x hx => hheap.perm.mem_iff.2 hx
  have hsW := fun {a : Word} ha => hO.siteW (lv := lv) hlvs hheap.heap (a := a) ha
  set M1 := m1.setMem (allocW V.env) (m1.getMem (allocW V.env) + m1.getMem (V.sp + 248#64)) with hM1
  -- the site's writes, then the store at `0x50`
  have hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ (V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x58) ∨
      (V.sp.toNat + 0xb8 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x138) ∨ a = allocW V.env) M M1 := by
    intro a ha
    rw [hM1, MachineState.getMem_setMem_ne fun h => ha (.inr (.inr (.inr h)))]
    refine hf a fun h => ha ?_
    rcases h with h | rfl | rfl | rfl
    · exact .inl h
    · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
    · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
    · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
  have hf2 : FrameW (fun a => StepW V.env lv V.sp a ∨ (V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x58) ∨
      (V.sp.toNat + 0xb8 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x138) ∨ a = allocW V.env) M
      (M1.setMem (V.sp + 80#64) nph) := by
    intro a ha
    rw [MachineState.getMem_setMem_ne fun h => ha (.inr (.inl ⟨by rw [h]; omega, by rw [h]; omega⟩))]
    exact hf1 a ha
  have hbH : ∀ x ∈ bbs, InHeapB V.env x := fun x hx => hheap.heap x (List.mem_append_left _ hx)
  have hdm := hO.hd_keep (regs' := r) hd hbH hf1
    (fun a ha => ⟨(hsW ha).1, (hsW ha).2.1, fun x hx => (hsW ha).2.2 x (List.mem_append_left _ hx)⟩)
    (by rw [hM1]; simp only [MachineState.code_setMem]; exact hcode) rfl rfl
  have hd' := hO.hd_keep (regs' := r') hd hbH hf2
    (fun a ha => ⟨(hsW ha).1, (hsW ha).2.1, fun x hx => (hsW ha).2.2 x (List.mem_append_left _ hx)⟩)
    (by rw [hM1]; simp only [MachineState.code_setMem]; exact hcode) (h2'.trans hfr.sp.symm)
    (h20'.trans hfr.alloc.symm)
  have hs' : StreamAt r' (M1.setMem (V.sp + 80#64) nph) ⟨bc, pi, st⟩ bst := streamAt_keep hs hf2
    (fun a ha x hx => (hsW ha).2.2 x (List.mem_append_right _ hx)) h22' h24' h25'
  have hv9 : r' .x9 = 0x0249249249249249#64 := by rw [h9']; exact getMem_data hO.fx.hd2 hdm.fr.static
  have hheap1 := heapM_alloc hheap hτb hNw
  have hheap2 := Rv64mc.ProofF.Main.HeapM.keep hheap1 (m' := M1.setMem (V.sp + 80#64) nph)
    (W := fun a => a = V.sp + 80#64) (fun a ha => MachineState.getMem_setMem_ne ha) fun a ha => by
      subst ha; exact ⟨.inr (by omega), .inl (.inr (by omega))⟩
  have hl64 : V.words.length - pos < 2 ^ 64 := by omega
  have hn64 : nph.toNat < 2 ^ 64 := nph.isLt
  refine h173 ⟨bc, pi, st⟩ b bbs bst [blk] nph.toNat [] (blk :: lv) r' _ ⟨hd', hs',
    ⟨Nat.pos_of_ne_zero hns0', ?_, ?_, ?_, ?_, h19'⟩,
    ⟨[blk], [], by simp, hn64, ?_, .inr ⟨by simp [GenF.Layouts.Vec.byteSize]; omega, blk, rfl, ?_, ?_⟩,
      fun h => absurd h hns0', rfl, fun k hk => absurd hk (by simp), by simp⟩, hv9,
    ⟨pos + 1, ?_, ?_, hp1, by simpa using hTn⟩, ?_⟩
  · rw [h12']; rfl
  · rw [h21']; apply BitVec.eq_of_toNat_eq; simp
  · rw [h27']; apply BitVec.eq_of_toNat_eq; simp
  · rw [h27']; exact MachineState.getMem_setMem_eq
  · rw [h8', hptr]; simp only [GenF.Layouts.Vec.byteSize]; omega
  · rw [h8', hptr]
  · simp [GenF.Layouts.Vec.byteSize, hblk]
  · rw [h23']; exact inputAddr_add pos 1
  · rw [h26']
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_lit (k := 1) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64, Nat.mod_eq_of_lt (by omega)]
    omega
  · refine Rv64mc.ProofF.Main.HeapM.mono hheap2 (le_of_eq ?_)
    simp only [phasesSpent, List.map_nil, List.sum_nil, Nat.add_zero, vecBytes, hns0', ite_false]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **Labels 136 to 172** from `X136`: the halts at 136 and 153, the capacity abort, no phase to `X400`, else the
outer vector's allocation and on to `M3P`. -/
theorem seg136 (hO : Ok V L need) (hPF : PhasesFits) (h173 : K173 V) (h400 : K400 V) : K136 V := by
  intro bc pi b bbs bst st lv r M hC
  obtain ⟨hd, hs, ⟨pos, hptr, hleft, hpos, hT⟩, hheap⟩ := id hC
  obtain ⟨h24, h25, -⟩ := id hs
  have hfr := hd.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have h20 := hfr.alloc
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hH := hO.callees.halt
  have hCO := hO.callees.capOvf
  have hae := hO.fx.hae
  have hD1 := hO.fx.hd1
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hd1w := hWs.data_ok _ hO.fx.hd1
  have hd2w := hWs.data_ok _ hO.fx.hd2
  have hv1 : M.getMem (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo) = 0x0555555555555555#64 :=
    getMem_data hD1 hfr.static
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
  have hl64 : V.words.length - pos < 2 ^ 64 := by omega
  have hR := And.intro h2 (And.intro h20 (And.intro hptr (And.intro hleft (And.intro h24 h25))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [346, 800, 282] with [hL] using [ha, hH]
  all_goals first
    | exact hfr.static
    | (with_reducible show inWindow (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo) 8 = true; exact hd1w.1)
    | (with_reducible show (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo).toNat % 8 = 0; exact hd1w.2)
    | (with_reducible show inWindow (L.d_c8_b47f51f3.hi + L.d_c8_b47f51f3.lo) 8 = true; exact hd2w.1)
    | (with_reducible show (L.d_c8_b47f51f3.hi + L.d_c8_b47f51f3.lo).toNat % 8 = 0; exact hd2w.2)
    | skip
  · -- 136: no word left
    intro fr st' r' m' h10 hacc
    have h0 : V.words.length - pos = 0 := ofNat_inj hl64 (by decide) hc
    rw [List.drop_eq_nil_of_le (by omega)] at hT
    exact hO.stop_abort hT rfl h10 hacc
  -- the count
  all_goals
    have hp1 : pos + 1 ≤ V.words.length := by
      have h0 : ¬ BitVec.ofNat 64 (V.words.length - pos) = 0#64 := by assumption
      have h1 : V.words.length - pos ≠ 0 := fun h => h0 (by rw [h]; try rfl)
      omega
  all_goals obtain ⟨hm0, eI0, hwin0⟩ := hO.input hfr (i := pos) (by omega)
  all_goals rw [drop_cons (i := pos) (by omega)] at hT
  all_goals
    have hTn : Tracks V.words (.phase ⟨bc, pi, st⟩ V.words[pos].toNat []) (V.words.drop (pos + 1)) :=
      hT.next rfl
  all_goals first
    | exact hwin0
    | (rw [eI0]; omega)
    | skip
  -- the count's bound, the size, from the capacity test's pass
  all_goals try
    have hle : (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos))).toNat ≤ 0x0555555555555555 := by
      have := BitVec.le_def.1 hc_2; rw [hv1] at this; exact this
    have hsz : (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos)) <<< 4 +
        M.getMem (inputBase + BitVec.ofNat 64 (8 * pos)) <<< 3).toNat =
        24 * (M.getMem (inputBase + BitVec.ofNat 64 (8 * pos))).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (a := _ * 2 ^ 4) (by omega), Nat.mod_eq_of_lt (a := _ * 2 ^ 3) (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hz : M.getMem (inputBase + BitVec.ofNat 64 (8 * pos)) = 0#64 ↔
        M.getMem (inputBase + BitVec.ofNat 64 (8 * pos)) <<< 4 +
          M.getMem (inputBase + BitVec.ofNat 64 (8 * pos)) <<< 3 = 0#64 := by
      refine ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq ?_⟩
      have := congrArg BitVec.toNat h
      rw [hsz] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this ⊢
      omega
  · -- 163 to 166: no phase, to `X400`
    have h0 : V.words[pos] = 0#64 := hm0 ▸ hc
    rw [h0] at hTn
    refine h400 ⟨bc, pi, st⟩ b bbs bst [] 0 [] lv _ M ⟨⟨hO.fr_keep hfr (FrameW.refl _ _) rfl
      (by rw [Tactic.rf_get_x2]; exact h2.symm) (by rw [Tactic.rf_get_x20]; exact h20.symm), hd.bytecode, hd.pub⟩,
      streamAt_keep (W := fun _ => False) hs (FrameW.refl _ _) (fun _ h => h.elim) (Tactic.rf_get_x22 ..)
        ((Tactic.rf_get_x24 ..).trans h24.symm) ((Tactic.rf_get_x25 ..).trans h25.symm), ⟨rfl, ?_, ?_⟩,
      ⟨[], [], le_refl _, by decide, ?_, .inl ⟨by simp, rfl⟩, fun _ => ?_, rfl, fun k hk => absurd hk (by simp), rfl⟩,
      ⟨pos + 1, ?_, hp1, by simpa using hTn⟩, ?_⟩
    · rw [Tactic.rf_get_x21, hc]
    · rw [Tactic.rf_get_x27]
    · rw [Tactic.rf_get_x8]; simp
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x26]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_lit (k := 1) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64, Nat.mod_eq_of_lt (by omega)]
      omega
    · simpa [phasesSpent, vecBytes] using hheap
  · -- 161 to 173 with a count whose size is `0`: none
    exact absurd (hz.2 hc_3) hc
  · -- the size's bound, the site's precondition
    rw [hsz, show (8#64 : Word).toNat = 8 from rfl]; omega
  · -- 153: `allocate_first_fit`'s `Err`, `halt`
    intro fr st' r' m' h10 hacc
    by_cases hdn : decodeInput V.words = none
    · exact hO.stop_input hdn h10 hacc
    refine hO.stop_heap ?_ h10 hacc
    have hn := AffErr.of_eq hret2_16 (w := V.sp + 240#64)
      (by rw [hO.sl_toNat (by decide), hO.sl_toNat (by decide)]) hc
    have hnr := galloc_none_not_room hA.1 hτ (by decide) hn
    rw [hsz, hm0] at hnr
    have hns0 : V.words[pos].toNat ≠ 0 := fun h =>
      hc_3 (hz.1 (by rw [hm0]; exact BitVec.eq_of_toNat_eq h))
    have hb := hPF _ _ _ _ _ hTn hd.bytecode.1 hdn
    have hv : vecBytes V.words[pos].toNat 24 = alignSize (24 * V.words[pos].toNat) := by simp [vecBytes, hns0]
    simp only [phasesSpent, List.map_nil, List.sum_nil, Nat.add_zero, hv] at hb
    exact fun hr => hnr (by unfold Room at hr ⊢; omega)
  · -- 154 to 172: the allocation's `Ok`, to `M3P`
    simp only [hsz, show (8#64 : Word).toNat = 8 from rfl, hO.sl_toNat (o := 232) (by decide)] at hret2_16
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret2_16 (w := V.sp + 240#64) (by rw [hO.sl_toNat (by decide)]) hc_4
    exact ok151 hO h173 hd hs hheap hbud hp1 (by rw [hm0]; exact hTn) hc hle hN hret2_14 hret2_17 _
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) ((Tactic.rf_get_x24 ..).trans h24.symm)
      ((Tactic.rf_get_x25 ..).trans h25.symm) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x12 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x26 ..)
  · -- 161 to 400 with a count `0` after a nonzero size: none
    exact absurd (hz.1 hc) hc_3
  · -- 141: the count above the bound, `capacity_overflow`
    have hgt : 0x0555555555555555 < V.words[pos].toNat := by
      have := BitVec.lt_def.1 hc; rw [hv1, hm0] at this; exact this
    rv_symTH hp stop [] with [hL] using [hCO]
    all_goals first
      | exact hfr.static
      | (with_reducible show WindowsH _ _ _
         exact (hO.fx.win.after hfr.code).callee (by omega))
      | skip
    intro fr st' r' m' h10 hacc
    refine hO.stop_input ?_ h10 hacc
    by_contra hne
    have := Tracks.phase_le hTn hne
    simp only [List.length_drop] at this
    omega

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.seg136' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg136

end Rv64mc.ProofF.Main
