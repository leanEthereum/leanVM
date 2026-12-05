/-
  Rv64mcFaithful.ProofF.Main.P1

  **P1** (labels 0 to 37, to `M1` at 38): the prologue and `Heap::init` (`segA`, through `P1Init`'s `initMem`), then
  the input's count, the halts at 27 (no words) and 31 (the count exceeds the words left), both `InputStop` through
  the decoder's abort, and `Bytecode::new` on the count's words (`segB`), whose result is `M1`'s by cases on the
  Model. `NewFits` (room for `Bytecode::new` on the fresh heap, its drift within `newSpent`) is a hypothesis,
  discharged apart (`P1Budget.newFits`).

  ## Main results

  * `segA`: labels 0 to 26, to `S27`
  * `segB`: labels 27 to 37, to `K38`
  * `p1`: the entry is total given `K38` and `NewFits`
-/

import Rv64mcFaithful.ProofF.Main.PCommon
import Rv64mcFaithful.ProofF.Main.P1Init
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

/-- **Label 27**: the saves and `Heap::init` done (`s4` the allocator's static), `a0` the input's length. -/
structure S27 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop where
  fr : Fr V.env V.words V.R0 V.m0 r M
  a0 : r .x10 = V.R0 .x10
  heap : AllocAt V.env.alloc M (LHeap.init 0x20000000 (0x78000000 - 0x20000000)) []

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 0 to 26**: the prologue and `Heap::init`, to `S27`. -/
theorem segA (hO : Ok V L need) (k : ∀ r M, S27 V r M → At V 54 r M) : At V 0 V.R0 V.m0 := by
  have hp := hO.fx.hp
  have hA := hO.fx.hA
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hr0 := hO.fx.r0sp
  have h2 : V.R0 .x2 = V.sp + 0x1a0#64 := by
    show V.R0 .x2 = V.R0 .x2 - 0x1a0#64 + 0x1a0#64
    bv_omega
  have hWs : WindowsH V.env V.top V.m0 := hO.fx.win
  have hs' : V.sp.toNat + 0x1a0 < 2 ^ 64 := by omega
  have hF : FrameW (HeapW V.env [] [] (fun _ _ _ => False) V.R0 V.m0) V.m0 (initMem V.m0 V.sp V.R0) := by
    refine (initMem_frame hs').mono fun a ha => ?_
    unfold HeapW MayWriteH
    rw [hr0]
    rcases ha with ha | ha | ha
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
    · exact .inr (.inr (.inr ⟨by omega, by omega, fun ⟨_, hb, _⟩ => absurd hb List.not_mem_nil⟩))
  unfold At
  rv_introT h2
  rv_symTH hp stop [54] with [hA]
  simp only [hA]
  have hsp' : 0xa0002038 ≤ (spOf V.R0).toNat := by show 0xa0002038 ≤ V.sp.toNat; omega
  refine k _ (initMem V.m0 V.sp V.R0) ⟨⟨hO.fx.pre, hO.fx.len, hO.fx.hae, Tactic.rf_get_x2 .., hF,
    EnvH.static_frameW hO.fx.static hF fun a ha => ?_, by simp [initMem], initMem_saved hsp' hs',
    fun i hi' => ?_, by rw [Tactic.rf_get_x20, allocW, hi.1]⟩, Tactic.rf_get_x10 .., ?_⟩
  · unfold HeapW MayWriteH at ha
    rcases ha with ha | ha | ha | ha
    · omega
    · exact absurd ha id
    · omega
    · omega
  · have hc := hO.fx.pre.2.1
    unfold inputCapacity at hc
    have e : (inputBase + BitVec.ofNat 64 (8 * i)).toNat = 0x10000000 + 8 * i := by
      rw [toNat_add_ofNat (by unfold inputBase; simp; omega)]; rfl
    rw [hF _ fun ha => by
      unfold HeapW MayWriteH at ha
      rw [e] at ha
      rcases ha with ha | ha | ha | ha
      · omega
      · exact ha
      · omega
      · omega]
    exact hO.fx.pre.2.2 i hi'
  · rw [hO.fx.hae]; exact initMem_alloc _ _ _

/-- `Bytecode::new`'s drift is within its peak (`Budget.newD_le_newP`, restated so that this safety part imports no
budget module). -/
private theorem newD_le_newP' (ws : List Word) : BytecodeNew.newD ws ≤ BytecodeNew.newP ws := by
  unfold BytecodeNew.newD BytecodeNew.newP
  split <;> omega

/-- The count's word after the length test: `len - 1` as a word, `len` nonzero. -/
private theorem len_sub_one {len : Nat} (hl : len < 2 ^ 24) (h1 : ¬ BitVec.ofNat 64 len = 0#64) :
    0 < len ∧ BitVec.ofNat 64 len + 18446744073709551615#64 = BitVec.ofNat 64 (len - 1) := by
  have hpos : 0 < len := Nat.pos_of_ne_zero fun e => h1 (by subst e; rfl)
  refine ⟨hpos, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := len) (by omega), Nat.mod_eq_of_lt (a := len - 1) (by omega)]
  omega

/-- The count read: the decoder at `.code n` past the count word. -/
private theorem tracks_code {words : List Word} (h : 0 < words.length) :
    Tracks words (.code (words[0]'h).toNat) (words.drop 1) := by
  cases words with
  | nil => simp at h
  | cons w r => exact (Tracks.start _).next rfl

set_option rv_sym.heap true in
/-- **Labels 27 to 37**: the input's count, the two halts, `Bytecode::new`, to `M1`. -/
theorem segB (hO : Ok V L need) (hNF : NewFits) (k : K38 V) (r : Reg → Word) (M : MachineState)
    (hS : S27 V r M) : At V 54 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hal := hO.sp_al
  obtain ⟨nN, hnc, hnN⟩ := hO.callees.new
  have hH := hO.callees.halt
  have hfr := hS.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  have hst := hfr.static
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have h10 : r .x10 = BitVec.ofNat 64 V.words.length := hS.a0.trans hfr.pre.1
  have hx0 : ∀ h : 0 < V.words.length, M.getMem 268435456#64 = V.words[0] := fun h =>
    (hO.input hfr h).1
  have hhi : (LHeap.init 0x20000000 (0x78000000 - 0x20000000)).list.hi ≤ 536870912 := by
    simp [LHeap.init, HoleList.hi, topOf, Hole.stop]
  have hspo : ∀ o, o < 416 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  have hwsOf : (M.getMem 268435456#64).toNat ≤ V.words.length - 1 →
      ((V.words.drop 1).take (M.getMem 268435456#64).toNat).length < maxDecodeWords := fun h => by
    simp only [List.length_take, List.length_drop]; unfold maxDecodeWords; omega
  have hR := And.intro h2 h10
  unfold At
  rv_introT hR
  rv_symTH hp stop [76] with [hL] using [hH,
    hnc ((V.words.drop 1).take (M.getMem 268435456#64).toNat) [] [] 0x20000000]
  · -- 27: no words
    intro fr st r' m' h10' hacc
    have hnil : V.words = [] := List.eq_nil_of_length_eq_zero (ofNat_inj (by omega) (by decide) hc)
    exact hO.stop_abort (s := .count) (r := V.words) (Tracks.start _) (by rw [hnil]; rfl) h10' hacc
  · -- 31: the count exceeds the words left
    intro fr st r' m' h10' hacc
    obtain ⟨hpos, e⟩ := len_sub_one hlen hc_1
    rw [e, hx0 hpos] at hc
    have hlt := BitVec.lt_def.1 hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt
    refine hO.stop_abort (tracks_code hpos) ?_ h10' hacc
    simp only [MainDecode.step, List.length_drop]
    split
    · omega
    · rfl
  all_goals obtain ⟨hpos, e18⟩ := len_sub_one hlen hc_1
  all_goals rw [e18] at hc
  all_goals have hn := BitVec.le_def.1 hc
  all_goals rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
  all_goals have hwl : ((V.words.drop 1).take (M.getMem 268435456#64).toNat).length =
    (M.getMem 268435456#64).toNat := by simp only [List.length_take, List.length_drop]; omega
  all_goals try rw [hwl]
  · simp
  · simp only [BitVec.toNat_ofNat]; omega
  · intro i hi'
    rw [hwl] at hi'
    have ea : 268435464#64 + BitVec.ofNat 64 (8 * i) = inputBase + BitVec.ofNat 64 (8 * (1 + i)) := by
      rw [show 268435464#64 = inputBase + BitVec.ofNat 64 (8 * 1) from rfl, inputAddr_add]
    obtain ⟨g1, -, g3⟩ := hO.input hfr (i := 1 + i) (by omega)
    rw [ea, g1, g3, List.getElem_take, List.getElem_drop]
    exact ⟨rfl, rfl⟩
  · intro a ha1 ha2
    simp only [BitVec.toNat_ofNat] at ha1 ha2
    refine ⟨fun h => by omega, fun h => ?_, fun h => by omega, fun h => by omega⟩
    unfold BytecodeNew.NewOut at h
    rw [Tactic.rf_set_x1, Tactic.rf_get_x10, hspo _ (by decide)] at h
    omega
  · exact ⟨_, hS.heap, by simp, hhi⟩
  all_goals have hws := hwsOf hn
  all_goals have hr := (hNF _ hws).1
  all_goals unfold Room at hr; rw [← hO.fx.hae] at hr
  · beta_reduce
    omega
  rw [Tactic.rf_set_x1] at hret3_14 hret3_16
  have hroom := newD_le_newP' ((V.words.drop 1).take (M.getMem 268435456#64).toNat)
  obtain ⟨h', live', hA', -, hNP, hhi'⟩ := HeapPost.hi_le
    (⟨_, hS.heap, by simp, hhi⟩ : HeapPre V.env.alloc [] [] 536870912 M) hret3_16 (by omega) (by omega)
  have hF3 : FrameW (MW V) M m3 := fun a ha => hret3_14 a fun hW => ha (by
    unfold HeapW MayWriteH at hW
    unfold MW
    rw [Tactic.rf_get_x2] at hW
    rcases hW with hW | hW | hW | hW
    · exact .inl ⟨hW.1, by omega⟩
    · unfold BytecodeNew.NewOut at hW
      rw [Tactic.rf_get_x10, hspo _ (by decide)] at hW
      exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl hW)
    · exact .inr (.inr ⟨hW.1, hW.2.1⟩))
  have hgd : V.words.getD 0 0 = M.getMem 268435456#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some, hx0 hpos]
  refine k live' _ m3 ⟨hO.fr_keep hfr hF3 hret3_17 ((Tactic.rf_get_x2 ..).trans h2.symm) (Tactic.rf_get_x20 ..),
    ⟨_, by rw [List.getElem?_eq_getElem hpos, hx0 hpos], Tactic.rf_get_x8 .., hn, Tactic.rf_get_x9 ..,
      (Tactic.rf_get_x18 ..).trans e18, by rw [hx0 hpos]; exact tracks_code hpos⟩, ?_⟩
  rw [hgd]
  unfold BytecodeNew.NewPost at hNP
  rw [Tactic.rf_get_x10] at hNP
  cases e : Model.newRust ((V.words.drop 1).take (M.getMem 268435456#64).toNat) with
  | none =>
    simp only [e] at hNP ⊢
    obtain ⟨h1, -, rfl, hk⟩ := hNP
    exact ⟨h1, List.Perm.refl _, by simp, List.nodup_nil, 536870912, ⟨_, hk _ hS.heap, by simp, hhi⟩, by omega⟩
  | some b =>
    simp only [e] at hNP ⊢
    obtain ⟨bufs, hb, hperm, -⟩ := hNP
    have hD := (hNF _ hws).2
    rw [hwl] at hD
    refine ⟨bufs, hb, hperm.trans (by simp), fun x hx => Rv64mc.ProofF.Shared.InHeapB.of_canon hA'
      (hperm.mem_iff.2 (by simp [hx])), Rv64mc.ProofF.Shared.nodup_of_post hA' hperm, h'.list.hi,
      ⟨h', hA', by simp, le_refl _⟩, by omega⟩

/-- **P1**: `main`'s entry is total, given `M1` (label 38) is and `NewFits`. -/
theorem p1 (hO : Ok V L need) (hNF : NewFits) (k : K38 V) : At V 0 V.R0 V.m0 :=
  segA hO (segB hO hNF k)

/-- info: 'Rv64mc.ProofF.Main.segA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms segA

/-- info: 'Rv64mc.ProofF.Main.segB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms segB

/-- info: 'Rv64mc.ProofF.Main.p1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1

end Rv64mc.ProofF.Main
