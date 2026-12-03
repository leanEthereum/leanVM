/-
  Rv64mcFaithful.ProofF.Drop.DropGlueLayout.Loop

  The tables' loop of `drop_glue::<Layout>` (labels 21 to 40; `s2` the cursor, a table's address plus 24, `s5` the
  end): per 80-byte `Table` at `t`, its padding row's buffer freed where its capacity is not zero (`lt_pad`, label 29
  to 21), then its `flushes.push` (`lt_push`, label 21 to 24) and `flushes.pull` (`lt_pull`, label 24 to 29 or out
  at 41) dropped by `drop_glue::<Vec<Vec<Form>>>`. `lt_loop` is the loop by induction on the tables left.

  ## Main definitions

  * `restB`, `LCur`, `LH`, `LV`, `LW`, `LX`

  ## Main results

  * `lt_pad`, `lt_push`, `lt_pull`, `lt_loop`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueLayout.State
import Rv64mc.Tactic.SymT

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared (HS hs_read freePre_intro free_contract le_alignSize)

/-- **A `Layout`'s blocks after its tables'**: the three bus sides', then the placements' and heights' buffers. -/
def restB (m : MachineState) (a : Nat) : List Hole :=
  bbB m (a + 24) ++ (bbB m (a + 48) ++ (bbB m (a + 72) ++ (oldBlocks (hcap m (a + 96)) (hptr m (a + 96)) 24 ++
    oldBlocks (hcap m (a + 120)) (hptr m (a + 120)) 8)))

theorem layoutB_eq (m : MachineState) (a : Nat) : layoutB m a = vecB 80 (tableB m) m a ++ restB m a := by
  simp only [layoutB, restB, List.append_assoc]

/-- The tables' cursor: `cnt` tables left from `t` (`s2 = t + 24`, `s5 = t + 24 + 80 cnt`), inside the tables'
buffer `Tb`, freed later; each with its flushes as `tableOk` says. -/
def LCur (m0 : MachineState) (Tb : Hole) (later : List Hole) (t cnt : Nat) (r : Reg → Word) : Prop :=
  (r .x18).toNat = t + 24 ∧ (r .x21).toNat = t + 24 + 80 * cnt ∧ t % 8 = 0 ∧ Tb ∈ later ∧ Tb.addr ≤ t ∧
    t + 80 * cnt ≤ Tb.stop ∧ ∀ j < cnt, tableOk m0 (t + 80 * j)

/-- The loop's head, label 29: the table at `t` and `cnt - 1` after it left. -/
def LH (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (a Pw : Word) (R0 : Reg → Word) (Tb :
    Hole)
    (later fin : List Hole) (t cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  LSt env top live own m0 M1 a Pw R0 r M ∧ r .x19 = 0xa0002010#64 ∧ LCur m0 Tb later t cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (seqB (tableB m0) t 80 cnt ++ later) fin

/-- The table's padding freed, label 21. -/
def LV (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (a Pw : Word) (R0 : Reg → Word) (Tb :
    Hole)
    (later fin : List Hole) (t cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  LSt env top live own m0 M1 a Pw R0 r M ∧ r .x19 = 0xa0002010#64 ∧ LCur m0 Tb later t cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (vvB m0 (t + 24) ++ (vvB m0 (t + 48) ++ (seqB (tableB m0) (t + 80) 80 (cnt - 1) ++ later)))
      fin

/-- The table's push dropped, label 24. -/
def LW (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (a Pw : Word) (R0 : Reg → Word) (Tb :
    Hole)
    (later fin : List Hole) (t cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  LSt env top live own m0 M1 a Pw R0 r M ∧ r .x19 = 0xa0002010#64 ∧ LCur m0 Tb later t cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (vvB m0 (t + 48) ++ (seqB (tableB m0) (t + 80) 80 (cnt - 1) ++ later)) fin

/-- Every table dropped, label 41. -/
def LX (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (a Pw : Word) (R0 : Reg → Word)
    (later fin : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  LSt env top live own m0 M1 a Pw R0 r M ∧ HS env live own m0 M later fin

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Core.Ptr.DropGlueLayout.Link} {needC : Nat}
  {top : Word} {m0 M1 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word}
  {rest : List Frame} {a Pw : Word} {R0 : Reg → Word}

set_option rv_sym.heap true in
/-- **A table's padding** (label 29 to 21): its buffer freed where its capacity is not zero. -/
theorem lt_pad (F : LFx env p i L needC top m0) {Tb : Hole} {later fin : List Hole} {t cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hH : LH env top live own m0 M1 a Pw R0 Tb later fin t cnt r M)
    (hk : ∀ r' M', LV env top live own m0 M1 a Pw R0 Tb later fin t cnt r' M' → r' .x18 = r .x18 →
      r' .x21 = r .x21 → LAt p i Q ret top rest 42 r' M') :
    LAt p i Q ret top rest 58 r M := by
  obtain ⟨hst, h19, ⟨h18, h21, ht8, hT, hTa, hTs, hok⟩, hcnt, hHS⟩ := hH
  obtain ⟨h2, h20, h8, h9, -⟩ := id hst
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hTb := hat.1.2.2.1.block Tb (hin Tb (by simp [hT])).1
  have hbot := hat.1.1
  have htp := hat.1.2.1
  rw [F.hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop] at hbot htp hTb hTs
  obtain ⟨-, -, -, hTlo, hThi⟩ := hTb
  rw [hbot] at hTlo
  rw [htp] at hThi
  have hL := F.hL
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hp := F.hp
  have he0 : True → r .x18 + 0xffffffffffffffe8#64 = BitVec.ofNat 64 t := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h18, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have he8 : True → r .x18 + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (t + 8) := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h18, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hkp0 : True → M.getMem (BitVec.ofNat 64 t) = m0.getMem (BitVec.ofNat 64 t) := fun _ =>
    hs_read hHS (c := Tb) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hkp8 : True → M.getMem (BitVec.ofNat 64 (t + 8)) = m0.getMem (BitVec.ofNat 64 (t + 8)) := fun _ =>
    hs_read hHS (c := Tb) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hR := And.intro h2 (And.intro h20 (And.intro h19 (And.intro h8 h9)))
  unfold LAt
  rv_introT hR
  rv_symT hp stop [42] with [hL] using [free_contract F.hae F.hD h lv
    ⟨(m0.getMem (BitVec.ofNat 64 (t + 8))).toNat, alignSize (16 * (m0.getMem (BitVec.ofNat 64 t)).toNat)⟩]
  · rw [he0 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · -- no buffer: nothing freed
    have hz : m0.getMem (BitVec.ofNat 64 t) = 0#64 := by rw [← hkp0 trivial, ← he0 trivial]; exact hc
    have hu : oldBlocks (hcap m0 t) (hptr m0 t) 16 = [] := by simp [oldBlocks, hcap, memNat, hz]
    rw [seqB_pos hcnt, tableB, hu, List.nil_append] at hHS
    simp only [List.append_assoc] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, (id hst).2.2.2.2⟩, rfl, ⟨h18, h21, ht8, hT, hTa, hTs, hok⟩, hcnt,
      hHS⟩ rfl rfl
  · rw [he8 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · exact hst.2.2.2.2.2.2.2.1
  all_goals
    obtain ⟨-, -, -, -, -, hfr, hF, hS, hcode⟩ := id hst
    have hz : m0.getMem (BitVec.ofNat 64 t) ≠ 0#64 := by rw [← hkp0 trivial, ← he0 trivial]; exact hc
    have hu : oldBlocks (hcap m0 t) (hptr m0 t) 16 = [⟨(m0.getMem (BitVec.ofNat 64 (t + 8))).toNat,
        alignSize (16 * (m0.getMem (BitVec.ofNat 64 t)).toNat)⟩] := by
      have : (m0.getMem (BitVec.ofNat 64 t)).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
      simp only [oldBlocks, hcap, hptr, memNat, this, ite_false]
    rw [seqB_pos hcnt, tableB, hu] at hn hin hd
    simp only [List.append_assoc, List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hbk := hat.1.2.2.1.block _ hbl
    have hbt := hat.1.2.1
    rw [F.hae] at hbt
    simp only [AllocEnv.image, Hole.stop] at hbk hbt
    have hsz := le_alignSize (16 * (m0.getMem (BitVec.ofNat 64 t)).toNat)
    have hsh : (m0.getMem (BitVec.ofNat 64 t) <<< 4).toNat = 16 * (m0.getMem (BitVec.ofNat 64 t)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h11 : (M.getMem (r .x18 + 0xfffffffffffffff0#64)).toNat = (m0.getMem (BitVec.ofNat 64 (t + 8))).toNat := by
      rw [he8 trivial, hkp8 trivial]
    have h13 : alignSize (M.getMem (r .x18 + 0xffffffffffffffe8#64) <<< 4).toNat =
        alignSize (16 * (m0.getMem (BitVec.ofNat 64 t)).toNat) := by
      rw [he0 trivial, hkp0 trivial, hsh]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · exact (F.win.callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hSt, hHS'⟩ := lfree_site F hst hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl rfl hst.2.2.2.2.1, rfl, ⟨h18, h21, ht8, hT, hTa, hTs, hok⟩, hcnt, hHS'⟩
      rfl rfl

/-- The frame of a call as the changes `lst_step` takes. -/
theorem changes {W : Word → Prop} {M M' : MachineState} (h : FrameW W M M') :
    ∀ a, M'.getMem a ≠ M.getMem a → W a := fun a ha => by_contra fun hw => ha (h a hw)

set_option rv_sym.heap true in
/-- **A table's push** (label 21 to 24), dropped by `drop_glue::<Vec<Vec<Form>>>`. -/
theorem lt_push (F : LFx env p i L needC top m0) {Tb : Hole} {later fin : List Hole} {t cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hH : LV env top live own m0 M1 a Pw R0 Tb later fin t cnt r M)
    (hk : ∀ r' M', LW env top live own m0 M1 a Pw R0 Tb later fin t cnt r' M' → r' .x18 = r .x18 →
      r' .x21 = r .x21 → LAt p i Q ret top rest 48 r' M') :
    LAt p i Q ret top rest 42 r M := by
  obtain ⟨hst, h19, ⟨h18, h21, ht8, hT, hTa, hTs, hok⟩, hcnt, hHS⟩ := hH
  obtain ⟨h2, h20, h8, h9, -⟩ := id hst
  have hL := F.hL
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hp := F.hp
  have hR := And.intro h2 (And.intro h20 (And.intro h19 (And.intro h8 h9)))
  unfold LAt
  rv_introT hR
  rv_symT hp stop [48] with [hL] using [sub_contractH F.hae (.inl rfl) F.hVV live own m0 (vvB m0 (t + 24))
    (vvB m0 (t + 48) ++ (seqB (tableB m0) (t + 80) 80 (cnt - 1) ++ later)) fin]
  all_goals
    obtain ⟨-, -, -, -, -, hfr, hF, hS, hcode⟩ := id hst
    obtain ⟨h, lv, hat, -, hin, -⟩ := id hHS
    have hTb := hat.1.2.2.1.block Tb (hin Tb (by simp [hT])).1
    have htp := hat.1.2.1
    rw [F.hae] at htp
    simp only [AllocEnv.image, Hole.stop] at htp hTb hTs
  · exact hS
  · refine subPreH_intro hHS ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x2, h18]
    · rfl
    · have := (hok 0 hcnt).1
      simp only [Nat.mul_zero, Nat.add_zero] at this
      exact this
    · exact agH_of_hs hHS (c := Tb) (by simp [hT]) (by omega) (by simp only [Hole.stop]; omega)
        (by simp only [Hole.stop]; omega)
    · omega
    · exact .inr ⟨Tb, by simp [hT], by omega, by simp only [Hole.stop]; omega⟩
  · exact (F.win.callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact hk _ _ ⟨lst_step (by omega) hst (changes hret1_14) hret1_15 hret1_17 _ rfl rfl rfl rfl hst.2.2.2.2.1, rfl,
      ⟨h18, h21, ht8, hT, hTa, hTs, hok⟩, hcnt, hret1_16⟩ rfl rfl

set_option rv_sym.heap true in
/-- **A table's pull** (label 24), dropped by `drop_glue::<Vec<Vec<Form>>>`, then the cursor: to the next table
(label 29) or out (label 41). -/
theorem lt_pull (F : LFx env p i L needC top m0) {Tb : Hole} {later fin : List Hole} {t cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hH : LW env top live own m0 M1 a Pw R0 Tb later fin t cnt r M)
    (hb : ∀ r' M', LH env top live own m0 M1 a Pw R0 Tb later fin (t + 80) (cnt - 1) r' M' →
      LAt p i Q ret top rest 58 r' M')
    (hx : ∀ r' M', LX env top live own m0 M1 a Pw R0 later fin r' M' → LAt p i Q ret top rest 82 r' M') :
    LAt p i Q ret top rest 48 r M := by
  obtain ⟨hst, h19, ⟨h18, h21, ht8, hT, hTa, hTs, hok⟩, hcnt, hHS⟩ := hH
  obtain ⟨h2, h20, h8, h9, -⟩ := id hst
  have hL := F.hL
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hp := F.hp
  have hR := And.intro h2 (And.intro h20 (And.intro h19 (And.intro h8 h9)))
  have hx18 : True → (r .x18 + 24#64).toNat = t + 48 := fun _ => by
    have := (r .x21).isLt
    rw [BitVec.toNat_add, h18, BitVec.toNat_ofNat]; omega
  have he : True → (r .x18 + 80#64).toNat = t + 80 + 24 := fun _ => by
    have := (r .x21).isLt
    rw [BitVec.toNat_add, h18, BitVec.toNat_ofNat]; omega
  unfold LAt
  rv_introT hR
  rv_symT hp stop [58, 82] with [hL] using [sub_contractH F.hae (.inl rfl) F.hVV live own m0 (vvB m0 (t + 48))
    (seqB (tableB m0) (t + 80) 80 (cnt - 1) ++ later) fin]
  all_goals
    obtain ⟨-, -, -, -, -, hfr, hF, hS, hcode⟩ := id hst
    obtain ⟨h, lv, hat, -, hin, -⟩ := id hHS
    have hTb := hat.1.2.2.1.block Tb (hin Tb (by simp [hT])).1
    have htp := hat.1.2.1
    rw [F.hae] at htp
    simp only [AllocEnv.image, Hole.stop] at htp hTb hTs
  · exact hS
  · refine subPreH_intro hHS ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x2, hx18 trivial]
    · rfl
    · have := (hok 0 hcnt).2
      simp only [Nat.mul_zero, Nat.add_zero] at this
      exact this
    · exact agH_of_hs hHS (c := Tb) (by simp [hT]) (by omega) (by simp only [Hole.stop]; omega)
        (by simp only [Hole.stop]; omega)
    · omega
    · exact .inr ⟨Tb, by simp [hT], by omega, by simp only [Hole.stop]; omega⟩
  · exact (F.win.callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · -- the last table: out
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h21] at e
    have h1 : cnt - 1 = 0 := by omega
    have hH' := hret1_16
    rw [h1] at hH'
    simp only [seqB, List.nil_append] at hH'
    exact hx _ _ ⟨lst_step (by omega) hst (changes hret1_14) hret1_15 hret1_17 _ rfl rfl rfl rfl hst.2.2.2.2.1, hH'⟩
  · -- the next table
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e, h21, h1]))
    refine hb _ _ ⟨lst_step (by omega) hst (changes hret1_14) hret1_15 hret1_17 _ rfl rfl rfl rfl hst.2.2.2.2.1, rfl,
      ⟨e, by show (r .x21).toNat = _; rw [h21]; omega, by omega, hT, by omega,
        by simp only [Hole.stop]; omega, fun j hj => ?_⟩, by omega, hret1_16⟩
    have := hok (j + 1) (by omega)
    rwa [show t + 80 * (j + 1) = t + 80 + 80 * j by ring] at this

/-- **The tables' loop**: from label 29 with `cnt` tables left, every one dropped, out at label 41. -/
theorem lt_loop (F : LFx env p i L needC top m0) {Tb : Hole} {later fin : List Hole} :
    ∀ (cnt t : Nat) (r : Reg → Word) (M : MachineState),
      LH env top live own m0 M1 a Pw R0 Tb later fin t cnt r M →
      (∀ r' M', LX env top live own m0 M1 a Pw R0 later fin r' M' → LAt p i Q ret top rest 82 r' M') →
      LAt p i Q ret top rest 58 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.2.1 (by omega)
  | cnt + 1, t, r, M, hH, hx =>
    lt_pad F hH fun _ _ hV _ _ => lt_push F hV fun _ _ hW _ _ => lt_pull F hW
      (fun r₃ M₃ hH₃ => lt_loop F cnt (t + 80) r₃ M₃ hH₃ hx) hx

end Rv64mc.ProofF.Drop.VecVecForm
