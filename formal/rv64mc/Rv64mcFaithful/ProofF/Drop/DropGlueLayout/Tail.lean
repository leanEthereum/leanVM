/-
  Rv64mcFaithful.ProofF.Drop.DropGlueLayout.Tail

  The tail of `drop_glue::<Layout>` (labels 41 to 86), after its tables: the tables' buffer freed (`lt_tab`, label
  41 to 54), the three bus sides dropped by `drop_glue::<Vec<BusBlock>>` (`lt_bus`, labels 54, 57, 60), the
  placements' and the table heights' buffers freed (`lt_place`, label 63 to 76; `lt_heights`, label 76 to 87). Each
  reads the `Layout`'s header, kept since the entry (`lhk`).

  ## Main definitions

  * `LG`, `LT`

  ## Main results

  * `sh64`, `lhk`, `lt_tab`, `lt_bus`, `lt_place`, `lt_heights`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueLayout.Loop

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared (HS freePre_intro free_contract le_alignSize)

/-- The drop's facts about the `Layout` at `a`: the live set distinct, the header where `LHdrAt` says, the lengths
within the capacities, `s1` the tables' pointer, the header in a window. -/
structure LG (live : List Hole) (top : Word) (m0 : MachineState) (a Pw : Word) : Prop where
  hlive : live.Nodup
  hhdr : LHdrAt live (layoutB m0 a.toNat) top a.toNat
  hok : layoutOk m0 a.toNat
  hPw : Pw = m0.getMem (BitVec.ofNat 64 (a.toNat + 8))
  hwin : (0x20000000 ≤ a.toNat ∧ a.toNat + 192 ≤ 0x78000000) ∨
    (0xa0000000 ≤ a.toNat ∧ a.toNat + 192 ≤ 0xc0000000)

/-- The tail's state: `rem` left to free. -/
def LT (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (a Pw : Word) (R0 : Reg → Word) (rem
    : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  LSt env top live own m0 M1 a Pw R0 r M ∧ HS env live own m0 M rem (live.diff (layoutB m0 a.toNat))

theorem sh64 {w : Word} (h : w.toNat < 2 ^ 40) : (w <<< 6 + w <<< 4).toNat = 80 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Core.Ptr.DropGlueLayout.Link} {needC : Nat}
  {top : Word} {m0 M1 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word}
  {rest : List Frame} {a Pw : Word} {R0 : Reg → Word}

/-- **A header word reads as at the entry.** -/
theorem lhk (F : LFx env p i L needC top m0) (G : LG live top m0 a Pw) {r : Reg → Word} {M : MachineState}
    {rem : List Hole} (hst : LSt env top live own m0 M1 a Pw R0 r M)
    (hH : HS env live own m0 M rem (live.diff (layoutB m0 a.toNat))) {o : Nat} (ho : o < 192) :
    M.getMem (BitVec.ofNat 64 (a.toNat + o)) = m0.getMem (BitVec.ofNat 64 (a.toNat + o)) := by
  obtain ⟨h, lv, hat, -, -, hd, -, hkp⟩ := hH
  have hlay := env.layout
  have hsst := env.stat_le_stack
  have hlim := F.win.stackLimit_ge
  have hroom := F.room
  have hae := F.hae
  exact lhdr_kept G.hlive hat G.hhdr hst.2.2.2.2.2.2.1 hd hkp
    (by rw [hae] at hlay ⊢; simp only [AllocEnv.image]; omega) (by omega) ho

theorem LG.bd (G : LG live top m0 a Pw) : a.toNat + 192 ≤ 0xc0000000 := by
  rcases G.hwin with h | h <;> omega

theorem ofNat_add (G : LG live top m0 a Pw) {o : Nat} (ho : o < 192) :
    a + BitVec.ofNat 64 o = BitVec.ofNat 64 (a.toNat + o) :=
  word_eq (toNat_addc rfl (by have := G.bd; omega))

/-- `hcap` at the header as the word read there. -/
theorem hcap_w (m : MachineState) (x : Word) : hcap m x.toNat = (m.getMem x).toNat := by
  show (m.getMem (BitVec.ofNat 64 _)).toNat = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option rv_sym.heap true in
/-- **The tables' buffer** (label 41 to 54), freed where its capacity is not zero. -/
theorem lt_tab (F : LFx env p i L needC top m0) (G : LG live top m0 a Pw) {r : Reg → Word} {M : MachineState}
    (hX : LX env top live own m0 M1 a Pw R0 (oldBlocks (hcap m0 a.toNat) (hptr m0 a.toNat) 80 ++ restB m0 a.toNat)
      (live.diff (layoutB m0 a.toNat)) r M)
    (hk : ∀ r' M', LT env top live own m0 M1 a Pw R0 (restB m0 a.toNat) r' M' → LAt p i Q ret top rest 108 r' M') :
    LAt p i Q ret top rest 82 r M := by
  obtain ⟨hst, hHS⟩ := hX
  obtain ⟨h2, h20, h8, h9, -⟩ := id hst
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hL := F.hL
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hp := F.hp
  have hbd := G.bd
  have hk0 : True → M.getMem a = m0.getMem a := fun _ => by
    have := lhk F G hst hHS (o := 0) (by omega)
    simpa using this
  have hR := And.intro h2 (And.intro h20 (And.intro h8 h9))
  unfold LAt
  rv_introT hR
  rv_symT hp stop [108] with [hL] using [free_contract F.hae F.hD h lv ⟨hptr m0 a.toNat, alignSize (80 * hcap m0
      a.toNat)⟩]
  · -- no buffer: nothing freed
    have hz : hcap m0 a.toNat = 0 := by rw [hcap_w, ← hk0 trivial, hc]; rfl
    rw [show oldBlocks (hcap m0 a.toNat) (hptr m0 a.toNat) 80 = [] by simp [oldBlocks, hz], List.nil_append]
      at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, hst.2.2.2.2⟩, hHS⟩
  · exact hst.2.2.2.2.2.2.2.1
  all_goals
    obtain ⟨-, -, -, -, -, hfr, hF, hS, hcode⟩ := id hst
    have hz : hcap m0 a.toNat ≠ 0 := fun h => hc (by
      apply BitVec.eq_of_toNat_eq; rw [hk0 trivial, ← hcap_w, h]; rfl)
    rw [show oldBlocks (hcap m0 a.toNat) (hptr m0 a.toNat) 80 =
      [⟨hptr m0 a.toNat, alignSize (80 * hcap m0 a.toNat)⟩]
      by simp [oldBlocks, hz], List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hbk := hat.1.2.2.1.block _ hbl
    have hbt := hat.1.2.1
    rw [F.hae] at hbt
    simp only [AllocEnv.image, Hole.stop] at hbk hbt
    have hsz := le_alignSize (80 * hcap m0 a.toNat)
    have h11 : Pw.toNat = hptr m0 a.toNat := by rw [G.hPw]; rfl
    have h13 : alignSize (M.getMem a <<< 6 + M.getMem a <<< 4).toNat = alignSize (80 * hcap m0 a.toNat) := by
      rw [hk0 trivial, sh64 (by rw [← hcap_w]; omega), ← hcap_w]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · exact (F.win.callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hSt, hHS'⟩ := lfree_site F hst hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl rfl hst.2.2.2.2.1, hHS'⟩

/-- **A bus side's call's precondition** at the header offset `o` (24, 48, 72): `SubPreH` for its blocks. -/
theorem bus_pre (F : LFx env p i L needC top m0) (G : LG live top m0 a Pw) {r regs : Reg → Word} {M : MachineState}
    {rest : List Hole} (hst : LSt env top live own m0 M1 a Pw R0 r M) {o : Nat} (ho : o = 24 ∨ o = 48 ∨ o = 72)
    (hH : HS env live own m0 M (bbB m0 (a.toNat + o) ++ rest) (live.diff (layoutB m0 a.toNat)))
    (h2 : regs .x2 = top + 0xffffffffffffffc0#64) (h10 : (regs .x10).toNat = a.toNat + o)
    (hokB : bbOk m0 (a.toNat + o)) :
    SubPreH env 4 live own m0 (bbB m0 (a.toNat + o)) rest (live.diff (layoutB m0 a.toNat)) regs M := by
  have hroom := F.room
  have hbd := G.bd
  have g : ∀ q, q < 24 → memNat M (a.toNat + o + q) = memNat m0 (a.toNat + o + q) := fun q hq => by
    unfold memNat
    rw [show a.toNat + o + q = a.toNat + (o + q) by omega, lhk F G hst hH (by omega)]
  have hA8 := G.hhdr.1
  refine subPreH_intro hH ?_ ?_ ?_ ?_ ?_ <;> rw [h10]
  · rfl
  · exact hokB
  · exact ⟨by simpa using g 0 (by omega), g 8 (by omega), g 16 (by omega)⟩
  · rcases ho with h | h | h <;> omega
  · rw [h2, sp64 (env := env) (top := top) (by omega)]
    rcases G.hhdr.2 with ⟨h1, h3⟩ | ⟨b, hb, hbB, h1, h3⟩
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨b, List.mem_append_right _ ((G.hlive.mem_sdiff_iff).2 ⟨hb, hbB⟩), by omega, by omega⟩

set_option rv_sym.heap true in
/-- **The push side** (label 54 to 57), dropped by `drop_glue::<Vec<BusBlock>>`. -/
theorem lt_bus1 (F : LFx env p i L needC top m0) (G : LG live top m0 a Pw) {r : Reg → Word} {M : MachineState}
    (hX : LT env top live own m0 M1 a Pw R0 (restB m0 a.toNat) r M)
    (hk : ∀ r' M', LT env top live own m0 M1 a Pw R0 (bbB m0 (a.toNat + 48) ++ (bbB m0 (a.toNat + 72) ++
      (oldBlocks (hcap m0 (a.toNat + 96)) (hptr m0 (a.toNat + 96)) 24 ++
        oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8))) r' M' →
      LAt p i Q ret top rest 114 r' M') :
    LAt p i Q ret top rest 108 r M := by
  obtain ⟨hst, hHS⟩ := hX
  unfold restB at hHS
  obtain ⟨h2, h20, h8, h9, -⟩ := id hst
  have hL := F.hL
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hp := F.hp
  have hbd := G.bd
  have hR := And.intro h2 (And.intro h20 (And.intro h8 h9))
  unfold LAt
  rv_introT hR
  rv_symT hp stop [114] with [hL] using [sub_contractH F.hae (.inr rfl) F.hBB live own m0 (bbB m0 (a.toNat + 24))
    (bbB m0 (a.toNat + 48) ++ (bbB m0 (a.toNat + 72) ++ (oldBlocks (hcap m0 (a.toNat + 96)) (hptr m0 (a.toNat + 96))
        24 ++
      oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8))) (live.diff (layoutB m0 a.toNat))]
  all_goals obtain ⟨-, -, -, -, -, hfr, hF, hS, hcode⟩ := id hst
  · exact hS
  · exact bus_pre F G hst (.inl rfl) hHS (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact toNat_addc rfl (by omega)) G.hok.2.2.1
  · exact (F.win.callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact hk _ _ ⟨lst_step (by omega) hst (changes hret1_14) hret1_15 hret1_17 _ rfl rfl rfl rfl hst.2.2.2.2.1,
      hret1_16⟩

set_option rv_sym.heap true in
/-- **The pull side** (label 57 to 60), dropped by `drop_glue::<Vec<BusBlock>>`. -/
theorem lt_bus2 (F : LFx env p i L needC top m0) (G : LG live top m0 a Pw) {r : Reg → Word} {M : MachineState}
    (hX : LT env top live own m0 M1 a Pw R0 (bbB m0 (a.toNat + 48) ++ (bbB m0 (a.toNat + 72) ++ (oldBlocks (hcap m0
        (a.toNat + 96)) (hptr m0 (a.toNat + 96)) 24 ++
        oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8))) r M)
    (hk : ∀ r' M', LT env top live own m0 M1 a Pw R0 (bbB m0 (a.toNat + 72) ++ (oldBlocks (hcap m0 (a.toNat + 96))
        (hptr m0 (a.toNat + 96)) 24 ++
        oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8)) r' M' →
      LAt p i Q ret top rest 120 r' M') :
    LAt p i Q ret top rest 114 r M := by
  obtain ⟨hst, hHS⟩ := hX
  obtain ⟨h2, h20, h8, h9, -⟩ := id hst
  have hL := F.hL
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hp := F.hp
  have hbd := G.bd
  have hR := And.intro h2 (And.intro h20 (And.intro h8 h9))
  unfold LAt
  rv_introT hR
  rv_symT hp stop [120] with [hL] using [sub_contractH F.hae (.inr rfl) F.hBB live own m0 (bbB m0 (a.toNat + 48))
    (bbB m0 (a.toNat + 72) ++ (oldBlocks (hcap m0 (a.toNat + 96)) (hptr m0 (a.toNat + 96)) 24 ++
        oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8)) (live.diff (layoutB m0 a.toNat))]
  all_goals obtain ⟨-, -, -, -, -, hfr, hF, hS, hcode⟩ := id hst
  · exact hS
  · exact bus_pre F G hst (.inr (.inl rfl)) hHS (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact toNat_addc rfl (by omega)) G.hok.2.2.2.1
  · exact (F.win.callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact hk _ _ ⟨lst_step (by omega) hst (changes hret1_14) hret1_15 hret1_17 _ rfl rfl rfl rfl hst.2.2.2.2.1,
      hret1_16⟩

set_option rv_sym.heap true in
/-- **The count side** (label 60 to 63), dropped by `drop_glue::<Vec<BusBlock>>`. -/
theorem lt_bus3 (F : LFx env p i L needC top m0) (G : LG live top m0 a Pw) {r : Reg → Word} {M : MachineState}
    (hX : LT env top live own m0 M1 a Pw R0 (bbB m0 (a.toNat + 72) ++ (oldBlocks (hcap m0 (a.toNat + 96)) (hptr m0
        (a.toNat + 96)) 24 ++
        oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8)) r M)
    (hk : ∀ r' M', LT env top live own m0 M1 a Pw R0
      (oldBlocks (hcap m0 (a.toNat + 96)) (hptr m0 (a.toNat + 96)) 24 ++
        oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8) r' M' → LAt p i Q ret top rest 126 r' M') :
    LAt p i Q ret top rest 120 r M := by
  obtain ⟨hst, hHS⟩ := hX
  obtain ⟨h2, h20, h8, h9, -⟩ := id hst
  have hL := F.hL
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hp := F.hp
  have hbd := G.bd
  have hR := And.intro h2 (And.intro h20 (And.intro h8 h9))
  unfold LAt
  rv_introT hR
  rv_symT hp stop [126] with [hL] using [sub_contractH F.hae (.inr rfl) F.hBB live own m0 (bbB m0 (a.toNat + 72))
    (oldBlocks (hcap m0 (a.toNat + 96)) (hptr m0 (a.toNat + 96)) 24 ++
        oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8) (live.diff (layoutB m0 a.toNat))]
  all_goals obtain ⟨-, -, -, -, -, hfr, hF, hS, hcode⟩ := id hst
  · exact hS
  · exact bus_pre F G hst (.inr (.inr rfl)) hHS (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact toNat_addc rfl (by omega)) G.hok.2.2.2.2
  · exact (F.win.callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact hk _ _ ⟨lst_step (by omega) hst (changes hret1_14) hret1_15 hret1_17 _ rfl rfl rfl rfl hst.2.2.2.2.1,
      hret1_16⟩


/-- A header word at a literal offset, as the executor reads it. -/
theorem lhk' (F : LFx env p i L needC top m0) (G : LG live top m0 a Pw) {r : Reg → Word} {M : MachineState}
    {rem : List Hole} (hst : LSt env top live own m0 M1 a Pw R0 r M)
    (hH : HS env live own m0 M rem (live.diff (layoutB m0 a.toNat))) {o : Nat} (ho : o < 192) :
    M.getMem (a + BitVec.ofNat 64 o) = m0.getMem (BitVec.ofNat 64 (a.toNat + o)) := by
  rw [ofNat_add G ho]; exact lhk F G hst hH ho

set_option rv_sym.heap true in
/-- **The placements' buffer** (label 63 to 76), freed where its capacity is not zero. -/
theorem lt_place (F : LFx env p i L needC top m0) (G : LG live top m0 a Pw) {r : Reg → Word} {M : MachineState}
    (hX : LT env top live own m0 M1 a Pw R0 (oldBlocks (hcap m0 (a.toNat + 96)) (hptr m0 (a.toNat + 96)) 24 ++
        oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8) r M)
    (hk : ∀ r' M', LT env top live own m0 M1 a Pw R0 (oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8)
      r' M' → LAt p i Q ret top rest 152 r' M') :
    LAt p i Q ret top rest 126 r M := by
  obtain ⟨hst, hHS⟩ := hX
  obtain ⟨h2, h20, h8, h9, -⟩ := id hst
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hL := F.hL
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hp := F.hp
  have hbd := G.bd
  have hk0 : True → M.getMem (a + 96#64) = m0.getMem (BitVec.ofNat 64 (a.toNat + 96)) := fun _ =>
    lhk' F G hst hHS (o := 96) (by omega)
  have hk8 : True → M.getMem (a + 104#64) = m0.getMem (BitVec.ofNat 64 (a.toNat + 96 + 8)) := fun _ => by
    rw [show a.toNat + 96 + 8 = a.toNat + 104 by omega]; exact lhk' F G hst hHS (o := 104) (by omega)
  have hR := And.intro h2 (And.intro h20 (And.intro h8 h9))
  unfold LAt
  rv_introT hR
  rv_symT hp stop [152] with [hL] using [free_contract F.hae F.hD h lv
    ⟨hptr m0 (a.toNat + 96), alignSize (24 * hcap m0 (a.toNat + 96))⟩]
  · -- no buffer: nothing freed
    have hz : hcap m0 (a.toNat + 96) = 0 := by
      show (m0.getMem (BitVec.ofNat 64 _)).toNat = 0; rw [← hk0 trivial, hc]; rfl
    rw [show oldBlocks (hcap m0 (a.toNat + 96)) (hptr m0 (a.toNat + 96)) 24 = [] by simp [oldBlocks, hz],
      List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, hst.2.2.2.2⟩, hHS⟩
  · exact hst.2.2.2.2.2.2.2.1
  all_goals
    obtain ⟨-, -, -, -, -, hfr, hF, hS, hcode⟩ := id hst
    have hz : hcap m0 (a.toNat + 96) ≠ 0 := fun h => hc (by
      apply BitVec.eq_of_toNat_eq; rw [hk0 trivial]; exact h)
    rw [show oldBlocks (hcap m0 (a.toNat + 96)) (hptr m0 (a.toNat + 96)) 24 =
      [⟨hptr m0 (a.toNat + 96), alignSize (24 * hcap m0 (a.toNat + 96))⟩] by simp [oldBlocks, hz],
      List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hbk := hat.1.2.2.1.block _ hbl
    have hbt := hat.1.2.1
    rw [F.hae] at hbt
    simp only [AllocEnv.image, Hole.stop] at hbk hbt
    have hsz := le_alignSize (24 * hcap m0 (a.toNat + 96))
    have h11 : (M.getMem (a + 104#64)).toNat = hptr m0 (a.toNat + 96) := by rw [hk8 trivial]; rfl
    have hcw : (M.getMem (a + 96#64)).toNat = hcap m0 (a.toNat + 96) := by rw [hk0 trivial]; rfl
    have h13 : alignSize (M.getMem (a + 96#64) <<< 4 + M.getMem (a + 96#64) <<< 3).toNat =
        alignSize (24 * hcap m0 (a.toNat + 96)) := by
      rw [sh43 (by rw [hcw]; omega), hcw]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · exact (F.win.callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hSt, hHS'⟩ := lfree_site F hst hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl rfl hst.2.2.2.2.1, hHS'⟩

set_option rv_sym.heap true in
/-- **The table heights' buffer** (label 76 to 87), freed where its capacity is not zero. -/
theorem lt_heights (F : LFx env p i L needC top m0) (G : LG live top m0 a Pw) {r : Reg → Word} {M : MachineState}
    (hX : LT env top live own m0 M1 a Pw R0 (oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8) r M)
    (hk : ∀ r' M', LT env top live own m0 M1 a Pw R0 [] r' M' → LAt p i Q ret top rest 174 r' M') :
    LAt p i Q ret top rest 152 r M := by
  obtain ⟨hst, hHS⟩ := hX
  obtain ⟨h2, h20, h8, h9, -⟩ := id hst
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hL := F.hL
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hp := F.hp
  have hbd := G.bd
  have hk0 : True → M.getMem (a + 120#64) = m0.getMem (BitVec.ofNat 64 (a.toNat + 120)) := fun _ =>
    lhk' F G hst hHS (o := 120) (by omega)
  have hk8 : True → M.getMem (a + 128#64) = m0.getMem (BitVec.ofNat 64 (a.toNat + 120 + 8)) := fun _ => by
    rw [show a.toNat + 120 + 8 = a.toNat + 128 by omega]; exact lhk' F G hst hHS (o := 128) (by omega)
  have hR := And.intro h2 (And.intro h20 (And.intro h8 h9))
  unfold LAt
  rv_introT hR
  rv_symT hp stop [174] with [hL] using [free_contract F.hae F.hD h lv
    ⟨hptr m0 (a.toNat + 120), alignSize (8 * hcap m0 (a.toNat + 120))⟩]
  · -- no buffer: nothing freed
    have hz : hcap m0 (a.toNat + 120) = 0 := by
      show (m0.getMem (BitVec.ofNat 64 _)).toNat = 0; rw [← hk0 trivial, hc]; rfl
    rw [show oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8 = [] by simp [oldBlocks, hz]] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, hst.2.2.2.2⟩, hHS⟩
  · exact hst.2.2.2.2.2.2.2.1
  all_goals
    obtain ⟨-, -, -, -, -, hfr, hF, hS, hcode⟩ := id hst
    have hz : hcap m0 (a.toNat + 120) ≠ 0 := fun h => hc (by
      apply BitVec.eq_of_toNat_eq; rw [hk0 trivial]; exact h)
    rw [show oldBlocks (hcap m0 (a.toNat + 120)) (hptr m0 (a.toNat + 120)) 8 =
      [⟨hptr m0 (a.toNat + 120), alignSize (8 * hcap m0 (a.toNat + 120))⟩] by simp [oldBlocks, hz]]
      at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hbk := hat.1.2.2.1.block _ hbl
    have hbt := hat.1.2.1
    rw [F.hae] at hbt
    simp only [AllocEnv.image, Hole.stop] at hbk hbt
    have hsz := le_alignSize (8 * hcap m0 (a.toNat + 120))
    have h11 : (M.getMem (a + 128#64)).toNat = hptr m0 (a.toNat + 120) := by rw [hk8 trivial]; rfl
    have hcw : (M.getMem (a + 120#64)).toNat = hcap m0 (a.toNat + 120) := by rw [hk0 trivial]; rfl
    have h13 : alignSize (M.getMem (a + 120#64) <<< 3).toNat = alignSize (8 * hcap m0 (a.toNat + 120)) := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hcw]; congr 1; omega
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · exact (F.win.callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hSt, hHS'⟩ := lfree_site F hst hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl rfl hst.2.2.2.2.1, hHS'⟩

end Rv64mc.ProofF.Drop.VecVecForm
