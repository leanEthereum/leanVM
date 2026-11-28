/-
  LeanVM.Guest.Local.Seen

  What a run of a compiled function has passed at a code offset, kept as it falls through and
  jumps: the offsets dominating it, and each enclosing block's offsets before it.
-/

module

public import LeanVM.Guest.Local.NodeSound
public import LeanVM.Guest.Local.Hop

/-!
# What a run has passed

The local soundness walk follows the run of the machine from offset to offset. At offset `o` in
block `b`, `Seen Y Hd b o` says what it passed: every offset dominating `o` (`PathHolds`), and,
for `b` and each block enclosing it, every offset before `o` its atoms may rest on (`BlockHolds`
from the block's start). A fall-through or a jump that is a hop of the layout (`Layout.Hop`: the
offsets it skips in blocks whose ranges hold neither end) keeps it (`Seen.hop`): a skipped offset
in a block holding `o` would hold `o`. Entering a child block at its start keeps it
(`Seen.enter`), and so does leaving for an enclosing block (`Seen.up`). The run falls through a
`Straight` stretch of instructions other than `JUMP`s (`seen_straight`).

A justification node the check reads at an offset the run reached (`nodeBy`, `nodeIs`,
`nonzeroBy`) holds its fact (`nodeBy_cellIs`): the offsets dominating its point dominate the
offset.
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec

@[expose] public section

/-- The offsets a run at `o` in block `b` has passed: those dominating `o`, and for `b` and each
block enclosing it, those before `o` its atoms may rest on. -/
def Seen (Y : Layout) (Hd : ℕ → Prop) (b o : ℕ) : Prop :=
  PathHolds Y Hd o ∧ ∀ a, Y.Anc a b → (Y.blk a).cs ≤ o ∧ BlockHolds Y Hd (Y.blk a).cs o

/-- The offsets `[o, z)` are instructions other than `JUMP`s. -/
def Straight (code : List OffsetInstruction) (o z : ℕ) : Prop :=
  ∀ y, o ≤ y → y < z → ∃ ins, code[y]? = some ins ∧ ins.isJump = false

end

public section

section Layout

variable {Y : Layout} {Hd : ℕ → Prop}

theorem anc_trans (hY : Y.ok = true) {a p b : ℕ} (ha : a < Y.nb) (hp : p < Y.nb) (h1 : Y.Anc a p)
    (h2 : Y.Anc p b) : Y.Anc a b :=
  ⟨h1.1.trans h2.1, lt_of_lt_of_le h2.2 (Layout.anc_hi hY p a ha h1 hp)⟩

theorem anc_self (hY : Y.ok = true) {b : ℕ} (hb : b < Y.nb) : Y.Anc b b :=
  ⟨le_rfl, Layout.self_lt_hi hY hb⟩

/-- An ancestor of a block is the block or an ancestor of its parent. -/
theorem anc_child (hY : Y.ok = true) {a b : ℕ} (hb : b < Y.nb) (h : Y.Anc a b) :
    a = b ∨ Y.Anc a (Y.blk b).par := by
  rcases Nat.eq_or_lt_of_le h.1 with rfl | hlt
  · exact .inl rfl
  · exact .inr (Layout.anc_par hY (by omega) hlt h.2)

theorem pathHolds_hop (hY : Y.ok = true) {o o' : ℕ} (hP : PathHolds Y Hd o) (ho : Hd o)
    (hh : Layout.Hop Y o o') : PathHolds Y Hd o' := by
  intro w r hr hw hp
  rcases Nat.lt_trichotomy w o with h | rfl | h
  · exact hP w r hr h (by have := hh.1; omega)
  · exact ho
  · exact absurd ⟨by have := (Layout.run_range hY hr).1; omega, hp⟩ (hh.2 w r h hw hr).2

theorem blockHolds_hop (hY : Y.ok = true) {cs o o' : ℕ} (hB : BlockHolds Y Hd cs o) (hcs : cs ≤ o)
    (ho : Hd o) (hh : Layout.Hop Y o o') : BlockHolds Y Hd cs o' := by
  intro w r hr hin hw
  rcases Nat.lt_trichotomy w o with h | rfl | h
  · exact hB w r hr hin h
  · exact ho
  · exact absurd ⟨by have := hin.1; omega, by have := (Layout.run_range hY hr).2; omega⟩ (hh.2 w r h hw hr).1

theorem BlockHolds.mono {cs ce ce' : ℕ} (h : BlockHolds Y Hd cs ce) (hle : ce' ≤ ce) : BlockHolds Y Hd cs ce' :=
  fun w r hr hin hw ↦ h w r hr hin (by omega)

/-- **A hop keeps what the run passed.** -/
theorem Seen.hop (hY : Y.ok = true) {b o o' : ℕ} (hS : Seen Y Hd b o) (ho : Hd o) (hh : Layout.Hop Y o o') :
    Seen Y Hd b o' :=
  ⟨pathHolds_hop hY hS.1 ho hh, fun a ha ↦
    ⟨(hS.2 a ha).1.trans hh.1.le, blockHolds_hop hY (hS.2 a ha).2 (hS.2 a ha).1 ho hh⟩⟩

/-- An enclosing block's view. -/
theorem Seen.up (hY : Y.ok = true) {p b o : ℕ} (hS : Seen Y Hd b o) (hp : p < Y.nb) (hpb : Y.Anc p b) :
    Seen Y Hd p o :=
  ⟨hS.1, fun a ha ↦ hS.2 a (anc_trans hY (by have := ha.1; omega) hp ha hpb)⟩

/-- **Entering a child block at its start.** -/
theorem Seen.enter (hY : Y.ok = true) {b : ℕ} (hb : b < Y.nb) (hS : Seen Y Hd (Y.blk b).par (Y.blk b).cs) :
    Seen Y Hd b (Y.blk b).cs := by
  refine ⟨hS.1, fun a ha ↦ ?_⟩
  rcases anc_child hY hb ha with rfl | ha
  · exact ⟨le_rfl, fun w r hr hin hw ↦ hS.1 w r hr hw hin.2⟩
  · exact hS.2 a ha

theorem Seen.root (hY : Y.ok = true) : Seen Y Hd 0 0 := by
  refine ⟨fun w _ _ hw _ ↦ absurd hw (Nat.not_lt_zero _), fun a ha ↦ ?_⟩
  obtain rfl : a = 0 := by have := ha.1; omega
  rw [(Layout.root hY).2.2.1]
  exact ⟨le_rfl, fun w _ _ _ hw ↦ absurd hw (Nat.not_lt_zero _)⟩

end Layout

section Run

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {entry : ℕ} {code : List OffsetInstruction} {Y : Layout}

/-- **A straight stretch**: the run falls through it, each offset holding, with as many steps fewer. -/
theorem seen_straight (hY : Y.ok = true) (hf : Fetches guestProgram entry code) {b o z k : ℕ}
    (hz : o ≤ z) (hs : Straight code o z) (hS : Seen Y (OffHolds L fp entry code) b o)
    (hk : SafeReached guestProgram L k ⟨addressOfIndex (entry + o), fp⟩) :
    ∃ k', k' ≤ k ∧ Seen Y (OffHolds L fp entry code) b z ∧
      SafeReached guestProgram L k' ⟨addressOfIndex (entry + z), fp⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨k', rfl, hh, hk'⟩ := step_straight hf n (fun i hi ↦ hs (o + i) (by omega) (by omega)) hk
  refine ⟨k', by omega, ?_, hk'⟩
  have : ∀ i ≤ n, Seen Y (OffHolds L fp entry code) b (o + i) := by
    intro i
    induction i with
    | zero => intro _; exact hS
    | succ i ih => intro hi; exact (ih (by omega)).hop hY (hh i (by omega)) (hop_succ _)
  exact this n le_rfl

end Run

section Nodes

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {D : LCert} {code : List OffsetInstruction} {entry : ℕ}
  {F : Exec.Facts}

/-- **A node the check reads at an offset the run reached holds its fact.** -/
theorem nodeBy_cellIs (hY : D.lay.ok = true) (hD : D.LanesSpec code) (hF : F.pows.Ok)
    (henv : EnvHolds L fp (envOf F.env)) (hfp : F.fpOne = true → fp = 1) (hn : D.nodesOk F = true) {x k : ℕ}
    (hx : x < D.lay.n) (hP : PathHolds D.lay (OffHolds L fp entry code) x) {r : NodeRec}
    (h : D.nodeBy k x = some r) (htag : r.tag < tagIns) : CellIs L fp r.o r.sym := by
  unfold LCert.nodeBy at h
  simp only [seqN_eq, LCert.ranBy, Bool.cond_eq_ite, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq,
    Nat.blt_eq] at h
  split_ifs at h with hc
  cases h
  obtain ⟨hk, hc⟩ := hc
  simp only [node_def] at hc htag ⊢
  refine node_cellIs (entry := entry) hY hD hF henv hfp hn k hk htag (hc.imp_right fun hr ↦ ?_)
  intro w hw hwp hpw
  have hs := lane_sub hY hD hw (by omega) hwp hpw
  exact offHolds_of_path hD hP (by rw [← hD.1]; exact hw) (by omega) (by omega)

theorem nodeIs_cellIs (hY : D.lay.ok = true) (hD : D.LanesSpec code) (hF : F.pows.Ok)
    (henv : EnvHolds L fp (envOf F.env)) (hfp : F.fpOne = true → fp = 1) (hn : D.nodesOk F = true) {x k o st e : ℕ}
    (hx : x < D.lay.n) (hP : PathHolds D.lay (OffHolds L fp entry code) x) (h : D.nodeIs k x o st e = true) :
    CellIs L fp o (symOfNat st e) := by
  unfold LCert.nodeIs at h
  cases hb : D.nodeBy k x with
  | none => rw [hb] at h; exact absurd h Bool.false_ne_true
  | some r =>
    rw [hb] at h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨ht, rfl⟩, rfl⟩, rfl⟩ := h
    exact nodeBy_cellIs hY hD hF henv hfp hn hx hP hb ht

theorem nonzeroBy_cellIs (hY : D.lay.ok = true) (hD : D.LanesSpec code) (hF : F.pows.Ok)
    (henv : EnvHolds L fp (envOf F.env)) (hfp : F.fpOne = true → fp = 1) (hn : D.nodesOk F = true) {x k o : ℕ}
    (hx : x < D.lay.n) (hP : PathHolds D.lay (OffHolds L fp entry code) x) (h : D.nonzeroBy k x o = true) :
    ∃ e, CellIs L fp o (.gp e) := by
  unfold LCert.nonzeroBy at h
  cases hb : D.nodeBy k x with
  | none => rw [hb] at h; exact absurd h Bool.false_ne_true
  | some r =>
    rw [hb] at h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    obtain ⟨⟨ht, rfl⟩, hst⟩ := h
    exact ⟨r.e, sym_one hst ▸ nodeBy_cellIs hY hD hF henv hfp hn hx hP hb ht⟩

end Nodes

end

end LeanVM.Guest.Local
