/-
  Aggregation.Guest.Local.Seen

  What a run of a compiled function has passed at a code offset, kept as it falls through and
  jumps: the offsets dominating it, and each enclosing block's offsets before it.
-/

module

public import Aggregation.Guest.Local.NodeSound
public import Aggregation.Guest.Local.Hop

/-!
# What a run has passed

The local soundness walk follows the run of the machine from offset to offset. At offset `o` in
block `b`, `Seen Y Hd b o` says what it passed: every offset dominating `o` (`PathHolds`), and,
for `b` and each block enclosing it, every offset before `o` its atoms may rest on (`BlockHolds`
from the block's start). A fall-through or a jump that is a hop of the layout (`Layout.Hop`: the
offsets it skips in blocks whose ranges hold neither end) keeps it (`Seen.hop`): a skipped offset
in a block holding `o` would hold `o`. Entering a child block at its start keeps it
(`Seen.enter`), and so does leaving for an enclosing block (`Seen.up`). The run falls through a
`Straight` stretch, where no offset acts: each an instruction other than a `JUMP`, or a `JUMP`
whose condition a node says is zero (`seen_straight`).

A justification node the check reads at an offset the run reached (`nodeBy`, `nodeIs`,
`nonzeroBy`) holds its fact (`nodeBy_cellIs`): the offsets dominating its point dominate the
offset (`ranBy_of_path`). So do the facts a control statement names (`factsAt`): their atoms' book
and their cells' environment hold (`factsAt_holds`).
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec
open LeanVM.Guest.Packed (fld)

@[expose] public section

/-- The offsets a run at `o` in block `b` has passed: those dominating `o`, and for `b` and each
block enclosing it, those before `o` its atoms may rest on. -/
def Seen (Y : Layout) (Hd : ℕ → Prop) (b o : ℕ) : Prop :=
  PathHolds Y Hd o ∧ ∀ a, Y.Anc a b → (Y.blk a).cs ≤ o ∧ BlockHolds Y Hd (Y.blk a).cs o

/-- From `o` the run goes straight on to `z`: no offset of `[o, z)` acts, each an instruction other
than a `JUMP` or a `JUMP` whose condition its zero node says is zero (`plainOk`). -/
def Straight (D : LCert) (o z : ℕ) : Prop := ∀ y, o ≤ y → y < z → y < D.lay.n ∧ D.plainOk y (D.lane y) = true

end

public section

section Straight

variable {D : LCert} (hsp : ∀ o < D.lay.n, D.SpineAt o)
include hsp

/-- **Each offset's next acting offset** is at or after it, and an offset of the code. -/
theorem na_bound : ∀ d o, o + d = D.lay.n → o < D.lay.n → o ≤ laneNA (D.lane o) ∧ laneNA (D.lane o) < D.lay.n
  | 0, o, h, ho => by omega
  | d + 1, o, h, ho => by
    by_cases ha : laneAct (D.lane o) = 1
    · rw [(hsp o ho).1 ha]; exact ⟨le_rfl, ho⟩
    · obtain ⟨-, h1, h2⟩ := (hsp o ho).2 ha
      have := na_bound d (o + 1) (by omega) h1
      rw [h2]; omega

/-- **What `straight` accepts**: no offset from `o` up to `t` acts. -/
theorem straight_spec {o t : ℕ} (h : D.straight o t = true) : o ≤ t ∧ Straight D o t := by
  simp only [LCert.straight, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  rcases h with rfl | ⟨⟨hot, hon⟩, htn⟩
  · exact ⟨le_rfl, fun y h1 h2 ↦ absurd h2 (by omega)⟩
  have key : ∀ d, o + d < laneNA (D.lane o) → o + d < D.lay.n ∧ laneAct (D.lane (o + d)) ≠ 1 ∧
      laneNA (D.lane (o + d)) = laneNA (D.lane o) := by
    intro d
    induction d with
    | zero =>
      intro hd
      refine ⟨hon, fun ha ↦ ?_, rfl⟩
      have := (hsp o hon).1 ha
      omega
    | succ d ih =>
      intro hd
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      obtain ⟨-, h4, h5⟩ := (hsp _ h1).2 h2
      refine ⟨h4, fun ha ↦ ?_, by rw [show o + (d + 1) = o + d + 1 by omega, ← h5, h3]⟩
      have := (hsp _ h4).1 ha
      rw [← h5, h3] at this
      omega
  refine ⟨hot.le, fun y h1 h2 ↦ ?_⟩
  obtain ⟨h3, h4, -⟩ := key (y - o) (by omega)
  rw [show o + (y - o) = y by omega] at h3 h4
  exact ⟨h3, ((hsp y h3).2 h4).1⟩

end Straight

theorem Straight.trans {D : LCert} {o z t : ℕ} (h1 : Straight D o z) (h2 : Straight D z t) : Straight D o t :=
  fun y h3 h4 ↦ if hy : y < z then h1 y h3 hy else h2 y (by omega) h4

/-- **The code is shorter than `done`**: its last offset is in a block's range, whose end is a
lane's field of 20 bits. -/
theorem n_lt_done {D : LCert} {code : List OffsetInstruction} (hY : D.lay.ok = true) (hD : D.LanesSpec code) :
    D.lay.n ≤ done := by
  rcases Nat.eq_zero_or_pos D.lay.n with h0 | h0
  · rw [h0]; exact Nat.zero_le _
  have hc : D.lay.n - 1 < code.length := by rw [← hD.1]; omega
  obtain ⟨ins, hins⟩ : ∃ ins, code[D.lay.n - 1]? = some ins := ⟨_, List.getElem?_eq_getElem hc⟩
  obtain ⟨-, r, hr, -, -, hce⟩ := hD.2 _ _ hins
  have h1 := (Layout.run_range hY hr).2
  have h2 : laneCe (D.lane (D.lay.n - 1)) < 2 ^ 20 := by
    unfold laneCe fld
    rw [Nat.pow_eq]
    exact Nat.mod_lt _ (Nat.two_pow_pos 20)
  rw [hce] at h2
  unfold done
  omega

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

section Nodes

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {D : LCert} {code : List OffsetInstruction} {entry : ℕ}
  {F : Exec.Facts}

/-- A point that ran by `x` (`ranBy`): the offsets dominating it dominate `x`. -/
theorem ranBy_of_path (hY : D.lay.ok = true) (hD : D.LanesSpec code) {x p : ℕ} (hx : x < D.lay.n)
    (hP : PathHolds D.lay (OffHolds L fp entry code) x) (hr : D.ranBy p x = true) :
    RanBy D (OffHolds L fp entry code) p := by
  simp only [LCert.ranBy, Bool.and_eq_true, Nat.blt_eq] at hr
  intro w hw hwp hpw
  have hs := lane_sub hY hD hw (by omega) hwp hpw
  exact offHolds_of_path hD hP (by rw [← hD.1]; exact hw) (by omega) (by omega)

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

/-- **The facts a control statement names hold** where the run reached: their atoms' book and
their cells' environment (`factsFrom`, from a book and environment that hold). -/
theorem factsFrom_holds (hY : D.lay.ok = true) (hD : D.LanesSpec code) (hF : F.pows.Ok)
    (henv : EnvHolds L fp (envOf F.env)) (hfp : F.fpOne = true → fp = 1) (hn : D.nodesOk F = true)
    (hκ : κ ≤ 32) (he : D.entry = entry) {x : ℕ} (hx : x < D.lay.n)
    (hP : PathHolds D.lay (OffHolds L fp entry code) x) {B : Check.Book} {ψ : Trie Sym} :
    ∀ (k i : ℕ) (B0 : Check.Book) (ψ0 : Trie Sym), Check.BookHolds L fp B0 → EnvHolds L fp ψ0 →
      D.factsFrom x k i B0 ψ0 = some (B, ψ) → Check.BookHolds L fp B ∧ EnvHolds L fp ψ
  | 0, _, B0, ψ0, hB, hψ, h => by
    obtain ⟨⟩ : some (B0, ψ0) = some (B, ψ) := h
    exact ⟨hB, hψ⟩
  | k + 1, i, B0, ψ0, hB, hψ, h => by
    unfold LCert.factsFrom at h
    dsimp only at h
    rw [seqN_eq] at h
    cases hb : D.nodeBy (D.sideAt i) x with
    | none => rw [hb] at h; exact absurd h (by simp)
    | some r =>
      rw [hb] at h
      dsimp only at h
      cases ht : Nat.blt r.tag tagIns
      · rw [ht] at h
        dsimp only [cond] at h
        cases ha : D.atomOf r with
        | none => rw [ha] at h; exact absurd h (by simp)
        | some a =>
          rw [ha] at h
          dsimp only at h
          rw [Trie.seq_eq] at h
          unfold LCert.nodeBy at hb
          simp only [seqN_eq, Bool.cond_eq_ite, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hb
          split_ifs at hb with hc
          cases hb
          simp only [node_def] at ht ha
          have hne : (D.node (D.sideAt i)).tag ≠ tagEntry := fun h0 ↦ by
            rw [h0] at ht; exact absurd ht (by decide)
          have hpt := ranBy_of_path hY hD hx hP (hc.2.resolve_left (by simpa only [node_def] using hne))
          simp only [node_def] at hpt
          have := node_atom (entry := entry) hY hD hF henv hfp hn hκ he (Nat.blt_eq.mp hc.1) ha hpt
          exact factsFrom_holds hY hD hF henv hfp hn hκ he hx hP k (i + 1) _ ψ0 (bookHolds_addW hB this) hψ h
      · rw [ht] at h
        dsimp only [cond] at h
        rw [Trie.seq_eq] at h
        have hc := nodeBy_cellIs hY hD hF henv hfp hn hx hP hb (Nat.blt_eq.mp ht)
        exact factsFrom_holds hY hD hF henv hfp hn hκ he hx hP k (i + 1) B0 _ hB (hψ.set hc) h

/-- **The facts at side list `i` hold** where the run reached (`factsAt`). -/
theorem factsAt_holds (hY : D.lay.ok = true) (hD : D.LanesSpec code) (hF : F.pows.Ok)
    (henv : EnvHolds L fp (envOf F.env)) (hfp : F.fpOne = true → fp = 1) (hn : D.nodesOk F = true)
    (hκ : κ ≤ 32) (he : D.entry = entry) {x i : ℕ} (hx : x < D.lay.n)
    (hP : PathHolds D.lay (OffHolds L fp entry code) x) {B : Check.Book} {ψ : Trie Sym}
    (h : D.factsAt x i = some (B, ψ)) : Check.BookHolds L fp B ∧ EnvHolds L fp ψ := by
  unfold LCert.factsAt at h
  rw [seqN_eq] at h
  exact factsFrom_holds hY hD hF henv hfp hn hκ he hx hP _ _ _ _ Check.BookHolds.nil EnvHolds.nil h

/-- **An offset that does not act** (`plainOk`), the run at it having passed what `Seen` says: it
holds, and the run falls through to the next offset with a step fewer. -/
theorem seen_plain (hY : D.lay.ok = true) (hD : D.LanesSpec code) (hF : F.pows.Ok)
    (henv : EnvHolds L fp (envOf F.env)) (hfp : F.fpOne = true → fp = 1) (hn : D.nodesOk F = true)
    (hf : Fetches guestProgram entry code) {b w k : ℕ} (hw : w < D.lay.n) (hp : D.plainOk w (D.lane w) = true)
    (hS : Seen D.lay (OffHolds L fp entry code) b w)
    (hk : SafeReached guestProgram L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k', k = k' + 1 ∧ Seen D.lay (OffHolds L fp entry code) b (w + 1) ∧
      SafeReached guestProgram L k' ⟨addressOfIndex (entry + (w + 1)), fp⟩ ∧ OffHolds L fp entry code w := by
  have hc := lane_code hD (hD.1 ▸ hw : w < code.length)
  unfold LCert.plainOk at hp
  have go : ∀ k', k = k' + 1 → OffHolds L fp entry code w →
      SafeReached guestProgram L k' ⟨addressOfIndex (entry + w + 1), fp⟩ →
      ∃ k', k = k' + 1 ∧ Seen D.lay (OffHolds L fp entry code) b (w + 1) ∧
        SafeReached guestProgram L k' ⟨addressOfIndex (entry + (w + 1)), fp⟩ ∧ OffHolds L fp entry code w :=
    fun k' hk' hh hs ↦ ⟨k', hk', hS.hop hY hh (hop_succ w), by rwa [← Nat.add_assoc], hh⟩
  generalize insOf (D.lane w) = ins at hc hp
  cases ins with
  | jump oc od of =>
    cases hb : D.nodeBy (laneZn (D.lane w)) w with
    | none => rw [hb] at hp; exact absurd hp Bool.false_ne_true
    | some r =>
      rw [hb] at hp
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hp
      obtain ⟨⟨ht, rfl⟩, hst⟩ := hp
      have h0 := nodeBy_cellIs hY hD hF henv hfp hn hw hS.1 hb ht
      rw [NodeRec.sym, hst] at h0
      obtain ⟨k', hk', hh, hs⟩ := step_zero hf hc h0 hk
      exact go k' hk' hh hs
  | _ =>
    obtain ⟨k', hk', hh, hs⟩ := step_plain hf hc rfl hk
    exact go k' hk' hh hs

/-- **A straight stretch**: the run falls through it, each offset holding, with as many steps fewer. -/
theorem seen_straight_holds (hY : D.lay.ok = true) (hD : D.LanesSpec code) (hF : F.pows.Ok)
    (henv : EnvHolds L fp (envOf F.env)) (hfp : F.fpOne = true → fp = 1) (hn : D.nodesOk F = true)
    (hf : Fetches guestProgram entry code) {b o z k : ℕ} (hz : o ≤ z) (hs : Straight D o z)
    (hS : Seen D.lay (OffHolds L fp entry code) b o)
    (hk : SafeReached guestProgram L k ⟨addressOfIndex (entry + o), fp⟩) :
    ∃ k', k' ≤ k ∧ Seen D.lay (OffHolds L fp entry code) b z ∧
      SafeReached guestProgram L k' ⟨addressOfIndex (entry + z), fp⟩ ∧
      ∀ y, o ≤ y → y < z → OffHolds L fp entry code y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hz
  have key : ∀ m ≤ n, ∃ k' ≤ k, Seen D.lay (OffHolds L fp entry code) b (o + m) ∧
      SafeReached guestProgram L k' ⟨addressOfIndex (entry + (o + m)), fp⟩ ∧
      ∀ y, o ≤ y → y < o + m → OffHolds L fp entry code y := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨k, le_rfl, hS, hk, fun y h1 h2 ↦ absurd h2 (by omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨k1, hk1, hS1, hs1, hh1⟩ := ih (by omega)
      obtain ⟨hy, hp⟩ := hs (o + m) (by omega) (by omega)
      obtain ⟨k2, rfl, hS2, hs2, hh2⟩ := seen_plain hY hD hF henv hfp hn hf hy hp hS1 hs1
      refine ⟨k2, by omega, hS2, hs2, fun y h1 h2 ↦ ?_⟩
      by_cases hy' : y < o + m
      · exact hh1 y h1 hy'
      · obtain rfl : y = o + m := by omega
        exact hh2
  exact key n le_rfl

theorem seen_straight (hY : D.lay.ok = true) (hD : D.LanesSpec code) (hF : F.pows.Ok)
    (henv : EnvHolds L fp (envOf F.env)) (hfp : F.fpOne = true → fp = 1) (hn : D.nodesOk F = true)
    (hf : Fetches guestProgram entry code) {b o z k : ℕ} (hz : o ≤ z) (hs : Straight D o z)
    (hS : Seen D.lay (OffHolds L fp entry code) b o)
    (hk : SafeReached guestProgram L k ⟨addressOfIndex (entry + o), fp⟩) :
    ∃ k', k' ≤ k ∧ Seen D.lay (OffHolds L fp entry code) b z ∧
      SafeReached guestProgram L k' ⟨addressOfIndex (entry + z), fp⟩ :=
  let ⟨k', h1, h2, h3, _⟩ := seen_straight_holds hY hD hF henv hfp hn hf hz hs hS hk
  ⟨k', h1, h2, h3⟩

end Nodes

end

end LeanVM.Guest.Local
