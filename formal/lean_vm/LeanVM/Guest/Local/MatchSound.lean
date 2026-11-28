/-
  LeanVM.Guest.Local.MatchSound

  A `match`'s transfer on the machine's run: the table jump through the slot the selector picks
  into its arm, and the arms' join.
-/

module

public import LeanVM.Guest.Local.RunSound

/-!
# Matches

A `match` on `v` jumps through a cell `t` a `DEREF *(fp[cell v]·g^base) = fp[t]` loaded from the
jump table: the selector `g^e` picks slot `base + e`, which holds the entry of arm `e`'s block
(`table_load`, the jump table holding). So the run lands at the start of the arm the selector
picks (`Pick`, `pick_of`), and an arm's landing or finish is the block's (`join_ok`). What the
local check does not test yet, the table, the selector's bound, the arms' blocks and the join, is
`MatchObl`.
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Core LeanVM.Guest.Check

public section

variable {κ : ℕ} {L : MemoryImage κ} {fp : K}

/-- **A table load**: `DEREF *(fp[s]·g^base) = fp[t]` with `fp[s] = g^e`, the jump table holding
`g^a` at slot `base + e`, leaves `g^a` in `fp[t]`. -/
theorem table_load {G : Glob} (hjt : JTHolds G L) {pc s base t e a : ℕ}
    (h : Guest.Holds L pc fp (.deref s base t .cell)) (hs : CellIs L fp s (.gp e))
    (hslot : G.jt.get (base + e) = some a) : CellIs L fp t (.gp a) := by
  obtain ⟨p, v3, hp, -, h3, h4⟩ := h
  unfold CellIs at hs ⊢
  obtain rfl := Option.some.inj (hp.symm.trans hs)
  have := hjt _ _ hslot
  rw [Sym.val, limb_ofK0, addressOfIndex, addressOfIndex, ← pow_add, Nat.add_comm, ← addressOfIndex] at h4
  rw [h3, Sym.val]
  exact congrArg some (Option.some.inj (h4.symm.trans this))

/-- The position of arm `e` of the arms `bs` starting at `a`. -/
def armPos (a : ℕ) (bs : List (List Stmt)) (e : ℕ) : ℕ := a + sizeA (bs.take e)

/-- **The arm the selector picks**: the run at arm `e`'s start, the selector `g^(j + e)`. -/
theorem pick_of {σ : Val} {R : Ctx → ℕ → List Stmt → Prop} {t : ℕ} {x : V} :
    ∀ (bs : List (List Stmt)) (j a e : ℕ) (he : e < bs.length), σ x = ofK (addressOfIndex (j + e)) →
      R ⟨armPos a bs e + sizeL bs[e], t, armPos a bs e⟩ (armPos a bs e) bs[e] → Pick σ R t x j a bs
  | [], _, _, _, he, _, _ => absurd he (Nat.not_lt_zero _)
  | b :: bs, j, a, 0, _, hx, hR => .inl ⟨by simpa using hx, by simpa [armPos, sizeA] using hR⟩
  | b :: bs, j, a, e + 1, he, hx, hR => .inr (pick_of bs (j + 1) (a + sizeL b) e (by simpa using he)
      (by rw [show j + 1 + e = j + (e + 1) by omega]; exact hx)
      (by
        have : armPos a (b :: bs) (e + 1) = armPos (a + sizeL b) bs e := by
          simp only [armPos, List.take_succ_cons, sizeA]; omega
        simpa [this] using hR))

variable {D : LCert} {code : List OffsetInstruction} {entry Kb : ℕ} {P : Spots} {C : Cert}

/-- **What a `match`'s transfer needs beyond its check**, at position `q` (record `y`, anchor `x`
a `JUMP` on its block's path through a cell `t` in this frame, its condition a power of `g`): each
arm `e` a block of the `match`'s, of the arm's context, inside the block after the anchor (a
hop), the jump table's slot `base + e` its start, and its run ahead from there; once the run
reached the anchor, the jump table holding, the selector `g^e` of an arm and the table load
`DEREF *(fp[cell v]·g^base) = fp[t]` having run; the block's run ahead from the join `ρ`, and the
arms (`ArmsOk`). -/
def MatchObl (D : LCert) (code : List OffsetInstruction) (P : Spots) {κ : ℕ} (G : Glob) (L : MemoryImage κ)
    (fp : K) (entry i : ℕ) (c : Ctx) (q : ℕ) (v : V) (arms : List (List Stmt)) (rest : List Stmt) : Prop :=
  let y := D.recAt q
  let x := sAnchor y
  ∃ oc t of base ρ, D.anchorJump x (sBlk y) = some (oc, t, of) ∧
    (∀ e (he : e < arms.length), ∃ be, be < D.lay.nb ∧
      (D.lay.blk be).ctx = ⟨armPos (q + 1) arms e + sizeL arms[e], q, armPos (q + 1) arms e⟩ ∧
      (D.lay.blk be).par = sBlk y ∧ G.jt.get (base + e) = some (entry + (D.lay.blk be).cs) ∧
      Layout.Hop D.lay x (D.lay.blk be).cs ∧ Ahead D code P i be (armPos (q + 1) arms e) arms[e] (D.lay.blk be).cs) ∧
    (PathHolds D.lay (OffHolds L fp entry code) x → JTHolds G L ∧ (∃ e0, CellIs L fp oc (.gp e0)) ∧
      CellIs L fp of (.fpg 0) ∧ (∃ e < arms.length, CellIs L fp (D.cellAt v) (.gp e)) ∧
      ∃ pc, Guest.Holds L pc fp (.deref (D.cellAt v) base t .cell)) ∧
    Ahead D code P i (sBlk y) (q + 1 + sizeA arms) rest ρ ∧ ArmsOk D P i c q x (sBlk y) ρ

/-- **A `match`'s transfer**: the run goes straight to its anchor and through the table into the
arm its selector picks; an arm's landing or finish is the block's. -/
theorem match_ok (B : Base D code L fp entry C.facts) (hinj : CtxInj D)
    (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {G : Glob} {CR : CallRel} {kret : List E → Prop}
    {i e q : ℕ} {c : Ctx} {rest : List Stmt} {v : V} {arms : List (List Stmt)}
    (hat : AtL (bodyCtx P.body) 0 P.body q (.match_ v arms) c) (hchk : D.Chk C.facts q c (.match_ v arms))
    (hob : MatchObl D code P G L fp entry i c q v arms rest) :
    StmtOk CR L.read (valG L fp C) kret (RunR D code P L fp entry Kb i) (FinR D code P L fp entry i) c e q rest
      (.match_ v arms) := by
  obtain ⟨st, hg, hsc, hsb, -⟩ := hchk
  obtain ⟨oc, t, of, base, ρ, hjx, harms, hfacts, hA, hjoin⟩ := hob
  have hxn := anchorJump_lt hjx
  obtain ⟨hw, rr, hrr, hrb⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx
  have hcsx : (D.lay.blk st.b).cs ≤ sAnchor (D.recAt q) := by
    have := (Layout.run_range B.lay hrr).1; rw [hrb, ← hsb] at this; exact this
  rw [← hsb] at hA hjoin
  refine ⟨fun hR ↦ ?_, join_ok B hg.1 (hg.2.1.trans hsc) hcsx hjoin hA⟩
  obtain ⟨b, o, k, hb, hcb, hS, hkb, hk, hstop⟩ := hR
  obtain rfl := blk_eq hinj hg hat hsc hb hcb
  have hstop' : o ≤ D.anchorAt q ∧ Straight code o (D.anchorAt q) := hstop
  obtain ⟨k', hk', hSx, hkx⟩ := seen_straight B.lay B.fetch hstop'.1 hstop'.2 hS hk
  obtain ⟨hjt, ⟨e0, hc⟩, hf, ⟨e, he, hsel⟩, pc, hload⟩ := hfacts hSx.1
  obtain ⟨be, hbe, hctx, hpar, hslot, hhop, hAe⟩ := harms e he
  have ht := table_load hjt hload hsel hslot
  obtain ⟨k1, d, f, rfl, hO, hd, hf', -, -, hs⟩ := step_taken B.fetch hw hc (gp_ne_zero e0 fp) hkx
  have hr := regs_next (t := (D.lay.blk be).cs) ht hf hd hf'
  simp only [Exec.Kind.Regs] at hr
  rw [hr] at hs
  have hSe : Seen D.lay (OffHolds L fp entry code) be (D.lay.blk be).cs :=
    Seen.enter B.lay hbe (by rw [hpar, ← hsb]; exact hSx.hop B.lay hO hhop)
  have hσ : valG L fp C v = ofK (addressOfIndex (0 + e)) := by
    unfold CellIs at hsel
    rw [Nat.zero_add, ← val_eq_valG (L := L) (fp := fp) hcells]
    simp only [wd, hsel, Option.getD_some, Sym.val]
  exact pick_of arms 0 (q + 1) e he hσ (ahead_go B hbe hctx hSe (by omega) hs hAe)

end

end LeanVM.Guest.Local
