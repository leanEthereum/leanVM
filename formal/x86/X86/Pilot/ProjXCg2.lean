module

public import X86.Pilot.ProjXCg

/-!
# `Terms::project`'s task semantics from `New_call_35`: the model's values alike

Under `Cg c c0`: `sequences.block`'s words (`e_blk`, below 64), `feed` on states alike (`PEq`: the last block's 64
words, `q`, the runs' tags, folds, sums and the mass's two words), `finish`, and `V35` (`e_V35`).
-/

namespace X86.Pilot.ProjX

open X86 X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35TurnBlkDefs X86.Pilot.NC35TurnBlkCall X86.Pilot.NC35TurnBlkXat
open X86.Pilot.XmulXAt (hAt xAt)
open X86.Pilot.XmulXAtF128 (hAt2 xAt2)

@[expose] public section

/-! ## States alike -/

/-- Two runs alike: tag, fold and sums, and the mass's two words. -/
structure RunEq (R1 R2 : Run) : Prop where
  tag : R1.tag = R2.tag
  fold : R1.fold = R2.fold
  m0 : R1.mass 0 = R2.mass 0
  m1 : R1.mass 1 = R2.mass 1
  sig : R1.sig = R2.sig

/-- The last blocks alike: both absent, or their 64 words. -/
def LEq : Option (Nat → BitVec 64) → Option (Nat → BitVec 64) → Prop
  | none, none => True
  | some f, some g => ∀ x < 64, f x = g x
  | _, _ => False

structure PEq (s1 s2 : PSt) : Prop where
  last : LEq s1.last s2.last
  q : s1.q = s2.q
  run : ∀ b, RunEq (s1.run b) (s2.run b)

theorem RunEq.rfl' (R : Run) : RunEq R R := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem endRun_eq {R1 R2 : Run} (h : RunEq R1 R2) : R1.endRun = R2.endRun := by
  unfold Run.endRun prodJ
  rw [h.tag, h.fold, h.m0, h.m1, h.sig]

theorem same_eq {s1 s2 : PSt} (hs : PEq s1 s2) {w1 w2 : Nat → BitVec 64} (hw : ∀ x < 64, w1 x = w2 x) :
    s1.same w1 = s2.same w2 := by
  obtain ⟨hl, -, -⟩ := hs
  unfold PSt.same
  revert hl
  generalize s1.last = l1
  generalize s2.last = l2
  intro hl
  cases l1 <;> cases l2
  · rfl
  · exact (hl : False).elim
  · exact (hl : False).elim
  · exact all_ext fun x hx => by
      have hx' := List.mem_range.mp hx
      simp only [hl x hx', hw x hx']

theorem feed_eq' (m : MachineData) (t hh : Nat) (w : Nat → BitVec 64) (st : PSt) :
    st.feed m t hh w = PSt.mk (if st.same w then st.last else some w)
      ((List.range (paN m)).foldl (qStep m t hh w (st.same w)) st.q)
      (fun b => if b < rgN m then rStep m hh w b (if st.same w then st.run b else (st.endRuns m).run b)
        else (if st.same w then st.run b else (st.endRuns m).run b)) := by
  unfold PSt.feed
  cases st.same w <;> rfl

/-! ## The pure parts -/

theorem colByte_lt (w : Nat → BitVec 64) (n j : Nat) : colByte w n j < 256 := bsum_lt _ 8

theorem colByte_w {w1 w2 : Nat → BitVec 64} (hw : ∀ x < 64, w1 x = w2 x) (n : Nat) {j : Nat} (hj : j < 8) :
    colByte w1 n j = colByte w2 n j := by
  unfold colByte
  exact bsum_ext fun k hk => by
    rw [hw (8 * j + k) (by omega)]

theorem foldW_w (d : DataMem) (tb : BitVec 64) {w1 w2 : Nat → BitVec 64} (hw : ∀ x < 64, w1 x = w2 x) :
    foldW d tb w1 = foldW d tb w2 := by
  funext i
  unfold foldW
  exact xs_ext fun j hj => by
    rw [colByte_w hw (i / 2) hj]

theorem dotBlock_eq {pi1 pi2 w1 w2 : Nat → BitVec 64} (hp : ∀ x < 128, pi1 x = pi2 x)
    (hw : ∀ x < 64, w1 x = w2 x) {cc : Nat} (hc : cc < 2) : dotBlock pi1 w1 cc = dotBlock pi2 w2 cc := by
  unfold dotBlock
  dsimp only
  have e : (xs128 64 fun x => BitVec.clmul (pi1 (2 * x + cc)) (w1 x)) =
      xs128 64 fun x => BitVec.clmul (pi2 (2 * x + cc)) (w2 x) :=
    xs128_ext fun x hx => by
      rw [hp (2 * x + cc) (by omega), hw x hx]
  rw [e]

theorem dotW_ext {g} {a a' b : Nat → BitVec 64} {n cc : Nat} (ha : ∀ i < 2 * n, a i = a' i) :
    dotW g a b n cc = dotW g a' b n cc := by
  unfold dotW
  split
  · rfl
  · dsimp only
    refine congr (congrArg HXor.hXor (congr (congrArg ReduceMap.red64 ?_) ?_)) ?_
    · exact xs_ext fun t ht => xs_ext fun e he => by
        rw [ha (2 * (8 * t + e)) (by omega), ha (2 * (8 * t + e) + 1) (by omega)]
    · exact xs_ext fun t ht => xs_ext fun e he => by
        rw [ha (2 * (8 * t + e)) (by omega), ha (2 * (8 * t + e) + 1) (by omega)]
    · exact xs_ext fun i hi => by
        rw [ha (2 * (8 * (n / 8) + i)) (by omega), ha (2 * (8 * (n / 8) + i) + 1) (by omega)]

section
variable [XHost] {c c0 : MachineData} (h : Cg c c0)
include h

/-! ## `sequences.block` -/

theorem hAt_sl {o : Ob} (ho : Ob.ok c0 o) (hf : far o = true) {P : BitVec 64} {len : Nat}
    (hs : Sl c0 o 8 P len) (k : Nat) : hAt c.dmem P len k = hAt c0.dmem P len k := by
  unfold hAt
  split
  · rename_i hk
    rcases hs with ⟨-, rfl⟩ | ⟨a, rfl, ha, -⟩
    · exact absurd hk (Nat.not_lt_zero _)
    · rw [← add_ofNat_add]
      exact h.wd ho hf (by omega)
  · rfl

theorem hAt2_sl {o : Ob} (ho : Ob.ok c0 o) (hf : far o = true) {P : BitVec 64} {len : Nat}
    (hs : Sl c0 o 16 P len) (k : Nat) : hAt2 c.dmem P len k = hAt2 c0.dmem P len k := by
  unfold hAt2
  split
  · rename_i hk
    rcases hs with ⟨-, rfl⟩ | ⟨a, rfl, ha, -⟩
    · exact absurd hk (Nat.not_lt_zero _)
    · rw [← add_ofNat_add, ← add_ofNat_add, h.wd ho hf (k := 16 * a + 16 * k) (by omega),
        h.wd ho hf (k := 16 * a + (16 * k + 8)) (by omega)]
  · rfl

theorem e_qd (t : Nat) : qd c t = qd c0 t := by unfold qd; rw [e_seqOf h, e_sW h]
theorem e_qr (t : Nat) : qr c t = qr c0 t := by unfold qr; rw [e_seqOf h, e_sW h]

theorem e_lN (t : Nat) : lN c t = lN c0 t := by
  unfold lN lL
  rw [e_qd h, e_qr h, e_sqA h (o := 8) (by omega), e_sqA h (o := 24) (by omega)]

theorem e_lP (t : Nat) : lP c t = lP c0 t := by
  unfold lP lL
  rw [e_qd h, e_qr h, e_sqA h (o := 8) (by omega), e_sqA h (o := 16) (by omega), e_sqA h (o := 24) (by omega)]

theorem e_sN (t : Nat) : sN c t = sN c0 t := by
  unfold sN sl
  rw [e_qd h, e_sqA h (o := 8) (by omega), e_sqA h (o := 24) (by omega)]

theorem e_sP (t : Nat) : sP c t = sP c0 t := by
  unfold sP sl
  rw [e_qd h, e_sqA h (o := 8) (by omega), e_sqA h (o := 16) (by omega), e_sqA h (o := 24) (by omega)]

theorem e_fN (h2 : sqT c0 = 2) (t : Nat) : fN c t = fN c0 t := by
  unfold fN sl
  rw [e_qd h, e_fd h h2 (o := 16) (by omega), e_fd h h2 (o := 32) (by omega)]

theorem e_fP (h2 : sqT c0 = 2) (t : Nat) : fP c t = fP c0 t := by
  unfold fP sl
  rw [e_qd h, e_fd h h2 (o := 8) (by omega), e_fd h h2 (o := 16) (by omega), e_fd h h2 (o := 32) (by omega)]

/-- **A block's 64 words** are `c0`'s. -/
theorem e_blk (t hh : Nat) {x : Nat} (hx : x < 64) : blk c t hh x = blk c0 t hh x := by
  rcases h.tg with h0 | h1 | h2
  · rw [blk_l ((e_sqT h).trans h0), blk_l h0, e_lN h, e_lP h]
    split
    · rename_i hcnd
      unfold lN at hcnd
      unfold lP
      cases hb : rowBad (lL c0 t) (sqA c0 8) (sqA c0 24)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcnd ⊢
        have := row_in hb
        rw [row_addr8]
        exact h.wd (o := .sdat) (by show sqT c0 ≠ 2; rw [h0]; decide) rfl
          (by show 8 * ((lL c0 t * sqA c0 8).toNat + (64 * hh + x)) + 8 ≤ 8 * (sqA c0 24).toNat; omega)
      · simp [hb] at hcnd
    · rfl
  · rw [blk_s ((e_sqT h).trans h1), blk_s h1, e_sP h, e_sN h]
    exact xAt_congr (hAt_sl h (o := .sdat) (by show sqT c0 ≠ 2; rw [h1]; decide) rfl (sl_s (t := t) (h.xr.1 h1)))
      (fun j hj => h.wd (o := .xc) trivial rfl (by show 1024 + 8 * j + 8 ≤ 1536; omega)) _
  · rw [blk_f ((e_sqT h).trans h2), blk_f h2, e_qr h, e_fP h h2, e_fN h h2,
      xAt2_congr (T := XmulXAt.T) (hAt2_sl h (o := .coefs) h2 rfl (sl_f (t := t) (h.xr.2 h2)))
        (fun j hj => h.wd (o := .xc) trivial rfl (by show 1024 + 8 * j + 8 ≤ 1536; omega))]

/-! ## `feed` -/

theorem e_foldW {b : Nat} (hb : b < rgN c0) (w : Nat → BitVec 64) :
    foldW c.dmem (tbP c b) w = foldW c0.dmem (tbP c0 b) w := by
  funext i
  unfold foldW
  rw [e_tbP h hb]
  exact xs_ext fun j hj => by
    have := colByte_lt w (i / 2) j
    have : i % 2 < 2 := Nat.mod_lt _ (by decide)
    exact h.wd (o := .tbl b) hb rfl
      (by show 4096 * j + 16 * colByte w (i / 2) j + 8 * (i % 2) + 8 ≤ 32768; omega)

theorem e_active {p : Nat} (hp : p < paN c0) (hh : Nat) : active c p hh = active c0 p hh := by
  unfold active
  rw [e_pcN h hp]
  exact any_ext fun i hi => by
    have hi' := List.mem_range.mp hi
    have hcl := h.hp p hp i hi'
    rw [e_pcl h hp hi', e_cS h hcl, e_cE h hcl]

theorem e_qStep {t hh p : Nat} (hp : p < paN c0) {w1 w2 : Nat → BitVec 64} (hw : ∀ x < 64, w1 x = w2 x)
    (sm : Bool) (q : Nat → BitVec 64) : qStep c t hh w1 sm q p = qStep c0 t hh w2 sm q p := by
  unfold qStep
  simp only [e_active h hp, e_bL h, e_bS h]
  split
  · apply upd2_ext <;> split <;> first | exact dotBlock_eq (fun x hx => e_piW h hp hx) hw (by decide) | rfl
  · rfl

theorem e_rStep {b hh : Nat} (hb : b < rgN c0) (hh' : hh < ehN c0 b) {w1 w2 : Nat → BitVec 64}
    (hw : ∀ x < 64, w1 x = w2 x) {R1 R2 : Run} (hR : RunEq R1 R2) :
    RunEq (rStep c hh w1 b R1) (rStep c0 hh w2 b R2) := by
  unfold rStep
  rw [e_ehW h hb hh' (cc := 0) (by omega), e_ehW h hb hh' (cc := 1) (by omega)]
  split
  · exact hR
  · refine ⟨rfl, ?_, ?_, ?_, hR.sig⟩
    · show (if R1.tag then R1.fold else foldW c.dmem (tbP c b) w1) =
        (if R2.tag then R2.fold else foldW c0.dmem (tbP c0 b) w2)
      rw [hR.tag, hR.fold, e_foldW h hb, foldW_w _ _ hw]
    · show R1.mass 0 ^^^ ehW c b hh 0 = R2.mass 0 ^^^ ehW c0 b hh 0
      rw [hR.m0, e_ehW h hb hh' (by omega)]
    · show R1.mass 1 ^^^ ehW c b hh 1 = R2.mass 1 ^^^ ehW c0 b hh 1
      rw [hR.m1, e_ehW h hb hh' (by omega)]

theorem e_feed {t hh : Nat} (hh' : hh < (nbW c0).toNat) {w1 w2 : Nat → BitVec 64} (hw : ∀ x < 64, w1 x = w2 x)
    {s1 s2 : PSt} (hs : PEq s1 s2) : PEq (s1.feed c t hh w1) (s2.feed c0 t hh w2) := by
  have hsm := same_eq hs hw
  have hX : ∀ b, RunEq (if s1.same w1 then s1.run b else (s1.endRuns c).run b)
      (if s2.same w2 then s2.run b else (s2.endRuns c0).run b) := fun b => by
    rw [hsm]
    split
    · exact hs.run b
    · show RunEq (if b < rgN c then (s1.run b).endRun else s1.run b)
        (if b < rgN c0 then (s2.run b).endRun else s2.run b)
      rw [e_rgN h]
      split
      · rw [endRun_eq (hs.run b)]
        exact RunEq.rfl' _
      · exact hs.run b
  rw [feed_eq', feed_eq', hsm]
  refine ⟨?_, ?_, fun b => ?_⟩
  · show LEq (if s2.same w2 then s1.last else some w1) (if s2.same w2 then s2.last else some w2)
    split
    · exact hs.last
    · exact hw
  · show List.foldl _ s1.q _ = List.foldl _ s2.q _
    rw [e_paN h, hs.q]
    exact foldl_ext (fun q p hp => e_qStep h (List.mem_range.mp hp) hw _ _) _
  · have hXb := hX b
    rw [hsm] at hXb
    show RunEq (if b < rgN c then _ else _) (if b < rgN c0 then _ else _)
    rw [e_rgN h]
    split
    · rename_i hb
      exact e_rStep h hb (Nat.lt_of_lt_of_le hh' (h.he b hb)) hw hXb
    · exact hXb

theorem e_psAt (t : Nat) : ∀ n, n ≤ bL c0 t → PEq (psAt c t n) (psAt c0 t n)
  | 0, _ => ⟨trivial, rfl, fun _ => RunEq.rfl' _⟩
  | n + 1, hn => by
    simp only [psAt]
    rw [e_bS h]
    have hlt : bS c0 t + n < (nbW c0).toNat := by
      unfold bL bE at hn
      omega
    exact e_feed h hlt (fun x hx => e_blk h t _ hx) (e_psAt t n (by omega))

/-! ## `finish` -/

theorem e_word128 : word128 c.dmem FieldMul.tableAddr = word128 c0.dmem FieldMul.tableAddr :=
  word128_congr fun i hi => h.ob .ft trivial rfl i hi

theorem e_rowClaims (t : Nat) (q : Nat → BitVec 64) : rowClaims c t q = rowClaims c0 t q := by
  unfold rowClaims
  rw [e_paN h]
  apply foldl_ext
  intro row p hp
  have hp' := List.mem_range.mp hp
  dsimp only
  rw [e_pcN h hp']
  apply foldl_ext
  intro row i hi
  have hi' := List.mem_range.mp hi
  have hcl := h.hp p hp' i hi'
  have hgm := h.hg _ hcl
  rw [e_pcl h hp' hi', e_cS h hcl, e_cE h hcl, e_bS h, e_bE h, e_bL h, e_word128 h, e_gamP h hcl]
  split
  · rename_i hlt
    apply upd2_ext <;> exact dotW_ext fun a ha => by
      unfold ew
      exact h.wd (o := .gamma _) hcl rfl (by
        have := Nat.min_le_left (cE c0 (pcl c0 p i)) (bE c0 t)
        show 16 * max (cS c0 (pcl c0 p i)) (bS c0 t) + 8 * a + 8 ≤ 16 * gamN c0 (pcl c0 p i)
        omega)
  · rfl

theorem e_rowRings {r1 r2 : Nat → Run} (hr : ∀ b < rgN c0, r1 b = r2 b) (row : Nat → BitVec 64) :
    rowRings c r1 row = rowRings c0 r2 row := by
  unfold rowRings
  rw [e_rgN h]
  apply foldl_ext
  intro row b hb
  have hb' := List.mem_range.mp hb
  rw [e_fst h hb', e_nT h, hr b hb']

theorem e_finish (t : Nat) {s1 s2 : PSt} (hs : PEq s1 s2) : finish c t s1 = finish c0 t s2 := by
  unfold finish
  have hq : (s1.endRuns c).q = (s2.endRuns c0).q := hs.q
  have hr : ∀ b < rgN c0, (s1.endRuns c).run b = (s2.endRuns c0).run b := fun b hb => by
    show (if b < rgN c then (s1.run b).endRun else s1.run b) = (if b < rgN c0 then (s2.run b).endRun else s2.run b)
    rw [e_rgN h]
    simp only [hb, ↓reduceIte]
    exact endRun_eq (hs.run b)
  rw [hq, e_rowClaims h t, e_rowRings h hr]

/-- **The task's values** are `c0`'s. -/
theorem e_V35 (t i : Nat) : V35 c t i = V35 c0 t i := by
  unfold V35
  rw [e_bL h, e_finish h t (e_psAt h t _ (Nat.le_refl _))]

end

end

end X86.Pilot.ProjX
