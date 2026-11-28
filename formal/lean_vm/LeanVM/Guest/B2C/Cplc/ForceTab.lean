/-
  LeanVM.Guest.B2C.Cplc.ForceTab

  The table reads and the next frame a taken block cites are in force, and with them every fact a
  lane of a taken block cites (`inForce`).
-/

module

public import LeanVM.Guest.B2C.Cplc.ForceCall
public import LeanVM.Guest.B2C.Cplc.SkelBr

/-!
# Table reads, the next frame, and the facts in force

A selector the skeleton names at a state of a taken block is a value the path names
(`named_of_sel`: the naming statement runs, `NmOk`, and selector indices are unique). A table read
in scope (`force_tab`) is a `match`'s through its own table, whose target cell holds the slot's
word of the arm its selector picks (`Slots`, `FrameHolds.arm`), or a dispatch's, whose target cell
holds the picked callee's entry, its table slot's (`FrameHolds.site`, `tcOkS`). A chained table
read in scope (`force_chain`) is a taken arm's, whose target cell holds the slot's word of the next
selector (`FrameHolds.chain`). A loop helper's next frame (`force_nx`) is its last call's, the tail
call, whose header, arguments and self cells `FrameHolds.kid` gives.
-/

namespace LeanVM.Guest.B2C.Cplc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Memory
open LeanVM.Guest.Check

@[expose] public section

/-- **What the facts in force on function `j`'s instance rest on**: the walked body, the instance
(`FrameHolds`, `KidsRun`, the path), the jump table, and the function's checks and pins. -/
structure ForceH {κ : ℕ} (L : MemoryImage κ) (X : SX) (j fp : ℕ) (σ : Val) (es : List Ev) (vs : List V)
    (kfps : List ℕ) (hdr : E × E) (ck : List (Opcode → ℕ)) : Prop where
  walked : Walked X (coreOf j).body
  layout : X.D.L.ok = true
  frame : FrameHolds L j fp σ es vs kfps hdr
  kids : KidsRun L σ es kfps ck
  path : walk σ (coreOf j).body = .ret es vs
  hev : ∀ e ∈ es, e.Holds L.read σ
  jt : JTHolds glob L
  tab : ∀ q ∈ Memory.tableCells, L.read (addressOfIndex q.1) = some q.2
  pins : Pins X j
  pin : pinOk X = true
  tabs : tabsOk X = true
  vc : vcOk X.vc (certOf j).locs = true
  last : lastOkS (coreOf j).body = true
  params : ((coreOf j).params == (List.range (coreOf j).params.length).map V.n) = true
  j1 : 1 ≤ j
  jn : j < nFns

variable {κ : ℕ} {L : MemoryImage κ} {X : SX} {j fp : ℕ} {σ : Val} {es : List Ev} {vs : List V} {kfps : List ℕ}
  {hdr : E × E} {ck : List (Opcode → ℕ)}

/-! ## Selectors named -/

theorem taken_up {body : List Stmt} (hW : Walked X body) {b B : ℕ} (h : Up X.D.L b B)
    (hB : Taken X.D.L σ body B) : Taken X.D.L σ body b := by
  revert hB
  induction h with
  | refl => exact id
  | par h0 _ ih => exact fun hB ↦ ih (hW.taken_par hB h0)

theorem ForceH.ns (H : ForceH L X j fp σ es vs kfps hdr ck) : walk σ (coreOf j).body ≠ .stuck := by
  rw [H.path]; exact Out.noConfusion

/-- A statement of a taken block runs: its event is the path's. -/
theorem ForceH.runs (H : ForceH L X j fp σ es vs kfps hdr ck) {b q : ℕ} {s : Stmt}
    (hb : Taken X.D.L σ (coreOf j).body b)
    (hq : Local.AtL (bodyCtx (Local.sizeL (coreOf j).body)) 0 (coreOf j).body q s (X.D.L.blk b).ctx) :
    Local.RunsL σ 0 (coreOf j).body q :=
  Taken.runs H.walked (fine_of_lastOkS H.last) H.path hb hq

theorem pick_at {x : V} {args rets : List V} : ∀ (fs : List String) (j0 : ℕ), pick σ x args rets j0 fs ≠ .stuck →
    ∃ k, ∃ hk : k < fs.length, σ x = ofK (addressOfIndex (j0 + k)) ∧
      pick σ x args rets j0 fs = .fall [.call fs[k] args rets]
  | [], _, h => absurd rfl h
  | g :: fs, j0, h => by
    unfold pick at h ⊢
    by_cases hx : σ x = ofK (addressOfIndex j0)
    · exact ⟨0, by simp, by simpa using hx, by simp [hx]⟩
    · simp only [hx, ↓reduceIte] at h ⊢
      obtain ⟨k, hk, hk', he⟩ := pick_at fs (j0 + 1) h
      exact ⟨k + 1, by simpa using hk, by rw [hk']; congr 2; omega, by simpa using he⟩

theorem walkArms_pick {x : V} : ∀ (arms : List (List Stmt)) (j0 : ℕ), walkArms σ x j0 arms ≠ .stuck →
    ∃ k < arms.length, σ x = ofK (addressOfIndex (j0 + k))
  | [], _, h => absurd (by unfold walkArms; rfl) h
  | a :: as, j0, h => by
    unfold walkArms at h
    by_cases hx : σ x = ofK (addressOfIndex j0)
    · exact ⟨0, by simp, by simpa using hx⟩
    · simp only [hx, ↓reduceIte] at h
      obtain ⟨k, hk, hk'⟩ := walkArms_pick as (j0 + 1) h
      exact ⟨k + 1, by simpa using hk, by rw [hk']; congr 2; omega⟩

/-- **A value a statement of a taken block names is named on the path.** -/
theorem ForceH.named (H : ForceH L X j fp σ es vs kfps hdr ck) {b q : ℕ} {s : Stmt} {u : V}
    (hb : Taken X.D.L σ (coreOf j).body b)
    (hq : Local.AtL (bodyCtx (Local.sizeL (coreOf j).body)) 0 (coreOf j).body q s (X.D.L.blk b).ctx)
    (hn : Names s u) : u ∈ namedOf (coreOf j).params es vs := by
  have hr := H.runs hb hq
  cases s with
  | atom a => exact uses_named (ev_in hq hr H.path (e := .atom a) fun _ ↦ List.mem_singleton_self _) hn
  | call f args rets =>
    exact uses_named (ev_in hq hr H.path (e := .call f args rets) fun _ ↦ List.mem_singleton_self _)
      (List.mem_append_right _ hn)
  | dispatch v fs args rets =>
    have hnot := ok_L hq hr H.ns
    rw [walk1] at hnot
    obtain ⟨g, -, hpk⟩ := pick_some fs 0 hnot
    exact uses_named (ev_in hq hr H.path (e := .call g args rets) fun _ ↦ by rw [walk1, hpk]; exact List.mem_singleton_self _)
      (List.mem_append_right _ hn)
  | _ => exact hn.elim

theorem v_n {v : V} (hp : v.path.isEmpty = true) (ht : v.tag = 0) : v = V.n v.idx := by
  obtain ⟨vp, vt, vi⟩ := v
  simp only [List.isEmpty_iff] at hp ht
  subst hp ht
  rfl

/-- **A selector the skeleton names at a state of a taken block is named on the path**: a
parameter, or the value of the naming statement (`NmOk`), the selector indices being unique. -/
theorem ForceH.named_sel (H : ForceH L X j fp σ es vs kfps hdr ck) {st : SkSt} (hN : NmOk X (coreOf j).body st)
    (hT : Taken X.D.L σ (coreOf j).body st.B) {v : V} (h : selOkS X st.nm v = true) :
    v ∈ namedOf (coreOf j).params es vs := by
  simp only [selOkS, natSeq_eq, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hp, ht⟩, h | ⟨hs0, hs⟩⟩ := h
  · have hpar : (coreOf j).params = (List.range (coreOf j).params.length).map V.n := beq_iff_eq.mp H.params
    unfold namedOf
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [hpar, v_n hp (Nat.eq_of_beq_eq_true ht)]
    exact List.mem_map_of_mem (List.mem_range.mpr (by rw [← H.pins.nargs]; exact Nat.blt_eq.mp h))
  · obtain ⟨b, q, s', u, hup, hq, hn, hu0, hut, hus⟩ := hN _ hs
    have hne : bits (vlane X.vc u.idx) 16 16 ≠ 0 := by
      rw [hus]; intro e; rw [e] at hs0; exact absurd hs0 (by decide)
    have hi := vcOk_sel_inj H.vc hus hne
    have hu : u = v := by
      rw [v_n (by simp [hu0]) hut, v_n hp (Nat.eq_of_beq_eq_true ht), hi]
    exact hu ▸ H.named (taken_up H.walked hup hT) hq hn

/-- A value the path names, at its cell in the frame, holds its word. -/
theorem ForceH.val_rd (H : ForceH L X j fp σ es vs kfps hdr ck) {v : V} (hv : v ∈ namedOf (coreOf j).params es vs)
    (hin : 2 ≤ vcell X v ∧ vcell X v < X.fs) : rd L fp (vcell X v) = some (σ v) := by
  have hc : vcell X v = cellJ j v := by unfold vcell; rw [vcOk_sound H.vc]; rfl
  rw [hc] at hin ⊢
  have := H.frame.val v hv hin.1 (by rw [← H.pins.fs]; exact hin.2)
  rw [gpow_addC] at this
  exact this

/-! ## Table reads -/

theorem tcOkS_spec {base na nr : ℕ} : ∀ (fs : List String) (k0 : ℕ), tcOkS X base na nr fs k0 = true →
    ∀ k (hk : k < fs.length), ∃ pc, X.G.jt.get (base + (k0 + k)) = some pc ∧ calleeOk X fs[k] na nr pc = true
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | f :: fs, k0, h, k, hk => by
    have e : tcOkS X base na nr (f :: fs) k0 = (Option.rec (motive := fun _ ↦ Bool) false
        (fun pc ↦ calleeOk X f na nr pc) (X.G.jt.get (base + k0)) && tcOkS X base na nr fs (k0 + 1)) := rfl
    rw [e, Bool.and_eq_true] at h
    cases k with
    | zero =>
      cases hg : X.G.jt.get (base + k0) with
      | none => rw [hg] at h; exact absurd h.1 Bool.false_ne_true
      | some pc => rw [hg] at h; exact ⟨pc, rfl, h.1⟩
    | succ k =>
      obtain ⟨pc, h1, h2⟩ := tcOkS_spec fs (k0 + 1) h.2 k (by simpa using hk)
      exact ⟨pc, by rw [← h1]; congr 2; omega, h2⟩

theorem jt_glob (hG : X.G = glob.restrict X.cs) {s : ℕ} {pc : ℕ} (h : X.G.jt.get s = some pc) :
    glob.jt.get s = some pc := by
  rw [hG, Glob.restrict_jt] at h; exact h

theorem read_slot (hjt : JTHolds glob L) {k b pc : ℕ} (h : glob.jt.get (b + k) = some pc) :
    L.read ((ofK (addressOfIndex k)).limb 0 * addressOfIndex b) = some (ofK (addressOfIndex pc)) := by
  rw [limb0, ← gpow_addC, Nat.add_comm]; exact hjt _ _ h

/-- **A table read in scope holds**: a `match`'s own or a dispatch's. -/
theorem force_tab (H : ForceH L X j fp σ es vs kfps hdr ck) {B : ℕ} (hB : Taken X.D.L σ (coreOf j).body B) (i : ℕ)
    (h : tabIn X.D B i ≠ 0) :
    TabHolds L fp (cTgt (tabIn X.D B i)) (cSel (tabIn X.D B i)) (cBase (tabIn X.D B i)) := by
  unfold tabIn at h ⊢
  simp only [natSeq_eq] at h ⊢
  generalize hx : gv Local.ctlW X.D.T.ctls i = x at h ⊢
  cases hc : ((Nat.beq (cKind x) ctlMatch || Nat.beq (cKind x) ctlDispatch) && anc X.D (cBlk x) B)
  · rw [hc] at h; simp only [Bool.cond_false] at h; exact absurd rfl h
  rw [hc] at h
  simp only [Bool.cond_true] at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hk, ha⟩ := hc
  have hkd : cKind x = ctlMatch ∨ cKind x = ctlDispatch := hk.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
  obtain ⟨q, s, c, st, hq, -, hcB, hN, hsl, hci, hna, st', hs⟩ := H.walked.ctl i (hx ▸ h)
  obtain ⟨-, hsk⟩ := ctlStep_spec hs
  subst hci
  have hTB : cBlk x = st.B → Taken X.D.L σ (coreOf j).body st.B := fun hb ↦ Taken.anc H.walked H.layout (hb ▸ ha) hB
  have hq' : cBlk x = st.B → Local.AtL (bodyCtx (Local.sizeL (coreOf j).body)) 0 (coreOf j).body q s
      (X.D.L.blk st.B).ctx := fun _ ↦ by rw [hcB]; exact hq
  have hbad : ∀ {kd : ℕ}, cKind x = kd → kd ≠ ctlMatch → kd ≠ ctlDispatch → False := fun e h1 h2 ↦ by
    rcases hkd with h | h <;> rw [e] at h
    · exact h1 h
    · exact h2 h
  cases s with
  | atom a => exact absurd rfl (hna a)
  | ite c0 z m =>
    obtain ⟨x', r, c1, hex, -⟩ := ite_spec hsk
    obtain ⟨-, hr, -, hk', -⟩ := exitAt_spec hex
    rw [hr, hx] at hk'; exact (hbad hk' (by decide) (by decide)).elim
  | call f args rets =>
    obtain ⟨x', r, c', hex, -⟩ := call_spec hsk
    obtain ⟨-, hr, -, hk', -⟩ := exitAt_spec hex
    rw [hr, hx] at hk'; exact (hbad hk' (by decide) (by decide)).elim
  | ret rs =>
    obtain ⟨x', r, c0, hex, -⟩ := ret_spec hsk
    obtain ⟨-, hr, -, hk', -⟩ := exitAt_spec hex
    rw [hr, hx] at hk'; exact (hbad hk' (by decide) (by decide)).elim
  | callIf cv f args =>
    by_cases ht : cKind (gv Local.ctlW X.D.T.ctls st.ci) = ctlTail
    · rw [hx] at ht; exact (hbad ht (by decide) (by decide)).elim
    · obtain ⟨x', r, c1, c2, hex, -⟩ := callIf_spec hsk ht
      obtain ⟨-, hr, -, hk', -⟩ := exitAt_spec hex
      rw [hr, hx] at hk'; exact (hbad hk' (by decide) (by decide)).elim
  | match_ v arms =>
    obtain ⟨hpe, htg, hsel, -, ct, chn, -, h' | ⟨hch, x0, r, c0, hex, -, hcs, hin, harm, -⟩⟩ := match_spec hsk
    · have hk7 := h'.2.1; rw [hx] at hk7; exact (hbad hk7 (by decide) (by decide)).elim
    obtain ⟨-, hr, -, -, -, hb, -⟩ := exitAt_spec hex
    subst hr
    rw [hx] at hcs hin harm hb
    have hT := hTB hb
    have hvn := v_n hpe htg
    have hnv := H.named_sel hN hT hsel
    have hnot := ok_L (hq' hb) (H.runs hT (hq' hb)) H.ns
    rw [walk1] at hnot
    obtain ⟨k, hkl, hσ⟩ := walkArms_pick arms 0 hnot
    rw [Nat.zero_add] at hσ
    -- the arm's slot
    obtain ⟨a, hslot⟩ := hsl k hkl
    have hbase : baseOf X (.match_ v arms) st = cBase x + 1 := by simp [baseOf, hch, hx]
    rw [hbase] at hslot
    unfold slotOk at hslot
    rw [show Nat.beq (cBase x + 1) 0 = false from rfl, Bool.false_or, beq_iff_eq] at hslot
    have hjt : glob.jt.get (cBase x + k) = some (X.entry + a) := jt_glob H.pins.G hslot
    -- the target cell
    obtain ⟨am, ham, hav⟩ := List.any_eq_true.mp harm
    simp only [Bool.and_eq_true, Nat.beq_eq] at hav
    obtain ⟨⟨ha1, ha2⟩, ha3⟩ := hav
    have hfr := inFr_mem hin
    have hS := hfr _ List.mem_cons_self
    have hTg := hfr _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hw := H.frame.arm am (H.pins.P ▸ ham) (by rw [ha2]; exact hTg.1) (by rw [ha2, ← H.pins.fs]; exact hTg.2)
    rw [gpow_addC, ha2, ha1, ha3] at hw
    obtain ⟨hf, hlt⟩ := jt_slot H.jt H.tab hjt
    rw [armWord_slot (σ := σ) (x := v.idx) (by rw [← hvn]; exact hσ) hf hlt] at hw
    refine ⟨σ v, _, by rw [hcs]; exact H.val_rd hnv (hcs ▸ hS), by rw [hσ]; exact inK_ofK _, hw, inK_ofK _, ?_⟩
    rw [hσ]; exact read_slot H.jt hjt
  | dispatch v fs args rets =>
    obtain ⟨x0, r, c', hex, -, -, -, -, -, -, -, hcs, hpe, htg, hsel, htc, -, hsite, hin, -, -⟩ := dispatch_spec hsk
    obtain ⟨-, hr, -, -, -, hb, -⟩ := exitAt_spec hex
    subst hr
    rw [hx] at hcs hin hsite htc hb
    have hT := hTB hb
    have hnv := H.named_sel hN hT hsel
    have hnot := ok_L (hq' hb) (H.runs hT (hq' hb)) H.ns
    rw [walk1] at hnot
    obtain ⟨k, hkl, hσ, hpk⟩ := pick_at fs 0 hnot
    rw [Nat.zero_add] at hσ
    have he : Ev.call fs[k] args rets ∈ es := ev_in (hq' hb) (H.runs hT (hq' hb)) H.path fun _ ↦ by
      rw [walk1, hpk]; exact List.mem_singleton_self _
    have hmem : (⟨fs[k], args, rets, true⟩ : Call) ∈ calls es := List.mem_filterMap.2 ⟨_, he, rfl⟩
    obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 hmem
    have hlt : i' < kfps.length := by rw [H.frame.len]; exact (List.getElem?_eq_some_iff.1 hi').1
    obtain ⟨s0, hs0, -, -, hst⟩ := siteOkS_spec H.pins.P hsite ⟨fs[k], args, rets, true⟩ rfl rfl
    have hfr := inFr_mem hin
    have hTg := hfr _ List.mem_cons_self
    have hS := hfr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hd := (H.frame.site i' _ kfps[i'] s0 hi' (List.getElem?_eq_getElem hlt) hs0).2 (by rw [hst]; omega)
      (by rw [hst]; exact hTg.1) (by rw [hst, ← H.pins.fs]; exact hTg.2)
    rw [hst, gpow_addC] at hd
    obtain ⟨pc, hpc, hco⟩ := tcOkS_spec fs 0 htc k hkl
    rw [Nat.zero_add] at hpc
    obtain ⟨j', hj2, hjn, hent, hgn⟩ := calleeOk_spec H.pins.G hco
    have hpe' : entryOf fs[k] = pc := by rw [hgn, entryOf_core (by omega) hjn, hent]
    rw [hpe'] at hd
    refine ⟨σ v, _, by rw [hcs]; exact H.val_rd hnv (hcs ▸ hS), by rw [hσ]; exact inK_ofK _, hd, inK_ofK _, ?_⟩
    rw [hσ]; exact read_slot H.jt (jt_glob H.pins.G hpc)

/-! ## Chained table reads -/

theorem bits_split {a R o w H : ℕ} (ha : a < 2 ^ H) : bits (a + 2 ^ H * R) (H + o) w = bits R o w := by
  rw [bits_eq, bits_eq, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos H),
    Nat.div_eq_of_lt ha, Nat.zero_add]

theorem bits_small {a w : ℕ} (ha : a < 2 ^ w) : bits a 0 w = a := by
  rw [bits_eq, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt ha]

/-- **A chained table read in scope holds**: the taken arm's row, its target cell holding the word
of the next selector's slot. -/
theorem force_chain (H : ForceH L X j fp σ es vs kfps hdr ck) {B : ℕ} (hB : Taken X.D.L σ (coreOf j).body B) (a : ℕ)
    (h : chainIn X.D B a ≠ 0) :
    TabHolds L fp (bits (chainIn X.D B a) 0 16) (bits (chainIn X.D B a) 16 16) (bits (chainIn X.D B a) 32 32) := by
  unfold chainIn at h ⊢
  cases ha : anc X.D a B
  · rw [ha] at h; simp only [Bool.cond_false] at h; exact absurd rfl h
  rw [ha] at h
  simp only [Bool.cond_true] at h ⊢
  have hTa := Taken.anc H.walked H.layout ha hB
  obtain ⟨ha0, hanb, q, x, arms, c, st, hq, -, hc, hN, ⟨st', hs⟩, hk, hpar, hctx, ct, chn, hpre, hrow⟩ :=
    H.walked.chain a h
  generalize hkk : (X.D.L.blk a).arm = k at hk hctx hrow
  -- the arm the path takes picks it
  have hT0 : Taken X.D.L σ (coreOf j).body st.B := by rw [← hpar]; exact H.walked.taken_par hTa ha0
  obtain ⟨-, h0 | ⟨s, c', hs', -, hp⟩⟩ := hTa
  · omega
  have hbr : (X.D.L.blk a).br = q := by have := congrArg Local.Ctx.t hctx; simpa [Local.Block.ctx] using this
  rw [hbr] at hs'
  obtain ⟨rfl, -⟩ := atL_det hs' hq
  obtain ⟨-, hσx⟩ := hp
  rw [hkk] at hσx
  obtain ⟨hpe, htg, -⟩ := match_spec (ctlStep_spec hs).2
  -- the row
  unfold chainRowOk at hrow
  rw [Nat.beq_eq] at hrow
  cases hc0 : Nat.beq chn 0
  swap
  · rw [hc0, Bool.cond_true] at hrow; exact absurd hrow h
  rw [hc0, Bool.cond_false] at hrow
  unfold chainPreS at hpre
  cases hco : chainOfS X x.idx with
  | none =>
    rw [hco] at hpre
    dsimp only at hpre
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hpre)
    exact absurd hc0 (by decide)
  | some ch3 =>
    rw [hco] at hpre
    dsimp only at hpre
    rw [natSeq_eq] at hpre
    obtain ⟨hb3, he3⟩ := cond_sn hpre
    simp only [Bool.and_eq_true] at hb3
    obtain ⟨⟨hlen3, hsel3⟩, hin3⟩ := hb3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he3
    unfold chainOfS at hco
    obtain ⟨ch, hch, rfl⟩ := Option.map_eq_some_iff.mp hco
    have hchm := List.mem_of_find?_eq_some hch
    have hchx : ch.2.1 = x.idx := Nat.eq_of_beq_eq_true (List.find?_some (p := fun ch : ℕ × ℕ × List ℕ × ℕ × ℕ ↦ Nat.beq ch.2.1 x.idx) hch)
    have hkt : k < ch.2.2.1.length := by rw [Nat.eq_of_beq_eq_true hlen3]; omega
    obtain ⟨e, pc, hσy, hjt, hrd⟩ := H.frame.chain ch (H.pins.P ▸ hchm) k ch.2.2.1[k] (List.getElem?_eq_getElem hkt)
      (by rw [hchx, ← v_n hpe htg]; exact hσx)
    have hfr := inFr_mem hin3
    have hy := hfr _ List.mem_cons_self
    have ht := hfr _ (List.mem_cons_of_mem _ (List.getElem_mem hkt))
    have hfs := tabsOk_fs H.tabs
    have hyn := H.named_sel hN hT0 hsel3
    obtain ⟨hf, hlt⟩ := jt_slot H.jt H.tab hjt
    have hb32 : ch.2.2.2.2 < 2 ^ 32 := by simp only [Data.mainCells, Data.jtSlots] at hlt; omega
    -- the row's fields
    have hhd : (ch.2.2.1.drop k).headD 0 = ch.2.2.1[k] := by rw [List.drop_eq_getElem_cons hkt]; rfl
    have ht16 : ch.2.2.1[k] < 2 ^ 16 := by omega
    have hcy : vcell X (V.n ch.2.2.2.1) < 2 ^ 16 := vcell_lt X _
    rw [hhd, lor_shift (m := 16) hcy, lor_shift ht16] at hrow
    have e0 : bits (ch.2.2.1[k] + 2 ^ 16 * (vcell X (V.n ch.2.2.2.1) + 2 ^ 16 * ch.2.2.2.2)) 0 16 = ch.2.2.1[k] := by
      rw [bits_hi (by norm_num), bits_small ht16]
    have e1 : bits (ch.2.2.1[k] + 2 ^ 16 * (vcell X (V.n ch.2.2.2.1) + 2 ^ 16 * ch.2.2.2.2)) 16 16 =
        vcell X (V.n ch.2.2.2.1) :=
      (bits_split (o := 0) ht16).trans (by rw [bits_hi (by norm_num), bits_small hcy])
    have e2 : bits (ch.2.2.1[k] + 2 ^ 16 * (vcell X (V.n ch.2.2.2.1) + 2 ^ 16 * ch.2.2.2.2)) 32 32 = ch.2.2.2.2 :=
      (bits_split (o := 16) ht16).trans ((bits_split (o := 0) hcy).trans (bits_small hb32))
    rw [hrow, e0, e1, e2]
    have hw := hrd ht.1 (by rw [← H.pins.fs]; exact ht.2)
    rw [armWord_slot hσy hf hlt, gpow_addC] at hw
    refine ⟨_, _, H.val_rd hyn hy, by rw [hσy]; exact inK_ofK _, hw, inK_ofK _, ?_⟩
    rw [hσy]; exact read_slot H.jt hjt

/-! ## The next frame -/

theorem recAll {p : ℕ → Bool} : ∀ m, Nat.rec (motive := fun _ ↦ Bool) true (fun o r ↦ r && p o) m = true →
    ∀ o < m, p o = true
  | 0, _, o, ho => absurd ho (Nat.not_lt_zero _)
  | m + 1, h, o, ho => by
    have h' : (Nat.rec (motive := fun _ ↦ Bool) true (fun o r ↦ r && p o) m && p m) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 ho with ho | rfl
    · exact recAll m h'.1 o ho
    · exact h'.2

/-- The next frame's table, as `tabsOk` checks it: a loop helper's alone, never `main`'s. -/
theorem tabsOk_nx (h : tabsOk X = true) : (X.ta = [] ∨ X.loop = true) ∧ (X.main = false ∨ X.ta = []) ∧
    ∀ o, nxC X.D o = 0 ∨ nxC X.D o = nxWant X (cellsV X X.ta) o := by
  unfold tabsOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, -⟩, -⟩, -⟩, h7⟩, -⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, fun o ↦ ?_⟩
  simp only [listSeq'_eq, natSeq_eq, Bool.and_eq_true] at h7
  have key : ∀ m, ptBelow wNx X.D.nx m = true →
      Nat.rec (motive := fun _ ↦ Bool) true (fun o r ↦ r && Nat.beq (nxC X.D o) (nxWant X (cellsV X X.ta) o)) m = true →
      nxC X.D o = 0 ∨ nxC X.D o = nxWant X (cellsV X X.ta) o := fun m hb hr ↦ by
    rcases Nat.lt_or_ge o m with ho | ho
    · exact .inr (Nat.eq_of_beq_eq_true (recAll (p := fun o ↦ Nat.beq (nxC X.D o) (nxWant X (cellsV X X.ta) o)) m hr o ho))
    · exact .inl (ptBelow_sound hb ho)
  exact key _ h7.1 h7.2

theorem nxHolds_zero {D : CD} {o : ℕ} : NxHolds L fp D o 0 :=
  ⟨fun h ↦ by rcases h with h | h <;> exact absurd h (by decide), fun h ↦ absurd h (by decide)⟩

/-- A loop helper ends with its tail call, then `ret []`. -/
theorem tail_split {fn : Core.Fn} (hl : fn.loop = true) (hok : B2C.lastOkC fn.body = true) :
    ∃ A cv, fn.body = A ++ [.callIf cv fn.name (tailArgs fn), .ret []] ∧ Stmt.noRetList A = true := by
  obtain ⟨A, c, args, hb⟩ := loop_split hl
  obtain ⟨A', vs', hb', hA'⟩ := lastOkC_split hok
  rw [hb, show A ++ [Stmt.callIf c fn.name args, .ret []] = (A ++ [.callIf c fn.name args]) ++ [.ret []] by simp] at hb'
  obtain ⟨rfl, -⟩ := List.append_inj' hb' rfl
  rw [noRetList_append] at hA'
  have hA := ((Bool.and_eq_true _ _).mp hA').1
  have ht : tailArgs fn = args := by unfold tailArgs; rw [hb]; simp [hA]
  exact ⟨A, c, by rw [hb, ht], hA⟩

/-- **A loop helper's last call is its tail call**, its arguments `tailArgs`. -/
theorem lastCall_tail {fn : Core.Fn} {σ : Val} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hl : fn.loop = true) (hok : B2C.lastOkC fn.body = true) :
    ∃ c, (calls es).getLast? = some c ∧ c.f = fn.name ∧ c.args = tailArgs fn := by
  obtain ⟨A, cv, hb, hA⟩ := tail_split hl hok
  rw [hb, walk_appendC] at hw
  rcases walk_noRetC A hA with ⟨eA, h1⟩ | h1
  · have hw2 : walk σ [Stmt.callIf cv fn.name (tailArgs fn), .ret []] =
        .ret [Ev.inK cv, if σ cv = 0 then Ev.skip fn.name (tailArgs fn) else Ev.call fn.name (tailArgs fn) []] [] := rfl
    rw [h1, hw2] at hw
    simp only [Out.seq, Out.pre, Out.ret.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    exact ⟨⟨fn.name, tailArgs fn, [], !(decide (σ cv = 0))⟩, by simp [calls, List.filterMap_append, callIf_ev], rfl, rfl⟩
  · rw [h1] at hw; cases hw

theorem call?_args {e : Ev} {c : Call} (h : e.call? = some c) : ∀ v ∈ c.args, v ∈ e.uses := by
  cases e with
  | call f args rets => simp only [Ev.call?, Option.some.injEq] at h; subst h; exact fun v hv ↦ List.mem_append_left _ hv
  | skip f args => simp only [Ev.call?, Option.some.injEq] at h; subst h; exact fun v hv ↦ hv
  | _ => simp [Ev.call?] at h

theorem atL_append {c : Local.Ctx} : ∀ (l1 : List Stmt) {p q : ℕ} {l2 : List Stmt} {s : Stmt} {c' : Local.Ctx},
    Local.AtL c (p + Local.sizeL l1) l2 q s c' → Local.AtL c p (l1 ++ l2) q s c'
  | [], _, _, _, _, _, h => by simpa [Local.sizeL] using h
  | _ :: l1, _, _, _, _, _, h => .tail (atL_append l1 (by rwa [Local.sizeL, ← Nat.add_assoc] at h))

/-- **The tail call's arguments' cells are in the frame or the next frame's** (`cellOkS`), as its
step checks. -/
theorem ForceH.tail_cells (H : ForceH L X j fp σ es vs kfps hdr ck) (hloop : (coreOf j).loop = true) :
    (cellsV X (tailArgs (coreOf j))).all (cellOkS X) = true := by
  obtain ⟨A, cv, hb, -⟩ := tail_split hloop (lastOkC_of H.last)
  have hq : Local.AtL (bodyCtx (Local.sizeL (coreOf j).body)) 0 (coreOf j).body (0 + Local.sizeL A)
      (.callIf cv (coreOf j).name (tailArgs (coreOf j))) (bodyCtx (Local.sizeL (coreOf j).body)) := by
    rw [hb]; exact atL_append A (.head _ _ _ _)
  obtain ⟨st, -, -, -, -, hstep⟩ := H.walked.pos _ _ _ hq
  rcases hstep with ⟨a, ha, -⟩ | ⟨-, st', hs⟩
  · cases ha
  have hsk := (ctlStep_spec hs).2
  by_cases hk : cKind (gv Local.ctlW X.D.T.ctls st.ci) = ctlTail
  · exact (tail_spec_end hsk hk).2.2.2.1
  · obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, hcl, -⟩ := callIf_spec hsk hk
    exact hcl

/-- **The next frame's cells are in force**: a loop helper's last call is its tail call, at the
next frame, whose header, arguments and self cells the caller's frame gives. -/
theorem force_nx (H : ForceH L X j fp σ es vs kfps hdr ck) (o : ℕ) : NxHolds L fp X.D o (nxC X.D o) := by
  obtain ⟨hlp, hmn, hnx⟩ := tabsOk_nx H.tabs
  rcases hnx o with h0 | h0
  · rw [h0]; exact nxHolds_zero
  rw [h0]
  unfold nxWant
  cases hta : X.ta with
  | nil => exact nxHolds_zero
  | cons t0 ts0 =>
  rw [show (cellsV X (t0 :: ts0)).isEmpty = false from rfl, Bool.cond_false]
  have hloop : (coreOf j).loop = true := by
    rw [← H.pins.loop]
    rcases hlp with h | h
    · rw [hta] at h; cases h
    · exact h
  have hmain : X.main = false := by
    rcases hmn with h | h
    · exact h
    · rw [hta] at h; cases h
  have hfs : X.D.fs = fsN j := by
    rcases (pinOk_spec H.pin).1 with h | h
    · rw [hmain] at h; cases h
    · rw [h, H.pins.fs]
  -- the last call, the tail call, at the next frame
  obtain ⟨c, hlast, hcf, hca⟩ := lastCall_tail H.path hloop (lastOkC_of H.last)
  have hcn : (calls es)[(calls es).length - 1]? = some c := by rw [← List.getLast?_eq_getElem?]; exact hlast
  have hlt := (List.getElem?_eq_some_iff.1 hcn).1
  have hnl : (calls es).length - 1 < kfps.length := by rw [H.frame.len]; exact hlt
  have hkn := List.getElem?_eq_getElem hnl
  have hkfp := H.frame.tail hloop _ (by rw [List.getLast?_eq_getElem?, H.frame.len]; exact hkn)
  obtain ⟨k0, k1, kargs, kself⟩ := H.frame.kid _ c _ hcn hkn
  have hkh : kidHdr j fp hdr es ((calls es).length - 1) = hdr := by
    unfold kidHdr; rw [hcn]; simp [hloop, show (calls es).length - 1 + 1 = (calls es).length by omega]
  rw [hkh, hkfp] at k0 k1
  rw [hkfp] at kargs kself
  have hnext : ∀ d, L.read (addressOfIndex (fp + X.D.fs) * addressOfIndex d) = L.read (addressOfIndex (fp + fsN j + d)) :=
    fun d ↦ by rw [hfs, ← gpow_addC]
  have hta' : tailArgs (coreOf j) = t0 :: ts0 := by rw [← H.pins.ta, hta]
  cases he : X.env.any (Nat.beq o)
  · rw [Bool.cond_false]
    cases ho2 : Nat.blt o 2
    · rw [Bool.cond_false]
      cases hk : Nat.blt (Nat.sub o 2) (cellsV X (t0 :: ts0)).length
      · rw [Bool.cond_false]; exact nxHolds_zero
      · rw [Bool.cond_true]
        -- argument `o - 2` of the tail call
        have hkl : o - 2 < (t0 :: ts0).length := by rw [cellsV_eq, List.length_map] at hk; exact Nat.blt_eq.mp hk
        have ho : 2 ≤ o := by
          by_contra h; rw [Nat.blt_eq.mpr (by omega : o < 2)] at ho2; cases ho2
        set w := (t0 :: ts0)[o - 2]
        have hget : (cellsV X (t0 :: ts0)).getD (Nat.sub o 2) 0 = vcell X w := by
          show (cellsV X (t0 :: ts0)).getD (o - 2) 0 = vcell X w
          rw [cellsV_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hkl]; rfl
        rw [show Nat.add 1 (Nat.mul 4 ((cellsV X (t0 :: ts0)).getD (Nat.sub o 2) 0)) = 4 * vcell X w + 1 by
          rw [hget]; simp only [Nat.add_eq, Nat.mul_eq]; omega]
        refine ⟨fun _ ↦ ⟨σ w, ?_, ?_⟩, fun h3 ↦ absurd h3 (by omega)⟩
        · rw [code_shr1]
          -- the argument, named on the path, at a cell of the frame or of the next frame
          obtain ⟨e, he1, he2⟩ := List.mem_filterMap.1 (List.mem_of_getLast? hlast)
          have hw : w ∈ c.args := by rw [hca, hta']; exact List.getElem_mem _
          have hnv : w ∈ namedOf (coreOf j).params es vs := uses_named he1 (call?_args he2 w hw)
          have hcl := List.all_eq_true.1 (H.tail_cells hloop) (vcell X w)
            (by rw [cellsV_eq, hta']; exact List.mem_map_of_mem (List.getElem_mem _))
          have hl : ∀ v, (locAll (certOf j).locs).cell v = vcell X v := fun v ↦ by
            rw [locAll_cell]; unfold vcell; rw [vcOk_sound H.vc]
          have := cellOk_cell H.frame (locAll_ok j) hnv (by rw [← H.pins.fs, ← H.pins.nx, cellOk_eq hl]; exact hcl)
          rw [hl] at this
          exact this
        · rw [hnext]
          have := kargs (o - 2) (by rw [hca, hta']; exact hkl)
          rw [show 2 + (o - 2) = o by omega] at this
          rw [this]; congr 2; simp only [hca, hta', w]
    · rw [Bool.cond_true]
      have ho : o < 2 := Nat.blt_eq.mp ho2
      rw [show Nat.add 2 (Nat.mul 4 o) = 4 * o + 2 by simp only [Nat.add_eq, Nat.mul_eq]; omega]
      refine ⟨fun _ ↦ ?_, fun h3 ↦ absurd h3 (by omega)⟩
      rw [code_shr, hnext]
      rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl
      · exact ⟨hdr.1, by have := H.frame.hdr0; rw [gpow_addC] at this; exact this, k0⟩
      · exact ⟨hdr.2, by have := H.frame.hdr1; rw [gpow_addC] at this; exact this, k1⟩
  · rw [Bool.cond_true]
    refine ⟨fun h ↦ by rcases h with h | h <;> exact absurd h (by decide), fun _ ↦ ?_⟩
    obtain ⟨d, hd, hod⟩ := List.any_eq_true.1 he
    obtain rfl := Nat.eq_of_beq_eq_true hod
    have hself : selfCells c.f = X.env := by
      rw [hcf]; unfold selfCells; rw [idx_coreOf H.j1 H.jn, H.pins.env]
    rw [hnext, ← hfs]
    have := kself o (by rw [hself]; exact hd)
    rw [← hfs] at this
    exact this

/-! ## The facts in force -/

/-- **The facts a lane of a taken block cites are in force.** -/
theorem inForce (H : ForceH L X j fp σ es vs kfps hdr ck) {B : ℕ} (hB : Taken X.D.L σ (coreOf j).body B) :
    InForce L fp X.D Data.powTree B where
  pows := force_pows
  hdr := force_hdr H.frame H.pin H.pins.main
  stat := force_stat H.frame H.tabs H.pins.P H.pins.fs
  atom := force_atom H.walked H.layout H.last H.path H.hev H.frame H.vc H.pins.fs H.pins.nx hB
  call := force_call H.walked H.layout H.frame H.kids H.path H.last H.pins H.pin H.tabs H.vc hB
  tab := force_tab H hB
  chain := force_chain H hB
  nx := force_nx H

end

end LeanVM.Guest.B2C.Cplc
