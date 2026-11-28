/-
  LeanVM.Guest.B2C.Cplc.ForceCall

  The calls a taken block cites are in force: each call record in scope is a running call's, whose
  callee frame holds the return registers, the arguments and returns, and the callee's self cells.
-/

module

public import LeanVM.Guest.B2C.Cplc.Force
public import LeanVM.Guest.B2C.CplWalk
public import LeanVM.Guest.B2C.CplRun

/-!
# Calls in force

A nonzero call record (`callIn`) is a control statement's (`Walked.ctl`): a `call`, a `dispatch`
or a conditional call that is not a loop's tail call, whose step (`call_spec`, `dispatch_spec`,
`callIf_spec`) checked its site (`siteOkS`), its frame row (`frameOk`) and, but for a dispatch,
its callee (`calleeOk`), whose self cells the self table lists (`selfRun`). Its block is taken,
so the statement runs and its call is one of the path's, never a loop's last (its callee is not the
function), so `FrameHolds` gives its callee frame and `KidsRun` its returns.
-/

namespace LeanVM.Guest.B2C.Cplc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Memory
  LeanVM.Guest.Local

@[expose] public section

/-- **The pins of `X` to function `j`**, as the generator builds them. -/
structure Pins (X : SX) (j : ℕ) : Prop where
  P : X.P = plumbOf j
  main : X.main = (j == 1)
  cs : X.cs = (certOf j).callees
  G : X.G = glob.restrict X.cs
  name : X.name = (coreOf j).name
  nargs : X.nargs = (coreOf j).params.length
  nret : X.nret = (certOf j).nret
  fs : X.fs = fsN j
  entry : X.entry = (fnOf j).entryPc
  nx : X.nx = nxOf j
  env : X.env = (certOf j).facts.env.map (·.1)
  ta : X.ta = tailArgs (coreOf j)

/-! ## The tables' rows -/

theorem frameRow_spec (X : SX) (i : ℕ) (cl : List ℕ) : ∀ n, Nat.rec (motive := fun _ ↦ Bool) true
    (fun o r ↦ r && Nat.beq (gv wFrame X.D.frame (Nat.add (Nat.mul i X.D.ff) o))
      (bif Nat.ble 2 o && Nat.blt (Nat.sub o 2) cl.length then Nat.add 1 (Nat.mul 4 (cl.getD (Nat.sub o 2) 0)) else 0)) n = true →
    ∀ o < n, gv wFrame X.D.frame (i * X.D.ff + o) =
      (bif Nat.ble 2 o && Nat.blt (o - 2) cl.length then 1 + 4 * cl.getD (o - 2) 0 else 0)
  | 0, _, o, ho => absurd ho (Nat.not_lt_zero _)
  | n + 1, h, o, ho => by
    have h' : _ && _ = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 ho with ho | rfl
    · exact frameRow_spec X i cl n h'.1 o ho
    · exact beq_t h'.2

/-- **A call's frame row**: an argument's or return's cell at slot `2 + k`, nothing else. -/
theorem frameOk_spec {X : SX} {i : ℕ} {cl : List ℕ} (h : frameOk X i cl = true) {o : ℕ} (ho : o < X.D.ff)
    (h1 : Nat.land (gv wFrame X.D.frame (i * X.D.ff + o)) 3 = 1) :
    2 ≤ o ∧ o - 2 < cl.length ∧ Nat.shiftRight (gv wFrame X.D.frame (i * X.D.ff + o)) 2 = cl.getD (o - 2) 0 := by
  unfold frameOk at h
  rw [Bool.and_eq_true] at h
  have he := frameRow_spec X i cl _ h.2 o ho
  rw [he] at h1 ⊢
  cases hc : (Nat.ble 2 o && Nat.blt (o - 2) cl.length)
  · rw [hc, Bool.cond_false] at h1; cases h1
  · rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
    rw [Bool.cond_true, show 1 + 4 * cl.getD (o - 2) 0 = 4 * cl.getD (o - 2) 0 + 1 by omega, code_shr1]
    exact ⟨hc.1, hc.2, rfl⟩

theorem selfRow_spec (X : SX) (k : ℕ) (js : ℕ × Check.Sig) : ∀ n, Nat.rec (motive := fun _ ↦ Bool) true
    (fun o r' ↦ r' && Nat.beq (gv wSelf X.D.self (Nat.add (Nat.mul 256 k) (Nat.add o 1)))
      (bif js.2.env.any (fun c ↦ Nat.beq c.1 (Nat.add o 1)) then 1 else 0)) n = true →
    ∀ o < n, gv wSelf X.D.self (256 * k + (o + 1)) = bif js.2.env.any (fun c ↦ Nat.beq c.1 (o + 1)) then 1 else 0
  | 0, _, o, ho => absurd ho (Nat.not_lt_zero _)
  | n + 1, h, o, ho => by
    have h' : _ && _ = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 ho with ho | rfl
    · exact selfRow_spec X k js n h'.1 o ho
    · exact beq_t h'.2

/-- **The self table**: a callee's row, from its entry `+ 2`, lists its self cells. -/
theorem selfRun_spec (X : SX) : ∀ (fuel k0 : ℕ), selfRun X fuel k0 = true → ∀ k, k0 ≤ k →
    gv wSelf X.D.self (256 * k) ≠ 0 → ∃ js, calleeSig X (gv wSelf X.D.self (256 * k) - 2) = some js ∧
      ∀ o < 255, gv wSelf X.D.self (256 * k + (o + 1)) =
        bif js.2.env.any (fun c ↦ Nat.beq c.1 (o + 1)) then 1 else 0
  | 0, _, h, _, _, _ => absurd h Bool.false_ne_true
  | fuel + 1, k0, h, k, hk, h0 => by
    have e : selfRun X (fuel + 1) k0 = natSeq (gv wSelf X.D.self (Nat.mul 256 k0)) fun e2 ↦
      bif Nat.beq e2 0 then ptBelow wSelf X.D.self (Nat.mul 256 k0)
      else Option.rec (motive := fun _ ↦ Bool) false
        (fun js ↦ Nat.ble 2 e2 &&
          Nat.rec (motive := fun _ ↦ Bool) true
            (fun o r' ↦ r' && Nat.beq (gv wSelf X.D.self (Nat.add (Nat.mul 256 k0) (Nat.add o 1)))
              (bif js.2.env.any (fun c ↦ Nat.beq c.1 (Nat.add o 1)) then 1 else 0)) 255 && selfRun X fuel (Nat.add k0 1))
        (calleeSig X (Nat.sub e2 2)) := rfl
    rw [e, natSeq_eq] at h
    cases hz : Nat.beq (gv wSelf X.D.self (Nat.mul 256 k0)) 0
    · rw [hz, Bool.cond_false] at h
      cases hs : calleeSig X (Nat.sub (gv wSelf X.D.self (Nat.mul 256 k0)) 2) with
      | none => rw [hs] at h; cases h
      | some js =>
        rw [hs] at h
        simp only [Bool.and_eq_true] at h
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact ⟨js, hs, selfRow_spec X k0 js 255 h.1.2⟩
        · exact selfRun_spec X fuel (k0 + 1) h.2 k (by omega) h0
    · rw [hz, Bool.cond_true] at h
      exact absurd (ptBelow_sound h (show 256 * k0 ≤ 256 * k by omega)) h0

/-- A callee the function sees, entered at `e`, is the guest's function of that name. -/
theorem calleeSig_spec {X : SX} {j : ℕ} (hp : Pins X j) {e : ℕ} {js : ℕ × Check.Sig}
    (h : calleeSig X e = some js) : js.2 = sigOf js.1 ∧ idxOf (coreOf js.1).name = some js.1 := by
  unfold calleeSig at h
  obtain ⟨j', hf, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hf
  have hg := List.find?_some hf
  rw [hp.G] at hg ⊢
  have hc : X.cs.contains j' = true := List.contains_iff_mem.2 hm
  simp only [Check.Glob.restrict, hc, Bool.cond_true, Bool.true_and, Bool.and_eq_true] at hg
  refine ⟨by simp only [Check.Glob.restrict, hc, Bool.cond_true]; rfl, idxOf_coreOf ?_ ?_⟩
  · have := hg.1; simp only [glob, good, Bool.and_eq_true, Nat.ble_eq] at this; omega
  · have := hg.1; simp only [glob, good, Bool.and_eq_true, Nat.blt_eq] at this; exact this.2

/-- **A callee's self cells, as the self table lists them.** -/
theorem self_of {X : SX} {j : ℕ} (hp : Pins X j) (ht : tabsOk X = true) {f : String} {na nr t k o : ℕ}
    (hc : calleeOk X f na nr t = true) (ho : 0 < o) (ho' : o < 256)
    (h1 : gv wSelf X.D.self (k * 256) = t + 2) (h2 : gv wSelf X.D.self (k * 256 + o) = 1) :
    o ∈ selfCells f := by
  obtain ⟨-, -, hs⟩ := tabsOk_spec ht
  rw [Nat.mul_comm] at h1 h2
  obtain ⟨js, hjs, hrow⟩ := selfRun_spec X _ 0 hs k (Nat.zero_le _) (by omega)
  rw [h1, Nat.add_sub_cancel] at hjs
  have hr := hrow (o - 1) (by omega)
  rw [show o - 1 + 1 = o by omega, h2] at hr
  unfold calleeOk at hc
  rw [hjs] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hsig, hidx⟩ := calleeSig_spec hp hjs
  rw [hc.1.1, hsig]
  unfold selfCells
  rw [show (sigOf js.1).name = (coreOf js.1).name from rfl, hidx]
  cases ha : js.2.env.any (fun c ↦ Nat.beq c.1 o)
  · rw [ha, Bool.cond_false] at hr; cases hr
  · obtain ⟨c, hcm, hco⟩ := List.any_eq_true.1 ha
    rw [hsig] at hcm
    exact List.mem_map.2 ⟨c, hcm, beq_t hco⟩


/-! ## A running statement -/

section Ok

variable {σ : Val}

mutual
/-- **A running statement is not stuck** on a path that is not. -/
theorem ok_L : ∀ {c : Ctx} {p : ℕ} {ss : List Stmt} {q : ℕ} {s : Stmt} {c' : Ctx},
    AtL c p ss q s c' → RunsL σ p ss q → walk σ ss ≠ .stuck → walk1 σ s ≠ .stuck
  | _, p, s :: ss, _, _, _, .head .., _, hw => by rw [walk] at hw; exact seq_stuck hw
  | c, p, s :: ss, q, s', c', .inside h, hr, hw => by
      have := atS_range h
      rw [walk] at hw
      simp only [RunsL] at hr
      rcases hr with hr | ⟨-, hr⟩
      · exact ok_S h hr (seq_stuck hw)
      · have := runsL_range hr; omega
  | c, p, s :: ss, q, s', c', .tail h, hr, hw => by
      have := atL_range h
      simp only [RunsL] at hr
      rcases hr with hr | ⟨⟨es, hf⟩, hr⟩
      · have := runsS_range hr; omega
      · rw [walk, hf] at hw
        exact ok_L h hr (pre_stuck hw)

theorem ok_S : ∀ {p : ℕ} {s : Stmt} {q : ℕ} {s' : Stmt} {c' : Ctx},
    AtS p s q s' c' → RunsS σ p s q → walk1 σ s ≠ .stuck → walk1 σ s' ≠ .stuck
  | p, .ite x z n, q, s', c', .zero h, hr, hw => by
      have := atL_range h
      simp only [RunsS] at hr
      rcases hr with rfl | ⟨h0, hr⟩ | ⟨-, hr⟩
      · omega
      · simp only [walk1, h0, ↓reduceIte] at hw
        exact ok_L h hr (pre_stuck hw)
      · have := runsL_range hr; omega
  | p, .ite x z n, q, s', c', .nonzero h, hr, hw => by
      have := atL_range h
      simp only [RunsS] at hr
      rcases hr with rfl | ⟨-, hr⟩ | ⟨h0, hr⟩
      · omega
      · have := runsL_range hr; omega
      · simp only [walk1, h0, ↓reduceIte] at hw
        exact ok_L h hr (pre_stuck hw)
  | p, .match_ x arms, q, s', c', .arm h, hr, hw => by
      have := atA_range h
      simp only [RunsS] at hr
      rcases hr with rfl | hr
      · omega
      · rw [walk1] at hw
        exact ok_A h hr hw

theorem ok_A : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c' : Ctx} {x : V} {j : ℕ},
    AtA t a bs q s c' → RunsA σ x j a bs q → walkArms σ x j bs ≠ .stuck → walk1 σ s ≠ .stuck
  | t, a, b :: bs, q, s, c', x, j, .here h, hr, hw => by
      have := atL_range h
      simp only [RunsA] at hr
      rcases hr with ⟨h0, hr⟩ | ⟨-, hr⟩
      · unfold walkArms at hw
        simp only [h0, ↓reduceIte] at hw
        exact ok_L h hr hw
      · have := runsA_range hr; omega
  | t, a, b :: bs, q, s, c', x, j, .next h, hr, hw => by
      have := atA_range h
      simp only [RunsA] at hr
      rcases hr with ⟨-, hr⟩ | ⟨h0, hr⟩
      · have := runsL_range hr; omega
      · unfold walkArms at hw
        simp only [h0, ↓reduceIte] at hw
        exact ok_A h hr hw
end

theorem pick_some {x : V} {args rets : List V} : ∀ (fs : List String) (j : ℕ), pick σ x args rets j fs ≠ .stuck →
    ∃ g ∈ fs, pick σ x args rets j fs = .fall [.call g args rets]
  | [], _, h => absurd rfl h
  | g :: fs, j, h => by
    unfold pick at h ⊢
    split_ifs with hx
    · exact ⟨g, List.mem_cons_self, rfl⟩
    · simp only [hx, ↓reduceIte] at h
      obtain ⟨g', hg, he⟩ := pick_some fs (j + 1) h
      exact ⟨g', List.mem_cons_of_mem _ hg, he⟩

end Ok

theorem lastOkC_of : ∀ {ss : List Stmt}, lastOkS ss = true → B2C.lastOkC ss = true
  | [], h => h
  | [s], h => by cases s <;> exact h
  | s :: t :: ts, h => by
      have h1 : lastOkS (s :: t :: ts) = (Stmt.noRet s && lastOkS (t :: ts)) := by cases s <;> rfl
      have h2 : B2C.lastOkC (s :: t :: ts) = (Stmt.noRet s && B2C.lastOkC (t :: ts)) := by cases s <;> rfl
      rw [h1, Bool.and_eq_true] at h
      rw [h2, Bool.and_eq_true]
      exact ⟨h.1, lastOkC_of h.2⟩

theorem inFr_mem {X : SX} : ∀ {cs : List ℕ}, inFr X cs = true → ∀ c ∈ cs, 2 ≤ c ∧ c < X.fs
  | [], _, _, h => by cases h
  | c :: cs, h, d, hd => by
    have h' : (Nat.ble 2 c && Nat.blt c X.fs && inFr X cs) = true := h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h'
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h'.1
    · exact inFr_mem h'.2 d hd

/-! ## A running call's record -/

section Call

variable {κ : ℕ} {L : MemoryImage κ} {j fp : ℕ} {σ : Val} {es : List Ev} {vs : List V} {kfps : List ℕ}
  {hdr : E × E} {ck : List (Opcode → ℕ)} {X : SX}

/-- **A call of the path, its record's checks passed, holds.** -/
theorem callHolds_of (hF : FrameHolds L j fp σ es vs kfps hdr) (hK : KidsRun L σ es kfps ck)
    (hw : walk σ (coreOf j).body = .ret es vs) (hl : lastOkS (coreOf j).body = true)
    (hp : Pins X j) (hpin : pinOk X = true) (ht : tabsOk X = true) (hv : vcOk X.vc (certOf j).locs = true)
    {i x t : ℕ} {c : Call} {e : Ev} (he : e ∈ es) (hc : e.call? = some c)
    (hf : c.f ≠ (coreOf j).name) (htk : c.rets ≠ [] → c.taken = true) (hu : ∀ v ∈ c.args ++ c.rets, v ∈ e.uses)
    (hs : siteOkS X c.args c.rets (cQ x) (X.entry + cR x) t = true)
    (hin : ∀ d ∈ cQ x :: cellsV X (c.args ++ c.rets), 2 ≤ d ∧ d < X.fs)
    (hfr : frameOk X i (cellsV X (c.args ++ c.rets)) = true)
    (hself : cKind x ≠ ctlDispatch → ∃ na nr, calleeOk X c.f na nr (cTgt x) = true) :
    CallHolds L fp X.D i x := by
  obtain ⟨i', hi'⟩ : ∃ i', (calls es)[i']? = some c := List.mem_iff_getElem?.1 (List.mem_filterMap.2 ⟨e, he, hc⟩)
  have hlt : i' < kfps.length := by rw [hF.len]; exact (List.getElem?_eq_some_iff.1 hi').1
  have hk : kfps[i']? = some kfps[i'] := List.getElem?_eq_getElem hlt
  generalize kfps[i'] = kfp at hk
  unfold siteOkS at hs
  cases hss : siteS X c.args c.rets with
  | none => rw [hss] at hs; cases hs
  | some s =>
  rw [hss] at hs
  simp only [Bool.and_eq_true, Nat.beq_eq] at hs
  obtain ⟨⟨hsq, hsr⟩, -⟩ := hs
  have hsite : siteOf j c = some s := by rw [← hss]; unfold siteS siteOf; rw [hp.P]
  have hfr' := hin
  have hq := (hF.site i' c kfp s hi' hk hsite).1 (hsq ▸ (hfr' _ List.mem_cons_self).1)
    (by rw [hsq, ← hp.fs]; exact (hfr' _ List.mem_cons_self).2)
  have hnl : ¬ ((coreOf j).loop = true ∧ i' + 1 = (calls es).length) := fun ⟨hlp, he'⟩ ↦
    hf (lastCall_of hw hlp (lastOkC_of hl) c (by rw [List.getLast?_eq_getElem?, ← he', Nat.add_sub_cancel]; exact hi'))
  have hkh : kidHdr j fp hdr es i' = (ofK (addressOfIndex s.r), ofK (addressOfIndex fp)) := by
    unfold kidHdr; rw [hi']; simp only [hnl, ↓reduceIte, hsite]
  obtain ⟨k0, k1, kargs, kself⟩ := hF.kid i' c kfp hi' hk
  rw [hkh] at k0 k1
  refine ⟨kfp, ?_, ?_, ?_, fun o2 ho2 hland ↦ ?_, fun o2 h0 h256 hkd hs1 hs2 ↦ ?_⟩
  · rw [rd, ← gpow_add, ← hsq]; exact hq
  · rw [← gpow_add, k0, hsr, (pinOk_spec hpin).2.1]
  · rw [← gpow_add, k1]
  · obtain ⟨h2, hlen, hshr⟩ := frameOk_spec hfr ho2 hland
    obtain ⟨k, rfl⟩ : ∃ k, o2 = 2 + k := ⟨o2 - 2, by omega⟩
    rw [Nat.add_sub_cancel_left] at hlen hshr
    rw [cellsV_eq, List.length_map] at hlen
    have hcell : (cellsV X (c.args ++ c.rets)).getD k 0 = vcell X (c.args ++ c.rets)[k] := by
      rw [cellsV_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]; rfl
    have hmem : (c.args ++ c.rets)[k] ∈ c.args ++ c.rets := List.getElem_mem _
    have hj : vcell X (c.args ++ c.rets)[k] = B2C.cellJ j (c.args ++ c.rets)[k] := by
      rw [vcell, vcOk_sound hv]; rfl
    have hfr2 := hfr' (vcell X (c.args ++ c.rets)[k])
      (List.mem_cons_of_mem _ (by rw [cellsV_eq]; exact List.mem_map_of_mem hmem))
    rw [hj, hp.fs] at hfr2
    refine ⟨σ (c.args ++ c.rets)[k], ?_, ?_⟩
    · rw [rd, hshr, hcell, hj, ← gpow_add]
      exact hF.val _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hu _ hmem⟩)))
        hfr2.1 hfr2.2
    · rw [← gpow_add]
      rcases Nat.lt_or_ge k c.args.length with ha | ha
      · rw [List.getElem_append_left ha]; exact kargs _ ha
      · have hr : k - c.args.length < c.rets.length := by simp only [List.length_append] at hlen; omega
        rw [List.getElem_append_right ha]
        have := (hK.2 i' c kfp hi' hk (htk (List.ne_nil_of_length_pos (by omega)))).2 _ hr
        rw [show 2 + k = 2 + c.args.length + (k - c.args.length) by omega]
        exact this
  · obtain ⟨na, nr, hco⟩ := hself hkd
    rw [← gpow_add]
    exact kself o2 (self_of hp ht hco h0 h256 hs1 hs2)

/-- **A call in scope holds.** -/
theorem force_call (hW : Walked X (coreOf j).body) (hok : X.D.L.ok = true)
    (hF : FrameHolds L j fp σ es vs kfps hdr) (hK : KidsRun L σ es kfps ck)
    (hw : walk σ (coreOf j).body = .ret es vs) (hl : lastOkS (coreOf j).body = true)
    (hp : Pins X j) (hpin : pinOk X = true) (ht : tabsOk X = true) (hv : vcOk X.vc (certOf j).locs = true)
    {B : ℕ} (hB : Taken X.D.L σ (coreOf j).body B) (i : ℕ) (h : callIn X.D B i ≠ 0) :
    CallHolds L fp X.D i (callIn X.D B i) := by
  unfold callIn at h ⊢
  simp only [natSeq_eq] at h ⊢
  generalize hx : gv Local.ctlW X.D.T.ctls i = x at h ⊢
  cases hc : (Nat.ble ctlCall (cKind x) && Nat.ble (cKind x) ctlCallIf && anc X.D (cBlk x) B)
  · rw [hc, Bool.cond_false] at h; exact absurd rfl h
  rw [hc, Bool.cond_true] at h
  rw [Bool.cond_true]
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨k3, k5⟩, ha⟩ := hc
  obtain ⟨q, s, c, st, hq, -, hcB, -, -, hci, hna, st', hs⟩ := hW.ctl i (hx ▸ h)
  obtain ⟨-, hsk⟩ := ctlStep_spec hs
  subst hci
  have hrun : cBlk x = st.B → RunsL σ 0 (coreOf j).body q := fun hb ↦ by
    rw [hb] at ha
    have hq' := hq
    rw [← hcB] at hq'
    exact Taken.runs hW (fine_of_lastOkS hl) hw (Taken.anc hW hok ha hB) hq'
  have hns : walk σ (coreOf j).body ≠ .stuck := by rw [hw]; exact Out.noConfusion
  have hname : ∀ {g : String}, (g == X.name) = false → g ≠ (coreOf j).name := fun hg e ↦ by
    rw [hp.name, ← e, beq_self_eq_true] at hg; cases hg
  cases s with
  | atom a => exact absurd rfl (hna a)
  | ite c0 z m =>
    obtain ⟨x', r, c1, hex, -⟩ := ite_spec hsk
    obtain ⟨-, hr, -, hk, -⟩ := exitAt_spec hex
    rw [hr, hx] at hk; rw [hk] at k3; exact absurd k3 (by decide)
  | match_ v arms =>
    obtain ⟨-, -, -, -, ct, chn, -, h' | ⟨-, x', r, c0, hex, -⟩⟩ := match_spec hsk
    · have hk := h'.2.1; rw [hx] at hk; rw [hk] at k5; exact absurd k5 (by decide)
    · obtain ⟨-, hr, -, hk, -⟩ := exitAt_spec hex
      rw [hr, hx] at hk; rw [hk] at k3; exact absurd k3 (by decide)
  | ret rs =>
    obtain ⟨x', r, c0, hex, -⟩ := ret_spec hsk
    obtain ⟨-, hr, -, hk, -⟩ := exitAt_spec hex
    rw [hr, hx] at hk; rw [hk] at k5; exact absurd k5 (by decide)
  | call f args rets =>
    obtain ⟨x', r, c', hex, -, -, -, -, -, hco, hfn, hsite, hin, hfr, -⟩ := call_spec hsk
    obtain ⟨-, hr, -, -, -, hb, -⟩ := exitAt_spec hex
    rw [hx] at hr; subst hr
    have he : Ev.call f args rets ∈ es := ev_in hq (hrun hb) hw fun _ ↦ List.mem_singleton_self _
    exact callHolds_of (c := ⟨f, args, rets, true⟩) hF hK hw hl hp hpin ht hv he rfl (hname hfn) (fun _ ↦ rfl)
      (fun _ hv ↦ hv) hsite (inFr_mem hin) hfr fun _ ↦ ⟨_, _, hco⟩
  | dispatch v fs args rets =>
    obtain ⟨x', r, c', hex, -, -, -, -, -, -, -, -, -, -, -, -, hfs, hsite, hin, hfr, -⟩ := dispatch_spec hsk
    obtain ⟨-, hr, -, hkd, -, hb, -⟩ := exitAt_spec hex
    rw [hx] at hr; subst hr
    have hnot := ok_L hq (hrun hb) hns
    rw [walk1] at hnot
    obtain ⟨g, hg, hpk⟩ := pick_some fs 0 hnot
    have he : Ev.call g args rets ∈ es := ev_in hq (hrun hb) hw fun _ ↦ by
      rw [walk1, hpk]; exact List.mem_singleton_self _
    have hgn : (g == X.name) = false := by
      have := List.all_eq_true.1 hfs g hg
      simpa using this
    refine callHolds_of (c := ⟨g, args, rets, true⟩) hF hK hw hl hp hpin ht hv he rfl (hname hgn) (fun _ ↦ rfl)
      (fun _ hv ↦ hv) hsite (fun d hd ↦ inFr_mem hin d ?_) hfr fun hk ↦ absurd hkd hk
    rcases List.mem_cons.1 hd with rfl | hd
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
  | callIf cv f args =>
    by_cases hk : cKind (gv Local.ctlW X.D.T.ctls st.ci) = ctlTail
    · rw [hx] at hk; rw [hk] at k5; exact absurd k5 (by decide)
    obtain ⟨x', r, c1, c2, hex, -, -, -, -, -, -, -, -, -, -, -, hco, hfn, hsite, hin, hfr, -⟩ := callIf_spec hsk hk
    obtain ⟨-, hr, -, -, -, hb, -⟩ := exitAt_spec hex
    rw [hx] at hr; subst hr
    have hin' : ∀ d ∈ cQ r :: cellsV X (args ++ []), 2 ≤ d ∧ d < X.fs := by
      rw [List.append_nil]; exact inFr_mem hin
    have hfr' : frameOk X st.ci (cellsV X (args ++ [])) = true := by rw [List.append_nil]; exact hfr
    by_cases h0 : σ cv = 0
    · have he : Ev.skip f args ∈ es := ev_in hq (hrun hb) hw fun _ ↦ by
        simp only [walk1, h0, ↓reduceIte]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
      exact callHolds_of (c := ⟨f, args, [], false⟩) hF hK hw hl hp hpin ht hv he rfl (hname hfn)
        (fun h ↦ absurd rfl h) (fun _ hv ↦ by simpa [Ev.uses] using hv) hsite hin' hfr' fun _ ↦ ⟨_, _, hco⟩
    · have he : Ev.call f args [] ∈ es := ev_in hq (hrun hb) hw fun _ ↦ by
        simp only [walk1, h0, ↓reduceIte]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
      exact callHolds_of (c := ⟨f, args, [], true⟩) hF hK hw hl hp hpin ht hv he rfl (hname hfn)
        (fun _ ↦ rfl) (fun _ hv ↦ hv) hsite hin' hfr' fun _ ↦ ⟨_, _, hco⟩

end Call

end

end LeanVM.Guest.B2C.Cplc
