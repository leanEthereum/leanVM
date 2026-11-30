module

public import X86.Auto.GPowVCuts
public import X86.Pilot.GPowersTask
public meta import X86.Auto.GPowVCuts
public meta import X86.Sym

/-!
# `g_powers`' pool task by autoproof

`X86.Pilot.GPowersTask.spec`'s contract again, written as the loop's invariant over the named values (`Inv`), what
`g_pow` gives (`InvC`), slot `i` carved (`InvS`), and one step per cut whose leaves are taken by their kind of stop
(`leafNext`, `leafExit`, the call), never by position. The location maps are `GPowCuts`' (`auto_cut`); no register,
frame offset or directive index appears below.
-/

namespace X86.Auto.GPowV

open X86 X86.Sym X86.Cfg X86.Auto.GPowVarCode X86.Pilot X86.Pilot.GPowersTask

@[expose] public section

sym_walk wE := run code jumps [hd] 0 cE.toCut2.S
sym_walk wH := run code jumps [hd] hd cH.toCut2.S
sym_walk wS := run code jumps [hd] cC.i cS.toCut2.S

/-- `i`. -/
abbrev iN (g : Nat → BitVec 64) : Nat := (g 18).toNat

section
variable [XHost] {k : Nat} {m : MachineData}

/-- **The loop's invariant**: `s ≤ i < e`, the base, slots `s..i` written. -/
def Inv (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  sOf m ≤ iN g ∧ iN g < eOf m ∧ g 19 = baseOf m ∧
    ∀ t, sOf m ≤ t → t < iN g → word d.dmem (slotA m t) = gpowE m (t % 2 ^ 32)

/-- Back from `g_pow`: its result. -/
def InvC (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Inv m g d ∧ g 21 = gpowE m (iN g % 2 ^ 32)

/-- Slot `i` carved. -/
def InvS (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvC m g d ∧ g 20 = slotA m (iN g)

/-! ## The slots, the heap range -/

theorem slots_pair {g : Nat → BitVec 64} (hf : Fixed m fsz g) (h19 : g 19 = baseOf m) (hse : sOf m ≤ eOf m)
    (hn : 8 * (eOf m - sOf m) < 2 ^ 64) (c : Cut) (d : MachineData) :
    (slotsT.1.eval (c.envAt k g d), (slotsT.2.eval (c.envAt k g d)).toNat) = (outOf m, 8 * (eOf m - sOf m)) := by
  have h4 : g 4 = m.regs.get64 .rsi := hf.regs .rsi
  have h3 : g 3 = m.regs.get64 .rdx := hf.regs .rdx
  simp only [slotsT, ev_bin, ev_var, ev_lit, vars_envAt, ap_add, ap_mul, ap_sub, h3, h4, h19, Prod.mk.injEq]
  unfold outOf sOf eOf at *
  refine ⟨congrArg (baseOf m + ·) (BitVec.eq_of_toNat_eq ?_), ?_⟩
  · simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rw [BitVec.toNat_mul, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), BitVec.toNat_ofNat]
    omega

theorem slotsH {g : Nat → BitVec 64} (hf : Fixed m fsz g) (h19 : g 19 = baseOf m) (hse : sOf m ≤ eOf m)
    (hn : 8 * (eOf m - sOf m) < 2 ^ 64) {c : Cut2H} (hc : c.heap = [slotsT]) {d : MachineData} :
    c.H k g d = [(outOf m, 8 * (eOf m - sOf m))] := by
  unfold Cut2H.H heapOf
  rw [hc]
  show [(slotsT.1.eval (c.envAt k g d), (slotsT.2.eval (c.envAt k g d)).toNat)] = _
  rw [slots_pair hf h19 hse hn]

/-- The slots' facts every cut needs: `e - s` slots, `8 (e - s)` bytes not wrapping. -/
theorem slots_nat (hpre : Pre m) : 8 * (eOf m - sOf m) < 2 ^ 64 ∧ (outOf m).toNat + 8 * (eOf m - sOf m) ≤ 2 ^ 64 := by
  have hn := hpre.oNw
  have ho := hpre.oK
  unfold NoWrap at hn
  unfold Apart at ho
  have := toNat_lt (F m)
  omega

/-- `base + 8 i` as a slot. -/
theorem slotX_eval {g : Nat → BitVec 64} (h19 : g 19 = baseOf m) (c : Cut) (d : MachineData) :
    slotX.eval (c.envAt k g d) = slotA m (iN g) := by
  simp only [slotX, ev_bin, ev_var, ev_lit, vars_envAt, ap_add, ap_mul, h19]
  unfold slotA
  refine congrArg (baseOf m + ·) (BitVec.eq_of_toNat_eq ?_)
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, iN]
  omega

/-- `i + 1` without wrapping. -/
theorem succ_eval {g : Nat → BitVec 64} (h : iN g + 1 < 2 ^ 64) (c : Cut) (d : MachineData) :
    ((Sym.bin .add .W64 (.var 18) (.lit 1)).eval (c.envAt k g d)).toNat = iN g + 1 := by
  simp only [ev_bin, ev_var, ev_lit, vars_envAt, ap_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  unfold iN at h ⊢
  omega

omit [XHost] in
/-- The footprint is the contract's. -/
theorem foot_xr {H : List (BitVec 64 × Nat)} (hH : H = [(outOf m, 8 * (eOf m - sOf m))]) {a : BitVec 64}
    (h : Foot m fsz [] H a) : Xr m (8 * (eOf m - sOf m)) a := by
  rcases h with h | ⟨o, ho, _⟩ | ⟨o, ho, h⟩
  · exact .inr h
  · cases ho
  · rw [hH, List.mem_singleton] at ho
    subst ho
    exact .inl h

/-- A slot below `e` is in the heap range. -/
theorem slot_within {t : Nat} (hpre : Pre m) (h1 : sOf m ≤ t) (h2 : t < eOf m) :
    Within (slotA m t) 8 (outOf m) (8 * (eOf m - sOf m)) := by
  have hn := hpre.oNw
  unfold NoWrap at hn
  unfold Within
  rw [slot_eq h1, toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## The steps -/

theorem entryE (hpre : Pre m) : At2H k m fsz [] cE (fun _ _ => True) (entryG m fsz []) ⟨m, Host.addrOf k⟩ := by
  have hwf : (cE.toCut2.envAt k (entryG m fsz []) m).WF :=
    Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (List.pairwise_pair.mpr hpre.cK.symm)
  exact At2H.ofAt2 (At2.entry2 hwf (fun w hw => nomatch hw) (fun _ _ _ _ o ho => nomatch ho) (fun o ho => nomatch ho)
    trivial) rfl (fun x hx => nomatch hx) (fun x hx => nomatch hx) List.Pairwise.nil

/-- **The entry**: the return for `e ≤ s`, else the loop's head at `i = s`. -/
theorem entry (hp : Placed code k) (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ ∃ g, At2H k m fsz [] cH (Inv m) g st ∧ iN g = sOf m)
      ⟨m, Host.addrOf k⟩ := by
  have hE := entryE (k := k) hpre
  have h4 : entryG m fsz [] 4 = m.regs.get64 .rsi := hE.fixed.regs .rsi
  have h3 : entryG m fsz [] 3 = m.regs.get64 .rdx := hE.fixed.regs .rdx
  have hn := hpre.oNw
  unfold NoWrap at hn
  refine hE.walk hp wE (by walk_ret) ?_
  repeat' apply And.intro
  all_goals first
    | trivial
    | by_stop
      (refine leafExit hE (lim := []) ?eok fun st' _ hc h1 h2 h3' h4' =>
         Or.inl ⟨h1, h2, fun t ht1 ht2 => ?_, h4'.mono fun a h => ?_, h3'⟩
       case eok => decide +kernel
       · have hc1 := hc.1
         auto_ev
         rw [h4, h3] at hc1
         unfold sOf at ht1
         unfold eOf at ht2
         omega
       · rcases h with ⟨q, hq, _⟩ | ⟨o, ho, _⟩ | ⟨o, ho, _⟩
         · cases hq
         · cases ho
         · cases ho)
      (refine leafNext hE (σ0 := namedH) (p := 1) (lim := [(0, 0, fsz)]) (B := cH0) (P' := Inv m) ?hok
         (by decide) rfl rfl fun st' _ hc => ?_
       case hok => decide +kernel
       have hc1 := hc.1
       auto_ev
       rw [h4, h3] at hc1
       have h19 : (Sym.load 1 0 8).eval (cE.envAt k (entryG m fsz []) m) = baseOf m :=
         (load_eq (r := 1) (show (cE.regions (entryG m fsz []))[1]? = some (m.regs.get64 .rdi, 8) from rfl)
           hpre.cMap (by decide)).trans (by rw [BitVec.add_zero]; rfl)
       have h18 : ((Sym.var 4).eval (cE.envAt k (entryG m fsz []) m)).toNat = sOf m := by
         simp only [ev_var, vars_envAt, h4]
         rfl
       unfold Inv iN
       rw [g'_lin (j := 18) (t := .var 4) ?l18, g'_lin (j := 19) (t := .load 1 0 8) ?l19, h18, h19]
       case l18 => decide +kernel
       case l19 => decide +kernel
       refine ⟨⟨Nat.le_refl _, by unfold sOf eOf at *; omega, rfl,
         fun t h1 h2 => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h1)).elim⟩,
         fun hA => Or.inr ⟨_, At2H.addHeap hA rfl (e := slotsT) (slots_pair hA.fixed hA.p.2.2.1 ?se
           (slots_nat hpre).1 cH0.toCut st'.data) hpre.oNw (hpre.oMap.of_kept hA.kept) (fun _ o ho => nomatch ho)
           (fun y hy => nomatch hy) ?hreg hA.p, ?_⟩⟩
       case se => unfold sOf eOf; omega
       case hreg =>
         intro r b n hb
         have hF : _ = F m := hA.fixed.base_eq
         obtain _ | r := r
         · rw [show (cH0.regions _)[0]? = some (_, 160) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
           obtain ⟨rfl, rfl⟩ := hb
           have := hpre.oK
           unfold Apart at this
           exact .inr (.inr (by unfold Apart; rw [hF]; omega))
         · cases hb
       · rw [g'_lin (j := 18) (t := .var 4) ?m18, h18]
         case m18 => decide +kernel)
      (fail "no such leaf")

/-- **The call**: from the head, `g_pow(i as u32)`; back with its result, `i` kept. -/
theorem callStep (hp : Placed code k) (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) (hpre : Pre m)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m fsz [] cH (Inv m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k m fsz [] cC (InvC m) g' st2 ∧ iN g' = iN g) st := by
  obtain ⟨hge, hlt, h19, hdone⟩ := hA.p
  unfold iN at hge hlt hdone
  obtain ⟨hn, hnw⟩ := slots_nat hpre
  have hH : cH.H k g st.data = [(outOf m, 8 * (eOf m - sOf m))] := slotsH hA.fixed h19 (by omega) hn rfl
  have hF : g 17 = F m := hA.fixed.base_eq
  have hk0 := hpre.kNw
  unfold NoWrap at hk0
  refine hA.walk hp wH (by walk_ret) ?_
  repeat' apply And.intro
  all_goals first
    | trivial
    | by_stop
      (fail "no such leaf")
      (fail "no such leaf")
      (intro st1 ⟨hm, _, hpc⟩
       have hsp : rspOf st1.data = F m + BitVec.ofNat 64 104 :=
         (hm.regs .rsp (.ptr 0 104) (by decide +kernel)).trans ((eval_ptr (sz := 160) rfl 104).trans (by rw [hF]))
       have hFd : GPow.F st1.data = F m := by unfold GPow.F; rw [hsp]; exact BitVec.add_sub_cancel _ _
       have hfr : SameOutside m.dmem st1.data.dmem (Xr m (8 * (eOf m - sOf m))) :=
         (At2H.footLeaf hA rfl (by decide) hm (lim := [(0, 0, fsz)]) (by decide +kernel) (by decide)).mono
           fun a h => foot_xr hH h
       have hk1 : Kept m.dmem st1.data.dmem := hA.kept.trans (hm.kept hA.wf)
       obtain ⟨t1, t2⟩ := tbl hpre (Nat.le_refl _) hfr
       have he : GPow.eOf st1.data = iN g % 2 ^ 32 := by
         unfold GPow.eOf
         rw [hm.regs .rdi (.un .trunc .W32 (.var 18)) (by decide +kernel)]
         exact trunc_mod (g 18)
       refine (At2H.call hA (relinE_match [] cH.toCut cC.toCut hm) hpc hg
         (gpre hpre hsp hk1 (Nat.le_refl _) hfr) rfl (B := cC) (σ0 := []) (res := [(.rax, 21)]) (resM := [])
         (lim := [(0, 0, fsz)]) (clim := [(0, 0, 104)]) (P' := InvC m) (by decide +kernel)
         fun st2 hq => ⟨?_, ?_, ?_⟩).mono fun st2 h => ⟨_, h, ?_⟩
       · refine CallEffH.nil (hq.2.1.mono fun a h => .inl ?_) hq.2.2
         rw [hFd, ← hF] at h
         exact inLim_of_inRange (sz := 160) rfl (by unfold NoWrap; rw [hF]; omega) h
       · intro q hq'
         cases hq'
       · unfold InvC Inv iN
         rw [gCH_lin (j := 18) (t := .var 18) (by decide) (by decide) ?c18,
           gCH_lin (j := 19) (t := .var 19) (by decide) (by decide) ?c19, gCH_res]
         case c18 => decide +kernel
         case c19 => decide +kernel
         simp only [ev_var, vars_envAt]
         refine ⟨⟨hge, hlt, h19, fun t h1 h2 => ?_⟩, ?_⟩
         · rw [← hdone t h1 h2, ← At2H.heapWord hA hm (lim := [(0, 0, fsz)]) (by decide +kernel) (by decide)
             (x := (outOf m, 8 * (eOf m - sOf m))) (by rw [hH]; exact List.mem_singleton_self _)
             (slot_within hpre h1 (by omega))]
           exact hq.2.1.word fun j hj h => slot_notF hpre h1 (by omega) hj (by rw [hFd] at h; exact h.mono (by omega))
         · rw [hq.1, gpowM_eq, he]
           exact gpowE_congr t1 t2 (Nat.mod_lt _ (by decide))
       · unfold iN
         rw [gCH_lin (j := 18) (t := .var 18) (by decide) (by decide) ?d18]
         · rfl
         · decide +kernel)

/-- **Slot `i` carved** from the cut after the call: no instruction run. -/
theorem carveStep (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m fsz [] cC (InvC m) g st) :
    ∃ g', At2H k m fsz [] cS (InvS m) g' st ∧ iN g' = iN g := by
  obtain ⟨⟨hge, hlt, h19, hdone⟩, h21⟩ := hA.p
  obtain ⟨hn, hnw⟩ := slots_nat hpre
  have hH : cC.H k g st.data = [(outOf m, 8 * (eOf m - sOf m))] := slotsH hA.fixed h19 (by omega) hn rfl
  have e18 : At2H.g' σS cC cS cC.toCut2.S (cC.envAt k g st.data) 18 = g 18 :=
    g'_lin (t := .var 18) (by decide +kernel)
  have e19 : At2H.g' σS cC cS cC.toCut2.S (cC.envAt k g st.data) 19 = g 19 :=
    g'_lin (t := .var 19) (by decide +kernel)
  have e21 : At2H.g' σS cC cS cC.toCut2.S (cC.envAt k g st.data) 21 = g 21 :=
    g'_lin (t := .var 21) (by decide +kernel)
  have e20 : At2H.g' σS cC cS cC.toCut2.S (cC.envAt k g st.data) 20 = slotA m (iN g) :=
    (g'_lin (t := slotX) (by decide +kernel)).trans (slotX_eval h19 _ _)
  refine ⟨_, At2H.carve hA rfl (B := cS) (σ0 := σS) (P' := InvS m) (p := 1) (by decide +kernel)
    (fun q hq b n hb => ?_) (pw_one (by decide)) (by decide +kernel) ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [cS, List.mem_singleton] at hq
    subst hq
    rw [show (cS.regions _)[1]? = some (At2H.g' σS cC cS cC.toCut2.S (cC.envAt k g st.data) 20, 8) from rfl,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, by rw [hH]; rfl, by rw [e20]; exact slot_within hpre hge hlt⟩
  · exact hge
  · exact hlt
  · exact e19.trans h19
  · exact hdone
  · rw [e21]; exact h21
  · exact e20
  · rfl

/-- **The slot**: `g_pow`'s result stored to slot `i`; the head at `i + 1`, or the return at `i + 1 = e`. -/
theorem slotStep (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m fsz [] cS (InvS m) g st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ ∃ g', At2H k m fsz [] cH (Inv m) g' st' ∧ iN g' = iN g + 1) st := by
  obtain ⟨⟨⟨hge, hlt, h19, hdone⟩, h21⟩, h20⟩ := hA.p
  obtain ⟨hn, hnw⟩ := slots_nat hpre
  have hH : cS.H k g st.data = [(outOf m, 8 * (eOf m - sOf m))] := slotsH hA.fixed h19 (by omega) hn rfl
  have he3 : (g 3).toNat = eOf m := by rw [show g 3 = m.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  have hb1 : (cS.envAt k g st.data).regions[1]? = some (g 20, 8) := rfl
  have hs : NoWrap (slotA m (iN g)) 8 := by
    have := slot_within hpre hge hlt
    unfold Within at this
    unfold NoWrap
    omega
  -- the slots: below `i` kept, `i` the result
  have slots : ∀ {S : SState} {st' : MachineState} {lim : List (Nat × Nat × Nat)},
      Match (cS.envAt k g st.data) S st'.data → writesWithin S lim = true → lim = [(1, 0, 8)] →
      loadSym S.mem 1 0 8 = .var 21 → ∀ t, sOf m ≤ t → t < iN g + 1 →
      word st'.data.dmem (slotA m t) = gpowE m (t % 2 ^ 32) := by
    intro S st' lim hm hw hl hv t h1 h2
    subst hl
    rcases Nat.lt_or_ge t (iN g) with h | h
    · have hy : NoWrap (slotA m t) 8 := by
        have := slot_within hpre h1 (by omega)
        unfold Within at this
        unfold NoWrap
        omega
      rw [At2H.keep_word hA hm hw hy fun q hq b nr hb => ?_]
      · exact hdone t h1 h
      · rw [List.mem_singleton] at hq
        subst hq
        rw [show (cS.regions g)[1]? = some (g 20, 8) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        rw [h20, slot_eq h1, slot_eq hge, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
        omega
    · obtain rfl : t = iN g := by omega
      rw [← h20, leaf_word hm hA.wf hb1 (Nat.le_refl 8), hv, ← h21]
      rfl
  refine hA.walk hp wS (by walk_ret) ?_
  repeat' apply And.intro
  all_goals first
    | trivial
    | by_stop
      (refine leafExit hA (lim := [(1, 0, 8)]) ?sok fun st' hm hc h1 h2 h3' h4 =>
         Or.inl ⟨h1, h2, fun t ht1 ht2 => slots hm ?w rfl ?v t ht1 ?_, h4.mono fun a h => foot_xr hH ?_, h3'⟩
       case sok => decide +kernel
       case w => decide +kernel
       case v => decide +kernel
       · have hc1 := hc.1
         auto_ev
         unfold iN at *
         bv_omega
       · rcases h with h | h
         · exact inLim_foot hA rfl (l := cS.dirty ++ [(1, 0, 8)]) (by decide) h
         · exact .inr h)
      (refine leafNext hA (σ0 := []) (p := 1) (lim := [(1, 0, 8)]) (B := cH) (P' := Inv m) ?tok
         (by decide) rfl rfl fun st' hm hc => ⟨?_, fun hB => Or.inr ⟨_, hB, ?_⟩⟩
       case tok => decide +kernel
       · have hc1 := hc.1
         auto_ev
         have hi : iN g + 1 < 2 ^ 64 := by unfold eOf at hlt; have := toNat_lt (m.regs.get64 .rdx); omega
         unfold Inv iN
         rw [g'_lin (j := 18) (t := .bin .add .W64 (.var 18) (.lit 1)) ?l18, g'_lin (j := 19) (t := .var 19) ?l19,
           succ_eval hi]
         case l18 => decide +kernel
         case l19 => decide +kernel
         simp only [ev_var, vars_envAt]
         refine ⟨by omega, ?_, h19, fun t h1 h2 => slots hm ?w2 rfl ?v2 t h1 h2⟩
         case w2 => decide +kernel
         case v2 => decide +kernel
         unfold iN at *
         bv_omega
       · unfold iN
         rw [g'_lin (j := 18) (t := .bin .add .W64 (.var 18) (.lit 1)) ?n18]
         · exact succ_eval (by unfold eOf at hlt; have := toNat_lt (m.regs.get64 .rdx); omega) _ _
         · decide +kernel)
      (fail "no such leaf")

/-- **The contract**, `GPowersTask.spec`'s, by the steps. -/
theorem spec (hp : Placed code k) (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with hr | ⟨g, hH, -⟩
  · exact .done _ hr
  · exact Sym.loop (Q := Ret m) (fun n st => ∃ g, n = eOf m - iN g ∧ At2H k m fsz [] cH (Inv m) g st)
      (fun _ st ⟨g, hn, hH⟩ => (callStep hp hg hpre hH).bind fun st2 ⟨g2, hC, hi2⟩ =>
        have ⟨g3, hS, hi3⟩ := carveStep hpre hC
        (slotStep hp hpre hS).mono fun st' h => h.elim .inl fun ⟨g4, hH4, hi4⟩ =>
          .inr ⟨_, by have := hH.p.2.1; omega, g4, rfl, hH4⟩) ⟨g, rfl, hH⟩

end

end

end X86.Auto.GPowV
