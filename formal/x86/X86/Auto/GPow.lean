module

public import X86.Auto.GPowCuts
public import X86.Auto.Vc
public import X86.Pilot.GPowersTask
public meta import X86.Auto.GPowCuts
public meta import X86.Sym

/-!
# `g_powers`' pool task by autoproof

`X86.Pilot.GPowersTask.spec`'s contract again: the loop's invariant over the named values (`Inv`), what `g_pow`
gives (`InvC`), slot `i` carved (`InvS`), one step per cut whose leaves are taken by their kind of stop. The cuts
are `GPowCuts`' skeleton's; no register, frame offset, directive or leaf order appears below.
-/

namespace X86.Auto.GPow

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_390ccfe5 X86.Pilot X86.Pilot.GPowersTask

@[expose] public section

sym_walk wE := run code jumps (heads code jumps) 0 cE.toCut2.S
sym_walk wH := run code jumps (heads code jumps) cH.i cH.toCut2.S
sym_walk wS := run code jumps (heads code jumps) cS.i cS.toCut2.S

abbrev iN (g : Nat → BitVec 64) : Nat := (g 18).toNat

section
variable [XHost] {k : Nat} {m : MachineData}

/-- Slot `t` holds `g_pow(t as u32)`. -/
abbrev gp (m : MachineData) (t : Nat) (d : DataMem) (a : BitVec 64) : Prop := word d a = gpowE m (t % 2 ^ 32)

/-- **The loop's invariant**: `s ≤ i < e`, the base, the slots' range, slots `s..i` written. -/
def Inv (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  sOf m ≤ iN g ∧ iN g < eOf m ∧ g 19 = baseOf m ∧ g 22 = outOf m ∧ (g 23).toNat = 8 * (eOf m - sOf m) ∧
    Elems (gp m) d.dmem (baseOf m) 8 (sOf m) (iN g)

def InvC (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := Inv m g d ∧ g 21 = gpowE m (iN g % 2 ^ 32)

def InvS (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := InvC m g d ∧ g 20 = slotA m (iN g)

/-! ## The contract's facts -/

theorem slot_within (hpre : Pre m) {t : Nat} (h1 : sOf m ≤ t) (h2 : t < eOf m) :
    Within (slotA m t) 8 (outOf m) (8 * (eOf m - sOf m)) := by
  have hn := hpre.oNw
  unfold NoWrap at hn
  unfold Within
  rw [slot_eq h1, toNat_add_ofNat _ _ (by omega)]
  omega

/-- `g_pow`'s precondition from the caller's footprint and its window inside the stack. -/
theorem gpreW (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem
    (Xr m (8 * (eOf m - sOf m)))) (h1 : 104 ≤ (rspOf d).toNat) (hw : Within (rspOf d - BitVec.ofNat 64 104) 112
    (F m) 160) (hal : (rspOf d).toNat % 16 = (rspOf m).toNat % 16) : GPow.Pre d :=
  ⟨h1, hal.trans hpre.al, mapped_within hw hpre.kNw (hpre.kMap.of_kept hk), nowrap_within hw hpre.kNw,
    hpre.lMap.of_kept hk, hpre.lNw, hpre.hMap.of_kept hk, hpre.hNw,
    hpre.mAt.of_sameOutside hf fun _ hj => notX hpre hpre.mNw hpre.oM.symm hpre.mF (Nat.le_refl _) hj, hpre.mNw,
    (apart_within hw hpre.lk.symm).symm, (apart_within hw hpre.hk.symm).symm, (apart_within hw hpre.mF.symm).symm,
    hpre.lh⟩

/-- The footprint at a cut of the loop is the contract's. -/
theorem foot_xr {c : Cut2H} (hc : c.heap = [(.var 22, .var 23)]) {g : Nat → BitVec 64} {d0 : MachineData}
    (h : Inv m g d0)
    {d : MachineData} {a : BitVec 64} (hf : Foot m 152 [] (c.H k g d) a) : Xr m (8 * (eOf m - sOf m)) a := by
  rw [H_vars hc, h.2.2.2.1, h.2.2.2.2.1] at hf
  exact foot_one hf

/-- Slots `s..hi` in the slots' range. -/
theorem slotsIn (hpre : Pre m) {hi : Nat} (h : hi ≤ eOf m) :
    ElemsIn (baseOf m) 8 (sOf m) (outOf m, 8 * (eOf m - sOf m)) hi :=
  ⟨by decide, hpre.oNw, by omega, fun _ h1 _ => slot_eq h1⟩

/-- The slots' bytes fit below `2 ^ 64`. -/
theorem slots_lt (hpre : Pre m) : 8 * (eOf m - sOf m) < 2 ^ 64 := by
  have hn := hpre.oNw
  have ho := hpre.oK
  unfold NoWrap at hn
  unfold Apart at ho
  have := toNat_lt (F m)
  omega

omit [XHost] in
/-- `base + 8 i` as a slot. -/
theorem slot_val (x y : BitVec 64) : x + y * 8#64 = x + BitVec.ofNat 64 (8 * y.toNat) :=
  congrArg (x + ·) (by bv_omega)

/-! ## The steps -/

/-- **The entry**: the return for `e ≤ s`, else the loop's head at `i = s`. -/
theorem entry (hp : Placed code k) (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ ∃ g, At2H k m 152 [] cH (Inv m) g st ∧ iN g = sOf m)
      ⟨m, Host.addrOf k⟩ := by
  have hE : At2H k m 152 [] cE _ _ _ := entryH (Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩
    (List.pairwise_pair.mpr hpre.cK.symm))
  have hb : (Sym.load 1 0 8).eval (cE.envAt k (entryG m 152 []) m) = baseOf m := by
    rw [ev_load (b := m.regs.get64 .rdi) rfl hpre.cMap (by decide), show ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x
      from BitVec.add_zero]
    rfl
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves
    (refine leafRet hE (by decide +kernel) fun st' _ hc h1 h2 h3 h4 => .inl ⟨h1, h2, fun t ht1 ht2 => ?_,
       h4.mono fun _ h => .inr (foot_nil h), h3⟩
     auto_vc [sOf, eOf])
    (refine leafAdd hE (σ0 := named) (B := cH) (P' := Inv m) (by decide +kernel) fun st' hm hc x l hxl => ?_
     rw [H_vars rfl, List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hxl
     obtain ⟨rfl, rfl⟩ := hxl
     have h8 := slots_lt hpre
     auto_vc [Inv, iN, hb, sOf, eOf, outOf, slot_val]
     all_goals try rw [show ((m.regs.get64 .rdx - m.regs.get64 .rsi) * 8#64).toNat = 8 * (eOf m - sOf m) by
       unfold eOf sOf at *; auto_bv]
     · exact hpre.oNw
     · exact hpre.oMap.of_kept (hm.kept hE.wf)
     · exact sep_frame rfl (by auto_vc; exact hpre.oK)
     · exact fun hB => .inr ⟨_, hB, by auto_vc [iN]⟩)
    (fail "no call")

/-- `g_pow` on the stack. -/
theorem gpowS (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) : StackSpec gpowL GPow.Pre GPow.Post 104 :=
  ⟨hg, fun _ _ h => ⟨h.2.1, h.2.2⟩⟩

/-- **The call**: from the head, `g_pow(i as u32)`; back with its result, `i` kept. -/
theorem callStep (hp : Placed code k) (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) (hpre : Pre m)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 152 [] cH (Inv m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k m 152 [] cC (InvC m) g' st2 ∧ iN g' = iN g) st := by
  obtain ⟨hge, hlt, h19, h22, h23, hdone⟩ := id hA.p
  have hX : ∀ {d : MachineData}, SameOutside m.dmem d.dmem (Foot m 152 [] (cH.H k g st.data)) →
      SameOutside m.dmem d.dmem (Xr m (8 * (eOf m - sOf m))) := fun hf => hf.mono fun _ => foot_xr rfl hA.p
  refine hA.walk hp wH (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callStack hA (gpowS hg) (res := [(.rax, 21)]) (B := cC) (P' := InvC m)
       (by decide +kernel) rfl (fun _ _ hk hf _ h1 hw hal => gpreW hpre hk (hX hf) h1 hw hal)
       (fun st1 st2 hm hf hq hk => ?_) st1 hl).mono fun st2 h => ⟨_, h, ?_⟩
     · obtain ⟨t1, t2⟩ := tbl hpre (Nat.le_refl _) (hX hf)
       auto_vc [InvC, Inv, iN]
       · exact hdone.keepH (local_word _) hk (x := (outOf m, 8 * (eOf m - sOf m)))
           (by rw [H_vars rfl, h22, h23]; exact List.mem_singleton_self _) (slotsIn hpre (Nat.le_of_lt hlt))
       · rw [hq.1, gpowM_eq, gpowE_congr t1 t2 (show GPow.eOf st1.data < 2 ^ 32 from Nat.mod_lt _ (by decide))]
         unfold GPow.eOf
         rw [hm.regs .rdi (.un .trunc .W32 (.var 18)) (by decide +kernel), ev_un, ev_var, vars_envAt, trunc_mod]
     · auto_vc [iN])

/-- **The slot**: slot `i` carved, `g_pow`'s result stored to it; the head at `i + 1`, or the return. -/
theorem slotStep (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hC : At2H k m 152 [] cC (InvC m) g st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ ∃ g', At2H k m 152 [] cH (Inv m) g' st' ∧ iN g' = iN g + 1) st := by
  obtain ⟨⟨hge, hlt, h19, h22, h23, hdone⟩, h21⟩ := id hC.p
  have hA := At2H.carveH hC 20 8 0 slotX (P' := InvS m) (B := cS) (by decide +kernel) (by rw [H_vars rfl]; rfl)
    (by auto_vc [h19, h22, h23, slot_val]; exact slot_within hpre hge hlt)
    (by auto_vc [InvS, InvC, Inv, iN, slot_val, h19])
  have hI := hA.p
  have hiN : iN (carveG cC cS 20 slotX (cC.envAt k g st.data)) = iN g := by auto_vc [iN]
  have h20 : carveG cC cS 20 slotX (cC.envAt k g st.data) 20 = slotA m (iN g) := hiN ▸ hI.2
  have hb1 : (cS.regions (carveG cC cS 20 slotX (cC.envAt k g st.data)))[1]? = some (slotA m (iN g), 8) := by
    rw [← h20]
    rfl
  -- slots `s..i` kept, slot `i` the result
  have slots : ∀ {S : SState} {st' : MachineState},
      Match (cS.envAt k (carveG cC cS 20 slotX (cC.envAt k g st.data)) st.data) S st'.data →
      onlyIn cS 1 S = true → loadSym S.mem 1 0 8 = .var 21 →
      Elems (gp m) st'.data.dmem (baseOf m) 8 (sOf m) (iN g + 1) := fun hm ho hv =>
    At2H.pushElem hA hm (local_word _) ho hb1 (x := (outOf m, 8 * (eOf m - sOf m)))
      (by rw [H_vars rfl, hI.1.1.2.2.2.1, hI.1.1.2.2.2.2.1]; exact List.mem_singleton_self _)
      (slotsIn hpre (Nat.succ_le_of_lt hlt)) hge hdone (by
      rw [gp, show baseOf m + BitVec.ofNat 64 (8 * iN g) = slotA m (iN g) from rfl, ← h21,
        leaf_word hm hA.wf hb1 (Nat.le_refl 8), hv]
      auto_ghosts)
  refine hA.walk hp wS (by walk_ret) ?_
  auto_leaves
    (refine leafRet hA (by decide +kernel) fun st' hm hc h1 h2 h3 h4 => .inl ⟨h1, h2, fun t ht1 ht2 => ?_,
       h4.mono fun _ h => foot_xr rfl hI.1.1 h, h3⟩
     have := slots hm (by decide +kernel) (by decide +kernel) t ht1
     auto_vc [iN, eOf]
     exact this (by auto_bv))
    (refine leafTo hA (σ0 := []) (B := cH) (P' := Inv m) (by decide +kernel) fun st' hm hc => ⟨?_, fun hB =>
       .inr ⟨_, hB, by auto_vc [iN, eOf]⟩⟩
     have := slots hm (by decide +kernel) (by decide +kernel)
     auto_vc [Inv, iN, sOf, eOf]
     rwa [show (g 18 + 1#64).toNat = (g 18).toNat + 1 by auto_bv])
    (fail "no call")

/-- **The contract**, `GPowersTask.spec`'s, by the steps. -/
theorem spec (hp : Placed code k) (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) :
    Spec (Host.addrOf k) Pre Post := fun m hpre => (entry hp hpre).bind fun _ h => h.elim (.done _) fun ⟨g, hH, _⟩ =>
  Sym.loop (Q := Ret m) (fun n st => ∃ g, n = eOf m - iN g ∧ At2H k m 152 [] cH (Inv m) g st)
    (fun _ _ ⟨_, hn, hH⟩ => (callStep hp hg hpre hH).bind fun _ ⟨_, hC, hi2⟩ =>
      (slotStep hp hpre hC).mono fun _ h => h.elim .inl fun ⟨g4, hH4, hi4⟩ =>
        .inr ⟨_, by have := hH.p.2.1; omega, g4, rfl, hH4⟩) ⟨g, rfl, hH⟩

end

end

end X86.Auto.GPow
