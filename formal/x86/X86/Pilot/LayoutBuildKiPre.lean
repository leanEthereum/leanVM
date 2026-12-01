module

public import X86.Pilot.LayoutBuildKiFam

/-!
# `cpu::layout::build`: the inputs' tasks' contracts

From `KiD`: each row's `ItemOk` in a task's view (`ki_item`), the task's precondition on every range (`ki_pre`), its
postcondition as its return in the family (`ki_out`), the tasks' contracts from `New_call_19`'s (`kiTasks`), and on the
join every row's lanes (`kiJoin`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.KeccakInputsWalks X86.Pilot.KeccakInputsTask
open X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {V : Vals} {m d m1 : MachineData} {I : BitVec 64} {s e : Nat}

omit [AllocModel] in
theorem ki_pageA (hc : KiCl m m1 I) (hen : NoWrap (execP m) 24)
    (hag : ∀ p, kiRo m p → m1.dmem.get? p = m.dmem.get? p) (p : Nat) : pageA m1 p = kiPage m p := by
  unfold pageA kiPage
  rw [ki_mPtr hc hen hag]

/-- **Row `i`'s `ItemOk`** in a task's view. -/
theorem ki_item (hD : KiD D V m d I) (hi : TaskIn (kiF m I) d s e m1) (hs : s < e) (he : e ≤ nrows m)
    (hcl : KiCl m m1 I) (hsI : sOf m1 = s) (heI : eOf m1 = e) {i : Nat} (h2 : i < e) : ItemOk m1 i := by
  have hk := hD.kin
  have hag := kiAg hD hi
  have hin : i < nrows m := by omega
  have hrow := hk.rows i hin
  have hpc := hrow.pcLt
  have eR : outR m1 = I + BitVec.ofNat 64 (200 * s) := by unfold outR; rw [hcl.out, hsI]
  have eN : outN m1 = 200 * (e - s) := by unfold outN; rw [hsI, heI]
  have rnw : NoWrap (kiRow m i) 8 := hk.rNw.shift (by omega) (by decide)
  obtain ⟨rM, rK, rO⟩ := ki_reg hD hi hs he (by decide) rnw fun p hp =>
    .inr (.inr (.inr (.inr (.inl (inSub hk.rNw (o := 116 * i) (by omega) hp)))))
  have inw : NoWrap (kiIns m i) 40 := hk.iNw.shift (by omega) (by decide)
  obtain ⟨iM', iK, iO⟩ := ki_reg hD hi hs he (by decide) inw fun p hp =>
    .inr (.inr (.inr (.inr (.inr (.inl (inSub hk.iNw (o := 40 * kiPc m i) (by omega) hp))))))
  have eA := ki_rowA hcl i
  have eI := ki_ins hk hcl hD.pn hag hin
  refine ⟨by rw [eA]; exact rM, by rw [eA]; exact rnw, by rw [eA]; exact rK, by rw [eA, eR, eN]; exact rO,
    by rw [eA, hcl.prog]; exact apSub hk.rP hk.rNw (by omega) (by decide),
    by rw [eA, hcl.mem]; exact apSub hk.rM hk.rNw (by omega) (by decide),
    by rw [ki_pc hk hcl hag hin, ki_pLen hcl hD.pn hag]; exact hpc,
    by rw [eI]; exact iM', by rw [eI]; exact inw, by rw [eI]; exact iK, by rw [eI, eR, eN]; exact iO,
    by rw [eI, hcl.prog]; exact apSub hk.iP hk.iNw (by omega) (by decide),
    by rw [eI, hcl.mem]; exact apSub hk.iM hk.iNw (by omega) (by decide),
    by rw [eI, eA]; exact (apSub (apSub hk.iR hk.iNw (o := 40 * kiPc m i) (by omega) (by decide)).symm hk.rNw
      (o := 116 * i) (by omega) (by decide)).symm,
    by rw [ki_tag hk hcl hD.pn hag hin]; exact hrow.tag, by rw [ki_odd hk hcl hD.pn hag hin]; exact hrow.odd,
    fun c hc => ?_⟩
  have eC := ki_cell hk hcl hD.pn hag hin (c := c)
  have eS := ki_src hk hcl hD.pn hD.en hag hin hc
  obtain ⟨sM, sK, sO⟩ := ki_reg hD hi hs he (by decide) (hrow.sNw c hc) fun p hp =>
    .inr (.inr (.inr (.inr (.inr (.inr ⟨i, hin, c, hc, .inr hp⟩)))))
  refine ⟨fun hlt => ?_, by rw [eS]; exact sM, by rw [eS]; exact hrow.sNw c hc, by rw [eS]; exact sK,
    by rw [eS, eR, eN]; exact sO⟩
  rw [eC, ki_mLen hcl hD.en hag] at hlt
  have hlt' : kiIn m i c := hlt
  obtain ⟨pnw, pw'⟩ := hrow.pg c hc hlt'
  have pR : ∀ p, InRange (kiPage m (kiCell m i c / 2 ^ 16)) 24 p → kiRo m p := fun p hp =>
    .inr (.inr (.inr (.inr (.inr (.inr ⟨i, hin, c, hc, .inl ⟨hlt', hp⟩⟩)))))
  obtain ⟨pM, pK, pO⟩ := ki_reg hD hi hs he (by decide) pnw pR
  rw [eC]
  refine ⟨by rw [ki_pageA hcl hD.en hag]; exact pM, by rw [ki_pageA hcl hD.en hag]; exact pnw,
    by rw [ki_pageA hcl hD.en hag]; exact pK, by rw [ki_pageA hcl hD.en hag, eR, eN]; exact pO, ?_⟩
  rw [ki_pageA hcl hD.en hag, word_of_agree pnw (by decide) fun p hp => hag p (pR p hp)]
  exact pw'

/-- **The task's precondition at every range's entry.** -/
theorem ki_pre (hD : KiD D V m d I) (hi : TaskIn (kiF m I) d s e m1) (hs : s < e) (he : e ≤ nOf d) :
    KeccakInputsTask.Pre m1 := by
  obtain ⟨hsI, heI, hcl⟩ := ki_se hD hi hs he
  have he' := he
  rw [hD.nn] at he'
  have hn := hD.n64
  have hk := hD.kin
  have hag := kiAg hD hi
  have hst := hi.stack
  have knw := stack_nw hst
  obtain ⟨klo, -, kmap⟩ := hst
  have eR : outR m1 = I + BitVec.ofNat 64 (200 * s) := by unfold outR; rw [hcl.out, hsI]
  have eN : outN m1 = 200 * (e - s) := by unfold outN; rw [hsI, heI]
  have hclo : clOf m1 = dataOf d := hi.data
  obtain ⟨pM, pK, pO⟩ := ki_reg hD hi hs he' (by decide) hD.pn fun p hp => .inl hp
  obtain ⟨mM, mK, mO⟩ := ki_reg hD hi hs he' (by decide) hD.en fun p hp => .inr (.inl hp)
  obtain ⟨-, tK, tO⟩ := ki_reg hD hi hs he' (by decide) hk.tNw fun p hp => .inr (.inr (.inl hp))
  obtain ⟨-, lK, lO⟩ := ki_reg hD hi hs he' (by decide) hk.lNw fun p hp => .inr (.inr (.inr (.inl hp)))
  have onw : NoWrap (I + BitVec.ofNat 64 (200 * s)) (200 * (e - s)) := hD.oNw.shift (by omega) (by omega)
  refine ⟨klo, kmap, knw, hi.align, hi.df, ?_, by rw [hclo]; exact hD.cNw, ?_, fun _ => ?_,
    by rw [hcl.prog]; exact pM, by rw [hcl.prog]; exact hD.pn, by rw [hcl.prog]; exact pK,
    by rw [hcl.prog, eR, eN]; exact pO, by rw [hcl.prog, hcl.mem]; exact hD.pe,
    by rw [hcl.mem]; exact mM, by rw [hcl.mem]; exact hD.en, by rw [hcl.mem]; exact mK,
    by rw [hcl.mem, eR, eN]; exact mO, fun j hj => ?_, hk.tNw, tK, by rw [eR, eN]; exact tO, fun j hj => ?_,
    hk.lNw, lK, by rw [eR, eN]; exact lO, hk.zLo, ?_, by rw [eR, eN]; exact onw, ?_,
    fun i _ h2 => ki_item hD hi hs he' hcl hsI heI (by omega)⟩
  · rw [hclo]; exact mapped_of_agree hD.cMap hD.cNw fun p hp => hi.shared p (.inl (.inl hp))
  · rw [hclo]; exact apart_of_notIn (by decide) (by decide) fun p hp hk => hi.apart p hk (.inl (.inl hp))
  · rw [heI, hcl.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact he'
  · rw [hag _ (.inr (.inr (.inl (inRange_self hk.tNw (by rw [tBytes_length] at hj; exact hj)))))]
    exact hk.tAt j hj
  · rw [hag _ (.inr (.inr (.inr (.inl (inRange_self hk.lNw
      (by rw [LanesOfCells.cellBytes_length] at hj; exact hj))))))]
    exact hk.lAt j hj
  · rw [eR, eN]
    exact mapped_of_agree (hD.oMap.shift (by omega)) onw fun p hp => hi.shared p (.inr ⟨he, hp⟩)
  · rw [eR, eN]
    exact apart_of_notIn (by omega) (by decide) fun p hp hk => hi.apart p hk (.inr ⟨he, hp⟩)

/-- **The task's postcondition is its return in the family.** -/
theorem ki_out (hD : KiD D V m d I) (hi : TaskIn (kiF m I) d s e m1) (hs : s < e) (he : e ≤ nOf d)
    {m1' : MachineData} (hq : KeccakInputsTask.Post m1 m1') : TaskOut (kiF m I) d s e m1 m1' := by
  obtain ⟨hsI, heI, hcl⟩ := ki_se hD hi hs he
  have he' := he
  rw [hD.nn] at he'
  have eR : outR m1 = I + BitVec.ofNat 64 (200 * s) := by unfold outR; rw [hcl.out, hsI]
  have eN : outN m1 = 200 * (e - s) := by unfold outN; rw [hsI, heI]
  obtain ⟨hw, hf, hsv⟩ := hq
  refine ⟨fun x h1 h2 l hl => ?_, hf.mono fun p hp => ?_, hsv⟩
  · have := hw x (by omega) (by omega) l hl
    rw [hcl.out, ki_lane hD.kin hcl hD.pn hD.en (kiAg hD hi) (by omega) hl] at this
    exact this
  · rcases hp with hp | hp
    · rw [eR, eN] at hp
      exact .inl ⟨he, hp⟩
    · exact .inr hp

/-- **`Tasks` from `New_call_19`'s contract.** -/
theorem kiTasks (h19 : Spec (Labels.label X86.Code.F.New_call_8c44fde2.sym) KeccakInputsTask.Pre KeccakInputsTask.Post)
    (hD : KiD D V m d I) : Tasks (kiF m I) d := by
  have h' : Spec (callOf d) KeccakInputsTask.Pre KeccakInputsTask.Post := by rw [hD.call]; exact h19
  exact tasks_of h' (fun _ _ _ hs he hi => ki_pre hD hi hs he) fun _ _ _ _ hs he hi hq => ki_out hD hi hs he hq

/-- **Every row's lanes** on the join. -/
theorem kiJoin {d' : MachineData} (hD : KiD D V m d I) (hj : Joined (kiF m I) d d') :
    ∀ x < nrows m, ∀ l < 25, word d'.dmem (I + BitVec.ofNat 64 (200 * x + 8 * l)) = kiLane m x l := by
  intro x hx
  refine hj.each (Res := fun x dd => ∀ l < 25, word dd (I + BitVec.ofNat 64 (200 * x + 8 * l)) = kiLane m x l)
    (fun s e m1 m1' _ _ _ hout t h1 h2 => hout.1 t h1 h2) (fun s e t dd dd' h1 h2 he hag hr l hl => ?_) x
    (by rw [hD.nn]; exact hx)
  rw [← hr l hl]
  exact word_congr fun j hj => hag _ ⟨he, by rw [addr_add]; exact inOff (by omega) (by omega)⟩

end

end

end X86.Pilot.LayoutBuild
