module

public import X86.Auto.ETabFree
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table` by autoproof: the return and the contract

`retStep`: from `low`'s drop, the return with `PostS` (the result's header, block and table; the registry gains the
result alone; the frame `EqTab.Post` names). `spec`: by recursion on `n` (`Spec.rec_placed`), the steps chained, the
FS base carried (`bindFs`) for the callees' `Amb`.
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
  X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k D : Nat} {m : MachineData}

/-- **The return**: `PostS`. -/
theorem retStep (hp : Placed code k) (hpre : Pre D m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 m J) (hA : At2H k m 96 (Ow D m ++ J) cF (InvF m) g st) :
    Eventually (stepX) (RetS D m) st := by
  obtain ⟨-, o, hO, hR⟩ := id hA.p
  have h := hpre.old
  have hz := h.sp
  have hwn := h.wNw
  unfold NoWrap at hwn
  have hzs : stack + D + 176 ≤ Z D (nOf m) := by unfold Z; omega
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hz
  refine hA.walk hp wF (by walk_ret) ⟨leafRetW hA (ws := [1]) retOk fun st' hm hc h1 h2 h3 h4 => ?_, trivial⟩
  have heq := leafEq hA hm (by decide +kernel)
  have hl : live st'.data.dmem = live st.data.dmem := live_congr fun _ _ => heq _
  have hw : ∀ a, word st'.data.dmem a = word st.data.dmem a := fun a => word_congr fun _ _ => heq _
  have hb : EqTableSerial.blk m st'.data = o := by
    unfold EqTableSerial.blk; rw [hw]; exact hO.hd.2.1
  have hkp : ∀ p, p ≠ o → live st'.data.dmem p = live m.dmem p := fun p hp => by
    rw [hl]; exact hR p (by simpa using hp)
  refine ⟨h1, h2, ⟨⟨by rw [hw]; exact hO.hd.1, by rw [hw]; exact hO.hd.2.2, by rw [hb]; exact hO.b.ne,
    by rw [hb]; exact hO.b.al,
    by rw [hb]; exact ⟨hO.b.fr.1, hO.b.fr.2.1, fun i hi => by rw [heq]; exact hO.b.fr.2.2.1 i hi,
      hO.b.fr.2.2.2⟩, by rw [hb, hl]; exact hO.b.lv, fun p hp _ => hkp p (by rwa [hb] at hp),
    by rw [hb]; exact fun j hj => by rw [hw, hw]; exact hO.t j hj, h4.mono fun a ha => ?_, h3⟩,
    ⟨by rw [hb, hl]; exact hO.b.lv, fun p hp => hkp p (by rwa [hb] at hp), by rw [hb]; exact hO.b.was⟩⟩⟩
  have hwz := z_eq D m
  have hwb : (winBase m 96 (cw D m)).toNat = (rspOf m).toNat - Z D (nOf m) := by rw [winB]; exact hK
  rcases ha with (ha | ⟨o', ho', ha⟩ | ⟨o', ho', _⟩) | ⟨r, hr, b, n, hbn, ha⟩
  · refine .inr (.inl ((inRange_iff (by omega)).mpr ?_))
    have := (inRange_iff (by rw [toNat_below (by omega)]; omega)).mp ha
    rw [toNat_below (by omega)] at this
    omega
  · rcases List.mem_append.mp ho' with ho' | ho'
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho'
      rcases ho' with rfl | rfl
      · dsimp only at ha
        refine .inr (.inl ((inRange_iff (by omega)).mpr ?_))
        have := (inRange_iff (by omega)).mp ha
        omega
      · exact .inr (.inr (.inl ha))
    · have h1' := hJ.2 o' ho'
      have h0 := hJ.1 o' ho' 0 (by rw [h1']; omega)
      rw [BitVec.add_zero] at h0
      rw [h1'] at ha
      have : a = o'.1 := by unfold InRange at ha; bv_omega
      subst this
      exact .inr (.inr (.inr h0))
  · simp [Cut2H.H, heapOf, show cF.heap = [] by decide +kernel] at ho'
  · rw [List.mem_singleton] at hr
    subst hr
    have hbn' : (cF.regions g)[1]? = some (b, n) := hbn
    rw [Cut.regions_get, show cF.rs[1]? = some (5, 24) by decide +kernel] at hbn'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbn'
    obtain ⟨rfl, rfl⟩ := hbn'
    rw [Fixed.rdi hA.fixed] at ha
    exact .inl ha

/-- **`multilinear::eq_table`**: its contract (`Pre` with `Amb`, `PostS`), given `eq_table_serial`'s, `map_collect`'s
(`MCSpec`) and libc's allocator. -/
theorem spec (hp : Placed code k) (hx : ExtFs) (hlibc : Alloc.Libc)
    (hser : Spec (Labels.label serL) Auto.ETS.Pre Auto.ETS.Post) (hmc : MCSpec D) :
    Spec (Host.addrOf k) (fun m => Pre D m ∧ Amb (Z D (nOf m)) m) (PostS D) :=
  Spec.rec_placed hp X86.Code.F.Multilinear_eq_table_522dbc3e.entry_at (fun m => nOf m)
    fun n ih m ⟨⟨hpre, ha⟩, hn⟩ =>
    bindFs hx (entry hp hx hser hpre) fun _ h hfs => h.elim (fun hr => .done _ hr) fun ⟨_, _, hJ, hJa, hA⟩ =>
      bindFs hx (recStep hp hx hpre ha (by subst hn; exact ih) hJ hJa hA hfs) fun _ ⟨_, _, hJ2, hJa2, hB⟩ hfs2 =>
        bindFs hx (mcStep hp hx hpre ha hmc hJ2 hJa2 hB (hfs2.trans hfs)) fun _ ⟨_, _, hJ3, hJa3, hC⟩ _ =>
          (frHStep hp hlibc hpre hJ3 hJa3 hC).bind fun _ ⟨_, _, hJ4, hJa4, hS⟩ =>
            (frLStep hp hlibc hpre hJ4 hJa4 hS).bind fun _ ⟨_, _, hJ5, _, hF⟩ => retStep hp hpre hJ5 hF

end

end

end X86.Auto.ETab
