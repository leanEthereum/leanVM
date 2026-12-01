module

public import X86.Auto.ViewETabRecV
public import X86.Auto.ViewETabMCV
public import X86.Auto.ViewETabFreeV
public import X86.Auto.ETab
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table` over view-native invariants: the entry, the return, the contract

`entryE`: below 16 variables the tail jump (`tailSame`, `etsPre`, `etsPost`), else `eq_table_serial(r[..10])` with
its cells matched from the entry's views (`sepE`) and its effect framed (`IA`). `retE`: `PostS` read off the views
and the output's vector view, the frame by `foot_alloc`. `specE`: the steps chained, as `spec`.
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
  X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)

@[expose] public section

section
variable [XHost] [AllocModel] {k D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem wi_offs {x : BitVec 64} {n o o' l l' : Nat} (hnw : NoWrap x n) (h1 : o' ≤ o) (h2 : o + l ≤ o' + l')
    (h3 : o' + l' ≤ n) (hl : 0 < l) : Wi (x + BitVec.ofNat 64 o, l) (x + BitVec.ofNat 64 o', l') := by
  unfold NoWrap at hnw
  show (x + BitVec.ofNat 64 o').toNat ≤ (x + BitVec.ofNat 64 o).toNat ∧ _
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

theorem nwFb (hpre : Pre D m) : NoWrap (Fb m) 104 := by
  have hF := hFb hpre
  have hK := hKm hpre
  have hsp := hpre.old.sp
  have hz := z_eq D m
  have hnw := hpre.old.wNw
  unfold NoWrap at hnw ⊢
  omega

/-- Frame bytes `[lo, hi)` above offset 56: in the frame's last cell. -/
theorem wiFr (hpre : Pre D m) (lo hi : Nat) (h : 56 ≤ lo ∧ hi ≤ 104 ∧ lo < hi := by decide) :
    Wi (fb m 96 + BitVec.ofNat 64 lo, hi - lo) (Fb m + BitVec.ofNat 64 56, 48) :=
  wi_offs (nwFb hpre) h.1 (by omega) (by omega) (by omega)

/-- `r`'s elements as at the entry. -/
theorem rVAt (hpre : Pre D m) {d : MachineData} (hro : ∀ c ∈ roT m, SameOn m.dmem d.dmem c) (hr : rP d = rP m)
    {i : Nat} (hi : i < nOf m) : rV d i = rV m i := by
  unfold EqTableSerial.rV
  rw [hr, BitVec.add_assoc, ← BitVec.ofNat_add, rAt hpre hro (o := 16 * i) (by omega),
    rAt hpre hro (o := 16 * i + 8) (by omega)]

/-- **The entry**: the tail jump below 16 variables, else `eq_table_serial`, `IA`. -/
theorem entryE (hp : Placed code k) (hx : ExtFs) (hser : Spec (Labels.label serL) Auto.ETS.Pre Auto.ETS.Post)
    (hpre : Pre D m) (ha : Amb (Z D (nOf m)) m) :
    Eventually (stepX) (fun st => RetS D m st ∨ Nx k D m cA (IA D m) st) ⟨m, Host.addrOf k⟩ := by
  have hE := entry0 (k := k) hpre
  have h := hpre.old
  refine At2H.walkFs hx hp hE wE (by walk_ret) ⟨fun st' ⟨hm, hc, hpc⟩ _ => ?_, fun st1 hl _ => ?_, trivial⟩
  · have h16 : nOf m < 16 := by
      have h1 : _ = _ := hc.1
      simp only [sev_or, sev_cmp, ev_var, ev_lit, vars_envAt, Fixed.rdx hE.fixed, cmp_ult, cmp_eq,
        Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      unfold EqTableSerial.nOf reg
      rcases h1 with h | h
      · exact Nat.lt_of_lt_of_le h (by decide)
      · rw [h]; decide
    have hs := tailSame (k := k) hpre hm
    obtain ⟨d, pc⟩ := st'
    simp only [Stop.Ok] at hpc
    subst hpc
    refine (hser d (etsPre hpre hs)).mono fun st ⟨h1, h2, h3⟩ => .inl ⟨?_, by rw [h2, hs.rsp], etsPost hpre hs h16 h3⟩
    rw [h1]; unfold X86.retOf; rw [hs.rsp, loadInt_congr fun i _ => hs.mem _]
  have h16 : 15 < nOf m := by
    have h1 : _ = _ := hl.2.1.1
    simp only [sev_or, sev_cmp, ev_var, ev_lit, vars_envAt, Fixed.rdx hE.fixed, cmp_ult, cmp_eq,
      Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h1
    unfold EqTableSerial.nOf reg
    have h2 : (m.regs.get64 .rdx).toNat ≠ 15 := fun h => h1.2 (BitVec.eq_of_toNat_eq h)
    have h3 := h1.1
    simp only [BitVec.toNat_ofNat] at h3
    omega
  obtain ⟨hV1, hk1⟩ := At2H.leafV hE rfl hl.1 (L := [(0, 0, 8), (0, 56, 64), (0, 64, 72), (0, 72, 80), (0, 80, 88),
    (0, 88, 96)]) (by decide +kernel) (by decide) (Views.init (sepE hpre ha)) (I := [0, 3, 3, 3, 3, 3])
    (by cells; exact wiRet hpre; all_goals exact wiFr hpre _ _)
  have hdi : EqTableSerial.outOf st1.data = Fb m + BitVec.ofNat 64 8 := At2H.reg0 hE rfl hl.1 (r := .rdi) 8
    (by decide +kernel)
  have hrs := rspF hE rfl hl.1 (by decide +kernel)
  have hrP : rP st1.data = rP m := (At2H.argV hl.1 .rsi 4 (by decide +kernel)).trans (Fixed.rsi hE.fixed)
  have hn1 : nOf st1.data = 10 := by
    unfold EqTableSerial.nOf reg; rw [hl.1.regs .rdx (.lit 10) (by decide +kernel)]; rfl
  have hF := hFb hpre
  have hsp := h.sp
  have hz := z_eq D m
  have hK : stack + 96 + 96 ≤ stack + cw D m := by unfold cw; omega
  have hro : ∀ c ∈ roT m, SameOn m.dmem st1.data.dmem c := fun c hc => hV1.ro c (List.mem_append_left _ hc)
  obtain ⟨htA, ht0, ht1⟩ := twAt hpre hro FieldMul.tableAddr (by simp [tbls])
  have hS : Sep st1.data.dmem [(W 96 st1.data, stack + 104), (EqTableSerial.outOf st1.data, 24)]
      [(rP st1.data, 16 * nOf st1.data), (FieldMul.tableAddr, 16)] := hV1.sep.sub (I := [0, 1]) (J := [5, 9])
    (by decide) (by cells [hdi]; exact winW hpre hrs (K' := stack + 96) (by omega))
    (by cells; rw [hrP, hn1]; exact ⟨Nat.le_refl _, by dsimp only; omega⟩) (by decide)
  refine (At2H.callV hE J1.nil (win hpre) hser serOk rfl (K := stack + 96) (by omega) hl
    (fun hdf => preS hS (by rw [hrs, hF]; omega) (hdf.trans h.df) (by omega) (by omega) htA ht0
      ht1) (fun _ hq => postS hq) (fun c hc a ha => by
        rw [List.mem_singleton.mp hc, hdi] at ha
        exact At2H.inLim0 hE rfl (lo := 8) (hi := 32) (List.mem_singleton_self _) (by decide) ha)
    fun st2 hq => ?_).mono fun _ h' => .inr h'
  have hsz : szOf st1.data = 16384 := by unfold szOf lenOf; rw [hn1]
  obtain ⟨hV2, hk2⟩ := hV1.call (postS hq).1 (I := [0, 1]) (by cells [hdi]; exact winW0 hpre hrs (by omega))
    hq.2.2.2.2.1 hq.2.2.2.2.2.1 (by omega)
  obtain ⟨p1, p2, p3, -, -, -, p7, -, -⟩ := hq
  have hln : lenOf st1.data = 1024 := by unfold lenOf; rw [hn1]
  rw [hsz] at hV2
  rw [hdi, hln] at p1 p2
  rw [hn1, hln] at p7
  exact ⟨⟨by auto_ghosts; exact Fixed.rdx hE.fixed, by auto_ghosts; exact Fixed.rsi hE.fixed, h16⟩, _, hV2,
    VecV.ofWords p3 p1 (by unfold EqTableSerial.blk; rw [hdi, BitVec.add_assoc, ← BitVec.ofNat_add]) p2 (by decide)
      (Nat.le_refl _) fun j hj => (tblV p7 j hj).trans
        (EqTab.eqT_congr (r := rV st1.data) (fun i hi => rVAt hpre hro hrP (by omega)) j)⟩

/-- **The return**: `PostS` from the views (`IF`), the frame by `foot_alloc`. -/
theorem retE (hp : Placed code k) (hpre : Pre D m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 m J) (hA : At2H k m 96 (Ow D m ++ J) cF (IF D m) g st) :
    Eventually (stepX) (RetS D m) st := by
  obtain ⟨-, o, hV, hO⟩ := id hA.p
  refine hA.walk hp wF (by walk_ret) ⟨leafRetW hA (ws := [1]) retOk fun st' hm _ h1 h2 h3 h4 => ?_, trivial⟩
  have heq := leafEq hA hm (by decide +kernel)
  have hV' := hV.ofEq heq
  have hv := hO.2.ofEq heq
  have hb : EqTableSerial.blk m st'.data = o := hv.ptrEq
  have hm1 : (o, szOf m) ∈ [(o, szOf m)] := List.mem_singleton_self _
  have hk : ∀ p, p ≠ o → live st'.data.dmem p = live m.dmem p := fun p hp => hV'.rg.rest p (by simpa using hp)
  refine ⟨h1, h2, ⟨hv.capWord (lenB hpre), hv.lenWord (lenB hpre), by rw [hb]; exact hv.nz, by rw [hb]; exact hO.1,
    by rw [hb]; exact hV'.freshB hm1, by rw [hb]; exact hV'.lv hm1, fun p hp _ => hk p (by rwa [hb] at hp),
    by rw [hb]; exact tblOf hv, h4.mono fun a ha => ?_, h3⟩, by rw [hb]; exact ⟨hV'.lv hm1, hk, hV.was _ hm1⟩⟩
  rcases ha with ha | ⟨r, hr, b, n, hbn, ha⟩
  · rcases foot_alloc hJ (win hpre).sp ha with ha | ha | ha
    · rw [winB, z_eq] at ha; exact .inr (.inl ha)
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))
  · rw [List.mem_singleton.mp hr] at hbn
    obtain ⟨rfl, rfl⟩ := region (show cF.rs[1]? = some (5, 24) by decide +kernel) hbn
    rw [Fixed.rdi hA.fixed] at ha
    exact .inl ha

/-- **`multilinear::eq_table`** over view-native invariants: `spec`'s statement. -/
theorem specE (hp : Placed code k) (hx : ExtFs) (hlibc : Alloc.Libc)
    (hser : Spec (Labels.label serL) Auto.ETS.Pre Auto.ETS.Post) (hmc : MCSpec D) :
    Spec (Host.addrOf k) (fun m => Pre D m ∧ Amb (Z D (nOf m)) m) (PostS D) :=
  Spec.rec_placed hp X86.Code.F.Multilinear_eq_table_522dbc3e.entry_at (fun m => nOf m)
    fun _ ih m ⟨⟨hpre, ha⟩, hn⟩ =>
    bindFs hx (entryE hp hx hser hpre ha) fun _ h hfs => h.elim (fun hr => .done _ hr) fun ⟨_, _, hJ, hA⟩ =>
      bindFs hx (recE hp hx hpre ha (by subst hn; exact ih) hJ hA hfs) fun _ ⟨_, _, hJ2, hB⟩ hfs2 =>
        bindFs hx (mcE hp hx hpre ha hmc hJ2 hB (hfs2.trans hfs)) fun _ ⟨_, _, hJ3, hC⟩ _ =>
          (frHE hp hlibc hpre hJ3 hC).bind fun _ ⟨_, _, hJ4, hS⟩ =>
            (frLE hp hlibc hpre hJ4 hS).bind fun _ ⟨_, _, hJ5, hF⟩ => retE hp hpre hJ5 hF

end

end

end X86.Auto.ETab
