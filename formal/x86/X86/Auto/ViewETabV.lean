module

public import X86.Auto.ViewETabRecV
public import X86.Auto.ViewETabMCV
public import X86.Auto.ViewETabFreeV
public import X86.Auto.ViewEntry
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table` over view-native invariants: the entry, the return, the contract

`entryE`: below 16 variables the tail jump (`At2H.tailAt`, `tailV`; `eq_table_serial`'s cells among the entry's,
`etsPreV`, its effect inside ours, `etsPostV`), else `eq_table_serial(r[..10])` with its cells matched from the entry's
views (`sepE`) and its effect framed (`IA`). `retE`: `PostV` read off the views and the output's vector view, the
frame by `foot_alloc`. `specV`: the steps chained, the contract as views.
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
  X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k D : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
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
theorem rVAt (hpre : Pre D m) {d : MachineData} (hro : ∀ c ∈ roS m, SameOn m.dmem d.dmem c) (hr : rP d = rP m)
    {i : Nat} (hi : i < nOf m) : rV d i = rV m i := by
  unfold EqTableSerial.rV
  rw [hr, BitVec.add_assoc, ← BitVec.ofNat_add, rAt hpre hro (o := 16 * i) (by omega),
    rAt hpre hro (o := 16 * i + 8) (by omega)]

/-- The return with `PostV`. -/
def RetV (D : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV D m st.data

/-- `eq_table_serial`'s precondition at the tail jump: its cells among the entry's. -/
theorem etsPreV (hv : PreV D m) {d : MachineData} (ht : TailAt m d) (ho : EqTableSerial.outOf d = EqTableSerial.outOf m)
    (hr : rP d = rP m) (hn : nOf d = nOf m) : ETS.PreV d := by
  have hz : stack + 176 ≤ Z D (nOf m) := by unfold Z; omega
  have hsp := hv.sp
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hsp
  obtain ⟨a, w0, w1⟩ := hv.tw FieldMul.tableAddr (by simp [tbls])
  refine ⟨Sep.tail ht (hv.sep.sub (own' := ETS.own d) (ro' := ETS.ro d) (I := [0, 1]) (J := [2, 6]) (by decide)
    (by cells [ho]; exact wi_win (by rw [ht.rsp, hK]; omega) (by omega)) (by cells [hr, hn]) (by decide)),
    by rw [ht.rsp]; omega, ht.df.trans hv.df, by rw [hn]; exact hv.n58, a,
    by rw [ht.mem]; exact w0, by rw [ht.mem]; exact w1⟩

/-- `PostV` from `eq_table_serial`'s at the tail jump, below 16 variables. -/
theorem etsPostV (hv : PreV D m) {d d' : MachineData} (ht : TailAt m d)
    (ho : EqTableSerial.outOf d = EqTableSerial.outOf m) (hr : rP d = rP m) (hn : nOf d = nOf m) (h16 : nOf m < 16)
    (hq : ETS.PostV d d') : PostV D m d' := by
  have hz : stack + 176 ≤ Z D (nOf m) := by unfold Z; omega
  have hsp := hv.sp
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hsp
  have hw := hv.kNw
  unfold NoWrap at hw
  have hbl : EqTableSerial.blk d d' = EqTableSerial.blk m d' := by unfold EqTableSerial.blk; rw [ho]
  have hrv : rV d = rV m := funext fun i => by unfold EqTableSerial.rV; rw [hr, ht.mem]
  obtain ⟨hb, hal, hvec⟩ := hq
  rw [show szOf d = szOf m by unfold szOf lenOf; rw [hn], hbl] at hb
  rw [ho, hbl, show lenOf d = lenOf m by unfold lenOf; rw [hn], hn, hrv] at hvec
  have hW : (W 96 d).toNat = (K D m).toNat + (Z D (nOf m) - (stack + 96)) := by
    unfold W; rw [ht.rsp, toNat_below (by omega), hK]; omega
  refine ⟨(hb.tail ht).wi (I := [0, 1])
    (by cells [ho]; exact ⟨by dsimp only; rw [hW]; omega, by dsimp only; rw [hW]; omega⟩) fun c hc => ?_,
    by rw [← hbl]; exact hal,
    hvec.congrF fun j _ => (EqTab.eqTab_lt _ h16 j).symm⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · show (K D m).toNat + Z D (nOf m) ≤ 2 ^ 64; omega
  · exact hv.oNw

/-- **The entry** from the views: the frame and the output's header owned, the window below the frame read-only. -/
theorem entry0V (hv : PreV D m) :
    At2H k m 96 (Ow D m ++ []) cE (fun _ _ => True) (entryG m 96 []) ⟨m, Host.addrOf k⟩ := by
  have hz := z_eq D m
  have hsp := hv.sp
  have hnw := hv.kNw
  unfold NoWrap at hnw
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hsp
  have hF : (Fb m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  have e1 : K D m + BitVec.ofNat 64 (stack + cw D m) = Fb m := BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat _ _ (by omega), hK, hF]; omega)
  have h := Sep.cut (pre := []) (o := stack + cw D m) hv.sep (by omega)
  rw [e1, show Z D (nOf m) + 8 - (stack + cw D m) = 104 by omega] at h
  have hS : Sep m.dmem (entryCells m 96 [(5, 24)]) [(K D m, stack + cw D m)] := by
    rw [show entryCells m 96 [(5, 24)] = [(Fb m, 104), (EqTableSerial.outOf m, 24)] from rfl]
    exact h.sub (I := [1, 2]) (J := [0]) (by decide) (by cells) (by cells) (by decide)
  refine At2H.entryV (rest := [(5, 24)]) hS (by decide) (fun c hc o ho => ?_) fun o ho => ?_
  · have hp : 0 < c.2 := by
      simp only [entryCells, List.map, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact Nat.succ_pos _
    simp only [Ow, allocO, winB, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact (hS.ro c hc _ (List.mem_singleton_self _)).apart hp (by dsimp only; unfold cw; omega)
    · exact hS.reg c (List.mem_append_left _ hc)
  · simp only [Ow, allocO, winB, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · unfold NoWrap; dsimp only; omega
    · exact base_nw

/-- **The entry**: the tail jump below 16 variables, else `eq_table_serial`, `IA`. -/
theorem entryE (hp : Placed code k) (hx : ExtFs) (hser : Spec (Labels.label serL) ETS.PreV ETS.PostV)
    (hv : PreV D m) :
    Eventually (stepX) (fun st => RetV D m st ∨ Nx k D m cA (IA D m) st) ⟨m, Host.addrOf k⟩ := by
  have hE := entry0V (k := k) hv
  refine At2H.walkFs hx hp hE wE (by walk_ret) ⟨fun st' ⟨hm, hc, hpc⟩ _ => ?_, fun st1 hl _ => ?_, trivial⟩
  · have h16 : nOf m < 16 := by
      have h1 : _ = _ := hc.1
      simp only [sev_or, sev_cmp, ev_var, ev_lit, vars_envAt, Fixed.rdx hE.fixed, cmp_ult, cmp_eq,
        Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      unfold EqTableSerial.nOf reg
      rcases h1 with h | h
      · exact Nat.lt_of_lt_of_le h (by decide)
      · rw [h]; decide
    obtain ⟨d, pc⟩ := st'
    simp only [Stop.Ok] at hpc
    subst hpc
    have ht := At2H.tailAt hE rfl rfl hm (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have ho : EqTableSerial.outOf d = EqTableSerial.outOf m :=
      (At2H.argP hm (r := 1) rfl .rdi 0 (by decide +kernel)).trans
      (by rw [BitVec.add_zero, Fixed.rdi hE.fixed]; rfl)
    have hr : rP d = rP m := At2H.regKept hE hm (r := .rsi) (by decide +kernel)
    have hn : nOf d = nOf m := by unfold nOf; rw [At2H.regKept hE hm (r := .rdx) (by decide +kernel)]
    exact (tailV hser ht (etsPreV hv ht ho hr hn) fun _ hq => etsPostV hv ht ho hr hn h16 hq).mono fun _ h => .inl h
  have h16 : 15 < nOf m := by
    have h1 : _ = _ := hl.2.1.1
    simp only [sev_or, sev_cmp, ev_var, ev_lit, vars_envAt, Fixed.rdx hE.fixed, cmp_ult, cmp_eq,
      Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h1
    unfold EqTableSerial.nOf reg
    have h2 : (m.regs.get64 .rdx).toNat ≠ 15 := fun h => h1.2 (BitVec.eq_of_toNat_eq h)
    have h3 := h1.1
    simp only [BitVec.toNat_ofNat] at h3
    omega
  have hpre := hv.pre (by omega)
  have h := hpre.old
  obtain ⟨hV1, hk1⟩ := At2H.leafV hE rfl hl.1 (L := [(0, 0, 8), (0, 56, 64), (0, 64, 72), (0, 72, 80), (0, 80, 88),
    (0, 88, 96)]) (by decide +kernel) (by decide) (Views.init (sepE hv)) (I := [0, 3, 3, 3, 3, 3])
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
  obtain ⟨htA, ht0, ht1⟩ := twAt hpre hV1.ro FieldMul.tableAddr (by simp [tbls])
  have hS : Sep st1.data.dmem [(W 96 st1.data, stack + 104), (EqTableSerial.outOf st1.data, 24)]
      [(rP st1.data, 16 * nOf st1.data), (FieldMul.tableAddr, 16)] := hV1.sep.sub (I := [0, 1]) (J := [5, 9])
    (by decide) (by cells [hdi]; exact winW hpre hrs (K' := stack + 96) (by omega))
    (by cells; rw [hrP, hn1]; exact ⟨Nat.le_refl _, by dsimp only; omega⟩) (by decide)
  refine (At2H.callV hE J1.nil (win hpre) hser serOk rfl (K := stack + 96) (by omega) hl
    (fun hdf => ⟨hS, by rw [hrs, hF]; omega, hdf.trans h.df, by omega, htA, ht0, ht1⟩)
    (fun _ hq => ⟨hq.1.eff, hq.1.saved⟩) (fun c hc a ha => by
        rw [List.mem_singleton.mp hc, hdi] at ha
        exact At2H.inLim0 hE rfl (lo := 8) (hi := 32) (List.mem_singleton_self _) (by decide) ha)
    fun st2 hq => ?_).mono fun _ h' => .inr h'
  obtain ⟨hV2, hk2⟩ := hV1.callB hq.1 (I := [0, 1]) (by cells [hdi]; exact winW0 hpre hrs (by omega)) (by
    unfold szOf lenOf; rw [hn1]; decide)
  have hv := hq.2.2
  rw [hdi, show lenOf st1.data = 1024 by unfold lenOf; rw [hn1], hn1] at hv
  rw [show szOf st1.data = 16384 by unfold szOf lenOf; rw [hn1]] at hV2
  exact ⟨⟨by auto_ghosts; exact Fixed.rdx hE.fixed, by auto_ghosts; exact Fixed.rsi hE.fixed, h16⟩, _, hV2,
    hv.congrF fun j _ => EqTab.eqT_congr (fun i hi => rVAt hpre hV1.ro hrP (by omega)) j⟩

/-- **The return**: `PostV` from the views (`IF`), the frame by `foot_alloc`. -/
theorem retE (hp : Placed code k) (hpre : Pre D m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 m J) (hA : At2H k m 96 (Ow D m ++ J) cF (IF D m) g st) :
    Eventually (stepX) (RetV D m) st := by
  obtain ⟨-, o, hV, hO⟩ := id hA.p
  refine hA.walk hp wF (by walk_ret) ⟨leafRetW hA (ws := [1]) retOk fun st' hm _ h1 h2 h3 h4 => ?_, trivial⟩
  have heq := leafEq hA hm (by decide +kernel)
  have hV' := hV.ofEq heq
  have hv := hO.2.ofEq heq
  have hm1 : (o, szOf m) ∈ [(o, szOf m)] := List.mem_singleton_self _
  unfold RetV PostV
  rw [show EqTableSerial.blk m st'.data = o from hv.ptrEq]
  refine ⟨h1, h2, ⟨⟨h4.mono fun a ha => ?_, h3.2.1⟩, h3, hV'.freshB hm1, hV'.lv hm1,
    fun p hp => hV'.rg.rest p (by simpa using hp), hV.was _ hm1⟩, hO.1, hv⟩
  rcases ha with ha | ⟨r, hr, b, n, hbn, ha⟩
  · rcases foot_alloc hJ (win hpre).sp ha with ha | ha | ha
    · rw [winB, z_eq] at ha; exact .inl ⟨_, List.mem_cons_self .., ha⟩
    · exact .inr (.inl ha)
    · exact .inr (.inr ha)
  · rw [List.mem_singleton.mp hr] at hbn
    obtain ⟨rfl, rfl⟩ := region (show cF.rs[1]? = some (5, 24) by decide +kernel) hbn
    rw [Fixed.rdi hA.fixed] at ha
    exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ha⟩

/-- **`multilinear::eq_table`**, its contract as views, given `eq_table_serial`'s and `map_collect`'s as views and
libc's allocator. -/
theorem specV (hp : Placed code k) (hx : ExtFs) (hlibc : Alloc.Libc)
    (hser : Spec (Labels.label serL) ETS.PreV ETS.PostV) (hmc : MCSpecV D) :
    Spec (Host.addrOf k) (fun m => PreV D m ∧ Amb (Z D (nOf m)) m) (PostV D) :=
  Spec.rec_placed hp X86.Code.F.Multilinear_eq_table_522dbc3e.entry_at (fun m => nOf m)
    fun _ ih m ⟨⟨hv, ha⟩, hn⟩ =>
    bindFs hx (entryE hp hx hser hv) fun _ h hfs => h.elim (fun hr => .done _ hr) fun ⟨_, _, hJ, hA⟩ =>
      have hpre := hv.pre (by have := hA.p.1.2.2; omega)
      bindFs hx (recE hp hx hpre ha (by subst hn; exact ih) hJ hA hfs) fun _ ⟨_, _, hJ2, hB⟩ hfs2 =>
        bindFs hx (mcE hp hx hpre ha hmc hJ2 hB (hfs2.trans hfs)) fun _ ⟨_, _, hJ3, hC⟩ _ =>
          (frHE hp hlibc hpre hJ3 hC).bind fun _ ⟨_, _, hJ4, hS⟩ =>
            (frLE hp hlibc hpre hJ4 hS).bind fun _ ⟨_, _, hJ5, hF⟩ => retE hp hpre hJ5 hF

end

end

end X86.Auto.ETab
