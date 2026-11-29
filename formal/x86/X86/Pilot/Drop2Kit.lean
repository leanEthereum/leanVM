module

public import X86.Pilot.Drop2Walks
public import X86.Pilot.Drop5Spec

/-!
# `<Vec<Result<(F128, Hints), AggregateError>> as Drop>::drop`: the points and their facts

As `Drop5Kit`: the places as numbers, `Com` and `Pt` (the blocks freed so far a prefix `L`), a walk between points,
a callee's effect appended (`eff_app`, `com_eff`), `free` on the next block (`free_step`).
-/

namespace X86.Pilot.Drop2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf notIn_apart)
open X86.Pilot.Drop5 (eAt vv same_word same_cap same_ptr same_len pM nM nw buf_ne buf_zero)

@[expose] public section

def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 32
def el (m : MachineData) (i : Nat) : BitVec 64 := eAt (pM m) i

theorem saves_off : ∀ p ∈ saves, 16 ≤ p.2 ∧ p.2 + 8 ≤ 32 := by decide

theorem savesOk_spec {S : SState} (h : savesOk S = true) : ∀ p ∈ saves, loadSym S.mem 0 p.2 8 = .reg p.1 := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simpa only [beq_iff_eq] using this

theorem com_spec {S : SState} (h : com S = true) : S.reg .rbp = some (.reg .rbp) ∧ S.reg .r12 = some (.reg .r12) ∧
    S.reg .r13 = some (.reg .r13) ∧ S.reg .r15 = some (.reg .r15) := by
  simp only [com, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem mid_spec {S : SState} (h : mid S = true) :
    com S = true ∧ S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S [(0, 0, 8)] = true ∧
      S.reg .r14 = some (.ptr 1 40) ∧ S.reg .rbx = some (.reg .rbx) := by
  simp only [mid, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩

theorem cl_spec {S : SState} (h : cl S = true) :
    com S = true ∧ S.reg .rsp = some (.ptr 0 0) ∧ writesWithin S [(0, 0, 8)] = true ∧
      S.reg .r14 = some (.ptr 1 40) ∧ S.reg .rbx = some (.reg .rbx) := by
  simp only [cl, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩

theorem off_notIn {a : BitVec 64} {o i : Nat} (hw : a.toNat + 40 ≤ 2 ^ 64) (ho : 8 ≤ o) (hi : o + i < 40) :
    ¬InRange a 8 (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega

section
variable [AllocModel] {m : MachineData}

def pre (m : MachineData) (i : Nat) : List (BitVec 64 × Nat) := blks m.dmem (pM m) i

theorem nums (hpre : Pre m) : (F m).toNat = (rspOf m).toNat - 32 ∧ (W m).toNat = (rspOf m).toNat - K ∧
    (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ K = stack + 96 := by
  have h := hpre.sp; have w := hpre.wNw; unfold NoWrap at w
  have hK : K = stack + 96 := rfl
  have hW : (W m).toNat = (rspOf m).toNat - K := by unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  exact ⟨by unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega, hW, by rw [hW] at w; omega, hK⟩

theorem F_eq (hpre : Pre m) : F m = W m + BitVec.ofNat 64 (stack + 64) := by
  obtain ⟨hF, hW, hr, hK⟩ := nums hpre
  have := hpre.sp
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), hF, hW]
  omega

theorem el_nat (hpre : Pre m) {i : Nat} (hi : i < nM m) : (el m i).toNat = (pM m).toNat + 48 * i := by
  have := hpre.tNw; unfold NoWrap at this
  exact toNat_add_ofNat _ _ (by omega)

theorem own_later (hpre : Pre m) {d : MachineData} {L r : List (BitVec 64 × Nat)} (hL : blkM m = L ++ r)
    (he : Eff m d L (W m) K) {b : BitVec 64 × Nat} (hb : b ∈ r) :
    live d.dmem b.1 = some b.2 ∧ Mapped d.dmem b.1 b.2 ∧ SameB m.dmem d.dmem b.1 b.2 := by
  have hbm : b ∈ blkM m := by rw [hL]; exact List.mem_append_right _ hb
  have hd : ∀ b' ∈ L, b'.1 ≠ b.1 ∧ Apart b'.1 b'.2 b.1 b.2 := by
    have h := hpre.dist
    rw [hL, List.pairwise_append] at h
    exact fun b' hb' => h.2.2 b' hb' b hb
  have hLm : ∀ b' ∈ L, b' ∈ blkM m := fun b' hb' => by rw [hL]; exact List.mem_append_left _ hb'
  obtain ⟨-, hl, hm, hn, hg, hw, -⟩ := hpre.own b hbm
  have hS : SameB m.dmem d.dmem b.1 b.2 := fun i hi => he.2.2.1 _ (by
    rintro (⟨b', hb', h⟩ | h | h)
    · exact notIn_of_apart (hd b' hb').2.symm hn (hpre.own b' (hLm b' hb')).2.2.2.1 hi h
    · exact notIn_of_apart hg hn base_nw hi h
    · exact notIn_of_apart (hw.mono (Nat.le_refl _) (by omega)) hn (hpre.wNw.mono (by omega)) hi h)
  exact ⟨(he.2.1 _ fun b' hb' => (hd b' hb').1.symm).trans hl, fun i hi => by rw [hS i hi]; exact hm i hi, hS⟩

theorem wmap (hpre : Pre m) {d : MachineData} {L r : List (BitVec 64 × Nat)} (hL : blkM m = L ++ r)
    (he : Eff m d L (W m) K) : Mapped d.dmem (W m) (K + 8) :=
  he.mapped hpre.wMap hpre.wNw fun b hb => by
    obtain ⟨-, -, -, hn, -, hw, -⟩ := hpre.own b (by rw [hL]; exact List.mem_append_left _ hb)
    exact ⟨hn, hw.symm⟩

theorem fmap (hpre : Pre m) {d : MachineData} {L r : List (BitVec 64 × Nat)} (hL : blkM m = L ++ r)
    (he : Eff m d L (W m) K) : Mapped d.dmem (F m) 40 := by
  rw [F_eq hpre]; exact (wmap hpre hL he).shift (by rw [show K = stack + 96 from rfl]; omega)

theorem eff_walk (hpre : Pre m) {d d' : MachineData} {L r : List (BitVec 64 × Nat)} (hL : blkM m = L ++ r)
    (he : Eff m d L (W m) K) (hs : SameOutside d.dmem d'.dmem (InRange (F m) 32)) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) : Eff m d' L (W m) K := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have w0 := hpre.wNw; unfold NoWrap at w0
  refine DropFields.Eff.keep he (hs.mono fun q h => ?_) hk hdf (hpre.wNw.mono (by omega))
    (hpre.wG.mono (by omega) (Nat.le_refl _)) fun b hb => ?_
  · revert h; range_omega
  · obtain ⟨-, -, -, hn, hg, hw, -⟩ := hpre.own b (by rw [hL]; exact List.mem_append_left _ hb)
    exact ⟨hn, hg, hw.mono (Nat.le_refl _) (by omega)⟩

/-- **A callee's blocks appended**: the next blocks of the list, freed within the stack range. -/
theorem eff_app (hpre : Pre m) {d d2 : MachineData} {L bs r : List (BitVec 64 × Nat)} (hL : blkM m = L ++ (bs ++ r))
    (he : Eff m d L (W m) K) {WB : BitVec 64} {WN : Nat} (hf : Eff d d2 bs WB WN)
    (hw : ∀ q, InRange WB WN q → InRange (W m) K q) : Eff m d2 (L ++ bs) (W m) K := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hLm : ∀ b' ∈ L, b' ∈ blkM m := fun b' hb' => by rw [hL]; exact List.mem_append_left _ hb'
  have hbm : ∀ b' ∈ bs, b' ∈ blkM m := fun b' hb' => by
    rw [hL]; exact List.mem_append_right _ (List.mem_append_left _ hb')
  have hd := hpre.dist
  rw [hL, List.pairwise_append] at hd
  refine he.trans (hf.widen hw) (hpre.wNw.mono (by omega)) (fun b' hb' => ?_) fun b1 hb1 b2 hb2 => ?_
  · obtain ⟨-, -, -, hn, hg, hw, -⟩ := hpre.own b' (hLm b' hb')
    exact ⟨hn, hg, hw.mono (Nat.le_refl _) (by omega)⟩
  · obtain ⟨h1, h2⟩ := hd.2.2 b1 hb1 b2 (List.mem_append_left _ hb2)
    exact ⟨h1, (hpre.own b2 (hbm b2 hb2)).2.2.2.1, h2⟩

structure Com (m d : MachineData) : Prop where
  rbp : reg d .rbp = reg m .rbp
  r12 : reg d .r12 = reg m .r12
  r13 : reg d .r13 = reg m .r13
  r15 : reg d .r15 = reg m .r15
  sv : ∀ q ∈ saves, word d.dmem (F m + BitVec.ofNat 64 q.2) = reg m q.1
  ret : SameB m.dmem d.dmem (rspOf m) 8
  elems : SameB m.dmem d.dmem (pM m) (48 * nM m)

structure Pt (m d : MachineData) (L : List (BitVec 64 × Nat)) : Prop where
  rsp : rspOf d = F m + BitVec.ofNat 64 8
  com : Com m d
  pfx : ∃ r, blkM m = L ++ r
  eff : Eff m d L (W m) K

theorem com_walk [Labels] (hpre : Pre m) {d d' : MachineData} (hc : Com m d) {R' : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d ((F m, 40) :: R') vars ret).WF)
    (hm : Match (Env.ofMachine d ((F m, 40) :: R') vars ret) S d')
    (hww : writesWithin S [(0, 0, 8)] = true) (hcom : com S = true) :
    Com m d' ∧ SameOutside d.dmem d'.dmem (InRange (F m) 32) := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  obtain ⟨c1, c2, c3, c4⟩ := com_spec hcom
  have t0 := hpre.tNw; have tW := hpre.tW; have hsp := hpre.sp
  unfold NoWrap at t0; unfold Apart at tW
  have hs : SameOutside d.dmem d'.dmem (InRange (F m) 8) := (hm.sameOutside_range hwf hww (r := 0) (sz := 40)
    (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega) (by decide)).mono fun q h => by revert h; range_omega
  refine ⟨⟨(hm.regs .rbp _ c1).trans hc.rbp, (hm.regs .r12 _ c2).trans hc.r12, (hm.regs .r13 _ c3).trans hc.r13,
    (hm.regs .r15 _ c4).trans hc.r15, fun q hq => ?_, fun i hi => ?_, fun i hi => ?_⟩, hs.mono fun q h => ?_⟩
  · obtain ⟨h1, h2⟩ := saves_off q hq
    rw [hs.word fun i hi => off_notIn (by omega) (by omega) (by omega)]; exact hc.sv q hq
  · rw [hs _ (by range_omega)]; exact hc.ret i hi
  · rw [hs _ (by range_omega)]; exact hc.elems i hi
  · revert h; range_omega

theorem pt_mid [Labels] (hpre : Pre m) {d d' : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt m d L)
    {R' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d ((F m, 40) :: R') vars ret).WF)
    (hm : Match (Env.ofMachine d ((F m, 40) :: R') vars ret) S d') (hmid : mid S = true) : Pt m d' L := by
  obtain ⟨hc, hrsp, hww, -, -⟩ := mid_spec hmid
  obtain ⟨hc', hs⟩ := com_walk hpre hp.com hwf hm hww hc
  obtain ⟨r, hL⟩ := hp.pfx
  exact ⟨(hm.regs .rsp _ hrsp).trans (eval_ptr rfl 8), hc', ⟨r, hL⟩, eff_walk hpre hL hp.eff hs (hm.kept hwf) hm.df⟩

theorem pt_cl [Labels] (hpre : Pre m) {d d' : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt m d L)
    {R' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d ((F m, 40) :: R') vars ret).WF)
    (hm : Match (Env.ofMachine d ((F m, 40) :: R') vars ret) S d') (hcl : cl S = true) :
    rspOf d' = F m ∧ Com m d' ∧ Eff m d' L (W m) K ∧ d'.df = false := by
  obtain ⟨hc, hrsp, hww, -, -⟩ := cl_spec hcl
  obtain ⟨hc', hs⟩ := com_walk hpre hp.com hwf hm hww hc
  obtain ⟨r, hL⟩ := hp.pfx
  exact ⟨(hm.regs .rsp _ hrsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hc',
    eff_walk hpre hL hp.eff hs (hm.kept hwf) hm.df, hm.df.trans (hp.eff.2.2.2.2.trans hpre.df)⟩

/-- `Com` through a callee freeing blocks of the slice, its stack within the stack range below the call slot. -/
theorem com_eff (hpre : Pre m) {d d2 : MachineData} {bs : List (BitVec 64 × Nat)} (hbs : ∀ b ∈ bs, b ∈ blkM m)
    (hc : Com m d) {WB : BitVec 64} {WN : Nat} (hw1 : (W m).toNat ≤ WB.toNat) (hw2 : WB.toNat + WN ≤ (F m).toNat)
    (hs : SameOutside d.dmem d2.dmem
      (fun q => (∃ b ∈ bs, InRange b.1 b.2 q) ∨ InRange base size q ∨ InRange WB WN q))
    (hcs : ∀ q, calleeSaved q = true → reg d2 q = reg d q) : Com m d2 := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp; have t0 := hpre.tNw; have w0 := hpre.wNw; have wg := hpre.wG; have tW := hpre.tW
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at t0 w0 b0; unfold Apart at wg tW
  have top : ∀ a : BitVec 64, ∀ n, (F m).toNat ≤ a.toNat → a.toNat + n ≤ (W m).toNat + (K + 8) → ∀ j < n,
      ¬((∃ b ∈ bs, InRange b.1 b.2 (a + BitVec.ofNat 64 j)) ∨ InRange base size (a + BitVec.ofNat 64 j) ∨
        InRange WB WN (a + BitVec.ofNat 64 j)) := by
    intro a n h1 h2 j hj
    rintro (⟨b, hbm, h⟩ | h | h)
    · obtain ⟨-, -, -, hn, -, hwb, -⟩ := hpre.own b (hbs b hbm)
      unfold NoWrap at hn; unfold Apart at hwb
      revert h; range_omega
    · revert h; range_omega
    · revert h; range_omega
  refine ⟨(hcs _ rfl).trans hc.rbp, (hcs _ rfl).trans hc.r12, (hcs _ rfl).trans hc.r13, (hcs _ rfl).trans hc.r15,
    fun q hq' => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, h2⟩ := saves_off q hq'
    have ha : (F m + BitVec.ofNat 64 q.2).toNat = (F m).toNat + q.2 := toNat_add_ofNat _ _ (by omega)
    rw [hs.word fun j hj => top _ 8 (by rw [ha]; omega) (by rw [ha]; omega) j hj]
    exact hc.sv q hq'
  · rw [hs _ (top _ 8 (by omega) (by omega) j hj)]; exact hc.ret j hj
  · refine (hs _ ?_).trans (hc.elems j hj)
    rintro (⟨b, hbm, h⟩ | h | h)
    · exact notIn_any hpre.tNw (fun b hb => ⟨(hpre.own b (hbs b hb)).2.2.2.1,
        (hpre.own b (hbs b hb)).2.2.2.2.2.2.symm⟩) hj ⟨b, hbm, h⟩
    · exact notIn_of_apart hpre.tG hpre.tNw base_nw hj h
    · revert h; range_omega

/-- **`free` on the next block**. -/
theorem free_step [Host] (hfree : Spec (Labels.label "free") FreePre FreePost) (hpre : Pre m) {d : MachineData}
    {L r : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (hL : blkM m = L ++ b :: r) (hc : Com m d)
    (he : Eff m d L (W m) K) (hrsp : rspOf d = F m) (hrdi : reg d .rdi = b.1) (hdf : d.df = false)
    {env : Env} {k j : Nat} {st : MachineState} (hst : st.data = d) (hpc : Stop.Ok env k st (.call "free" j))
    {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + j) → (∀ q, calleeSaved q = true → reg st'.data q = reg d q) →
      Pt m st'.data (L ++ [b]) → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  subst hst
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp
  have hbm : b ∈ blkM m := by rw [hL]; exact List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨h0, -, -, hn, hg, hwb, -⟩ := hpre.own b hbm
  obtain ⟨hl, hmp, -⟩ := own_later hpre hL he (List.mem_cons_self ..)
  have hwin : win st.data = W m + BitVec.ofNat 64 64 := by
    apply BitVec.eq_of_toNat_eq
    unfold win
    rw [hrsp, toNat_add_ofNat _ _ (by omega), BitVec.toNat_sub, BitVec.toNat_ofNat, hFn, hW]
    omega
  have hwn : (win st.data).toNat = (W m).toNat + 64 := by rw [hwin]; exact toNat_add_ofNat _ _ (by omega)
  have hwm := wmap hpre hL he
  have w0 := hpre.wNw; have wg := hpre.wG
  unfold NoWrap at w0 hn; unfold Apart at wg hwb
  have hpreF : FreePre st.data := by
    refine ⟨⟨by rw [hrsp, hFn]; omega, ?_, ?_, ?_, hdf⟩, .inr ⟨b.2, ?_⟩⟩
    · rw [hwin]; exact hwm.shift (by omega)
    · unfold NoWrap; omega
    · unfold Apart; omega
    · unfold Owned; rw [hrdi]
      exact ⟨hl, hmp, by unfold NoWrap; omega, hg, by unfold Apart; omega⟩
  refine call_leaf hpc hfree hpreF fun st2 hpc2 hsp2 hq => ?_
  have hl' : live st.data.dmem (reg st.data .rdi) = some b.2 := by rw [hrdi]; exact hl
  have h0' : reg st.data .rdi ≠ 0 := by rw [hrdi]; exact h0
  have hcs := (hq.2 _ hl' h0').2.2.2.2.1
  have hef := Eff.ofFree hq hl' h0'
  rw [hrdi] at hef
  have hef' : Eff st.data st2.data [b] (win st.data) stack := hef
  refine cont st2 hpc2 hcs ⟨by rw [hsp2, hrsp], com_eff hpre (bs := [b]) (fun b' hb' => by
    rw [List.mem_singleton] at hb'; subst hb'; exact hbm) hc (by omega) (by omega) hef'.2.2.1 hcs, ⟨r, by simp [hL]⟩,
    ?_⟩
  have := eff_app hpre (bs := [b]) (r := r) (by simpa using hL) he hef' fun q h => by revert h; range_omega
  exact this

end

end

end X86.Pilot.Drop2
