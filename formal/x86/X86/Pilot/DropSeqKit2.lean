module

public import X86.Pilot.DropSeqKit

/-!
# A drop's points, its stack 128 bytes deep

`DropSeqKit`'s frame (seven pushes, `free` called from 64 bytes below the return address, `F`) for a drop whose stack
goes 128 bytes below its return address, `K = stack + 128`: a callee with `DropSeqKit`'s depth called from `F` keeps
its stack within `K`. No register is fixed (`Com` holds the saves, the return address and the `N m` bytes at RDI).
Each step from a point keeps the 64 bytes above the call slot (`top`). A callee's blocks are appended by `eff_app`.
-/

namespace X86.Pilot.DropSeq2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf notIn_apart)
open X86.Pilot.DropSeq (saves savesOk saves_off savesOk_spec exit_cs6 F F_ret F_ret8 off_notIn nw)

@[expose] public section

/-- A walk between points: RSP above the call slot, at most a call's return address written. -/
def mid (S : SState) : Bool := S.reg .rsp == some (.ptr 0 8) && writesWithin S [(0, 0, 8)]

/-- A call leaf: RSP at the call slot. -/
def cl (S : SState) : Bool := S.reg .rsp == some (.ptr 0 0) && writesWithin S [(0, 0, 8)]

theorem mid_spec {S : SState} (h : mid S = true) :
    S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S [(0, 0, 8)] = true := by
  simp only [mid, Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem cl_spec {S : SState} (h : cl S = true) :
    S.reg .rsp = some (.ptr 0 0) ∧ writesWithin S [(0, 0, 8)] = true := by
  simp only [cl, Bool.and_eq_true, beq_iff_eq] at h
  exact h

section
variable [AllocModel]

/-- The stack: seven pushes, a callee's return address and its stack (`stack + 64`) below. -/
def K : Nat := stack + 128

def pM (m : MachineData) : BitVec 64 := reg m .rdi
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 K

variable (N : MachineData → Nat) (B : MachineData → List (BitVec 64 × Nat))

/-- A block the drop owns: nonnull, live, data memory, apart from the registry, the stack and the bytes at RDI. -/
def OwnB (m : MachineData) (b : BitVec 64 × Nat) : Prop :=
  b.1 ≠ 0 ∧ live m.dmem b.1 = some b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧
    Apart b.1 b.2 (W m) (K + 8) ∧ Apart b.1 b.2 (pM m) (N m)

/-- **What every point needs of the precondition**: the `N m` bytes at RDI and the stack data memory, not wrapping,
apart from each other and the registry; DF clear; the blocks owned, distinct and apart. -/
structure Core (m : MachineData) : Prop where
  sp : K ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W m) (K + 8)
  wNw : NoWrap (W m) (K + 8)
  wG : Apart (W m) (K + 8) base size
  tMap : Mapped m.dmem (pM m) (N m)
  tNw : NoWrap (pM m) (N m)
  tW : Apart (pM m) (N m) (W m) (K + 8)
  tG : Apart (pM m) (N m) base size
  df : m.df = false
  own : ∀ b ∈ B m, OwnB N m b
  dist : (B m).Pairwise fun b b' => b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2

/-- **What every point keeps**: the saves, the return address, the bytes at RDI. -/
structure Com (m d : MachineData) : Prop where
  sv : ∀ q ∈ saves, word d.dmem (F m + BitVec.ofNat 64 q.2) = reg m q.1
  ret : SameB m.dmem d.dmem (rspOf m) 8
  elems : SameB m.dmem d.dmem (pM m) (N m)

/-- A point: RSP above the call slot, `Com`, the prefix `L` of the blocks freed. -/
structure Pt (m d : MachineData) (L : List (BitVec 64 × Nat)) : Prop where
  rsp : rspOf d = F m + BitVec.ofNat 64 8
  com : Com N m d
  pfx : ∃ r, B m = L ++ r
  eff : Eff m d L (W m) K

variable {N B} {m : MachineData}

theorem K_eq : K = stack + 128 := rfl

theorem nums (hpre : Core N B m) : (F m).toNat = (rspOf m).toNat - 64 ∧ (W m).toNat = (rspOf m).toNat - K ∧
    (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ K = stack + 128 := by
  have h := hpre.sp; have w := hpre.wNw; unfold NoWrap at w
  have hK : K = stack + 128 := rfl
  have hW : (W m).toNat = (rspOf m).toNat - K := by unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  exact ⟨by unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega, hW, by rw [hW] at w; omega, hK⟩

theorem F_eq (hpre : Core N B m) : F m = W m + BitVec.ofNat 64 (stack + 64) := by
  obtain ⟨hF, hW, hr, hK⟩ := nums hpre
  have := hpre.sp
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), hF, hW]
  omega

/-- A block after the freed prefix: live, data memory, its bytes the entry's. -/
theorem own_later (hpre : Core N B m) {d : MachineData} {L r : List (BitVec 64 × Nat)} (hL : B m = L ++ r)
    (he : Eff m d L (W m) K) {b : BitVec 64 × Nat} (hb : b ∈ r) :
    live d.dmem b.1 = some b.2 ∧ Mapped d.dmem b.1 b.2 ∧ SameB m.dmem d.dmem b.1 b.2 := by
  have hbm : b ∈ B m := by rw [hL]; exact List.mem_append_right _ hb
  have hd : ∀ b' ∈ L, b'.1 ≠ b.1 ∧ Apart b'.1 b'.2 b.1 b.2 := by
    have h := hpre.dist
    rw [hL, List.pairwise_append] at h
    exact fun b' hb' => h.2.2 b' hb' b hb
  have hLm : ∀ b' ∈ L, b' ∈ B m := fun b' hb' => by rw [hL]; exact List.mem_append_left _ hb'
  obtain ⟨-, hl, hm, hn, hg, hw, -⟩ := hpre.own b hbm
  have hS : SameB m.dmem d.dmem b.1 b.2 := fun i hi => he.2.2.1 _ (by
    rintro (⟨b', hb', h⟩ | h | h)
    · exact notIn_of_apart (hd b' hb').2.symm hn (hpre.own b' (hLm b' hb')).2.2.2.1 hi h
    · exact notIn_of_apart hg hn base_nw hi h
    · exact notIn_of_apart (hw.mono (Nat.le_refl _) (by omega)) hn (hpre.wNw.mono (by omega)) hi h)
  exact ⟨(he.2.1 _ fun b' hb' => (hd b' hb').1.symm).trans hl, fun i hi => by rw [hS i hi]; exact hm i hi, hS⟩

/-- Bytes apart from every block, the registry and the stack keep the entry's through any prefix freed. -/
theorem same_apart (hpre : Core N B m) {d : MachineData} {L r : List (BitVec 64 × Nat)} (hL : B m = L ++ r)
    (he : Eff m d L (W m) K) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (hb : ∀ b ∈ B m, Apart a n b.1 b.2) (hg : Apart a n base size) (hw : Apart a n (W m) (K + 8)) :
    SameB m.dmem d.dmem a n := by
  have hLm : ∀ b ∈ L, b ∈ B m := fun b hb' => by rw [hL]; exact List.mem_append_left _ hb'
  intro j hj
  exact he.2.2.1 _ (notIn_apart hn (fun b hb' => ⟨(hpre.own b (hLm b hb')).2.2.2.1, hb b (hLm b hb')⟩) hg
    (hpre.wNw.mono (by omega)) (hw.mono (Nat.le_refl _) (by omega)) hj)

theorem wmap (hpre : Core N B m) {d : MachineData} {L r : List (BitVec 64 × Nat)} (hL : B m = L ++ r)
    (he : Eff m d L (W m) K) : Mapped d.dmem (W m) (K + 8) :=
  he.mapped hpre.wMap hpre.wNw fun b hb => by
    obtain ⟨-, -, -, hn, -, hw, -⟩ := hpre.own b (by rw [hL]; exact List.mem_append_left _ hb)
    exact ⟨hn, hw.symm⟩

theorem fmap (hpre : Core N B m) {d : MachineData} {L r : List (BitVec 64 × Nat)} (hL : B m = L ++ r)
    (he : Eff m d L (W m) K) : Mapped d.dmem (F m) 72 := by
  rw [F_eq hpre]; exact (wmap hpre hL he).shift (by rw [K_eq]; omega)

/-- The effect carried through a walk writing within the pushes and the call slot. -/
theorem eff_walk (hpre : Core N B m) {d d' : MachineData} {L r : List (BitVec 64 × Nat)} (hL : B m = L ++ r)
    (he : Eff m d L (W m) K) (hs : SameOutside d.dmem d'.dmem (InRange (F m) 64)) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) : Eff m d' L (W m) K := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have w0 := hpre.wNw; unfold NoWrap at w0
  refine DropFields.Eff.keep he (hs.mono fun q h => ?_) hk hdf (hpre.wNw.mono (by omega))
    (hpre.wG.mono (by omega) (Nat.le_refl _)) fun b hb => ?_
  · revert h; range_omega
  · obtain ⟨-, -, -, hn, hg, hw, -⟩ := hpre.own b (by rw [hL]; exact List.mem_append_left _ hb)
    exact ⟨hn, hg, hw.mono (Nat.le_refl _) (by omega)⟩

/-- **The next blocks freed** (a callee's or `free`'s), within the stack. -/
theorem eff_app (hpre : Core N B m) {d d2 : MachineData} {L bs r : List (BitVec 64 × Nat)}
    (hL : B m = L ++ (bs ++ r)) (he : Eff m d L (W m) K) {WB : BitVec 64} {WN : Nat} (hf : Eff d d2 bs WB WN)
    (hw : ∀ q, InRange WB WN q → InRange (W m) K q) : Eff m d2 (L ++ bs) (W m) K := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hLm : ∀ b' ∈ L, b' ∈ B m := fun b' hb' => by rw [hL]; exact List.mem_append_left _ hb'
  have hbm : ∀ b' ∈ bs, b' ∈ B m := fun b' hb' => by
    rw [hL]; exact List.mem_append_right _ (List.mem_append_left _ hb')
  have hd := hpre.dist
  rw [hL, List.pairwise_append] at hd
  refine he.trans (hf.widen hw) (hpre.wNw.mono (by omega)) (fun b' hb' => ?_) fun b1 hb1 b2 hb2 => ?_
  · obtain ⟨-, -, -, hn, hg, hw, -⟩ := hpre.own b' (hLm b' hb')
    exact ⟨hn, hg, hw.mono (Nat.le_refl _) (by omega)⟩
  · obtain ⟨h1, h2⟩ := hd.2.2 b1 hb1 b2 (List.mem_append_left _ hb2)
    exact ⟨h1, (hpre.own b2 (hbm b2 hb2)).2.2.2.1, h2⟩

/-- A walk from a point: `Com` at a leaf writing at most a call's return address, the frame above it kept. -/
theorem com_walk [Labels] (hpre : Core N B m) {d d' : MachineData} (hc : Com N m d) {R' : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d ((F m, 72) :: R') vars ret).WF)
    (hm : Match (Env.ofMachine d ((F m, 72) :: R') vars ret) S d')
    (hww : writesWithin S [(0, 0, 8)] = true) :
    Com N m d' ∧ SameOutside d.dmem d'.dmem (InRange (F m) 64) ∧
      SameB d.dmem d'.dmem (F m + BitVec.ofNat 64 8) 64 := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have t0 := hpre.tNw; have tW := hpre.tW; have hsp := hpre.sp
  unfold NoWrap at t0; unfold Apart at tW
  have hs : SameOutside d.dmem d'.dmem (InRange (F m) 8) := (hm.sameOutside_range hwf hww (r := 0) (sz := 72)
    (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega) (by decide)).mono fun q h => by revert h; range_omega
  refine ⟨⟨fun q hq => ?_, fun i hi => ?_, fun i hi => ?_⟩, hs.mono fun q h => ?_, fun i hi => ?_⟩
  · obtain ⟨h1, h2⟩ := saves_off q hq
    rw [hs.word fun i hi => off_notIn (by omega) (by omega) (by omega)]; exact hc.sv q hq
  · rw [hs _ (by range_omega)]; exact hc.ret i hi
  · rw [hs _ (by range_omega)]; exact hc.elems i hi
  · revert h; range_omega
  · exact hs _ (off_notIn (by omega) (Nat.le_refl _) (by omega))

theorem pt_mid [Labels] (hpre : Core N B m) {d d' : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt N B m d L)
    {R' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d ((F m, 72) :: R') vars ret).WF)
    (hm : Match (Env.ofMachine d ((F m, 72) :: R') vars ret) S d') (hmid : mid S = true) :
    Pt N B m d' L ∧ SameB d.dmem d'.dmem (F m + BitVec.ofNat 64 8) 64 := by
  obtain ⟨hrsp, hww⟩ := mid_spec hmid
  obtain ⟨hc', hs, ht⟩ := com_walk hpre hp.com hwf hm hww
  obtain ⟨r, hL⟩ := hp.pfx
  exact ⟨⟨(hm.regs .rsp _ hrsp).trans (eval_ptr rfl 8), hc', ⟨r, hL⟩,
    eff_walk hpre hL hp.eff hs (hm.kept hwf) hm.df⟩, ht⟩

/-- A call leaf from a point: RSP at the call slot. -/
theorem pt_cl [Labels] (hpre : Core N B m) {d d' : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt N B m d L)
    {R' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d ((F m, 72) :: R') vars ret).WF)
    (hm : Match (Env.ofMachine d ((F m, 72) :: R') vars ret) S d') (hcl : cl S = true) :
    rspOf d' = F m ∧ Com N m d' ∧ Eff m d' L (W m) K ∧ d'.df = false ∧
      SameB d.dmem d'.dmem (F m + BitVec.ofNat 64 8) 64 := by
  obtain ⟨hrsp, hww⟩ := cl_spec hcl
  obtain ⟨hc', hs, ht⟩ := com_walk hpre hp.com hwf hm hww
  obtain ⟨r, hL⟩ := hp.pfx
  exact ⟨(hm.regs .rsp _ hrsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hc',
    eff_walk hpre hL hp.eff hs (hm.kept hwf) hm.df, hm.df.trans (hp.eff.2.2.2.2.trans hpre.df), ht⟩

/-- `Com` through a callee freeing blocks of the drop, its stack within the stack below the call slot; the frame
above the call slot kept. -/
theorem com_eff (hpre : Core N B m) {d d2 : MachineData} {bs : List (BitVec 64 × Nat)} (hbs : ∀ b ∈ bs, b ∈ B m)
    (hc : Com N m d) {WB : BitVec 64} {WN : Nat} (hw1 : (W m).toNat ≤ WB.toNat) (hw2 : WB.toNat + WN ≤ (F m).toNat)
    (hs : SameOutside d.dmem d2.dmem
      (fun q => (∃ b ∈ bs, InRange b.1 b.2 q) ∨ InRange base size q ∨ InRange WB WN q)) :
    Com N m d2 ∧ SameB d.dmem d2.dmem (F m + BitVec.ofNat 64 8) 64 := by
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
  have hF8 : (F m + BitVec.ofNat 64 8).toNat = (F m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  refine ⟨⟨fun q hq' => ?_, fun j hj => ?_, fun j hj => ?_⟩, fun j hj => hs _ (top _ 64 (by omega) (by omega) j hj)⟩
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

/-- **`free` on the next block**: the point after the call, the block freed, the frame above the call slot kept. -/
theorem free_step [Host] (hfree : Spec (Labels.label "free") FreePre FreePost) (hpre : Core N B m) {d : MachineData}
    {L r : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (hL : B m = L ++ b :: r) (hc : Com N m d)
    (he : Eff m d L (W m) K) (hrsp : rspOf d = F m) (hrdi : reg d .rdi = b.1) (hdf : d.df = false)
    {env : Env} {k j : Nat} {st : MachineState} (hst : st.data = d) (hpc : Stop.Ok env k st (.call "free" j))
    {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + j) → (∀ q, calleeSaved q = true → reg st'.data q = reg d q) →
      Pt N B m st'.data (L ++ [b]) → SameB d.dmem st'.data.dmem (F m + BitVec.ofNat 64 8) 64 →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  subst hst
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp
  have hbm : b ∈ B m := by rw [hL]; exact List.mem_append_right _ (List.mem_cons_self ..)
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
  obtain ⟨hc2, ht2⟩ := com_eff hpre (bs := [b]) (fun b' hb' => by
    rw [List.mem_singleton] at hb'; subst hb'; exact hbm) hc (by omega) (by omega) hef'.2.2.1
  refine cont st2 hpc2 hcs ⟨by rw [hsp2, hrsp], hc2, ⟨r, by simp [hL]⟩, ?_⟩ ht2
  exact eff_app hpre (bs := [b]) (r := r) (by simpa using hL) he hef' fun q h => by revert h; range_omega

end

end

end X86.Pilot.DropSeq2
