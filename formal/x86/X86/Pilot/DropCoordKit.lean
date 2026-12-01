module

public import X86.Pilot.DropCoordWalks
public import X86.Pilot.DropFields

/-!
# The drop glue of `Vec<Coord>`: the points and their facts

The places as numbers (`nums`, `bufN`), what every point between walks keeps (`Com`), the loop's points (`Hd` at the
head, `Bd` after an element, `Xd` at the exit), the walks' environments (`wf1`, `wf2`) and their starts.
-/

namespace X86.Pilot.DropCoord

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall

@[expose] public section

/-- Region 1's base: the pushes, a call's return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def R1 (m : MachineData) : List (BitVec 64 × Nat) := [(selfOf m, 24), (F m, 56)]
def pt (m : MachineData) : BitVec 64 := ptrOf m.dmem (selfOf m)
def ln (m : MachineData) : Nat := lenOf m.dmem (selfOf m)
def el (m : MachineData) (i : Nat) : BitVec 64 := elemOf m.dmem (selfOf m) i
def R2 (m : MachineData) (i : Nat) : List (BitVec 64 × Nat) := [(selfOf m, 24), (F m, 56), (el m i, 32)]

theorem same_trans {d1 d2 d3 : DataMem} {a : BitVec 64} {n : Nat} (h1 : SameB d1 d2 a n) (h2 : SameB d2 d3 a n) :
    SameB d1 d3 a n := fun i hi => (h2 i hi).trans (h1 i hi)

theorem com_spec {S : SState} (h : com S = true) : S.reg .rbx = some (.load 0 8 8) ∧ S.reg .r14 = some (.ptr 0 0) ∧
    S.reg .rbp = some (.reg .rbp) ∧ S.reg .r13 = some (.reg .r13) := by
  simp only [com, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem savesOk_spec {S : SState} (h : savesOk S = true) : ∀ p ∈ saves, loadSym S.mem 1 p.2 8 = .reg p.1 := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simpa only [beq_iff_eq] using this

theorem off_notIn {a : BitVec 64} {o i : Nat} (hw : a.toNat + 56 ≤ 2 ^ 64) (ho : 8 ≤ o) (hi : o + i < 56) :
    ¬InRange a 8 (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega

theorem saves_off : ∀ p ∈ saves, 16 ≤ p.2 ∧ p.2 + 8 ≤ 48 := by decide

section
variable [AllocModel] {N : Nat} {m : MachineData}

def sb (m : MachineData) : Nat := szOf m.dmem (pt m)
def ks (N : Nat) (m : MachineData) (j : Nat) : List (BitVec 64 × Nat) := kids N m.dmem (selfOf m) j
def kd (N : Nat) (m : MachineData) (i : Nat) : List (BitVec 64 × Nat) := kid N m.dmem (selfOf m) i

theorem nums {n : Nat} (hpre : Pre n m) : (F m).toNat = (rspOf m).toNat - 48 ∧
    (W n m).toNat = (rspOf m).toNat - K n ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ stack + 48 ≤ K n := by
  have h := hpre.sp; have hl := (rspOf m).isLt; have w := hpre.wNw; unfold NoWrap at w
  have hK : stack + 48 ≤ K n := by unfold K; omega
  have hW : (W n m).toNat = (rspOf m).toNat - K n := by unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨by unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega, hW, by rw [hW] at w; omega, hK⟩

/-- The blocks: the elements' then the buffer's. -/
theorem blk_split (N : Nat) (m : MachineData) {i : Nat} (hi : i < ln m) :
    ∃ r, blkM (N + 1) m = ks N m i ++ (kd N m i ++ r) := by
  obtain ⟨r, hr⟩ := kids_le N m.dmem (selfOf m) (Nat.succ_le_of_lt hi)
  refine ⟨r ++ bufB m.dmem (selfOf m), ?_⟩
  unfold blkM ks kd ln at *
  rw [blk_succ, hr, kids_succ, List.append_assoc, List.append_assoc]

theorem ks_sub {j : Nat} (hj : j ≤ ln m) {b : BitVec 64 × Nat} (hb : b ∈ ks N m j) : b ∈ blkM (N + 1) m := by
  obtain ⟨r, hr⟩ := kids_le N m.dmem (selfOf m) hj
  unfold blkM; rw [blk_succ]
  refine List.mem_append_left _ ?_
  unfold ln at hr; rw [hr]; exact List.mem_append_left _ hb

theorem kd_sub {i : Nat} (hi : i < ln m) {b : BitVec 64 × Nat} (hb : b ∈ kd N m i) : b ∈ blkM (N + 1) m := by
  obtain ⟨r, hr⟩ := blk_split N m hi
  rw [hr]; exact List.mem_append_right _ (List.mem_append_left _ hb)

theorem kd_dist (hpre : Pre (N + 1) m) {i : Nat} (hi : i < ln m) {b b' : BitVec 64 × Nat} (hb : b ∈ ks N m i)
    (hb' : b' ∈ kd N m i) : b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨r, hr⟩ := blk_split N m hi
  have h := hpre.dist
  rw [hr, List.pairwise_append] at h
  exact h.2.2 b hb b' (List.mem_append_left _ hb')

theorem kd_pw (hpre : Pre (N + 1) m) {i : Nat} (hi : i < ln m) :
    (kd N m i).Pairwise fun b b' => b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨r, hr⟩ := blk_split N m hi
  have h := hpre.dist
  rw [hr, List.pairwise_append, List.pairwise_append] at h
  exact h.2.1.1

theorem buf_mem (hpre : Pre (N + 1) m) (hL : 0 < ln m) : (pt m, sb m) ∈ blkM (N + 1) m ∧ 32 * ln m ≤ sb m := by
  have hg : _ ∧ _ ∧ _ := hpre.good
  obtain ⟨h0, hsz, -⟩ := hg
  have hc : capOf m.dmem (selfOf m) ≠ 0 := fun h => by have := h0 h; unfold ln at hL; omega
  exact ⟨by unfold blkM; rw [blk_succ]; exact List.mem_append_right _ (mem_buf hc), hsz hc⟩

theorem buf_dist (hpre : Pre (N + 1) m) (hL : 0 < ln m) {b : BitVec 64 × Nat} (hb : b ∈ ks N m (ln m)) :
    b.1 ≠ pt m ∧ Apart b.1 b.2 (pt m) (sb m) := by
  have h := hpre.dist
  unfold blkM at h
  rw [blk_succ, List.pairwise_append] at h
  have hg : _ ∧ _ ∧ _ := hpre.good
  have hc : capOf m.dmem (selfOf m) ≠ 0 := fun h => by have := hg.1 h; unfold ln at hL; omega
  exact h.2.2 b hb _ (mem_buf hc)

/-- The buffer's facts as numbers. -/
theorem bufN (hpre : Pre (N + 1) m) (hL : 0 < ln m) :
    (pt m).toNat + sb m ≤ 2 ^ 64 ∧ 32 * ln m ≤ sb m ∧
    ((pt m).toNat + sb m ≤ (W (N + 1) m).toNat ∨ (W (N + 1) m).toNat + (K (N + 1) + 8) ≤ (pt m).toNat) ∧
    ((pt m).toNat + sb m ≤ (selfOf m).toNat ∨ (selfOf m).toNat + 24 ≤ (pt m).toNat) ∧
    Apart (pt m) (sb m) base size ∧ Mapped m.dmem (pt m) (sb m) ∧ live m.dmem (pt m) = some (sb m) ∧ pt m ≠ 0 := by
  obtain ⟨hb, h32⟩ := buf_mem hpre hL
  obtain ⟨h0, hl, hm, hn, hg, hw, hs⟩ := hpre.own _ hb
  exact ⟨hn, h32, hw, hs, hg, hm, hl, h0⟩

theorem el_nat (h : (pt m).toNat + sb m ≤ 2 ^ 64) (h2 : 32 * ln m ≤ sb m) {i : Nat} (hi : i < ln m) :
    (el m i).toNat = (pt m).toNat + 32 * i :=
  show (pt m + BitVec.ofNat 64 (32 * i)).toNat = _ from toNat_add_ofNat _ _ (by omega)

theorem kid_nat (h : (pt m).toNat + sb m ≤ 2 ^ 64) (h2 : 32 * ln m ≤ sb m) {i : Nat} (hi : i < ln m) :
    (kidOf (el m i)).toNat = (pt m).toNat + 32 * i + 8 := by
  unfold kidOf; rw [toNat_add_ofNat _ _ (by rw [el_nat h h2 hi]; omega), el_nat h h2 hi]

/-- An owned block's facts at the point machine `d` (`bs` the blocks freed so far, all before it). -/
theorem own_at {n : Nat} {d : MachineData} {bs : List (BitVec 64 × Nat)} (hpre : Pre n m)
    (he : Eff m d bs (W n m) (K n)) (hbs : ∀ b ∈ bs, b ∈ blkM n m) {b : BitVec 64 × Nat} (hb : b ∈ blkM n m)
    (hd : ∀ b' ∈ bs, b'.1 ≠ b.1 ∧ Apart b'.1 b'.2 b.1 b.2) :
    live d.dmem b.1 = some b.2 ∧ Mapped d.dmem b.1 b.2 ∧ SameB m.dmem d.dmem b.1 b.2 := by
  obtain ⟨-, hl, hm, hn, hg, hw, -⟩ := hpre.own b hb
  have hS : SameB m.dmem d.dmem b.1 b.2 := fun i hi => he.2.2.1 _ (by
    rintro (⟨b', hb', h⟩ | h | h)
    · exact notIn_of_apart (hd b' hb').2.symm hn (hpre.own b' (hbs b' hb')).2.2.2.1 hi h
    · exact notIn_of_apart hg hn base_nw hi h
    · exact notIn_of_apart (hw.mono (Nat.le_refl _) (by omega)) hn (hpre.wNw.mono (by omega)) hi h)
  exact ⟨(he.2.1 _ fun b' hb' => (hd b' hb').1.symm).trans hl, fun i hi => by rw [hS i hi]; exact hm i hi, hS⟩

/-- The stack range still data memory. -/
theorem wmap {n : Nat} {d : MachineData} {bs : List (BitVec 64 × Nat)} (hpre : Pre n m)
    (he : Eff m d bs (W n m) (K n)) (hbs : ∀ b ∈ bs, b ∈ blkM n m) : Mapped d.dmem (W n m) (K n + 8) :=
  he.mapped hpre.wMap hpre.wNw fun b hb => by
    obtain ⟨-, -, -, hn, -, hw, -⟩ := hpre.own b (hbs b hb)
    exact ⟨hn, hw.symm⟩

theorem F_eq {n : Nat} (hpre : Pre n m) : F m = W n m + BitVec.ofNat 64 (K n - 48) := by
  obtain ⟨hF, hW, hr, hK⟩ := nums hpre
  have := hpre.sp
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), hF, hW]
  omega

theorem fmap {n : Nat} {d : MachineData} {bs : List (BitVec 64 × Nat)} (hpre : Pre n m)
    (he : Eff m d bs (W n m) (K n)) (hbs : ∀ b ∈ bs, b ∈ blkM n m) : Mapped d.dmem (F m) 56 := by
  have hK := (nums hpre).2.2.2
  rw [F_eq hpre]; exact (wmap hpre he hbs).shift (by omega)

/-- **What every point between walks keeps**: `self` in R14 and its pointer in RBX, RBP and R13, the saves, the
return address, `self` and the elements. -/
structure Com (m d : MachineData) : Prop where
  r14 : reg d .r14 = selfOf m
  rbx : reg d .rbx = pt m
  rbp : reg d .rbp = reg m .rbp
  r13 : reg d .r13 = reg m .r13
  sv : ∀ q ∈ saves, word d.dmem (F m + BitVec.ofNat 64 q.2) = reg m q.1
  ret : SameB m.dmem d.dmem (rspOf m) 8
  self : SameB m.dmem d.dmem (selfOf m) 24
  elems : SameB m.dmem d.dmem (pt m) (32 * ln m)

/-- The head of the loop at element `i`: elements `0` to `i - 1` done. -/
structure Hd [XHostV] (k N : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 12)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  com : Com m st.data
  lt : i < ln m
  r15 : reg st.data .r15 = kidOf (el m i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (ln m - i)
  eff : Eff m st.data (ks N m i) (W (N + 1) m) (K (N + 1))

/-- After element `i`. -/
structure Bd [XHostV] (k N : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 17)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  com : Com m st.data
  lt : i < ln m
  r15 : reg st.data .r15 = kidOf (el m i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (ln m - i)
  eff : Eff m st.data (ks N m (i + 1)) (W (N + 1) m) (K (N + 1))

/-- The exit: every element done. -/
structure Xd [XHostV] (k N : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 21)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  com : Com m st.data
  eff : Eff m st.data (ks N m (ln m)) (W (N + 1) m) (K (N + 1))

theorem self_map {d : MachineData} (hpre : Pre (N + 1) m) (hc : Com m d) : Mapped d.dmem (selfOf m) 24 :=
  fun i hi => by rw [hc.self i hi]; exact hpre.sMap i hi

omit [AllocModel] in
theorem el_same {d : MachineData} (hc : Com m d) {i : Nat} (hi : i < ln m) : SameB m.dmem d.dmem (el m i) 32 :=
  same_off hc.elems (o := 32 * i) (by omega)

theorem wf1 [Labels] {d : MachineData} (hpre : Pre (N + 1) m) (hc : Com m d) (hF : Mapped d.dmem (F m) 56)
    {vars : Nat → BitVec 64} {ret : BitVec 64} : (Env.ofMachine d (R1 m) vars ret).WF := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have s0 := hpre.sNw; have sW := hpre.sW; have hsp := hpre.sp
  unfold NoWrap at s0; unfold Apart at sW
  have hFw : NoWrap (F m) 56 := by unfold NoWrap; omega
  refine Env.wf_of ⟨⟨self_map hpre hc, hpre.sNw⟩, ⟨hF, hFw⟩, trivial⟩ ?_
  show List.Pairwise _ [(selfOf m, 24), (F m, 56)]
  refine List.Pairwise.cons (fun a ha => ?_) (List.pairwise_singleton _ _)
  have h01 : Apart (selfOf m) 24 (F m) 56 := by unfold Apart; omega
  rw [List.mem_singleton] at ha; subst ha; exact h01

theorem wf2 [Labels] {d : MachineData} (hpre : Pre (N + 1) m) (hc : Com m d) (hF : Mapped d.dmem (F m) 56)
    {i : Nat} (hi : i < ln m) {vars : Nat → BitVec 64} {ret : BitVec 64} : (Env.ofMachine d (R2 m i) vars ret).WF := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  obtain ⟨b0, b1, b2, b3, -, bm, -, -⟩ := bufN hpre (by omega)
  have s0 := hpre.sNw; have sW := hpre.sW; have hsp := hpre.sp
  unfold NoWrap at s0; unfold Apart at sW
  have he := el_nat b0 b1 hi
  have hem : Mapped d.dmem (el m i) 32 := fun j hj => by
    rw [el_same hc hi j hj]
    show (m.dmem.get? (pt m + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j)).isSome
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact bm _ (by omega)
  have hFw : NoWrap (F m) 56 := by unfold NoWrap; omega
  have hew : NoWrap (el m i) 32 := by unfold NoWrap; omega
  refine Env.wf_of ⟨⟨self_map hpre hc, hpre.sNw⟩, ⟨hF, hFw⟩, ⟨hem, hew⟩, trivial⟩ ?_
  show List.Pairwise _ [(selfOf m, 24), (F m, 56), (el m i, 32)]
  have h01 : Apart (selfOf m) 24 (F m) 56 := by unfold Apart; omega
  have h02 : Apart (selfOf m) 24 (el m i) 32 := by unfold Apart; omega
  have h12 : Apart (F m) 56 (el m i) 32 := by unfold Apart; omega
  refine List.Pairwise.cons (fun a ha => ?_) (List.Pairwise.cons (fun a ha => ?_) (List.pairwise_singleton _ _))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h01
    · exact h02
  · rw [List.mem_singleton] at ha; subst ha; exact h12

/-- RBX's `load 0 8 8` at a point: `self`'s pointer. -/
theorem rbx_eval [Labels] {d : MachineData} (hpre : Pre (N + 1) m) (hc : Com m d) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hR : R[0]? = some (selfOf m, 24)) :
    (Sym.load 0 8 8).eval (Env.ofMachine d R vars ret) = pt m := by
  show (Env.ofMachine d R vars ret).load 0 8 8 = _
  rw [load_eq hR (self_map hpre hc) (by decide)]
  exact word_congr (same_off hc.self (by omega))

omit [AllocModel] in
theorem eval_p00 [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hR : R[0]? = some (selfOf m, 24)) :
    (Sym.ptr 0 0).eval (Env.ofMachine d R vars ret) = selfOf m :=
  (eval_ptr (env := Env.ofMachine d R vars ret) hR 0).trans (BitVec.add_zero _)

/-- A walk from a point: `Com` at a leaf whose state knows `com`, writing at most a return address at region 1's base;
memory outside it the same. -/
theorem com_walk [Labels] {d d' : MachineData} (hpre : Pre (N + 1) m) (hc : Com m d)
    {R' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d ((selfOf m, 24) :: (F m, 56) :: R') vars ret).WF)
    (hm : Match (Env.ofMachine d ((selfOf m, 24) :: (F m, 56) :: R') vars ret) S d')
    (hww : writesWithin S [(1, 0, 8)] = true) (hcom : com S = true) :
    Com m d' ∧ SameOutside d.dmem d'.dmem (InRange (F m) 8) := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  obtain ⟨c1, c2, c3, c4⟩ := com_spec hcom
  have s0 := hpre.sNw; have sW := hpre.sW; have hsp := hpre.sp
  unfold NoWrap at s0; unfold Apart at sW
  have hs := hm.sameOutside_range hwf hww (r := 1) (sz := 56) (lo := 0) (hi := 8) rfl
    (by unfold NoWrap; omega) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hs
  refine ⟨⟨?_, ?_, ?_, ?_, fun q hq => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, hs⟩
  · exact (hm.regs .r14 _ c2).trans (eval_p00 rfl)
  · exact (hm.regs .rbx _ c1).trans (rbx_eval hpre hc rfl)
  · exact (hm.regs .rbp _ c3).trans hc.rbp
  · exact (hm.regs .r13 _ c4).trans hc.r13
  · obtain ⟨h1, h2⟩ := saves_off q hq
    rw [hs.word fun i hi => off_notIn (by omega) (by omega) (by omega)]; exact hc.sv q hq
  · rw [hs _ (by range_omega)]; exact hc.ret i hi
  · rw [hs _ (by range_omega)]; exact hc.self i hi
  · by_cases hL : 0 < ln m
    · obtain ⟨b0, b1, b2, -⟩ := bufN hpre hL
      rw [hs _ (by range_omega)]; exact hc.elems i hi
    · omega

/-- The effect carried through a walk writing within region 1's first 8 bytes. -/
theorem eff_walk {d d' : MachineData} {bs : List (BitVec 64 × Nat)} (hpre : Pre (N + 1) m)
    (he : Eff m d bs (W (N + 1) m) (K (N + 1))) (hbs : ∀ b ∈ bs, b ∈ blkM (N + 1) m)
    (hs : SameOutside d.dmem d'.dmem (InRange (F m) 8)) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) :
    Eff m d' bs (W (N + 1) m) (K (N + 1)) := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have w0 := hpre.wNw; unfold NoWrap at w0
  refine DropFields.Eff.keep he (hs.mono fun q h => ?_) hk hdf (hpre.wNw.mono (by omega))
    (hpre.wG.mono (by omega) (Nat.le_refl _)) fun b hb => ?_
  · revert h; range_omega
  · obtain ⟨-, -, -, hn, hg, hw, -⟩ := hpre.own b (hbs b hb)
    exact ⟨hn, hg, hw.mono (Nat.le_refl _) (by omega)⟩

end

end

end X86.Pilot.DropCoord
