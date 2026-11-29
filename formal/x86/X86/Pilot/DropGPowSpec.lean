module

public import X86.Pilot.DropGPowKit

/-!
# The drop glue of `GPow`: the contract

The branch conditions read back (`zc_eval`, `box_eval`, `bz_eval`), then the walks: the entry and the first vector
(`entry`), the second and third (`vec_step`), the box's test (`w17`), its vector (`inner`), the box freed by the tail
jump (`w25`). `spec`: the walks in sequence.
-/

namespace X86.Pilot.DropGPow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Code.F.Ptr_drop_glue_16
open X86.Pilot.DropCoord (SameB same_off)

@[expose] public section

/-- A capacity tested zero. -/
def zc (r o : Nat) : SBool := .cmp .eq .W64 (.load r o 8) (.lit 0)

section
variable [AllocModel] {m : MachineData}

omit [AllocModel] in
theorem word_eval [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {r n o : Nat} {a : BitVec 64} (hR : R[r]? = some (a, n)) (hsm : Mapped d.dmem a n)
    (hs : SameB m.dmem d.dmem a n) (ho : o + 8 ≤ n) :
    (Sym.load r o 8).eval (Env.ofMachine d R vars ret) = word m.dmem (a + BitVec.ofNat 64 o) := by
  show (Env.ofMachine d R vars ret).load r o 8 = _
  rw [load_eq hR hsm ho]
  exact word_congr (same_off hs ho)

omit [AllocModel] in
theorem zc_eval [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {r n o : Nat} {a : BitVec 64} (hR : R[r]? = some (a, n)) (hsm : Mapped d.dmem a n)
    (hs : SameB m.dmem d.dmem a n) (ho : o + 8 ≤ n) :
    (zc r o).eval (Env.ofMachine d R vars ret) = decide (word m.dmem (a + BitVec.ofNat 64 o) = 0) := by
  show CmpOp.apply .eq .W64 ((Sym.load r o 8).eval (Env.ofMachine d R vars ret)) (BitVec.ofNat 64 0) = _
  rw [word_eval hR hsm hs ho]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact Iff.rfl

omit [AllocModel] in
theorem box_eval [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hR : R[0]? = some (selfOf m, 96)) (hsm : Mapped d.dmem (selfOf m) 96)
    (hs : SameB m.dmem d.dmem (selfOf m) 96) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 88 8) (.load 0 88 8)) (.lit 0)).eval (Env.ofMachine d R vars ret) =
      decide (boxOf m = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 0 88 8).eval (Env.ofMachine d R vars ret))
    ((Sym.load 0 88 8).eval (Env.ofMachine d R vars ret))) (BitVec.ofNat 64 0) = _
  rw [word_eval hR hsm hs (by decide)]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact Iff.rfl

theorem bufs (m : MachineData) : blocks m =
    vb m (wOf m 0) (wOf m 8) ++ vb m (wOf m 24) (wOf m 32) ++ vb m (wOf m 56) (wOf m 64) ++ boxB m := rfl

/-- A block before the box: apart from the box's first 16 bytes. -/
theorem apart_box (hpre : Pre m) {L r : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat}
    (hbl : blocks m = L ++ b :: r) (hr : boxOf m ≠ 0 → (boxOf m, sz m (boxOf m)) ∈ r) :
    boxOf m ≠ 0 → Apart b.1 b.2 (boxOf m) 16 := fun hb => by
  have h := hpre.dist
  rw [hbl, List.pairwise_append, List.pairwise_cons] at h
  exact (h.2.1.1 _ (hr hb)).2.mono (Nat.le_refl _) (hpre.box hb)

theorem boxB_mem (hb : boxOf m ≠ 0) : (boxOf m, sz m (boxOf m)) ∈ boxB m := by
  unfold boxB; simp only [hb, ↓reduceIte]; simp

theorem wf1 [Labels] (hpre : Pre m) {d : MachineData} (hs : Mapped d.dmem (selfOf m) 96)
    (hF : Mapped d.dmem (F m) 24) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d [(selfOf m, 96), (F m, 24)] vars ret).WF := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have s0 := hpre.sNw; have sW := hpre.sW; have hsp := hpre.sp
  unfold NoWrap at s0; unfold Apart at sW
  have hFw : NoWrap (F m) 24 := by unfold NoWrap; omega
  have h01 : Apart (selfOf m) 96 (F m) 24 := by unfold Apart; omega
  exact Env.wf_of ⟨⟨hs, hpre.sNw⟩, ⟨hF, hFw⟩, trivial⟩
    (List.Pairwise.cons (fun a ha => by rw [List.mem_singleton] at ha; subst ha; exact h01)
      (List.pairwise_singleton _ _))

theorem wf2 [Labels] (hpre : Pre m) (hb : boxOf m ≠ 0) {d : MachineData} (hs : Mapped d.dmem (selfOf m) 96)
    (hF : Mapped d.dmem (F m) 24) (hx : Mapped d.dmem (boxOf m) 16) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d [(selfOf m, 96), (F m, 24), (boxOf m, 16)] vars ret).WF := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have s0 := hpre.sNw; have sW := hpre.sW; have hsp := hpre.sp
  obtain ⟨-, -, -, hn, -, hw, hsb⟩ := hpre.own _ (box_mem hb)
  have h16 := hpre.box hb
  dsimp only at hn hw hsb
  unfold NoWrap at s0 hn; unfold Apart at sW hw hsb; unfold K at hw hW
  have hFw : NoWrap (F m) 24 := by unfold NoWrap; omega
  have hxw : NoWrap (boxOf m) 16 := by unfold NoWrap; omega
  have h01 : Apart (selfOf m) 96 (F m) 24 := by unfold Apart; omega
  have h02 : Apart (selfOf m) 96 (boxOf m) 16 := by unfold Apart; omega
  have h12 : Apart (F m) 24 (boxOf m) 16 := by unfold Apart; omega
  refine Env.wf_of ⟨⟨hs, hpre.sNw⟩, ⟨hF, hFw⟩, ⟨hx, hxw⟩, trivial⟩ ?_
  refine List.Pairwise.cons (fun a ha => ?_) (List.Pairwise.cons (fun a ha => ?_) (List.pairwise_singleton _ _))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h01
    · exact h02
  · rw [List.mem_singleton] at ha; subst ha; exact h12

theorem self_at {o : Nat} {v : BitVec 64} {L : List (BitVec 64 × Nat)} {d : MachineData} (hpre : Pre m)
    (h : Fx m o v L d) : Mapped d.dmem (selfOf m) 96 := fun i hi => by rw [h.self i hi]; exact hpre.sMap i hi

omit [AllocModel] in
theorem nil_ww {S : SState} (h : S.mem = []) : writesWithin S [(1, 0, 8)] = true := by
  simp [writesWithin, h]

/-- The point at directive `j`: RBX `v`, the blocks `L` freed. -/
def Pt [Host] (k j : Nat) (m : MachineData) (v : BitVec 64) (L : List (BitVec 64 × Nat)) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (k + j) ∧ Fx m 8 v L st.data

/-- **The entry**: the push, then the first vector. -/
theorem entry [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) :
    Eventually (step1 Host.exe) (Pt k 7 m (selfOf m) (vb m (wOf m 0) (wOf m 8))) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hF : Mapped m.dmem (F m) 24 := by rw [F_eq hpre]; exact hpre.wMap.shift (by unfold K; omega)
  have hwf := wf1 (vars := fun _ => 0) (ret := (Host.addrOf (k + 7)).toBitVec) hpre hpre.sMap hF
  have hm : Match (Env.ofMachine m [(selfOf m, 96), (F m, 24)] (fun _ => 0) (Host.addrOf (k + 7)).toBitVec) eS m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 16).trans (BitVec.sub_add_cancel _ _)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with p0 p1 rb0 rb1 rdi1 sv0 sv1 ww0 ww1 rg0 rg1
  have hz := zc_eval (d := m) (R := [(selfOf m, 96), (F m, 24)]) (vars := fun _ => 0)
    (ret := (Host.addrOf (k + 7)).toBitVec) (r := 0) (o := 0) rfl hpre.sMap (fun _ _ => rfl) (by decide)
  have hz' : (SBool.cmp .eq .W64 (.load 0 0 8) (.lit 0)).eval (Env.ofMachine m [(selfOf m, 96), (F m, 24)]
      (fun _ => 0) (Host.addrOf (k + 7)).toBitVec) = decide (wOf m 0 = 0) := hz
  refine walk_then hp wE hwf (by walk_ret) rfl hm
    ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ⟨hpc', ?_⟩, fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  · have hc : wOf m 0 = 0 := by
      have h1 := hcd.1; dsimp only at h1; rw [hz'] at h1
      exact of_decide_eq_true h1
    have := fx_entry hpre hwf hm' rg0 ww0 p0 sv0 rb0
    rw [show vb m (wOf m 0) (wOf m 8) = [] by unfold vb; simp only [hc, ↓reduceIte]]
    exact this
  · have hc : wOf m 0 ≠ 0 := by
      have h1 := hcd.1; dsimp only at h1; rw [hz'] at h1
      exact of_decide_eq_false h1
    have hfx := fx_entry hpre hwf hm' rg1 ww1 p1 sv1 rb1
    have hv : vb m (wOf m 0) (wOf m 8) = [(wOf m 8, sz m (wOf m 8))] := by unfold vb; simp only [hc, ↓reduceIte]
    have hbl : blocks m = [] ++ (wOf m 8, sz m (wOf m 8)) :: (vb m (wOf m 24) (wOf m 32) ++
        vb m (wOf m 56) (wOf m 64) ++ boxB m) := by rw [bufs, hv]; simp
    have hrdi : reg st'.data .rdi = wOf m 8 :=
      (hm'.regs .rdi _ rdi1).trans (word_eval (r := 0) rfl hpre.sMap (fun _ _ => rfl) (by decide))
    refine Eventually.mono (fx_free hfree hpre hfx hbl hpc' hrdi (apart_box hpre hbl fun hb =>
      List.mem_append_right _ (boxB_mem hb))) fun st2 ⟨h1, h2⟩ => ⟨h1, ?_⟩
    rw [hv]; exact h2

/-- **A vector of `self`** (capacity at `c`, pointer at `p`) from a point at `j`, to the point at `j'`. -/
theorem vec_step [Host] {k j j' c p : Nat} {S0 S1 : SState} (hp : Placed code k)
    (hfree : Spec (Labels.label "free") FreePre FreePost) (hpre : Pre m)
    (hw : run code jumps cuts j bS = some [⟨[(zc 0 c, true)], S0, .at j'⟩, ⟨[(zc 0 c, false)], S1, .call "free" j'⟩])
    (hok : vecOk S0 S1 p = true) (hc : c + 8 ≤ 96) (hpo : p + 8 ≤ 96) {L r : List (BitVec 64 × Nat)}
    (hbl : blocks m = L ++ vb m (wOf m c) (wOf m p) ++ r) (hbr : boxOf m ≠ 0 → (boxOf m, sz m (boxOf m)) ∈ r)
    {st : MachineState} (h : Pt k j m (selfOf m) L st) :
    Eventually (step1 Host.exe) (Pt k j' m (selfOf m) (L ++ vb m (wOf m c) (wOf m p))) st := by
  obtain ⟨hpc, hfx⟩ := h
  have hs := self_at hpre hfx
  have hF := fx_F hpre hfx
  have hwf := wf1 (vars := fun _ => 0) (ret := (Host.addrOf (k + j')).toBitVec) hpre hs hF
  have hm : Match (Env.ofMachine st.data [(selfOf m, 96), (F m, 24)] (fun _ => 0)
      (Host.addrOf (k + j')).toBitVec) bS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm,
      hfx.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  simp only [vecOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨p0, p1⟩, rb0⟩, rb1⟩, rdi1⟩, mem0⟩, ww1⟩ := hok
  have hz := zc_eval (d := st.data) (R := [(selfOf m, 96), (F m, 24)]) (vars := fun _ => 0)
    (ret := (Host.addrOf (k + j')).toBitVec) (r := 0) (o := c) rfl hs hfx.self hc
  refine walk_then hp hw hwf (by walk_ret) hpc hm
    ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ⟨hpc', ?_⟩, fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  · have hc0 : wOf m c = 0 := by
      have h1 := hcd.1; dsimp only at h1; rw [hz] at h1; exact of_decide_eq_true h1
    rw [show vb m (wOf m c) (wOf m p) = [] by unfold vb; simp only [hc0, ↓reduceIte], List.append_nil]
    exact fx_walk hpre hfx hwf hm' (nil_ww mem0) p0 ((hm'.regs .rbx _ rb0).trans
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
  · have hc0 : wOf m c ≠ 0 := by
      have h1 := hcd.1; dsimp only at h1; rw [hz] at h1; exact of_decide_eq_false h1
    have hfx' := fx_walk hpre hfx hwf hm' ww1 p1 ((hm'.regs .rbx _ rb1).trans
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
    have hv : vb m (wOf m c) (wOf m p) = [(wOf m p, sz m (wOf m p))] := by unfold vb; simp only [hc0, ↓reduceIte]
    have hbl' : blocks m = L ++ (wOf m p, sz m (wOf m p)) :: r := by rw [hbl, hv]; simp
    have hrdi : reg st'.data .rdi = wOf m p := (hm'.regs .rdi _ rdi1).trans (word_eval (r := 0) rfl hs hfx.self hpo)
    rw [hv]
    exact fx_free hfree hpre hfx' hbl' hpc' hrdi (apart_box hpre hbl' hbr)

/-- The three vectors' blocks. -/
def v3 (m : MachineData) : List (BitVec 64 × Nat) :=
  vb m (wOf m 0) (wOf m 8) ++ vb m (wOf m 24) (wOf m 32) ++ vb m (wOf m 56) (wOf m 64)

theorem boxB_ne (hb : boxOf m ≠ 0) : boxB m = vb m (bw m 0) (bw m 8) ++ [(boxOf m, sz m (boxOf m))] := by
  unfold boxB; simp only [hb, ↓reduceIte]

/-- **The box's test**: null, the return; else the box's point. -/
theorem step17 [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) {st : MachineState}
    (h : Pt k 17 m (selfOf m) (v3 m) st) :
    Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ (boxOf m ≠ 0 ∧ Pt k 21 m (boxOf m) (v3 m) st')) st := by
  obtain ⟨hpc, hfx⟩ := h
  have hs := self_at hpre hfx
  have hF := fx_F hpre hfx
  have hwf := wf1 (vars := fun _ => 0) (ret := 0) hpre hs hF
  have hm : Match (Env.ofMachine st.data [(selfOf m, 96), (F m, 24)] (fun _ => 0) 0) bS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm,
      hfx.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  ok_split w17_ok with sp0 pop0 mem0 p1 rb1 mem1
  have hbx := box_eval (d := st.data) (R := [(selfOf m, 96), (F m, 24)]) (vars := fun _ => 0) (ret := 0) rfl hs
    hfx.self
  refine walk_then hp w17 hwf (by walk_ret) hpc hm
    ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hb : boxOf m = 0 := by
      have h1 := hcd.1; dsimp only at h1; rw [hbx] at h1; exact of_decide_eq_true h1
    refine fx_ret hpre hfx ?_ hwf hm' mem0 sp0 pop0 hpc'
    rw [bufs]; unfold boxB v3; simp only [hb, ↓reduceIte, List.append_nil]
  · have hb : boxOf m ≠ 0 := by
      have h1 := hcd.1; dsimp only at h1; rw [hbx] at h1; exact of_decide_eq_false h1
    exact ⟨hb, hpc', fx_walk hpre hfx hwf hm' (nil_ww mem1) p1 ((hm'.regs .rbx _ rb1).trans
      (word_eval (r := 0) rfl hs hfx.self (by decide)))⟩

/-- **The box's vector**, then the point before the box is freed. -/
theorem inner [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) (hb : boxOf m ≠ 0) {st : MachineState} (h : Pt k 21 m (boxOf m) (v3 m) st) :
    Eventually (step1 Host.exe) (Pt k 25 m (boxOf m) (v3 m ++ vb m (bw m 0) (bw m 8))) st := by
  obtain ⟨hpc, hfx⟩ := h
  have hs := self_at hpre hfx
  have hF := fx_F hpre hfx
  have hx := box_at hpre hb (hfx.box hb)
  have hwf := wf2 (vars := fun _ => 0) (ret := (Host.addrOf (k + 25)).toBitVec) hpre hb hs hF hx
  have hm : Match (Env.ofMachine st.data [(selfOf m, 96), (F m, 24), (boxOf m, 16)] (fun _ => 0)
      (Host.addrOf (k + 25)).toBitVec) xS st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm,
      hfx.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  ok_split w21_ok with p0 p1 rb0 rb1 rdi1 mem0 ww1
  have hz := zc_eval (d := st.data) (R := [(selfOf m, 96), (F m, 24), (boxOf m, 16)]) (vars := fun _ => 0)
    (ret := (Host.addrOf (k + 25)).toBitVec) (r := 2) (o := 0) rfl hx (hfx.box hb) (by decide)
  have hz' : (SBool.cmp .eq .W64 (.load 2 0 8) (.lit 0)).eval (Env.ofMachine st.data
      [(selfOf m, 96), (F m, 24), (boxOf m, 16)] (fun _ => 0) (Host.addrOf (k + 25)).toBitVec) =
      decide (bw m 0 = 0) := hz
  have hrb : ∀ d' : MachineData, ∀ S : SState, Match (Env.ofMachine st.data [(selfOf m, 96), (F m, 24),
      (boxOf m, 16)] (fun _ => 0) (Host.addrOf (k + 25)).toBitVec) S d' → S.reg .rbx = some (.ptr 2 0) →
      reg d' .rbx = boxOf m := fun d' S hm' h' => (hm'.regs .rbx _ h').trans ((eval_ptr rfl 0).trans
    (BitVec.add_zero _))
  refine walk_then hp w21 hwf (by walk_ret) hpc hm
    ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ⟨hpc', ?_⟩, fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  · have hc0 : bw m 0 = 0 := by
      have h1 := hcd.1; dsimp only at h1; rw [hz'] at h1; exact of_decide_eq_true h1
    rw [show vb m (bw m 0) (bw m 8) = [] by unfold vb; simp only [hc0, ↓reduceIte], List.append_nil]
    exact fx_walk hpre hfx hwf hm' (nil_ww mem0) p0 (hrb _ _ hm' rb0)
  · have hc0 : bw m 0 ≠ 0 := by
      have h1 := hcd.1; dsimp only at h1; rw [hz'] at h1; exact of_decide_eq_false h1
    have hfx' := fx_walk hpre hfx hwf hm' ww1 p1 (hrb _ _ hm' rb1)
    have hv : vb m (bw m 0) (bw m 8) = [(bw m 8, sz m (bw m 8))] := by unfold vb; simp only [hc0, ↓reduceIte]
    have hbl : blocks m = v3 m ++ (bw m 8, sz m (bw m 8)) :: [(boxOf m, sz m (boxOf m))] := by
      rw [bufs, boxB_ne hb, hv]; unfold v3; simp
    have hrdi : reg st'.data .rdi = bw m 8 :=
      (hm'.regs .rdi _ rdi1).trans (word_eval (r := 2) rfl hx (hfx.box hb) (by decide))
    rw [hv]
    exact fx_free hfree hpre hfx' hbl hpc' hrdi (apart_box hpre hbl fun _ => List.mem_singleton_self _)

/-- **The box freed** by the tail jump to `free`. -/
theorem step25 [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) (hb : boxOf m ≠ 0) {st : MachineState}
    (h : Pt k 25 m (boxOf m) (v3 m ++ vb m (bw m 0) (bw m 8)) st) : Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨hpc, hfx⟩ := h
  have hs := self_at hpre hfx
  have hF := fx_F hpre hfx
  have hx := box_at hpre hb (hfx.box hb)
  have hwf := wf2 (vars := fun _ => 0) (ret := 0) hpre hb hs hF hx
  have hm : Match (Env.ofMachine st.data [(selfOf m, 96), (F m, 24), (boxOf m, 16)] (fun _ => 0) 0) xS st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm,
      hfx.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  ok_split w25_ok with sp0 rdi0 pop0 mem0
  refine walk_then hp w25 hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  have hbl : blocks m = (v3 m ++ vb m (bw m 0) (bw m 8)) ++ [(boxOf m, sz m (boxOf m))] := by
    rw [bufs, boxB_ne hb]; unfold v3; simp
  exact fx_tail hfree hpre hfx hbl hwf hm' mem0 sp0 pop0 hpc'
    ((hm'.regs .rdi _ rdi0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))

/-- **The contract of the drop glue of `GPow`**: placed anywhere, given `free`'s contract, it frees the three
vectors' buffers, then, the box nonnull, its vector's buffer and the box. -/
theorem spec [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hfree hpre) fun s1 h1 => ?_
  refine Eventually.bind (vec_step hp hfree hpre w7 w7_ok (by decide) (by decide)
    (r := vb m (wOf m 56) (wOf m 64) ++ boxB m) (by rw [bufs, List.append_assoc])
    (fun hb => List.mem_append_right _ (boxB_mem hb)) h1) fun s2 h2 => ?_
  refine Eventually.bind (vec_step hp hfree hpre w12 w12_ok (by decide) (by decide) (r := boxB m) (bufs m)
    boxB_mem h2) fun s3 h3 => ?_
  refine Eventually.bind (step17 hp hpre h3) fun s4 h4 => ?_
  rcases h4 with hr | ⟨hb, h4⟩
  · exact .done _ hr
  · exact Eventually.bind (inner hp hfree hpre hb h4) fun s5 h5 => step25 hp hfree hpre hb h5

end

end

end X86.Pilot.DropGPow
