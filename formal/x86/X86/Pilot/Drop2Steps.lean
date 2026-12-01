module

public import X86.Pilot.Drop2Kit

/-!
# `<Vec<Result<(F128, Hints), AggregateError>> as Drop>::drop`: the points and the element's steps

The prefixes, the environment, `Drop5`'s precondition at the call (`d5_pre`), the points (`Hd` at the head, `Sd`
after the string, `Cd` after the inner slice's drop, `Ud` at the element's end) and the steps `head`, `sstep`, `cstep`.
-/

namespace X86.Pilot.Drop2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Drop_f81826c4
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)
open X86.Pilot.Drop5 (eAt vv same_word same_cap same_ptr same_len pM nM nw buf_ne buf_zero cz_eval az_eval ld)

@[expose] public section

theorem nv_eval [Labels] (E : Env) :
    (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)).eval E = decide (E.load 1 0 8 = NV) := by
  show CmpOp.apply .eq .W64 (E.load 1 0 8) (BitVec.ofNat 64 18446744073709551615) = _
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact Iff.rfl

theorem z_of {x : BitVec 64} (h : decide (x.toNat = 0) = true) : x = 0 :=
  BitVec.eq_of_toNat_eq (of_decide_eq_true h)

theorem nz_of {x : BitVec 64} (h : decide (x.toNat = 0) = false) : x ≠ 0 := fun h' => by
  rw [h'] at h; exact absurd h (by decide)

section
variable [AllocModel]

/-! ## Prefixes -/

theorem splitE {d : DataMem} {p : BitVec 64} {n i : Nat} (hi : i < n) (hn : word d (eAt p i) ≠ NV) :
    ∃ r, blks d p n = blks d p i ++ (bufB d (eAt p i) ++ (Drop5.blks d (ptrOf d (vv (eAt p i)))
      (lenOf d (vv (eAt p i))) ++ (bufB d (vv (eAt p i)) ++ r))) := by
  obtain ⟨r, hr⟩ := blks_le d p (show i + 1 ≤ n by omega)
  rw [blks_succ] at hr
  unfold eblk at hr
  simp only [hn, ↓reduceIte] at hr
  exact ⟨r, by rw [hr]; simp only [List.append_assoc]⟩

theorem splitN {d : DataMem} {p : BitVec 64} {i : Nat} (hn : word d (eAt p i) = NV) :
    blks d p (i + 1) = blks d p i := by
  rw [blks_succ]; unfold eblk; simp only [hn, ↓reduceIte, List.append_nil]

theorem pfxS {d : DataMem} {p : BitVec 64} {n i : Nat} (hi : i < n) (hn : word d (eAt p i) ≠ NV)
    (hc : capOf d (eAt p i) ≠ 0) :
    ∃ r, blks d p n = blks d p i ++ (ptrOf d (eAt p i), szOf d (ptrOf d (eAt p i))) :: r := by
  obtain ⟨r, hr⟩ := splitE (d := d) (p := p) hi hn
  rw [buf_ne hc] at hr
  exact ⟨_, hr⟩

theorem pfxC {d : DataMem} {p : BitVec 64} {n i : Nat} (hi : i < n) (hn : word d (eAt p i) ≠ NV) :
    ∃ r, blks d p n = (blks d p i ++ bufB d (eAt p i)) ++
      (Drop5.blks d (ptrOf d (vv (eAt p i))) (lenOf d (vv (eAt p i))) ++ r) ∧ ∀ b ∈ bufB d (vv (eAt p i)), b ∈ r := by
  obtain ⟨r, hr⟩ := splitE (d := d) (p := p) hi hn
  exact ⟨bufB d (vv (eAt p i)) ++ r, by rw [hr]; simp only [List.append_assoc],
    fun b hb => List.mem_append_left _ hb⟩

theorem pfxT {d : DataMem} {p : BitVec 64} {n i : Nat} (hi : i < n) (hn : word d (eAt p i) ≠ NV)
    (hc : capOf d (vv (eAt p i)) ≠ 0) :
    ∃ r, blks d p n = (blks d p i ++ (bufB d (eAt p i) ++ Drop5.blks d (ptrOf d (vv (eAt p i)))
      (lenOf d (vv (eAt p i))))) ++ (ptrOf d (vv (eAt p i)), szOf d (ptrOf d (vv (eAt p i)))) :: r := by
  obtain ⟨r, hr⟩ := splitE (d := d) (p := p) hi hn
  rw [buf_ne hc] at hr
  refine ⟨r, ?_⟩
  rw [hr]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem endE {d : DataMem} {p : BitVec 64} {i : Nat} (hn : word d (eAt p i) ≠ NV) :
    blks d p (i + 1) = blks d p i ++ (bufB d (eAt p i) ++ (Drop5.blks d (ptrOf d (vv (eAt p i)))
      (lenOf d (vv (eAt p i))) ++ bufB d (vv (eAt p i)))) := by
  rw [blks_succ]; unfold eblk; simp only [hn, ↓reduceIte]

/-! ## The environment -/

variable {m : MachineData}

theorem env1 [Labels] (hpre : Pre m) {d : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt m d L) {i : Nat}
    (hi : i < nM m) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d [(F m, 40), (el m i, 48)] vars ret).WF ∧ Mapped d.dmem (el m i) 48 ∧
      SameB m.dmem d.dmem (el m i) 48 := by
  obtain ⟨r, hL⟩ := hp.pfx
  have hF := fmap hpre hL hp.eff
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp; have t0 := hpre.tNw; have tW := hpre.tW
  unfold NoWrap at t0; unfold Apart at tW
  have he := el_nat hpre hi
  have hes : SameB m.dmem d.dmem (el m i) 48 := same_off hp.com.elems (o := 48 * i) (by omega)
  have hem : Mapped d.dmem (el m i) 48 := fun j hj => by
    rw [hes j hj]; exact hpre.tMap.shift (o := 48 * i) (by omega) j hj
  refine ⟨Env.wf_of ⟨⟨hF, nw (a := F m) (n := 40) (by omega)⟩, ⟨hem, nw (a := el m i) (n := 48) (by omega)⟩,
    trivial⟩ ?_, hem, hes⟩
  have h01 : Apart (F m) 40 (el m i) 48 := by unfold Apart; omega
  exact List.Pairwise.cons (fun a ha => by rw [List.mem_singleton] at ha; subst ha; exact h01)
    (List.pairwise_singleton _ _)

omit [AllocModel] in
theorem ptr10 [Labels] {d : MachineData} {i : Nat} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hR : R[1]? = some (el m i, 48)) (o : Nat) :
    (Sym.ptr 1 o).eval (Env.ofMachine d R vars ret) = el m i + BitVec.ofNat 64 o :=
  eval_ptr (env := Env.ofMachine d R vars ret) hR o

/-! ## `Drop5` at the call -/

/-- **`Drop5`'s precondition** at the call on element `i`'s inner slice, its blocks element `i`'s middle ones. -/
theorem d5_pre (hpre : Pre m) {d : MachineData} {i : Nat} (hi : i < nM m) (hn : word m.dmem (el m i) ≠ NV)
    (he : Eff m d (pre m i ++ bufB m.dmem (el m i)) (W m) K) (hrsp : rspOf d = F m)
    (hrdi : reg d .rdi = ip m i) (hrsi : (reg d .rsi).toNat = il m i) (hdf : d.df = false) :
    Drop5.Pre d ∧ Drop5.blkM d = Drop5.blks m.dmem (ip m i) (il m i) := by
  obtain ⟨g0, g1, g2⟩ := hpre.good i hi hn
  obtain ⟨r, hL, hbv⟩ := pfxC (d := m.dmem) (p := pM m) (n := nM m) hi hn
  have hL' : blkM m = (pre m i ++ bufB m.dmem (el m i)) ++ (Drop5.blks m.dmem (ip m i) (il m i) ++ r) := hL
  have hpd : Drop5.pM d = ip m i := hrdi
  have hnd : Drop5.nM d = il m i := hrsi
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp
  have hW5 : Drop5.W d = W m := by
    apply BitVec.eq_of_toNat_eq
    unfold Drop5.W
    rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat, hFn, hW, show Drop5.K = stack + 64 from rfl]
    omega
  have hbs : ∀ b ∈ Drop5.blks m.dmem (ip m i) (il m i),
      live d.dmem b.1 = some b.2 ∧ Mapped d.dmem b.1 b.2 ∧ SameB m.dmem d.dmem b.1 b.2 := fun b hb =>
    own_later hpre hL' he (List.mem_append_left _ hb)
  have hin : SameB m.dmem d.dmem (ip m i) (48 * il m i) ∧ Mapped d.dmem (ip m i) (48 * il m i) := by
    by_cases hl0 : il m i = 0
    · rw [hl0]; exact ⟨fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
    · have hc0 : capOf m.dmem (vv (eAt (pM m) i)) ≠ 0 := fun h => hl0 (g0 h)
      have h48 := g1 hc0
      obtain ⟨-, hbm, hbs'⟩ := own_later hpre hL' he (List.mem_append_right _ (hbv _ (mem_buf hc0)))
      exact ⟨fun j hj => hbs' j (by unfold il ip at *; omega), hbm.mono (by unfold il ip at *; omega)⟩
  have hbm5 : ∀ b ∈ Drop5.blks m.dmem (ip m i) (il m i), b ∈ blkM m := fun b hb => by
    rw [hL']; exact List.mem_append_right _ (List.mem_append_left _ hb)
  obtain ⟨hg5, hbl5⟩ := Drop5.congr g2 hin.1 fun b hb =>
    ⟨(hbs b hb).2.2, (hbs b hb).1.trans (hpre.own b (hbm5 b hb)).2.1.symm⟩
  have hblk : Drop5.blkM d = Drop5.blks m.dmem (ip m i) (il m i) := by
    unfold Drop5.blkM; rw [hpd, hnd]; exact hbl5
  obtain ⟨s0, s1, s2⟩ := hpre.sub i hi hn
  have hd0 := hpre.dist
  rw [hL'] at hd0
  have hd1 := List.pairwise_append.mp (List.pairwise_append.mp hd0).2.1
  refine ⟨⟨by rw [show Drop5.K = stack + 64 from rfl, hrsp, hFn]; omega, ?_, ?_, ?_, by rw [hpd, hnd]; exact hin.2,
    by rw [hpd, hnd]; exact s0, ?_, by rw [hpd, hnd]; exact s2, hdf, by rw [hpd, hnd]; exact hg5, fun b hb => ?_,
    by rw [hblk]; exact hd1.1⟩, hblk⟩
  · rw [hW5]; exact (wmap hpre hL' he).mono (by rw [show Drop5.K = stack + 64 from rfl]; omega)
  · rw [hW5]; exact hpre.wNw.mono (by rw [show Drop5.K = stack + 64 from rfl]; omega)
  · rw [hW5]; exact hpre.wG.mono (by rw [show Drop5.K = stack + 64 from rfl]; omega) (Nat.le_refl _)
  · rw [hpd, hnd, hW5]; exact s1.mono (Nat.le_refl _) (by rw [show Drop5.K = stack + 64 from rfl]; omega)
  · rw [hblk] at hb
    have hbm : b ∈ blkM m := by rw [hL']; exact List.mem_append_right _ (List.mem_append_left _ hb)
    obtain ⟨h0, -, -, hnw, hg, hwb, -⟩ := hpre.own b hbm
    obtain ⟨hl, hmp, -⟩ := hbs b hb
    refine ⟨h0, hl, hmp, hnw, hg, ?_, ?_⟩
    · rw [hW5]; exact hwb.mono (Nat.le_refl _) (by rw [show Drop5.K = stack + 64 from rfl]; omega)
    rw [hpd, hnd]
    by_cases hl0 : il m i = 0
    · rw [hl0] at hb; exact absurd hb List.not_mem_nil
    · have hc0 : capOf m.dmem (vv (eAt (pM m) i)) ≠ 0 := fun h => hl0 (g0 h)
      have h48 := g1 hc0
      exact (hd1.2.2 b hb _ (hbv _ (mem_buf hc0))).2.mono (Nat.le_refl _) (by unfold il ip at *; omega)

/-! ## The points -/

structure Hd [XHostV] (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 9)
  pt : Pt m st.data (pre m i)
  lt : i < nM m
  r14 : reg st.data .r14 = el m i + BitVec.ofNat 64 40
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nM m - i)

structure Sd [XHostV] (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 17)
  pt : Pt m st.data (pre m i ++ bufB m.dmem (el m i))
  nn : word m.dmem (el m i) ≠ NV
  lt : i < nM m
  r14 : reg st.data .r14 = el m i + BitVec.ofNat 64 40
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nM m - i)

structure Cd [XHostV] (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 21)
  pt : Pt m st.data (pre m i ++ (bufB m.dmem (el m i) ++ Drop5.blks m.dmem (ip m i) (il m i)))
  nn : word m.dmem (el m i) ≠ NV
  lt : i < nM m
  r14 : reg st.data .r14 = el m i + BitVec.ofNat 64 40
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nM m - i)

structure Ud [XHostV] (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 25)
  pt : Pt m st.data (pre m (i + 1))
  lt : i < nM m
  r14 : reg st.data .r14 = el m i + BitVec.ofNat 64 40
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nM m - i)

/-! ## The steps -/

/-- **The head**: the niche (nothing), else the string's capacity, then nothing or `free` on its buffer. -/
theorem head [XHostV] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {i : Nat} {st : MachineState} (h : Hd k m i st) :
    Eventually (stepX) (fun st' => Ud k m i st' ∨ Sd k m i st') st := by
  obtain ⟨hwf, hem, hes⟩ := env1 hpre h.pt h.lt (vars := fun _ => 0) (ret := (Host.addrOf (k + 17)).toBitVec)
  have hm : Match (Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 17)).toBitVec)
      hS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, h.r14.trans (ptr10 rfl 40).symm,
      trivial⟩ trivial trivial trivial
  ok_split wH_ok with m0 m1 c2 rdi2
  obtain ⟨-, -, -, r140, rbx0⟩ := mid_spec m0
  obtain ⟨-, -, -, r141, rbx1⟩ := mid_spec m1
  obtain ⟨-, -, -, r142, rbx2⟩ := cl_spec c2
  have hld : (Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 17)).toBitVec).load 1 0 8
      = word m.dmem (el m i) := by rw [ld (m := m) rfl hem hes (by omega), BitVec.add_zero]
  have hnv := nv_eval (Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 17)).toBitVec)
  rw [hld] at hnv
  have hcap := az_eval (Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 17)).toBitVec)
    (.load 1 0 8)
  rw [show (Sym.load 1 0 8).eval (Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0)
    (Host.addrOf (k + 17)).toBitVec) = _ from hld] at hcap
  refine walk_then hp wH hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  · have hn : word m.dmem (el m i) = NV := by
      have := hcd.1; dsimp only at this; rw [hnv] at this; exact of_decide_eq_true this
    refine ⟨hpc', ?_, h.lt, (hm'.regs .r14 _ r140).trans (ptr10 rfl 40), (hm'.regs .rbx _ rbx0).trans h.rbx⟩
    show Pt m st'.data (blks m.dmem (pM m) (i + 1))
    rw [splitN hn]; exact pt_mid hpre h.pt hwf hm' m0
  · have hn : word m.dmem (el m i) ≠ NV := by
      have := hcd.2.1; dsimp only at this; rw [hnv] at this; exact of_decide_eq_false this
    have hc0 : capOf m.dmem (el m i) = 0 := by have := hcd.1; dsimp only at this; rw [hcap] at this; exact z_of this
    refine ⟨hpc', ?_, hn, h.lt, (hm'.regs .r14 _ r141).trans (ptr10 rfl 40), (hm'.regs .rbx _ rbx1).trans h.rbx⟩
    rw [buf_zero hc0, List.append_nil]; exact pt_mid hpre h.pt hwf hm' m1
  · have hn : word m.dmem (el m i) ≠ NV := by
      have := hcd.2.1; dsimp only at this; rw [hnv] at this; exact of_decide_eq_false this
    have hc0 : capOf m.dmem (el m i) ≠ 0 := by have := hcd.1; dsimp only at this; rw [hcap] at this; exact nz_of this
    obtain ⟨hrsp', hc', he', hdf'⟩ := pt_cl hpre h.pt hwf hm' c2
    obtain ⟨r, hL⟩ := pfxS (d := m.dmem) (p := pM m) (n := nM m) h.lt hn hc0
    have hrdi : reg st'.data .rdi = ptrOf m.dmem (el m i) := (hm'.regs .rdi _ rdi2).trans (ld rfl hem hes (by omega))
    refine free_step hfree hpre hL hc' he' hrsp' hrdi hdf' rfl hpc' fun st2 hpc2 hcs hpt => .done _ (.inr ⟨hpc2, ?_,
      hn, h.lt, (hcs _ rfl).trans ((hm'.regs .r14 _ r142).trans (ptr10 rfl 40)),
      (hcs _ rfl).trans ((hm'.regs .rbx _ rbx2).trans h.rbx)⟩)
    rw [buf_ne hc0]; exact hpt

/-- **After the string**: `Drop5` on the inner slice (its contract assumed). -/
theorem sstep [XHostV] {k : Nat} (hp : Placed code k) (hpre : Pre m)
    (hd5 : Spec (Labels.label X86.Code.F.Drop_01ade6b1.sym) Drop5.Pre Drop5.Post) {i : Nat} {st : MachineState}
    (h : Sd k m i st) : Eventually (stepX) (Cd k m i) st := by
  obtain ⟨hwf, hem, hes⟩ := env1 hpre h.pt h.lt (vars := fun _ => 0) (ret := (Host.addrOf (k + 21)).toBitVec)
  have hm : Match (Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec)
      hS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, h.r14.trans (ptr10 rfl 40).symm,
      trivial⟩ trivial trivial trivial
  ok_split wS_ok with c0 rdi0 rsi0
  obtain ⟨-, -, -, r140, rbx0⟩ := cl_spec c0
  refine walk_then hp wS hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  obtain ⟨hrsp', hc', he', hdf'⟩ := pt_cl hpre h.pt hwf hm' c0
  have hrdi : reg st'.data .rdi = ip m i := by
    refine (hm'.regs .rdi _ rdi0).trans ?_
    show (Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec).load 1 32 8 = _
    rw [ld (m := m) rfl hem hes (by omega)]
    unfold ip ptrOf vv el
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrsi : (reg st'.data .rsi).toNat = il m i := by
    rw [show reg st'.data .rsi = _ from hm'.regs .rsi _ rsi0]
    show ((Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec).load 1 40 8
      ).toNat = _
    rw [ld (m := m) rfl hem hes (by omega)]
    unfold il lenOf vv el
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨hq5, hblk⟩ := d5_pre hpre h.lt h.nn he' hrsp' hrdi hrsi hdf'
  refine call_leaf hpc' hd5 hq5 fun st2 hpc2 hsp2 ⟨hpost, hcs⟩ => .done _ ?_
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp
  have hW5 : rspOf st'.data - BitVec.ofNat 64 Drop5.K = W m := by
    apply BitVec.eq_of_toNat_eq
    rw [hrsp', BitVec.toNat_sub, BitVec.toNat_ofNat, hFn, hW, show Drop5.K = stack + 64 from rfl]
    omega
  have hpost' := hpost
  rw [hblk, hW5] at hpost'
  obtain ⟨r, hL, -⟩ := pfxC (d := m.dmem) (p := pM m) (n := nM m) h.lt h.nn
  have hL' : blkM m = (pre m i ++ bufB m.dmem (el m i)) ++ (Drop5.blks m.dmem (ip m i) (il m i) ++ r) := hL
  have hbs : ∀ b ∈ Drop5.blks m.dmem (ip m i) (il m i), b ∈ blkM m := fun b hb => by
    rw [hL']; exact List.mem_append_right _ (List.mem_append_left _ hb)
  refine ⟨hpc2, ⟨by rw [hsp2, hrsp'], com_eff hpre hbs hc' (Nat.le_refl _)
    (by rw [hFn, hW, hK, show Drop5.K = stack + 64 from rfl]; omega) hpost'.2.2.1 hcs,
    ⟨r, by rw [hL']; simp only [List.append_assoc]⟩, ?_⟩, h.nn, h.lt,
    (hcs _ rfl).trans ((hm'.regs .r14 _ r140).trans (ptr10 rfl 40)),
    (hcs _ rfl).trans ((hm'.regs .rbx _ rbx0).trans h.rbx)⟩
  have := eff_app hpre hL' he' hpost' fun q hq => hq.mono (by rw [hK, show Drop5.K = stack + 64 from rfl]; omega)
  simp only [List.append_assoc] at this
  exact this

/-- **After the inner slice**: its buffer's capacity, then nothing or `free` on it. -/
theorem cstep [XHostV] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {i : Nat} {st : MachineState} (h : Cd k m i st) : Eventually (stepX) (Ud k m i) st := by
  obtain ⟨hwf, hem, hes⟩ := env1 hpre h.pt h.lt (vars := fun _ => 0) (ret := (Host.addrOf (k + 25)).toBitVec)
  have hm : Match (Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 25)).toBitVec)
      hS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, h.r14.trans (ptr10 rfl 40).symm,
      trivial⟩ trivial trivial trivial
  ok_split wC_ok with m0 c1 rdi1
  obtain ⟨-, -, -, r140, rbx0⟩ := mid_spec m0
  obtain ⟨-, -, -, r141, rbx1⟩ := cl_spec c1
  have hcap := cz_eval (Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 25)).toBitVec)
    1 24
  rw [ld (m := m) rfl hem hes (by omega)] at hcap
  refine walk_then hp wC hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  · have hc0 : capOf m.dmem (vv (eAt (pM m) i)) = 0 := by
      have := hcd.1; dsimp only at this; rw [hcap] at this; exact of_decide_eq_true this
    refine ⟨hpc', ?_, h.lt, (hm'.regs .r14 _ r140).trans (ptr10 rfl 40), (hm'.regs .rbx _ rbx0).trans h.rbx⟩
    show Pt m st'.data (blks m.dmem (pM m) (i + 1))
    rw [endE h.nn, buf_zero hc0, List.append_nil]
    exact pt_mid hpre h.pt hwf hm' m0
  · have hc0 : capOf m.dmem (vv (eAt (pM m) i)) ≠ 0 := by
      have := hcd.1; dsimp only at this; rw [hcap] at this; exact of_decide_eq_false this
    obtain ⟨hrsp', hc', he', hdf'⟩ := pt_cl hpre h.pt hwf hm' c1
    obtain ⟨r, hL⟩ := pfxT (d := m.dmem) (p := pM m) (n := nM m) h.lt h.nn hc0
    have hrdi : reg st'.data .rdi = ptrOf m.dmem (vv (eAt (pM m) i)) := by
      refine (hm'.regs .rdi _ rdi1).trans ?_
      show (Env.ofMachine st.data [(F m, 40), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 25)).toBitVec).load 1 32 8
        = _
      rw [ld (m := m) rfl hem hes (by omega)]
      unfold ptrOf vv el
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine free_step hfree hpre hL hc' he' hrsp' hrdi hdf' rfl hpc' fun st2 hpc2 hcs hpt => .done _ ⟨hpc2, ?_, h.lt,
      (hcs _ rfl).trans ((hm'.regs .r14 _ r141).trans (ptr10 rfl 40)),
      (hcs _ rfl).trans ((hm'.regs .rbx _ rbx1).trans h.rbx)⟩
    show Pt m st2.data (blks m.dmem (pM m) (i + 1))
    rw [endE h.nn, buf_ne hc0]
    have hpt' := hpt
    simp only [List.append_assoc] at hpt'
    exact hpt'

end

end

end X86.Pilot.Drop2
