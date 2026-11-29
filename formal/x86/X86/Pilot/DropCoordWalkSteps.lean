module

public import X86.Pilot.DropCoordSteps

/-!
# The drop glue of `Vec<Coord>`: the walks as steps

`entry`: the pushes, to the exit (no elements) or the head of element 0. `head`: the tag test, then nothing or the
recursive call (its contract assumed). `bstep`: the next element's head, or the exit. `xstep`: the return, or the
tail jump to `free` on the buffer.
-/

namespace X86.Pilot.DropCoord

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Ptr_drop_glue_14

@[expose] public section

section
variable [AllocModel] {N : Nat} {m : MachineData}

/-- The entry's walk to a point: the pushes, nothing freed. -/
theorem com_entry [Labels] (hpre : Pre (N + 1) m) {S : SState} {d : MachineData}
    (hwf : (Env.ofMachine m (R1 m) (fun _ => 0) 0).WF) (hm : Match (Env.ofMachine m (R1 m) (fun _ => 0) 0) S d)
    (hreg : S.regions = [24, 56]) (hww : writesWithin S [(1, 8, 48)] = true) (hcom : com S = true)
    (hsv : savesOk S = true) : Com m d ∧ Eff m d [] (W (N + 1) m) (K (N + 1)) := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  obtain ⟨c1, c2, c3, c4⟩ := com_spec hcom
  have s0 := hpre.sNw; have sW := hpre.sW; have hsp := hpre.sp; have w0 := hpre.wNw
  unfold NoWrap at s0 w0; unfold Apart at sW
  have hs := hm.sameOutside_range hwf hww (r := 1) (sz := 56) (lo := 8) (hi := 48) rfl
    (by unfold NoWrap; omega) (by decide)
  refine ⟨⟨(hm.regs .r14 _ c2).trans (eval_p00 rfl), (hm.regs .rbx _ c1).trans (load_eq (r := 0) rfl hpre.sMap
    (by decide)), hm.regs .rbp _ c3, hm.regs .r13 _ c4, fun q hq => ?_, fun i hi => hs _ ?_, fun i hi => hs _ ?_,
    fun i hi => hs _ ?_⟩, Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _))
    (hs.mono fun q h => ?_) (hm.kept hwf) hm.df⟩
  · obtain ⟨h1, h2⟩ := saves_off q hq
    rw [hm.word hwf (r := 1) (sz := 56) (by rw [hreg]; rfl) rfl (by omega), savesOk_spec hsv q hq]
    rfl
  · range_omega
  · range_omega
  · by_cases hL : 0 < ln m
    · obtain ⟨b0, b1, b2, -⟩ := bufN hpre hL
      range_omega
    · omega
  · revert h; range_omega

/-- **The entry**: the pushes, then the exit (no elements) or element 0's head. -/
theorem entry [Host] {k : Nat} (hp : Placed code k) (hpre : Pre (N + 1) m) :
    Eventually (step1 Host.exe) (fun st => Xd k N m st ∨ Hd k N m 0 st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have s0 := hpre.sNw; have sW := hpre.sW; have hsp := hpre.sp; have w0 := hpre.wNw
  unfold NoWrap at s0 w0; unfold Apart at sW
  have hF : Mapped m.dmem (F m) 56 := by rw [F_eq hpre]; exact hpre.wMap.shift (by omega)
  have hFw : NoWrap (F m) 56 := by unfold NoWrap; omega
  have h01 : Apart (selfOf m) 24 (F m) 56 := by unfold Apart; omega
  have hwf : (Env.ofMachine m (R1 m) (fun _ => 0) 0).WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hF, hFw⟩, trivial⟩
    (List.Pairwise.cons (fun a ha => by rw [List.mem_singleton] at ha; subst ha; exact h01)
      (List.pairwise_singleton _ _))
  have hm : Match (Env.ofMachine m (R1 m) (fun _ => 0) 0) eS m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(eval_p00 rfl).symm, ((eval_ptr rfl 48).trans
      (BitVec.sub_add_cancel _ _)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with c0 c1 sp0 sp1 r12 r15 ww0 ww1 sv0 sv1 rg0 rg1
  have hlen := len_eval (d := m) (R := R1 m) (vars := fun _ => 0) (ret := 0) rfl hpre.sMap (fun _ _ => rfl)
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · obtain ⟨hc, he⟩ := com_entry hpre hwf hm' rg0 ww0 c0 sv0
    have hL : ln m = 0 := by have := hcd.1; dsimp only at this; rw [hlen] at this; simpa using this
    refine ⟨hpc', (hm'.regs .rsp _ sp0).trans (eval_ptr rfl 8), hc, ?_⟩
    rw [hL]; exact he
  · obtain ⟨hc, he⟩ := com_entry hpre hwf hm' rg1 ww1 c1 sv1
    have hL : ln m ≠ 0 := by have := hcd.1; dsimp only at this; rw [hlen] at this; simpa using this
    refine ⟨hpc', (hm'.regs .rsp _ sp1).trans (eval_ptr rfl 8), hc, by omega, ?_, ?_, he⟩
    · refine (hm'.regs .r15 _ r15).trans ?_
      show BinOp.apply .add .W64 ((Env.ofMachine m (R1 m) (fun _ => 0) 0).load 0 8 8) (BitVec.ofNat 64 8) = _
      rw [load_eq (r := 0) rfl hpre.sMap (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64, kidOf, el, elemOf, Nat.mul_zero, BitVec.add_zero]
      rfl
    · refine (hm'.regs .r12 _ r12).trans ?_
      show (Env.ofMachine m (R1 m) (fun _ => 0) 0).load 0 16 8 = _
      rw [load_eq (r := 0) rfl hpre.sMap (by decide), Nat.sub_zero]
      unfold ln lenOf
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The head's start. -/
theorem match_hS [Labels] (hpre : Pre (N + 1) m) {d : MachineData} (hc : Com m d)
    (hrsp : rspOf d = F m + BitVec.ofNat 64 8) {i : Nat} (hr15 : reg d .r15 = kidOf (el m i)) {ret : BitVec 64} :
    Match (Env.ofMachine d (R2 m i) (fun _ => 0) ret) hS d :=
  match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 8).symm, hc.r14.trans (eval_p00 rfl).symm,
    hc.rbx.trans (rbx_eval hpre hc rfl).symm, hr15.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial

/-- **The head**: element `i`'s tag, then nothing (no vector) or the recursive call on its vector. -/
theorem head [Host] {k : Nat} (hp : Placed code k) (hpre : Pre (N + 1) m)
    (hself : Spec (Labels.label sym) (Pre N) (Post N)) {i : Nat} {st : MachineState} (h : Hd k N m i st) :
    Eventually (step1 Host.exe) (Bd k N m i) st := by
  have hbs : ∀ b ∈ ks N m i, b ∈ blkM (N + 1) m := fun b hb => ks_sub (Nat.le_of_lt h.lt) hb
  have hF := fmap hpre h.eff hbs
  have hwf := wf2 (vars := fun _ => 0) (ret := (Host.addrOf (k + 17)).toBitVec) hpre h.com hF h.lt
  have hm := match_hS hpre h.com h.rsp h.r15 (ret := (Host.addrOf (k + 17)).toBitVec)
  ok_split wH_ok with c0 c1 sp0 sp1 r150 r151 r120 r121 rdi1 mem0 ww1 rg0 rg1
  have hem : Mapped st.data.dmem (el m i) 32 := hwf.mapped 2 _ _ rfl
  have htag := tag_eval (vars := fun _ => 0) (ret := (Host.addrOf (k + 17)).toBitVec) hem (el_same h.com h.lt)
  refine walk_then hp wH hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  · have hsm : small m.dmem (el m i) = true := by have := hcd.1; dsimp only at this; rwa [htag] at this
    have hww : writesWithin wH.S0 [(1, 0, 8)] = true := by simp [writesWithin, mem0]
    obtain ⟨hc', hs'⟩ := com_walk hpre h.com hwf hm' hww c0
    refine ⟨hpc', (hm'.regs .rsp _ sp0).trans (eval_ptr rfl 8), hc', h.lt, (hm'.regs .r15 _ r150).trans
      (eval_ptr rfl 8), (hm'.regs .r12 _ r120).trans h.r12, ?_⟩
    rw [show ks N m (i + 1) = ks N m i ++ kd N m i from kids_succ _ _ _ _,
      show kd N m i = [] from kid_small hsm, List.append_nil]
    exact eff_walk hpre h.eff hbs hs' (hm'.kept hwf) hm'.df
  · have hsm : small m.dmem (el m i) = false := by have := hcd.1; dsimp only at this; rwa [htag] at this
    obtain ⟨hc', hs'⟩ := com_walk hpre h.com hwf hm' ww1 c1
    have he' := eff_walk hpre h.eff hbs hs' (hm'.kept hwf) hm'.df
    have hrsp' : rspOf st'.data = F m :=
      (hm'.regs .rsp _ sp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hrdi : reg st'.data .rdi = kidOf (el m i) := (hm'.regs .rdi _ rdi1).trans (eval_ptr rfl 8)
    have hdf : st'.data.df = false := hm'.df.trans (h.eff.2.2.2.2.trans hpre.df)
    obtain ⟨hq, hblk⟩ := child_pre hpre hc' he' h.lt hsm hrsp' hrdi hdf
    refine call_leaf hpc' hself hq fun st2 hpc2 hsp2 ⟨hpost, hcs⟩ => .done _ ?_
    have hpost' := hpost
    rw [hblk, show rspOf st'.data - BitVec.ofNat 64 (K N) = W (N + 1) m from WK hrsp'] at hpost'
    obtain ⟨hc2, he2⟩ := after_call hpre hc' he' h.lt hpost' hcs
    exact ⟨hpc2, by rw [hsp2, hrsp'], hc2, h.lt, (hcs _ rfl).trans ((hm'.regs .r15 _ r151).trans (eval_ptr rfl 8)),
      (hcs _ rfl).trans ((hm'.regs .r12 _ r121).trans h.r12), he2⟩

omit [AllocModel] in
theorem el_succ (m : MachineData) (i : Nat) : el m i + BitVec.ofNat 64 40 = kidOf (el m (i + 1)) := by
  unfold el elemOf kidOf
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    show 32 * i + 40 = 32 * (i + 1) + 8 by omega]

omit [AllocModel] in
theorem sub_eval [Labels] {E : Env} {i : Nat} (hr : E.regs .r12 = BitVec.ofNat 64 (ln m - i)) (hi : i < ln m) :
    (Sym.bin .sub .W64 (.reg .r12) (.lit 1)).eval E = BitVec.ofNat 64 (ln m - (i + 1)) := by
  show BinOp.apply .sub .W64 (E.regs .r12) (BitVec.ofNat 64 1) = _
  have h1 : BitVec.ofNat 64 (ln m - i) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (ln m - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [hr]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact h1

/-- **After element `i`**: the next element's head, or the exit. -/
theorem bstep [Host] {k : Nat} (hp : Placed code k) (hpre : Pre (N + 1) m) {i : Nat} {st : MachineState}
    (h : Bd k N m i st) : Eventually (step1 Host.exe) (fun st' => Hd k N m (i + 1) st' ∨ Xd k N m st') st := by
  have hbs : ∀ b ∈ ks N m (i + 1), b ∈ blkM (N + 1) m := fun b hb => ks_sub h.lt hb
  have hF := fmap hpre h.eff hbs
  have hwf := wf2 (vars := fun _ => 0) (ret := 0) hpre h.com hF h.lt
  have hm := match_hS hpre h.com h.rsp h.r15 (ret := 0)
  ok_split wB_ok with c0 sp0 r150 r120 mem0 rg0
  have hww : writesWithin wB.S0 [(1, 0, 8)] = true := by simp [writesWithin, mem0]
  have hr12 : (Env.ofMachine st.data (R2 m i) (fun _ => 0) 0).regs .r12 = BitVec.ofNat 64 (ln m - i) := h.r12
  have hcnt := cnt_eval hr12 h.lt ln_lt
  refine walk_then hp wB hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · obtain ⟨hc', hs'⟩ := com_walk hpre h.com hwf hm' hww c0
    have hlt : i + 1 ≠ ln m := by have := hcd.1; dsimp only at this; rw [hcnt] at this; simpa using this
    refine ⟨hpc', (hm'.regs .rsp _ sp0).trans (eval_ptr rfl 8), hc', by have := h.lt; omega,
      (hm'.regs .r15 _ r150).trans ((eval_ptr rfl 40).trans (el_succ m i)),
      (hm'.regs .r12 _ r120).trans (sub_eval hr12 h.lt), eff_walk hpre h.eff hbs hs' (hm'.kept hwf) hm'.df⟩
  · obtain ⟨hc', hs'⟩ := com_walk hpre h.com hwf hm' hww c0
    have hlt : i + 1 = ln m := by have := hcd.1; dsimp only at this; rw [hcnt] at this; simpa using this
    refine ⟨hpc', (hm'.regs .rsp _ sp0).trans (eval_ptr rfl 8), hc', ?_⟩
    rw [← hlt]; exact eff_walk hpre h.eff hbs hs' (hm'.kept hwf) hm'.df

end

end

end X86.Pilot.DropCoord
