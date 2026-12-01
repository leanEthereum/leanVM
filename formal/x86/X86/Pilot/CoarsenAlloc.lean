module

public import X86.Pilot.CoarsenEntry

/-!
# `gkr::coarsen`: the allocation

`afterAlloc`: from the call to `__rust_alloc`, its contract with a nonnull block, then the walk `wA` to the loop's
head (`H 0`), the null block's and the zero divisor's traps refuted. `entry`: the empty vector's return or the head.
-/

namespace X86.Pilot.Coarsen

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.PushKit
  X86.Pilot.PushLoopKit
open X86.Pilot.CoarsenWalks X86.Code.F.Gkr_coarsen_2f593fe4

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem rdx_eq (m : MachineData) : reg m .rdx = BitVec.ofNat 64 (nOf m) := by
  unfold nOf; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Back from `__rust_alloc`**: to the loop's head. -/
theorem afterAlloc {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    (hn : nOf m ≠ 0) {st1 : MachineState} (hm1 : Match (E0 k m) wE.S1 st1.data)
    (hpc1 : Stop.Ok (E0 k m) k st1 (.call allocL 19)) : Eventually stepX (H k m 0) st1 := by
  obtain ⟨hwf, -⟩ := E0_ok (k := k) hpre
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre (Kept.refl _)
  have hBn' := hBn
  unfold NoWrap at hBn'
  have h63 := hpre.n63
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have gW := wG hpre
  unfold Apart at gW
  ok_split wE_ok with s0cs s0sp s0o0 s0o8 s0o16 s0ww s0rg s1bx s1di s1si s1sp s1r12 s1r14 s1r15 s1kp s1ret s1o40
    s1pu s1ww s1rg
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 96 m := (reg_of hm1 s1sp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 96 m) 96) := by
    have h := hm1.sameOutside_range hwf s1ww (r := 0) (sz := 104) (lo := 0) (hi := 96) rfl (hBn.mono (by decide))
      (by decide)
    simp only [add_ofNat_zero, Nat.sub_zero] at h
    exact h
  have hdi : (reg st1.data .rdi).toNat = 16 * nOf m := by
    rw [show reg st1.data .rdi = _ from reg_of hm1 s1di]
    show (BinOp.apply .shl .W64 (reg m .rdx) (BitVec.ofNat 64 4)).toNat = _
    rw [rdx_eq, PushSiteKit.shl4 (by omega), BitVec.toNat_ofNat]
    omega
  have hsi : (reg st1.data .rsi).toNat = 8 := by rw [show reg st1.data .rsi = _ from reg_of hm1 s1si]; rfl
  have hpre1 := rustAllocPre hpre.stk hsp1 hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := E0 k m) (k := k) (i := 19) hpc1 hra hpre1 fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hp0, hF, -, hAdd, hfr, hfr1, hsv⟩ := afterRustAlloc hpre.stk hsp1 hk1 hf1 hq2
  rw [hdi] at hF hAdd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1]; rfl)
  -- The frame's words after the call.
  have hw1 : ∀ o, o + 8 ≤ 104 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wE.S1.mem 0 o 8).eval (E0 k m) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 104) (by rw [s1rg]; rfl) rfl ho
  have hws1 : WordsAt st1.data.dmem (B m) (ws m) := fun p hp => by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hpw : ∀ q ∈ pushes, word st1.data.dmem (B m + BitVec.ofNat 64 q.2) = reg m q.1 := fun q hq => by
      have h := List.all_eq_true.mp s1pu q hq
      simp only [beq_iff_eq] at h
      have hle : q.2 + 8 ≤ 104 := by
        simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hw1 _ hle, h]
      rfl
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show word st1.data.dmem (B m + BitVec.ofNat 64 40) = outOf m
      rw [hw1 40 (by decide), s1o40]; rfl
    · exact hpw (.rbx, 48) (by simp [pushes])
    · exact hpw (.r12, 56) (by simp [pushes])
    · exact hpw (.r13, 64) (by simp [pushes])
    · exact hpw (.r14, 72) (by simp [pushes])
    · exact hpw (.r15, 80) (by simp [pushes])
    · exact hpw (.rbp, 88) (by simp [pushes])
    · show word st1.data.dmem (B m + BitVec.ofNat 64 96) = word m.dmem (rspOf m)
      rw [hf1.word fun i hi hq => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show R 96 m = B m from rfl, inRange_iff (by omega),
          toNat_add_ofNat _ _ (by omega)] at hq
        omega]
      unfold B; rw [r_add]
  have hws2 : WordsAt st2.data.dmem (B m) (ws m) := ws_keep hws1 hfr1 fun o h1 h2 hq => by
    have hs : (m.dmem.get? (B m + BitVec.ofNat 64 o)).isSome := hBm o h2
    rcases hq with hq | hq | hq
    · exact RustAlloc.not_fresh hF hs hq
    · rw [inRange_iff b0, toNat_add_ofNat _ _ (by omega)] at hq
      omega
    · rw [inRange_iff (by have := hpre.stk.wNw; unfold NoWrap at this; omega), toNat_add_ofNat _ _ (by omega)] at hq
      have := hpre.stk.nat.1
      omega
  -- The walk to the head.
  obtain ⟨hBm2, -⟩ := B_ok hpre hk2
  let EA := Env.ofMachine st2.data [(B m, 104)] (fun _ => 0) 0
  have hwfA : EA.WF := Env.wf_of ⟨⟨hBm2, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmA : Match EA SA st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with a2cx a2sp a2r12 a2r13 a2kp a2o32 a2o24 a2o16 a2ww a2rg
  have h14 : reg st2.data .r14 = reg m .rcx := (hreg .r14 rfl).trans (reg_of hm1 s1r14)
  refine walk_then hp wA hwfA (by walk_ret) hpc2 hmA ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  · exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st2.data .rax) (reg st2.data .rax))
      (BitVec.ofNat 64 0) = true := hc.1
    rw [andZ, eqN] at h1
    exact hp0 (BitVec.eq_of_toNat_eq (by simpa using h1))
  · exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st2.data .r14) (reg st2.data .r14))
      (BitVec.ofNat 64 0) = true := hc.1
    rw [andZ, eqN, h14] at h1
    exact hpre.b0 (by unfold byOf; simpa using h1)
  -- The head.
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwfA
  have hd3 : SameOutside st2.data.dmem st3.data.dmem (InRange (B m + BitVec.ofNat 64 16) 24) := by
    have h := hm3.sameOutside_range hwfA a2ww (r := 0) (sz := 104) (lo := 16) (hi := 40) rfl (hBn.mono (by decide))
      (by decide)
    exact h
  have hw3 : ∀ o, o + 8 ≤ 104 → word st3.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wA.S2.mem 0 o 8).eval EA :=
    fun o ho => hm3.word hwfA (r := 0) (sz := 104) (by rw [a2rg]; rfl) rfl ho
  have hhv : ∀ o, hv m + BitVec.ofNat 64 o = B m + BitVec.ofNat 64 (16 + o) := fun o => by
    unfold hv; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcap : capAt st3.data.dmem (hv m) = nOf m := by
    unfold capAt
    rw [show hv m = B m + BitVec.ofNat 64 16 from rfl, hw3 16 (by decide), a2o16]
    show (reg st2.data .rbx).toNat = _
    rw [(hreg .rbx rfl).trans (reg_of hm1 s1bx)]
    rfl
  have hptr : ptrAt st3.data.dmem (hv m) = reg st2.data .rax := by
    unfold ptrAt; rw [hhv, hw3 24 (by decide), a2o24]; rfl
  have hl0 : lenAt st3.data.dmem (hv m) = 0 := by
    unfold lenAt; rw [hhv, hw3 32 (by decide), a2o32]; rfl
  have hB16 : (B m + BitVec.ofNat 64 16).toNat = (B m).toNat + 16 := toNat_add_ofNat _ _ (by omega)
  have hBG : Apart base size (B m + BitVec.ofNat 64 16) 24 := by
    unfold Apart; rw [hB16]; omega
  have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q :=
    MallocKit.live_eq hd3 fun i hi hq => nin' base_nw (by unfold NoWrap; omega) hBG (Nat.le_refl _) hi hq
  have hn16 : 16 * nOf m = nOf m * 16 := Nat.mul_comm _ _
  rw [hn16] at hF hAdd hfr
  have hNb := hF.1
  unfold NoWrap at hNb
  have hvA : Apart (reg st2.data .rax) (nOf m * 16) (hv m) 24 := by
    refine apart_of_out hF.1 (by omega) (by decide) fun i hi hin => RustAlloc.not_fresh hF ?_ hin
    rw [hhv]
    exact hBm _ (by omega)
  have hvr : VecRel m.dmem st3.data.dmem (hv m) 16 8 0 :=
    vecRel_fresh hn hcap hptr (by rw [hl0]; exact Nat.zero_le _) (by omega) hp0 hF.1 hF.2.1
      (hF.2.2.1.of_kept hk3) hF.2.2.2 (by rw [hlv3]; exact hAdd.1) (fun q hq => by rw [hlv3]; exact hAdd.2 q hq) hvA
      (hk2.trans hk3)
  refine ⟨hpc3, Nat.pos_of_ne_zero hn, (reg_of hm3 a2sp).trans (eval_ptr rfl 8), ?_, ?_,
    (reg_all hm3 a2kp (by simp)).trans h14, (reg_of hm3 a2r13).trans (by rw [hl0]; rfl),
    (reg_of hm3 a2cx).trans hptr.symm, ws_keep hws2 hd3 fun o h1 h2 hq => ?_, hm3.df.trans (hsv.2.2.trans hm1.df),
    ⟨hvr, hcap, by rw [hl0]; rfl, (hfr.trans hd3).mono fun q hq => ?_⟩⟩
  · rw [show reg st3.data .r15 = reg m .rsi from (reg_all hm3 a2kp (q := .r15) (by simp)).trans
      ((hreg .r15 rfl).trans (reg_of hm1 s1r15)), Nat.mul_zero, add_ofNat_zero]
    rfl
  · refine (reg_of hm3 a2r12).trans ?_
    show BinOp.apply .add .W64 (reg st2.data .r15) (reg st2.data .r12) = _
    rw [(hreg .r15 rfl).trans (reg_of hm1 s1r15), (hreg .r12 rfl).trans (reg_of hm1 s1r12)]
    show BinOp.apply .add .W64 (reg m .rsi) (BinOp.apply .shl .W64 (reg m .rdx) (BitVec.ofNat 64 4)) = _
    rw [rdx_eq, PushSiteKit.shl4 (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · rw [inRange_iff (by omega), hB16, toNat_add_ofNat _ _ (by omega)] at hq
    omega
  · rw [hcap, hptr]
    rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inr hq)
    · exact .inl hq
    · exact .inr (.inl (by rw [show stack + 32 + 96 = stack + 128 by omega] at hq; exact hq))
    · exact .inr (.inl (B_in hpre (lo := 16) (n := 24) (by decide) hq))

/-- **The entry**: the empty vector's return or the loop's head. -/
theorem entry {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m) :
    Eventually stepX (fun st => Ret m st ∨ H k m 0 st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hwf, hm⟩ := E0_ok (k := k) hpre
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl (retEmpty hpre ?_ hm'
    hpc')), fun st1 ⟨hm1, hc1, hpc1⟩ => Eventually.mono (afterAlloc hp hra hpre ?_ hm1 hpc1) fun _ h => .inr h,
    trivial⟩
  · have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg m .rdx) (reg m .rdx)) (BitVec.ofNat 64 0) = true :=
      hc.1
    rw [andZ, eqN] at h1
    simpa [nOf] using h1
  · have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg m .rdx) (reg m .rdx)) (BitVec.ofNat 64 0) = false :=
      hc1.1
    rw [andZ, eqN] at h1
    simpa [nOf] using h1

end

end X86.Pilot.Coarsen
