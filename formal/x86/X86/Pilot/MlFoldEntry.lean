module

public import X86.Pilot.MlFoldArith

/-!
# `multilinear::fold`: from the entry to directive 29

`n / 2 = 0` goes straight to 29 with the dangling `8`; otherwise `malloc(16 (n / 2))`, whose nonnull result is the
block at 29 (`entry`).
-/

namespace X86.Pilot.MlFold

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_fold

@[expose] public section

section
variable [AllocModel] [XHost]

/-- The frame's environment over `d`. -/
abbrev EF (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(B m, 152)] (fun _ => 0) ret

omit [XHost] in
theorem wf_F {m d : MachineData} (hs : Stk 144 m) (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (EF m d ret).WF :=
  Env.wf_of ⟨⟨hs.frame.1.of_kept hk, hs.frame.2⟩, trivial⟩ (List.pairwise_singleton _ _)

/-- The caller's words after the entry's writes. -/
theorem ws_entry {m d : MachineData} {ret : BitVec 64} (hs : Stk 144 m) {S : SState} (hm : Match (EF m m ret) S d)
    (hwf : (EF m m ret).WF) (hok : wsOk S = true) (hr : S.regions = [152]) : WordsAt d.dmem (B m) (ws m) := by
  have hb : ∀ q ∈ wsSyms, q.1 + 8 ≤ 152 := by decide
  have hw : ∀ q ∈ wsSyms, word d.dmem (B m + BitVec.ofNat 64 q.1) = q.2.eval (EF m m ret) := fun q hq => by
    have h1 := List.all_eq_true.mp hok q hq
    rw [beq_iff_eq] at h1
    rw [← h1]
    exact hm.word hwf (r := 0) (sz := 152) (by rw [hr]; rfl) rfl (hb q hq)
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hw (32, .reg .rcx) (by simp [wsSyms])
  · exact hw (40, .reg .rdi) (by simp [wsSyms])
  · exact hw (96, .reg .rbx) (by simp [wsSyms])
  · exact hw (104, .reg .r12) (by simp [wsSyms])
  · exact hw (112, .reg .r13) (by simp [wsSyms])
  · exact hw (120, .reg .r14) (by simp [wsSyms])
  · exact hw (128, .reg .r15) (by simp [wsSyms])
  · exact hw (136, .reg .rbp) (by simp [wsSyms])
  · refine (hw (144, .load 0 144 8) (by simp [wsSyms])).trans ?_
    show (EF m m ret).load 0 144 8 = _
    rw [load_eq rfl hs.frame.1 (by decide)]
    exact congrArg (word m.dmem) (r_add 144 m)

/-- The caller's words' offsets. -/
def wsOffs : List Nat := [32, 40, 96, 104, 112, 120, 128, 136, 144]

omit [AllocModel] [XHost] in
/-- `wordsAvoid` of the caller's words, by their offsets. -/
theorem avoid_ws (m : MachineData) {lim : List (Nat × Nat × Nat)}
    (h : wsOffs.all (fun o => decide (o + 8 ≤ 152) && lim.all fun q => q.1 != 0 || decide (o + 8 ≤ q.2.1) ||
      decide (q.2.2 ≤ o)) = true) : wordsAvoid (ws m) 0 152 lim = true := by
  simpa only [wordsAvoid, ws, wsOffs, List.all_cons, List.all_nil] using h

omit [XHost] in
/-- The block's facts at the entry, the capacity zero. -/
theorem body0 {m : MachineData} (hc : capOf m = 0) : Body m (BitVec.ofNat 64 8) m :=
  ⟨⟨fun _ => ⟨rfl, fun _ => rfl⟩, fun h => absurd hc h⟩, fun _ _ => rfl⟩

/-- The frame of a walk writing bytes `[0, 144)` of the frame. -/
theorem frame144 {m d d' : MachineData} {ret : BitVec 64} (hs : Stk 144 m) (hk : Kept m.dmem d.dmem) {S : SState}
    (hm : Match (EF m d ret) S d') {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 144)) = true) :
    SameOutside d.dmem d'.dmem (InRange (B m) 144) := by
  have h := hm.sameOutside_range (wf_F hs hk ret) hw (r := 0) (b := B m) (sz := 152) (lo := 0) (hi := 144) rfl
    (hs.frame.2.mono (by omega)) hl
  simp only [BitVec.add_zero, Nat.sub_zero] at h
  exact h

/-- **The entry**: at 29 with the block. -/
theorem entry {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => ∃ blk, At29 k m blk st) ⟨m, Host.addrOf k⟩ := by
  have hs := hpre.stk
  obtain ⟨hRm, hRn⟩ := hs.frame
  have hnl := hpre.nLt
  let EA := EF m m (Host.addrOf (k + 21)).toBitVec
  have hwf : EA.WF := wf_F hs (Kept.refl _) _
  have hm : Match EA SE m := match_ofMachine ⟨rfl, trivial⟩
    ⟨((eval_ptr rfl 144).trans (B_add m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hk0 hbp0 hsp0 h80 h110 h120 h130 h150 hws0 hww0 hr0 hbx1 hdi1 hbp1 hsp1 h121 h131 h151 hws1
    hww1 hr1
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hk0
  have hcap : ∀ b : Bool, (SBool.cmp .eq .W64 halfS (.lit 0)).eval EA = b → (b = true ↔ capOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, halfS, Sym.eval] at hb
    rw [← hb, show EA.regs .rdx = reg m .rdx from rfl, shr1_eval]
    simp only [beq_iff_eq, capOf, nOf]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (reg m .rdx).isLt; omega)] at this
      exact this
    · intro h
      rw [h]
  have hhalf : halfS.eval EA = BitVec.ofNat 64 (capOf m) := by
    show BinOp.apply .shr .W64 (reg m .rdx) (BitVec.ofNat 64 1) = _
    rw [shr1_eval]
    rfl
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- `n / 2 = 0`: the dangling pointer.
    have hc0 : capOf m = 0 := (hcap _ hc1.1).mp rfl
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hf1 := frame144 hs (Kept.refl _) hm1 hww0 (by decide)
    exact .done _ ⟨_, hpc1, (hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 8), hm1.regs .r8 _ h80,
      (hm1.regs .r11 _ h110).trans hhalf, hm1.regs .rcx _ hk0, hm1.regs .r12 _ h120, hm1.regs .r13 _ h130,
      hm1.regs .rbp _ hbp0, hm1.regs .r15 _ h150, ⟨ws_entry hs hm1 hwf hws0 hr0, hm1.df, hk1⟩,
      Body.step hs (body0 hc0) hf1 (fun _ h => .inl h) hk1⟩
  · -- `malloc(16 (n / 2))`.
    have hc0 : capOf m ≠ 0 := fun h => by have := (hcap _ hc1.1).mpr h; simp at this
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 144 m) 144) :=
      frame144 hs (Kept.refl _) hm1 hww1 (by decide)
    have hsp1' : rspOf st1.data = R 144 m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
    have hcf1 : CallFrame m (B m) (ws m) st1.data := ⟨ws_entry hs hm1 hwf hws1 hr1, hm1.df, hk1⟩
    refine call_leaf hpc1 hmal (mallocPre hs hsp1' hk1 hm1.df) fun st2 hpc2 hsp2 hq => ?_
    have hdi : (reg st1.data .rdi).toNat = 16 * capOf m := by
      rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi1]
      show (BinOp.apply .shl .W64 (halfS.eval EA) (BitVec.ofNat 64 4)).toNat = _
      rw [hhalf, shl_eval _ 4 rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold capOf nOf at *
      rw [Nat.mod_eq_of_lt (show (reg m .rdx).toNat / 2 < 2 ^ 64 by omega)]
      omega
    obtain ⟨hp0, hF, h16, hadd, hfr, hfr1, hsv⟩ := afterMalloc hs hsp1' hk1 hf1 hq
    rw [hdi] at hF hadd hfr hfr1
    have w0 := hs.wNw
    have g := hs.frameG
    have b0 := base_nw (self := ‹AllocModel›)
    have hR := r_eq 144 m
    unfold NoWrap at w0 b0 hRn
    unfold Apart at g
    have hcf2 : CallFrame m (B m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
      have ho : 32 ≤ p.1 ∧ p.1 ≤ 144 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
      · exact not_inRange_of_apart hs.frameG hs.frame.2 base_nw (by omega) hx
      · revert hx
        show ¬InRange (W 144 m) stack (R 144 m + BitVec.ofNat 64 (p.1 + j))
        rw [hR, BitVec.add_assoc, ← BitVec.ofNat_add]
        range_omega
    have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
    have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1']; rfl)
    let EB := EF m st2.data 0
    have hwfB : EB.WF := wf_F hs hk2 0
    have hmB : Match EB SB st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩
      trivial trivial trivial
    ok_split wB_ok with hkB hcxB hspB h8B h11B hmemB
    simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hkB
    obtain ⟨hbxB, hbpB, h12B, h13B, h15B⟩ := hkB
    refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB ⟨fun st3 ⟨_, hc, _⟩ => ?_,
      fun st3 ⟨hm3, _, hpc3⟩ => .done _ ⟨reg st2.data .rax, ?_⟩, trivial⟩
    · exfalso
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st2.data .rax) (reg st2.data .rax))
        (BitVec.ofNat 64 0) = true := hc.1
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
      exact hp0 h
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwfB hmemB
    have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hsv.1
    refine ⟨hpc3, (hm3.regs .rsp _ hspB).trans (eval_ptr rfl 8), hm3.regs .r8 _ h8B, ?_, ?_,
      (hm3.regs .r12 _ h12B).trans ((hcs .r12 rfl).trans (hm1.regs .r12 _ h121)),
      (hm3.regs .r13 _ h13B).trans ((hcs .r13 rfl).trans (hm1.regs .r13 _ h131)),
      (hm3.regs .rbp _ hbpB).trans ((hcs .rbp rfl).trans (hm1.regs .rbp _ hbp1)),
      (hm3.regs .r15 _ h15B).trans ((hcs .r15 rfl).trans (hm1.regs .r15 _ h151)),
      ⟨hd3 ▸ hcf2.words, hm3.df.trans hcf2.df, hd3 ▸ hcf2.kept⟩,
      ⟨⟨fun h => absurd h hc0, fun _ => ⟨hp0, h16, hd3 ▸ hF, hd3 ▸ hadd⟩⟩, hd3 ▸ hfr⟩⟩
    · exact (hm3.regs .r11 _ h11B).trans ((hcs .rbx rfl).trans ((hm1.regs .rbx _ hbx1).trans hhalf))
    · refine (hm3.regs .rcx _ hcxB).trans ?_
      show EB.load 0 32 8 = _
      rw [load_eq rfl (hRm.of_kept hk2) (by decide)]
      exact hcf2.words (32, reg m .rcx) (by simp [ws])

end

end

end X86.Pilot.MlFold
