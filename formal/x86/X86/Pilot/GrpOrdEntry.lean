module

public import X86.Pilot.GrpOrdKit
public import X86.Pilot.FromElemUsize

/-!
# `child::group_order`: from the entry

No member: `order` the dangling `8`, straight to 103 (`entry`'s first leaf). Otherwise `__rust_alloc(24 n, 8)`, its
nonnull result `order`'s block, then the sort's head at `i = 0` (`aCall`).
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

section
variable [AllocModel] [XHostV]

/-- **`__rust_alloc(24 n, 8)`**, then the null test and the sort's head. -/
theorem aCall {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {st1 : MachineState} (hm1 : Match (EF m m (Host.addrOf (k + 18)).toBitVec) w0.S1 st1.data)
    (hpc1 : st1.pc = Labels.label raL ∧ retOf st1.data = Host.addrOf (k + 18)) (hn : nOf m ≠ 0) :
    Eventually (stepX) (fun st => ∃ ob, At33 k m ob 0 st) st1 := by
  have g := hpre.geo
  have gb := g.b
  have gl := g.lo
  have gt := g.top
  have hst := hpre.stk
  have hWR := hst.nat.1
  obtain ⟨fM, fN, fG, fS, fO⟩ := hpre.frame
  let EA := EF m m (Host.addrOf (k + 18)).toBitVec
  have hwf : EA.WF := wf_F hpre (Kept.refl _) _
  ok_split w0_ok with x0 x1 x2 x3 x4 x5 x6 x7 x8 hsp1 hsi1 hdi1 hbx1 h141 h151 hws1 hww1 hr1
  have hk1 := hm1.kept hwf
  have hreg1 : ∀ q s, w0.S1.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
  obtain ⟨hf1r, -⟩ := fr_frame hpre (Kept.refl _) hm1 hww1 (lo := 8) (hi := 152) (by decide) (by decide)
    (by decide)
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 144 m) 144) := by rw [r144 hpre]; exact hf1r
  have hsp1' : rspOf st1.data = R 144 m := (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 8).trans (r144 hpre).symm)
  have hcf1 : CallFrame m (B m) (ws m) st1.data := ⟨ws_entry hpre hm1 hwf hws1 hr1, hm1.df, hk1⟩
  have h24 : n24S.eval EA = BitVec.ofNat 64 (24 * nOf m) := n24_eval EA rfl hpre.n24
  have hdi : (reg st1.data .rdi).toNat = 24 * nOf m := by
    rw [hreg1 _ _ hdi1, h24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hpre.n24; omega_only [this])]
  have hsi : (reg st1.data .rsi).toNat = 8 := by rw [hreg1 _ _ hsi1]; rfl
  have hpre1 := rustAllocPre hst hsp1' hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EA) (k := k) (i := 18) hpc1 hra hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hst hsp1' hk1 hf1 hq
  rw [hdi] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (B m) (ws m) st2.data := hcf1.call hsv hfr1 fun pr hpr j hj hx => by
    have ho := ws_off hpr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (fM _ (by omega)) hx
    · exact not_inRange_of_apart fG fN base_nw (by omega) hx
    · rw [inRange_iff (hst.wNw.mono (by omega)), toNat_add_ofNat _ _ (by omega_only [gb, gl, gt, ho, hj]), gb,
        hWR] at hx
      omega_only [hx, gb, gl, ho]
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 16 := hsp2.trans (by rw [hsp1', r144 hpre, BitVec.add_assoc]; rfl)
  have hreg2 : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  let EB := EF m st2.data 0
  have hwfB : EB.WF := wf_F hpre hk2 0
  have hmB0 : Match EB (init [160] [(.rsp, .ptr 0 16)]) st2.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hmB : Match EB SB st2.data := hmB0.withAlign (by show (B m).toNat % 2 ^ 4 = 0; exact al_F hpre)
  ok_split w18_ok with hk18 hdi18 hsp18 h818 h918 h1018 h1118 h1218 h1318 h56 h64 h72 h88 hww18 hr18
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk18
  obtain ⟨hax18, hbx18, h1418⟩ := hk18
  refine walk_then hp w18 hwfB (by walk_ret) hpc2 hmB ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ⟨reg st2.data .rax, ?_⟩, trivial⟩
  · exfalso
    exact hp0 ((FromElemUsize.zero_test .rax true hc.1).mp rfl)
  have hk3 := hm3.kept hwfB
  obtain ⟨-, hf3⟩ := fr_frame hpre hk2 hm3 hww18 (lo := 56) (hi := 96) (by decide) (by decide) (by decide)
  have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := by
    obtain ⟨hf3r, -⟩ := fr_frame hpre hk2 hm3 hww18 (lo := 56) (hi := 96) (by decide) (by decide) (by decide)
    exact live_W hpre hf3r fun q hq => inW hpre (by decide) (by decide) hq
  have hw3 : ∀ o, o + 8 ≤ 160 → word st3.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w18.S1.mem 0 o 8).eval EB :=
    fun o ho => hm3.word hwfB (r := 0) (sz := 160) (by rw [hr18]; rfl) rfl ho
  have hbx : reg st2.data .rbx = BitVec.ofNat 64 (nOf m) :=
    (hreg2 .rbx rfl).trans ((hreg1 _ _ hbx1).trans (ofNat_tn _).symm)
  have h14 : reg st2.data .r14 = sOf m := (hreg2 .r14 rfl).trans (hreg1 _ _ h141)
  have h15 : reg st2.data .r15 = BitVec.ofNat 64 (24 * nOf m) := (hreg2 .r15 rfl).trans ((hreg1 _ _ h151).trans h24)
  have hend : (Sym.bin .add .W64 (.reg .r14) (.reg .r15)).eval EB = sOf m + BitVec.ofNat 64 (24 * nOf m) := by
    show BinOp.apply .add .W64 (reg st2.data .r14) (reg st2.data .r15) = _
    rw [h14, h15]
    rfl
  have hfr' : SameOutside m.dmem st2.data.dmem (Fr m) := hfr.mono fun q hq => by
    rcases hq with hq | hq | hq
    · exact .inr (.inr (fresh_none hF hq))
    · exact .inl hq
    · refine .inr (.inl ?_)
      have gw := g.w
      rw [inRange_iff (hst.wNw.mono (by omega_only [])), hWR] at hq
      exact (inRange_iff (hpre.wNw.mono (by omega_only []))).mpr (by omega_only [hq, gw, gl])
  refine ⟨hpc3, Nat.pos_of_ne_zero hn, (hm3.regs _ _ hsp18).trans (eval_ptr rfl 16), hm3.regs _ _ hax18,
    (hm3.regs _ _ hdi18).trans hbx, hm3.regs _ _ h818, hm3.regs _ _ h918, (hm3.regs _ _ h1018).trans hend,
    hm3.regs _ _ h1118, hm3.regs _ _ h1218, (hm3.regs _ _ h1318).trans
      (show BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 0 - 1 by decide),
    (hm3.regs _ _ h1418).trans (h14.trans (BitVec.add_zero _).symm),
    (hw3 88 (by decide)).trans (by rw [h88]; exact hend),
    (hw3 72 (by decide)).trans (by rw [h72]; rfl),
    ⟨⟨fun h => absurd h hn, fun _ => ⟨hp0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩, by rw [hlv3]; exact hadd.1,
      fun q hq => (hlv3 q).trans (hadd.2 q hq)⟩⟩, (hfr'.trans hf3).mono fun _ h => h.elim id id,
      hcf2.walk hm3 hwfB hww18 (r := 0) (sz := 160) rfl (avoid_ws m (by decide)) fun q hq hne => ?_, ?_⟩,
    fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact absurd rfl hne
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (hw3 56 (by decide)).trans (by rw [h56]; exact hbx)
    · exact (hw3 64 (by decide)).trans (by rw [h64]; rfl)

/-- **The entry**: no member to 103, else `order`'s allocation and the sort's head. -/
theorem entry {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => (∃ ob, At103 k m ob st) ∨ ∃ ob, At33 k m ob 0 st) ⟨m, Host.addrOf k⟩ := by
  let EA := EF m m (Host.addrOf (k + 18)).toBitVec
  have hwf : EA.WF := wf_F hpre (Kept.refl _) _
  have hm0 : Match EA (init [160] [(.rsp, .ptr 0 152)]) m := match_ofMachine ⟨rfl, trivial⟩
    ⟨((eval_ptr rfl 152).trans (B_add m)).symm, trivial⟩ trivial trivial trivial
  have hm : Match EA S0 m := hm0.withAlign (by show (B m).toNat % 2 ^ 4 = 0; exact al_F hpre)
  ok_split w0_ok with hsp0 h80 h90 h560 h640 h720 hws0 hww0 hr0 x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ⟨8#64, ?_⟩),
    fun st1 ⟨hm1, hc1, hpc1⟩ => Eventually.mono (aCall hp hra hpre hm1 hpc1 fun hn => ?_) fun _ h => .inr h, trivial⟩
  · have hn : nOf m = 0 := by
      have h := (FromElemUsize.zero_test .rdx true hc1.1).mp rfl
      unfold nOf
      rw [show reg m .rdx = EA.regs .rdx from rfl, h]
      rfl
    have hk1 := hm1.kept hwf
    obtain ⟨hf1r, hf1⟩ := fr_frame hpre (Kept.refl _) hm1 hww0 (lo := 56) (hi := 152) (by decide) (by decide)
      (by decide)
    have hlv : ∀ q, live st1.data.dmem q = live m.dmem q := live_W hpre hf1r fun q hq => inW hpre (by decide)
      (by decide) hq
    have hw1 : ∀ o, o + 8 ≤ 160 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w0.S0.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 160) (by rw [hr0]; rfl) rfl ho
    have hg : gN m = 0 := by unfold gN; rw [hn]; rfl
    refine ⟨hpc1, (hm1.regs _ _ hsp0).trans (eval_ptr rfl 16), (hm1.regs _ _ h80).trans (by rw [hg]; rfl),
      (hm1.regs _ _ h90).trans (by rw [hn]; rfl), (hw1 72 (by decide)).trans (by rw [h720, hn]; rfl),
      ⟨⟨fun _ => ⟨rfl, hlv⟩, fun h => absurd hn h⟩, hf1, ⟨ws_entry hpre hm1 hwf hws0 hr0, hm1.df, hk1⟩, ?_⟩,
      fun q hq => absurd hq (by rw [hn]; exact Nat.not_lt_zero _)⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (hw1 56 (by decide)).trans (by rw [h560, hn]; rfl)
    · exact (hw1 64 (by decide)).trans (by rw [h640]; rfl)
  · have h0 : EA.regs .rdx = 0 := BitVec.eq_of_toNat_eq (by show (reg m .rdx).toNat = (0 : BitVec 64).toNat; exact hn)
    exact absurd ((FromElemUsize.zero_test .rdx false hc1.1).mpr h0) (by decide)

end

end

end X86.Pilot.GrpOrd
