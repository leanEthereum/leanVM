module

public import X86.Pilot.PairSteps

/-!
# `keccak_gkr::table::Summand::pair`: the flags, the entry and the exit

The flag tests the walks branch on (`tst1`, `tst32`, `andZ`), the flag values they set (`merge1`, `byteT`, `flagB_eq`);
the entry (`entry`: the pushes, the prologue, to the lane loop's head) and the exit (`exit`: the pops and the return).
-/

namespace X86.Pilot.PairSteps2

open X86.Sym X86.Code.F.Pair X86.Pilot.PairWalks X86.Pilot.PairModel X86.Pilot.PairInv X86.Pilot.PairSteps

@[expose] public section

/-! ## Flags -/

theorem tst1 (x : BitVec 64) : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
    decide (x.toNat % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rcases h : decide (x.toNat % 2 = 0) with _ | _
  · simp only [decide_eq_false_iff_not] at h
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp [BitVec.toNat_setWidth] at this
    omega
  · simp only [decide_eq_true_eq] at h
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
    omega

theorem trunc32_mod (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat % 2 = x.toNat % 2 := by
  simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, Width.bits]
  omega

theorem tst32 (x : BitVec 64) : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 x)
    (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (x.toNat % 2 = 0) := by
  rw [tst1, trunc32_mod]

theorem merge1 (x : BitVec 64) : (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)).toNat % 2 = 1 := by
  have h := congrArg BitVec.toNat (Gf2.low8_replaceLow x (low .W8 (BitVec.ofNat 64 1)))
  simp only [BinOp.apply]
  simp only [low, BitVec.toNat_setWidth, Width.bits] at h ⊢
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl] at h
  omega

theorem byteT (x : BitVec 64) : (UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W8 x)).toNat = x.toNat % 256 := by
  simp only [UnOp.apply, Sym.bytesOf, low, ext, Width.bits, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem andZ (x : BitVec 64) : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) =
    decide (x.toNat = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rcases h : decide (x.toNat = 0) with _ | _
  · simp only [decide_eq_false_iff_not] at h
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    exact h (by rw [he]; rfl)
  · simp only [decide_eq_true_eq] at h
    simp only [beq_iff_eq]
    exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)

theorem eqLit {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 n) = decide (x.toNat = n) := by
  simp only [CmpOp.apply, low_W64]
  rcases h : decide (x.toNat = n) with _ | _
  · simp only [decide_eq_false_iff_not] at h
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    exact h (by rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
  · simp only [decide_eq_true_eq] at h
    simp only [beq_iff_eq]
    exact BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])

/-- A byte's one-byte load is the byte. -/
theorem wordN1 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) :
    (wordN d a 1).toNat = ((d.get? a).getD 0).toNat := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
  rw [BitVec.add_zero] at hb
  have h := loadInt_of_get? d a 1 (fun _ => b) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, hb]
  unfold wordN
  rw [h, hb]
  simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul,
    Int.zero_add, Option.getD_some, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have := b.toNat_lt
  omega

/-- A walk's test of a one-byte flag at frame `o`. -/
theorem inL {g x : Nat} {lim : List (Nat × Nat × Nat)} {lo hi : Nat}
    (hl : lim.all (fun q => decide (lo ≤ q.2.1) && decide (q.2.2 ≤ hi)) = true)
    (h : ∃ q ∈ lim, g + q.2.1 ≤ x ∧ x < g + q.2.2) : g + lo ≤ x ∧ x < g + hi := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  omega

section
variable [Host]

theorem flagB_eq {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    (wordN d (G m + BitVec.ofNat 64 79) 1).toNat = flagB m d :=
  wordN1 (mapP hpre hk (o := 79) (n := 1) (by decide) (by decide)).1

/-! ## The entry -/

/-- The pushes: the walk's words at the pushes' base. -/
theorem pushes_of {m : MachineData} {d : DataMem} (h : ∀ o, o < 48 → o % 8 = 0 →
    word d (SA m + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 0 o 8).eval (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0)) :
    ∀ o < 48, o % 8 = 0 → word d (SA m + BitVec.ofNat 64 o) =
      [m.regs.get64 .rbx, m.regs.get64 .r12, m.regs.get64 .r13, m.regs.get64 .r14, m.regs.get64 .r15,
        m.regs.get64 .rbp].getD (o / 8) 0 := by
  ok_split wE_ok with a1 a2 a3 l0 l8 l16 l24 l32 l40 a4 a5
  intro o ho h8
  rw [h o ho h8]
  obtain rfl | rfl | rfl | rfl | rfl | rfl : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by omega
  · rw [l0]; rfl
  · rw [l8]; rfl
  · rw [l16]; rfl
  · rw [l24]; rfl
  · rw [l32]; rfl
  · rw [l40]; rfl

omit [Host] in
theorem rsp_entry {m : MachineData} :
    BinOp.apply .sub .W64 (BinOp.apply .and .W64 (SA m) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 2240) = G m + BitVec.ofNat 64 64 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold G
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
  omega

/-- **The entry**: the pushes, the prologue, the first lane's head. -/
theorem entry {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (OH kk m 0) ⟨m, Host.addrOf kk⟩ := by
  obtain ⟨hga, g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmS, hnS⟩ := mapS hpre (Kept.refl m.dmem)
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hkr1 b1 b2 b3 b4 b5 b6 hww1 hrg1
  refine walk_then hp wE hwf0 (by walk_ret) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf0 hww1 (r := 0) (b := SA m) (sz := 56) rfl (by decide)
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 0, 48)], (SA m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (SA m).toNat + q.2.2) →
      (SA m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 48 := fun p hp => by
    have := inL (lo := 0) (hi := 48) (by decide) hp
    omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hkq1 : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r12, .r13, .r14, .r15, .rbx],
      st1.data.regs.get64 q = m.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr1 q hq))
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 64 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 2240) = _
    rw [show (Sym.ptr 0 0).eval E0 = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    exact rsp_entry
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  have sK := hpre.sK
  have s0 := hpre.sNw
  unfold Apart at sK
  unfold NoWrap at s0
  have hsl : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (selfP m + BitVec.ofNat 64 o) =
      word m.dmem (selfP m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  have hsM : Mapped st1.data.dmem (selfP m) 16 := hpre.sMap.of_kept hk1
  let EP := Env.ofMachine st1.data [(G m, 2304), (selfP m, 16)] (fun _ => 0) 0
  have a1 : Apart (G m) 2304 (selfP m) 16 := hpre.sK.symm.mono (by decide) (Nat.le_refl _)
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hsM, hpre.sNw⟩, trivial⟩ (by simp [EP, a1])
  have hl1 : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval EP = word m.dmem (selfP m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl hsM ho).trans (hsl o ho)
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [2304, 16] [(.rsp, .ptr 0 64), (.rsi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 64).symm,
        (hkq1 .rsi (by simp)).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2304) rfl]; omega)
  ok_split wP_ok with ax sp r14 r15 kr l80 l96 l104 l112 l120 l128 l136 zs ww rg
  refine walk_then hp wP hwfP (by walk_ret) hpc1 hmP ⟨fun st2 ⟨hm2, _, hpc2⟩ => .done _ ?_, trivial⟩
  have hf2 := frR hm2 hwfP ww (r := 0) (b := G m) (sz := 2304) rfl (by decide)
  have hX2 : ∀ p : BitVec 64, (∃ q ∈ [(0, 80, 144), (0, 992, 1504)], (G m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (G m).toNat + q.2.2) → (G m).toNat + 80 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1504 :=
    fun p hp => inL (by decide) hp
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans (hm2.kept hwfP)
  have hw : ∀ o, o + 8 ≤ 2304 → word st2.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S0.mem 0 o 8).eval EP :=
    fun o ho => hm2.word hwfP (r := 0) (sz := 2304) (by rw [rg]; rfl) rfl ho
  have hkr : ∀ q ∈ [Reg64.rbp, .r12, .r13, .rbx], st2.data.regs.get64 q = st1.data.regs.get64 q := fun q hq =>
    hm2.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kr q hq))
  have hs2 : ∀ o, o + 8 ≤ 56 → word st2.data.dmem (SA m + BitVec.ofNat 64 o) =
      word st1.data.dmem (SA m + BitVec.ofNat 64 o) := fun o ho =>
    keepW hf2 (by rw [sa_add hpre (by omega)]; omega) fun p hp => by
      have := hX2 p hp; rw [sa_add hpre (by omega)]; omega
  have hfix : Fix m st2 := by
    refine ⟨(hkr .rbp (by simp)).trans hrbp1, pushes_of fun o ho _ => (hs2 o (by omega)).trans
      (hm1.word hwf0 (r := 0) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      (hf1.trans hf2).mono fun p hp => ?_, hk2, hm2.df.trans hm1.df⟩
    · rw [← sa48 m, hs2 48 (by decide), keepW hf1 (by rw [sa_add hpre (by omega)]; omega) fun p hp => by
        have := hX1 p hp; rw [sa_add hpre (by omega)]; omega]
    · rw [hw 80 (by decide), l80]; exact hkq1 .rdi (by simp)
    · rw [hw 96 (by decide), l96, hl1 0 (by decide), BitVec.add_zero]; rfl
    · rw [hw 104 (by decide), l104]; exact eval_ptr rfl 16
    · rw [hw 112 (by decide), l112]; exact hkq1 .rcx (by simp)
    · rw [hw 120 (by decide), l120]; exact hkq1 .r8 (by simp)
    · rw [hw 128 (by decide), l128]; exact hkq1 .rdx (by simp)
    · rw [hw 136 (by decide), l136, hl1 8 (by decide)]
    · rw [inRange_iff hpre.kNw]
      rcases hp with hp | hp
      · have := hX1 p hp; omega
      · have := hX2 p hp; omega
  refine ⟨hpc2, by decide, hfix, (hm2.regs .rsp _ sp).trans (eval_ptr rfl 64), hm2.regs .rax _ ax,
    (hm2.regs .r14 _ r14).trans (hkq1 .r8 (by simp)), (hm2.regs .r15 _ r15).trans (hkq1 .rcx (by simp)),
    fun k hk e he c hc q hq => ?_⟩
  have ho := accOff_lt he hc hq
  have h8 : accOff e c q % 8 = 0 := by unfold accOff; omega
  rw [hw _ (by omega), show 992 + 256 * k + accOff e c q = 992 + 8 * ((256 * k + accOff e c q) / 8) by omega,
    isZ_eval EP (List.all_eq_true.mp zs _ (List.mem_range.mpr (by omega)))]
  rfl

/-! ## The exit -/

/-- The exit (directive 302): the output written; the pushes, the return address, RBP, the memory kept, DF. -/
structure EXb (kk : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 302)
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  pushes : ∀ o < 48, o % 8 = 0 → word st.data.dmem (SA m + BitVec.ofNat 64 o) =
    [m.regs.get64 .rbx, m.regs.get64 .r12, m.regs.get64 .r13, m.regs.get64 .r14, m.regs.get64 .r15,
      m.regs.get64 .rbp].getD (o / 8) 0
  ret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m)
  kept : Kept m.dmem st.data.dmem
  df : st.data.df = m.df
  out : ∀ k < 2, ∀ c < 2, word st.data.dmem (outP m + BitVec.ofNat 64 (16 * k + 8 * c)) = outV m k c
  oframe : SameOutside m.dmem st.data.dmem (fun p => InRange (outP m) 32 p ∨ InRange (G m) 2400 p)

/-- **The exit**: the pops and the return. -/
theorem exit {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EXb kk m st) :
    Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨hmS, hnS⟩ := mapS hpre hX.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp h1 h2 h3 h4 h5 h6 hmem
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hpu := hX.pushes
  refine ⟨?_, ?_, ⟨fun k hk c hc => hd ▸ hX.out k hk c hc, hd ▸ hX.oframe, fun q hq => ?_,
    hd ▸ hX.kept, hm'.df.trans hX.df⟩⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval E) := hpc'
    rw [hpc0, hld 48 (by decide), sa48, hX.ret]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 0) (sz := 56) rfl 56).trans ?_
    rw [← sa48 m, BitVec.add_assoc]
    rfl
  · have hc : q = .rbx ∨ q = .r12 ∨ q = .r13 ∨ q = .r14 ∨ q = .r15 ∨ q = .rbp := by
      cases q <;> simp_all [calleeSaved]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hm'.regs _ _ h1, hld 0 (by decide), hpu 0 (by decide) (by decide)]; rfl
    · rw [hm'.regs _ _ h2, hld 8 (by decide), hpu 8 (by decide) (by decide)]; rfl
    · rw [hm'.regs _ _ h3, hld 16 (by decide), hpu 16 (by decide) (by decide)]; rfl
    · rw [hm'.regs _ _ h4, hld 24 (by decide), hpu 24 (by decide) (by decide)]; rfl
    · rw [hm'.regs _ _ h5, hld 32 (by decide), hpu 32 (by decide) (by decide)]; rfl
    · rw [hm'.regs _ _ h6, hld 40 (by decide), hpu 40 (by decide) (by decide)]; rfl

end

end

end X86.Pilot.PairSteps2
