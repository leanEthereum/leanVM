module

public import X86.Pilot.LeafHashAlloc

/-!
# `LeafHasher::hash`: the divisions and the copies

From directive 24 (`AtV`): the checks `image ≠ 0`, `row_bytes ≠ 0`, `row_bytes ≤ image` (refuted traps), the two
divisions giving the leaves' count `n` (both `len / image` and `8 w / row_bytes`), then `hash_many` at once for
`n = 0`, else the copy loop's head (`AtL`). A turn copies row `i` behind image `i`'s zeros (`img_step`).
-/

namespace X86.Pilot.LeafHash

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LeafHashWalks X86.Code.F.Hash_d0f4fd82 X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- At the copy loop's head with `i` rows copied. -/
structure AtL (k : Nat) (m : MachineData) (p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 51)
  lt : i < (nOf m).toNat
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 i
  r12 : st.data.regs.get64 .r12 = rwOf m + BitVec.ofNat 64 (rbOf m.dmem (sfOf m) * i)
  r13 : st.data.regs.get64 .r13 = word m.dmem (sfOf m + BitVec.ofNat 64 200)
  r14 : st.data.regs.get64 .r14 =
    p + BitVec.ofNat 64 (imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m) + imOf m.dmem (sfOf m) * i)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (nOf m).toNat
  rbp : st.data.regs.get64 .rbp = word m.dmem (sfOf m + BitVec.ofNat 64 208)
  cf : CallFrame m (B m) (ws m) st.data
  lw : WordsAt st.data.dmem (B m) (lw m p)
  blk : Blk m p st.data.dmem
  img : ImgAt st.data.dmem p (imOf m.dmem (sfOf m)) (rbOf m.dmem (sfOf m)) (nOf m).toNat i (leafB m)
  fr : SameOutside m.dmem st.data.dmem (Fr m p)

/-- The facts of the precondition the arithmetic needs. -/
theorem nums {m : MachineData} (hpre : Pre m) :
    0 < rbOf m.dmem (sfOf m) ∧ rbOf m.dmem (sfOf m) ≤ imOf m.dmem (sfOf m) ∧ lenL m < 2 ^ 63 ∧
      8 * (nwOf m).toNat = rbOf m.dmem (sfOf m) * (nOf m).toNat ∧ 32 * (nOf m).toNat < 2 ^ 63 ∧
      rbOf m.dmem (sfOf m) * (nOf m).toNat ≤ lenL m := by
  have := hpre.l63
  have r := hpre.rbI
  exact ⟨hpre.rb0, r, by unfold lenL; omega, hpre.eq, hpre.o63, Nat.mul_le_mul_right _ r⟩

omit [AllocModel] in
/-- A frame word a walk from the frame leaves where it was, or writes. -/
theorem fword {E : Env} {S : SState} {d : MachineData} {m : MachineData} (hm : Match E S d) (hwf : E.WF)
    (hrg : S.regions = [136]) (hb : E.regions[0]? = some (B m, 136)) {o : Nat} (ho : o + 8 ≤ 136) :
    word d.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval E :=
  hm.word hwf (by rw [hrg]; rfl) hb ho

omit [AllocModel] [XHostV] in
theorem unch_eq {S : SState} {os : List Nat} (h : unch S os = true) {o : Nat} (ho : o ∈ os) :
    loadSym S.mem 0 o 8 = .load 0 o 8 :=
  beq_iff_eq.mp (List.all_eq_true.mp h o ho)

omit [AllocModel] [XHostV] in
/-- The image's zero prefix: a leaf's byte there is zero. -/
theorem leafB_lo {m : MachineData} {j o : Nat} (ho : o < imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m)) :
    leafB m j o = 0 := by
  unfold leafB
  rw [leafL_getD (by omega)]
  simp only [ho, ↓reduceIte]

omit [AllocModel] [XHostV] in
/-- A byte of a mapped range is data memory. -/
theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← e]
  exact hm _ h

omit [AllocModel] [XHostV] in
theorem inR_self {p : BitVec 64} {x L : Nat} (h : x < L) (hL : L < 2 ^ 64) : InRange p L (p + BitVec.ofNat 64 x) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, lt64 (by omega)]
  exact h

/-- **The checks and the divisions**: `hash_many` at once for no leaves, else the copy loop's head. -/
theorem divStep {k : Nat} (hp : Placed code k) (hhm : Spec (Labels.label hmL) HashMany.Pre HashMany.Post)
    {m : MachineData} (hpre : Pre m) {p : BitVec 64} (st : MachineState) (hV : AtV k m p st) :
    Eventually (stepX) (fun st' => AtL k m p 0 st' ∨ AtX k m p st') st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := nums hpre
  have hk := hV.cf.kept
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  let E := Env.ofMachine st.data [(B m, 136)] (fun _ => 0) (Host.addrOf (k + 71)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fm, fn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S8 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hV.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hW : ∀ o v, (o, v) ∈ [(48, sfOf m), (56, BitVec.ofNat 64 (lenL m)), (64, p), (72, BitVec.ofNat 64 (lenL m))] →
      E.load 0 o 8 = v := fun o v h =>
    (load_eq (r := 0) rfl fm (by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h; omega)).trans (hV.vw _ h)
  have h48 := hW 48 (sfOf m) (by simp)
  have h56 := hW 56 (BitVec.ofNat 64 (lenL m)) (by simp)
  have h64 := hW 64 p (by simp)
  have h72 := hW 72 (BitVec.ofNat 64 (lenL m)) (by simp)
  have hrbp : E.regs .rbp = word m.dmem (sfOf m + BitVec.ofNat 64 208) := hV.rbp
  have hr13 : E.regs .r13 = word m.dmem (sfOf m + BitVec.ofNat 64 200) := hV.r13
  have hr15 : E.regs .r15 = BitVec.ofNat 64 (8 * (nwOf m).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (E.regs .r15).toNat = 8 * (nwOf m).toNat from hV.r15, lt64 (by omega)]
  have hq1 : q1S.eval E = BitVec.ofNat 64 (nOf m).toNat := by
    show BinOp.apply .udiv .W64 (E.load 0 72 8) (E.regs .rbp) = _
    rw [h72, udivN (by omega), hrbp]
    congr 1
    exact Nat.mul_div_cancel_left _ (by unfold imOf rbOf at *; omega)
  have hq2 : q2S.eval E = BitVec.ofNat 64 (nOf m).toNat := by
    show BinOp.apply .udiv .W64 (E.regs .r15) (E.regs .r13) = _
    rw [hr15, udivN (by omega), hr13]
    congr 1
    unfold rbOf at n3 n0
    rw [n3]
    exact Nat.mul_div_cancel_left _ n0
  have hmin : minS.eval E = BitVec.ofNat 64 (nOf m).toNat := by
    have : ∀ c : Bool, (if c = true then q1S.eval E else q2S.eval E) = BitVec.ofNat 64 (nOf m).toNat := fun c => by
      cases c <;> simp only [hq1, hq2, Bool.false_eq_true, ↓reduceIte]
    exact this _
  ok_split wA_ok with ka ra da spa wwa rga
  refine walk_then hp wA hwf (by walk_ret) hV.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rbp) (E.regs .rbp)) (BitVec.ofNat 64 0) = true :=
      hc.1
    rw [andZ, eqN, hrbp] at h
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.zero_mod] at h
    unfold imOf at n1
    omega
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .r13) (E.regs .r13)) (BitVec.ofNat 64 0) = true :=
      hc.1
    rw [andZ, eqN, hr13] at h
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.zero_mod] at h
    unfold rbOf at n0
    omega
  -- The first division.
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hdp1 : (divD .W64 .rbp :: code.drop 36).IsInfixAt Host.prog (k + 35) :=
    List.IsInfixAt.trans (show (divD .W64 .rbp :: code.drop 36).IsInfixAt code 35 from ⟨[], by rfl⟩) hp.1
      (List.cons_ne_nil _ _)
  obtain ⟨S1, hS1⟩ := Option.isSome_iff_exists.mp wA_d
  have hb1 : (d1.regs.get (.low .rbp .W64)).toNat ≠ 0 := by
    rw [get_low, reg_all hm1 ka (q := .rbp) (by simp), low_W64, hrbp]
    unfold imOf at n1
    omega
  refine Eventually.bind (div_ok rfl hdp1 hwf hm1 hS1 (by rw [hm1.getR da]; rfl) hb1) fun st2 ⟨hm2, hpc2⟩ => ?_
  have hst1 : SD1 = S1 := by
    show (divState .W64 .rbp (leafState (run code jumps cuts 24 S8) 2 S8)).getD S8 = S1
    rw [lA2, hS1]
    rfl
  ok_split wD1_ok with dd1 kd1
  refine walk_then hp wD1 hwf (by walk_ret) hpc2 (hst1 ▸ hm2) ⟨fun ⟨d3, pc3⟩ ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  -- The second.
  simp only [Stop.Ok] at hpc3
  subst hpc3
  have hdp2 : (divD .W64 .r13 :: code.drop 40).IsInfixAt Host.prog (k + 39) :=
    List.IsInfixAt.trans (show (divD .W64 .r13 :: code.drop 40).IsInfixAt code 39 from ⟨[], by rfl⟩) hp.1
      (List.cons_ne_nil _ _)
  obtain ⟨S2, hS2⟩ := Option.isSome_iff_exists.mp wD1_d
  have hb2 : (d3.regs.get (.low .r13 .W64)).toNat ≠ 0 := by
    rw [get_low, reg_all hm3 kd1 (q := .r13) (by simp), low_W64, hr13]
    unfold rbOf at n0
    omega
  refine Eventually.bind (div_ok rfl hdp2 hwf hm3 hS2 (by rw [hm3.getR dd1]; rfl) hb2) fun st4 ⟨hm4, hpc4⟩ => ?_
  have hst2 : SD2 = S2 := by
    show (divState .W64 .r13 (leafState (run code jumps cuts 36 SD1) 0 S8)).getD S8 = S2
    rw [lD1, hS2]
    rfl
  ok_split wD2_ok with k0 bx0 cx0 dx0 si0 di0 sp0 r80 r90 ra0 w160 w240 w320 w400 ww0 rg0 u0 k2 bx2 sp2 r142 r152
    w162 w242 w322 w402 ww2 rg2 u2
  have hf5 : ∀ {S : SState} {d : MachineData}, Match E S d → writesWithin S [(0, 0, 8), (0, 16, 48)] = true →
      SameOutside st.data.dmem d.dmem (InRange (B m) 48) := fun {S d} hm' hww =>
    (frR hm' hwf hww (r := 0) rfl rfl).mono fun q h => by
      obtain ⟨g, hg, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rw [inRange_iff (fn.mono (by decide))]
      rcases hg with rfl | rfl <;> dsimp only at h1 h2 <;> omega_only [h1, h2]
  have hf5' : ∀ {S : SState} {d : MachineData}, Match E S d → writesWithin S [(0, 16, 48)] = true →
      SameOutside st.data.dmem d.dmem (InRange (B m) 48) := fun {S d} hm' hww =>
    (frR hm' hwf hww (r := 0) rfl rfl).mono fun q h => by
      obtain ⟨g, hg, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rw [inRange_iff (fn.mono (by decide))]
      subst hg
      dsimp only at h1 h2
      omega_only [h1, h2]
  obtain ⟨-, -, fG⟩ := kpart hpre (Kept.refl _) (a := B m) (n := 136) (by omega_only [g0, g1, g2])
    (by omega_only [g1, g2])
  have hb := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hb fn
  unfold Apart at fG
  have hreg : ∀ i < size, ¬InRange (B m) 48 (base + BitVec.ofNat 64 i) := fun i hi h => by
    rw [inRange_iff (by omega_only [fn]), toNat_add_ofNat _ _ (by omega_only [hb, hi])] at h
    omega_only [h, fG, hi]
  have hfrK : ∀ q, InRange (B m) 48 q → InRange (KOf (rspOf m)) (stack + 3152) q := fun q h => by
    rw [inRange_iff (by omega_only [fn])] at h
    rw [inRange_iff (by omega_only [g0, g2, g3])]
    omega_only [h, g0, g1, g2]
  have hfr : ∀ {d : DataMem}, SameOutside st.data.dmem d (InRange (B m) 48) → SameOutside m.dmem d (Fr m p) :=
    fun hf => (hV.fr.trans hf).mono fun q h => h.elim id fun h => .inl (hfrK q h)
  have hL : lenL m < 2 ^ 64 := by omega_only [n2]
  -- The block's bytes are not in the frame.
  have hbF : ∀ x < lenL m, ¬InRange (B m) 48 (p + BitVec.ofNat 64 x) := fun x hx h => by
    have hF := (hV.blk.nz (by omega_only [hx])).2.1
    exact RustAlloc.not_fresh hF (mapped_in (frame_ok hpre (Kept.refl _)).1
      (by rw [inRange_iff (by omega_only [fn])] at h ⊢; omega_only [h])) (inR_self hx hL)
  have hlw : ∀ {S : SState} {d : MachineData}, Match E S d → S.regions = [136] →
      loadSym S.mem 0 16 8 = .load 0 64 8 → loadSym S.mem 0 24 8 = .load 0 72 8 → loadSym S.mem 0 32 8 = .reg .r14 →
      loadSym S.mem 0 40 8 = .reg .rbx → unch S [48, 56] = true → WordsAt d.dmem (B m) (lw m p) :=
    fun {S d} hm' hrg a b c e u q hq => by
      simp only [lw, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only)
      · exact (fword hm' hwf hrg rfl (by decide)).trans (by rw [a]; exact h64)
      · exact (fword hm' hwf hrg rfl (by decide)).trans (by rw [b]; exact h72)
      · exact (fword hm' hwf hrg rfl (by decide)).trans (by rw [c]; exact hV.r14)
      · exact (fword hm' hwf hrg rfl (by decide)).trans (by rw [e]; exact hV.rbx)
      · exact (fword hm' hwf hrg rfl (by decide)).trans (by rw [unch_eq u (by simp)]; exact h48)
      · exact (fword hm' hwf hrg rfl (by decide)).trans (by rw [unch_eq u (by simp)]; exact h56)
  refine walk_then hp wD2 hwf (by walk_ret) hpc4 (hst2 ▸ hm4) ⟨fun st5 ⟨hm5, hc5, hpc5⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => ?_, fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (.inl ?_), trivial⟩
  · -- No leaves: `hash_many` at once.
    have hn0 : (nOf m).toNat = 0 := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (minS.eval E) (minS.eval E)) (BitVec.ofNat 64 0) =
          true := hc5.1
      rw [hmin, andZ, eqN, lt64 (by omega_only [n4])] at h
      simpa using h
    have hf := hf5 hm5 ww0
    refine Eventually.mono (hmStep hhm hpre hpc5 ⟨(reg_of hm5 di0).trans h64, ?_, ?_, (reg_of hm5 cx0).trans h48,
      (reg_of hm5 r80).trans hV.r14, ?_, (reg_of hm5 bx0).trans h64,
      (reg_of hm5 sp0).trans ((eval_ptr (sz := 136) rfl 0).trans (BitVec.add_zero _)),
      CallFrame.walk1 hV.cf hm5 hwf ww0 (r := 0) rfl rfl rfl,
      hlw (S := wD2.S0) hm5 rg0 w160 w240 w320 w400 u0,
      hV.blk.keep hf hreg (hm5.kept hwf), fun j hj => absurd hj (by omega_only [hj, hn0]), hfr hf⟩) fun _ h => .inr h
    · rw [reg_of hm5 si0]
      show (E.load 0 72 8).toNat = _
      rw [h72, lt64 hL]
    · rw [reg_of hm5 dx0]
      show (E.regs .rbp).toNat = _
      rw [hrbp]
      rfl
    · rw [reg_of hm5 r90]
      show (BinOp.apply .shl .W64 (E.regs .rbx) (BitVec.ofNat 64 5)).toNat = _
      rw [shl_nat _ rfl, show E.regs .rbx = nOf m from hV.rbx]
      omega_only [n4]
  · exfalso
    have h : CmpOp.apply .ult .W64 (E.regs .rbp) (E.regs .r13) = true := hc.1
    rw [ultN, hrbp, hr13] at h
    simp only [decide_eq_true_eq] at h
    unfold imOf rbOf at n1
    omega_only [h, n1]
  -- The copy loop's head.
  have hn : (nOf m).toNat ≠ 0 := by
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (minS.eval E) (minS.eval E)) (BitVec.ofNat 64 0) =
        false := hc5.2.1
    rw [hmin, andZ, eqN, lt64 (by omega_only [n4])] at h
    simpa using h
  have hL0 : lenL m ≠ 0 := by
    have : rbOf m.dmem (sfOf m) * (nOf m).toNat ≠ 0 := Nat.mul_ne_zero (by omega_only [n0]) hn
    omega_only [this, n5]
  have hf := hf5' hm5 ww2
  simp only [Stop.Ok] at hpc5
  refine ⟨hpc5, by omega_only [hn], (reg_of hm5 sp2).trans (eval_ptr (sz := 136) rfl 8), reg_of hm5 bx2,
    (reg_all hm5 k2 (q := .r12) (by simp)).trans (hV.r12.trans (by rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm)),
    (reg_all hm5 k2 (q := .r13) (by simp)).trans hV.r13, ?_, (reg_of hm5 r152).trans hmin,
    (reg_all hm5 k2 (q := .rbp) (by simp)).trans hV.rbp, CallFrame.walk1 hV.cf hm5 hwf ww2 (r := 0) rfl rfl rfl,
    hlw (S := wD2.S2) hm5 rg2 w162 w242 w322 w402 u2,
    hV.blk.keep hf hreg (hm5.kept hwf), fun j hj o ho => ?_, hfr hf⟩
  · rw [reg_of hm5 r142]
    show BinOp.apply .add .W64 (E.load 0 64 8) (BinOp.apply .sub .W64 (E.regs .rbp) (E.regs .r13)) = _
    rw [h64, hrbp, hr13, Nat.mul_zero, Nat.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
    unfold imOf rbOf at n1 ⊢
    have := (word m.dmem (sfOf m + BitVec.ofNat 64 208)).isLt
    omega_only [n1, this]
  · have hjn : imOf m.dmem (sfOf m) * (j + 1) ≤ imOf m.dmem (sfOf m) * (nOf m).toNat := Nat.mul_le_mul_left _ hj
    have hx : imOf m.dmem (sfOf m) * j + o < lenL m := by
      unfold lenL
      rw [Nat.mul_succ] at hjn
      rw [Nat.mul_comm (imOf m.dmem (sfOf m)) (nOf m).toNat] at hjn ⊢
      omega_only [hjn, ho]
    rw [hf _ (hbF _ hx), hV.zero _ hx]
    by_cases h : o < imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m)
    · simp only [h, or_true, ↓reduceIte, leafB_lo h]
    · simp only [h, Nat.not_lt_zero, false_or, ↓reduceIte]

end

end

end X86.Pilot.LeafHash
