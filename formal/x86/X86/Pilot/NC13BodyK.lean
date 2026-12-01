module

public import X86.Pilot.NC13BodyN
public import X86.Pilot.Memset
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_48a0ed0b
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): a task's head and a tree's head

From the task head to tree 0's head (`s58`, `wK`: each tree's chunk in the slices), and from a tree's head through
`memset` (its `acc` zeroed) to its first group's head or, without groups, the reduction (`s109`, `wT t`, `wM`).
-/

namespace X86.Pilot.NC13BodyK

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN

@[expose] public section

/-! ## Arithmetic -/

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = x <<< 4 := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]

theorem binAdd (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem binMul (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem binSub (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem binAnd (x y : BitVec 64) : BinOp.apply .and .W64 x y = x &&& y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- The chunk's groups' bytes: the low 10 bits cleared. -/
theorem mask_mod (x : BitVec 64) : (x &&& BitVec.ofNat 64 (2 ^ 64 - 1024)).toNat % 1024 = 0 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1024 : Nat) = 2 ^ 10 from rfl, Nat.and_mod_two_pow,
    show (2 ^ 64 - 1024) % 2 ^ 64 % 2 ^ 10 = 0 from rfl, Nat.and_zero]

theorem mask_eq (m : MachineData) (t task : Nat) :
    (chN m t task <<< 4) &&& BitVec.ofNat 64 (2 ^ 64 - 1024) = BitVec.ofNat 64 (1024 * nGr m t task) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := mask_mod (chN m t task <<< 4)
  have h2 := ((chN m t task <<< 4) &&& BitVec.ofNat 64 (2 ^ 64 - 1024)).isLt
  unfold nGr
  rw [BitVec.toNat_ofNat]
  omega

theorem word_zero_of {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) {o : Nat} (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = 0 := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some ((fun _ => (0 : UInt8)) i) :=
    fun i hi => by
      rw [← add_ofNat_add]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
      have hb := congrArg (fun l => l[o + i]?) h
      simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + i < n by omega), Option.map_some, hy,
        Option.getD_some, List.getElem?_replicate, show o + i < n by omega, ↓reduceIte] at hb
      rw [hy, hb]
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget]
  rfl

section
variable [XHostV]

/-! ## A group the task leaves as it was -/

/-- A group of task `task` neither padded nor folded holds its entry value at the task's head. -/
theorem cur0 {m : MachineData} (hpre : PreX m) {b task : Nat} {d : DataMem} (hD : Done m b task d) {t j : Nat}
    (hg : Grp m b task t j) {q : Nat} (hq : q < 128) (hn : pad m t task j = false) (hr : rSome m = false) :
    word d (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q := by
  have hW : grpW m t task j q = word m.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) := by
    simp only [grpW, hn, hr, Bool.false_eq_true, ↓reduceIte]
    rfl
  by_cases hex : ∃ b', b' < b ∧ Grp m b' task t j
  · obtain ⟨b', hb', hg'⟩ := hex
    exact hD.prog.grp b' task t j hb' hg' q hq
  rw [hW]
  have hP := hpre.toPre
  have hgn := hP.gNw b task t j hg
  have hgz := hpre.zGrp b task t j hg
  have hgo := hP.goAp b task t j hg
  have hO := hP.outNw
  have k0 := hP.kNw
  unfold NoWrap at hgn hO k0
  unfold Apart at hgz hgo
  have e : (grA m t task j + BitVec.ofNat 64 (8 * q)).toNat = (grA m t task j).toNat + 8 * q :=
    toNat_add_ofNat _ _ (by omega)
  have hoth : ∀ (p : BitVec 64) b' task' t' j', Grp m b' task' t' j' → (task, t, j) ≠ (task', t', j') →
      InRange (grA m t' task' j') 1024 p → p.toNat < (grA m t task j).toNat + 8 * q ∨
        (grA m t task j).toNat + 8 * q + 8 ≤ p.toNat := fun p b' task' t' j' hg' hne hp => by
    have ha := hP.gAp b task t j b' task' t' j' hg hg' hne
    have hn' := hP.gNw b' task' t' j' hg'
    unfold Apart at ha
    unfold NoWrap at hn'
    rw [inRange_iff (by omega)] at hp
    omega
  refine keepW hD.frame (by rw [e]; omega) fun p hp => ?_
  rw [e]
  rcases hp with (hp | ⟨b', task', t', j', hb', hg', hp⟩ | hp) | ⟨task', t', j', ht', hg', hp⟩
  · unfold outA at hp
    rw [inRange_iff (by omega)] at hp
    omega
  · refine hoth p b' task' t' j' hg' (fun he => hex ⟨b', hb', ?_⟩) hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact hg'
  · rw [inRange_iff (by omega)] at hp
    omega
  · exact hoth p b task' t' j' hg' (fun he => by simp only [Prod.mk.injEq] at he; omega) hp

/-! ## The task head -/

/-- `wK`'s environment: the frame and the three views. -/
abbrev EK (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(G m, 2368), (viewsP m + BitVec.ofNat 64 (32 * 0), 32),
    (viewsP m + BitVec.ofNat 64 (32 * 1), 32), (viewsP m + BitVec.ofNat 64 (32 * 2), 32)] (fun _ => 0) 0

theorem viewsN {m : MachineData} (hpre : Pre m) {c : Nat} (hc : c ≤ 2) :
    (viewsP m + BitVec.ofNat 64 (32 * c)).toNat = (viewsP m).toNat + 32 * c := by
  have hn := (envQ hpre (q := (viewsP m, 96)) (by simp [env0])).2.1
  unfold NoWrap at hn
  exact toNat_add_ofNat _ _ (by simp only at hn; omega)

theorem viewsM {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {c : Nat} (hc : c ≤ 2) :
    Mapped d (viewsP m + BitVec.ofNat 64 (32 * c)) 32 ∧ NoWrap (viewsP m + BitVec.ofNat 64 (32 * c)) 32 := by
  obtain ⟨hm, hn, -⟩ := envQ hpre (q := (viewsP m, 96)) (by simp [env0])
  have e := viewsN hpre hc
  simp only at hm hn
  unfold NoWrap at hn
  exact part_ok hm hn hk (by omega) (by omega)

theorem wfK {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem) :
    (EK m st).WF := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨hmG, hnG⟩ := mapG0 hpre hk
  obtain ⟨m0, n0⟩ := viewsM hpre hk (c := 0) (by decide)
  obtain ⟨m1, n1⟩ := viewsM hpre hk (c := 1) (by decide)
  obtain ⟨m2, n2⟩ := viewsM hpre hk (c := 2) (by decide)
  have e0 := viewsN hpre (c := 0) (by decide)
  have e1 := viewsN hpre (c := 1) (by decide)
  have e2 := viewsN hpre (c := 2) (by decide)
  have ha := (envQ hpre (q := (viewsP m, 96)) (by simp [env0])).2.2
  simp only at ha
  unfold Apart at ha
  refine Env.wf_of ⟨⟨hmG, hnG⟩, ⟨m0, n0⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, trivial⟩ ?_
  simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  repeat' apply And.intro
  all_goals first | exact trivial | (rw [Apart]; omega)

/-- A view's word, read by `wK`. -/
theorem ldV {m : MachineData} (hpre : Pre m) {b task : Nat} {st : MachineState}
    (hf : SameOutside m.dmem st.data.dmem (FrT m b task)) (hk : Kept m.dmem st.data.dmem) {c o : Nat} (hc : c < 3)
    (ho : o + 8 ≤ 32) : (Sym.load (c + 1) o 8).eval (EK m st) = vw m c o := by
  have hr : ([(G m, 2368), (viewsP m + BitVec.ofNat 64 (32 * 0), 32), (viewsP m + BitVec.ofNat 64 (32 * 1), 32),
      (viewsP m + BitVec.ofNat 64 (32 * 2), 32)] : List (BitVec 64 × Nat))[c + 1]? =
      some (viewsP m + BitVec.ofNat 64 (32 * c), 32) := by
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    all_goals rfl
  show (EK m st).load (c + 1) o 8 = _
  rw [load_eq hr (viewsM hpre hk (by omega)).1 ho, offG]
  exact envKeepT hpre hf (q := (viewsP m, 96)) (by simp [env0]) (by simp only; omega)

/-- What a leaf of `wK` must give: view `c` in range when bit `2 - c` of `j` is set. -/
def kOk (S : SState) (j : Nat) : Bool :=
  keeps S [.rbx, .rbp] && S.reg .rsp == some (.ptr 0 32) && S.reg .r12 == some (.lit 0) &&
    S.reg .r15 == some (.ptr 0 520) && loadSym S.mem 0 48 8 == .reg .rbx &&
    loadSym S.mem 0 160 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    writesWithin S [(0, 48, 56), (0, 160, 168), (0, 224, 248), (0, 744, 800), (0, 1056, 1080), (0, 1312, 1360)] &&
    S.regions == [2368, 32, 32, 32] && entOk S j 0 && entOk S j 1 && entOk S j 2

omit [XHostV] in
theorem k0 : kOk wK.S0 0 = true := by decide +kernel
omit [XHostV] in
theorem k1 : kOk wK.S1 1 = true := by decide +kernel
omit [XHostV] in
theorem k2 : kOk wK.S2 2 = true := by decide +kernel
omit [XHostV] in
theorem k3 : kOk wK.S3 3 = true := by decide +kernel
omit [XHostV] in
theorem k4 : kOk wK.S4 4 = true := by decide +kernel
omit [XHostV] in
theorem k5 : kOk wK.S5 5 = true := by decide +kernel
omit [XHostV] in
theorem k6 : kOk wK.S6 6 = true := by decide +kernel
omit [XHostV] in
theorem k7 : kOk wK.S7 7 = true := by decide +kernel

/-- A slice at a leaf of `wK`: view `c`'s chunk. -/
theorem sliceK {k : Nat} {m : MachineData} (hpre : PreX m) {b task : Nat} {st : MachineState}
    (h : At58 k m b task st) {S : SState} {j c : Nat} (hc : c < 3) (hent : entOk S j c = true)
    (hcond : (outC (c + 1)).eval (EK m st) = !(j.testBit (2 - c))) {st1 : MachineState}
    (hm1 : Match (EK m st) S st1.data) (hrg : S.regions = [2368, 32, 32, 32]) :
    fwd m st1.data.dmem (744 + 16 * c) = chP m c task ∧ fwd m st1.data.dmem (752 + 16 * c) = chN m c task := by
  have hP := hpre.toPre
  have hk : Kept m.dmem st.data.dmem := h.base.cf.kept
  have hwf := wfK hP hk
  have hw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym S.mem 0 o 8).eval (EK m st) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [hrg]; rfl) rfl ho
  have hv : ∀ o, o + 8 ≤ 32 → (Sym.load (c + 1) o 8).eval (EK m st) = vw m c o :=
    fun o ho => ldV hP h.dn.frame hk hc ho
  have htn : (BitVec.ofNat 64 task).toNat = task := by
    have := h.hi
    unfold bHi at this
    have := (nT m * BitVec.ofNat 64 (b + 1) / nBl m).isLt
    rw [BitVec.toNat_ofNat]
    omega
  have hcnt : (outC (c + 1)).eval (EK m st) = !(decide (task < (vw m c 24).toNat)) := by
    show (!CmpOp.apply .ult .W64 (st.data.regs.get64 .rbx) ((Sym.load (c + 1) 24 8).eval (EK m st))) = _
    rw [ultN, h.rbx, hv 24 (by decide), htn]
  rw [hcnt] at hcond
  unfold entOk at hent
  by_cases hb : j.testBit (2 - c) = true
  · simp only [hb, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hent
    simp only [hb, Bool.not_true, Bool.not_eq_false', decide_eq_true_eq] at hcond
    rw [hw _ (by omega), hw _ (by omega), hent.1, hent.2]
    refine ⟨?_, ?_⟩
    · show BinOp.apply .add .W64 ((Sym.load (c + 1) 0 8).eval (EK m st)) (BinOp.apply .shl .W64
        (BinOp.apply .mul .W64 ((Sym.load (c + 1) 8 8).eval (EK m st)) (st.data.regs.get64 .rbx))
        (BitVec.ofNat 64 4)) = _
      rw [hv 0 (by decide), hv 8 (by decide), h.rbx, binMul, shl4, binAdd]
      simp only [chP, hcond, ↓reduceIte]
    · show (if CmpOp.apply .ult .W64 ((Sym.load (c + 1) 8 8).eval (EK m st))
          (BinOp.apply .sub .W64 ((Sym.load (c + 1) 16 8).eval (EK m st))
            (BinOp.apply .mul .W64 ((Sym.load (c + 1) 8 8).eval (EK m st)) (st.data.regs.get64 .rbx)))
          then (Sym.load (c + 1) 8 8).eval (EK m st)
          else BinOp.apply .sub .W64 ((Sym.load (c + 1) 16 8).eval (EK m st))
            (BinOp.apply .mul .W64 ((Sym.load (c + 1) 8 8).eval (EK m st)) (st.data.regs.get64 .rbx))) = _
      rw [hv 8 (by decide), hv 16 (by decide), h.rbx, binMul, binSub, ultN]
      simp only [chN, chRem, hcond, ↓reduceIte, decide_eq_true_eq, BitVec.lt_def]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hent
    simp only [Bool.not_eq_true] at hb
    simp only [hb, Bool.not_false, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
    rw [hw _ (by omega), hw _ (by omega), hent.1, hent.2]
    exact ⟨by simp only [chP, hcond, ↓reduceIte]; rfl, by simp only [chN, hcond, ↓reduceIte]; rfl⟩

/-- A leaf of `wK`: tree 0's head. -/
theorem kLeaf {k : Nat} {m : MachineData} (hpre : PreX m) {b task : Nat} {st : MachineState}
    (h : At58 k m b task st) {S : SState} {j : Nat} (hok : kOk S j = true) {st1 : MachineState}
    (hm1 : Match (EK m st) S st1.data) (hpc1 : st1.pc = Host.addrOf (k + 109))
    (h1 : (outC 1).eval (EK m st) = !(j.testBit 2)) (h2 : (outC 2).eval (EK m st) = !(j.testBit 1))
    (h3 : (outC 3).eval (EK m st) = !(j.testBit 0)) : At109 k m b task 0 st1 := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hD := h.dn
  have hB := h.base
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  have hwf := wfK hP hk
  unfold kOk at hok
  ok_split hok with kp sp r12 r15 w48 w160 ww rg e0 e1 e2
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) hB.cf
  have hw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym S.mem 0 o 8).eval (EK m st) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [rg]; rfl) rfl ho
  have hZ : ∀ p, LimX (G m).toNat [(0, 48, 56), (0, 160, 168), (0, 224, 248), (0, 744, 800), (0, 1056, 1080),
      (0, 1312, 1360)] p → InRange (Z m) 8200 p := fun p hp => by
    have := inLim (lo := 0) (hi := 2368) (by decide) hp
    rw [inRange_iff (by omega)]
    omega
  have hkw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 48 ∨ 56 ≤ o) → (o + 8 ≤ 160 ∨ 168 ≤ o) → (o + 8 ≤ 224 ∨ 248 ≤ o) →
      (o + 8 ≤ 744 ∨ 800 ≤ o) → (o + 8 ≤ 1056 ∨ 1080 ≤ o) → (o + 8 ≤ 1312 ∨ 1360 ≤ o) →
      fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho a1 a2 a3 a4 a5 a6 =>
    fwd_keep hP hf1 ho fun p ⟨q, hq, hq1, hq2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hq1 hq2 <;> omega
  have c2 := h.c2
  have hsl : ∀ c < 3, fwd m st1.data.dmem (744 + 16 * c) = chP m c task ∧
      fwd m st1.data.dmem (752 + 16 * c) = chN m c task := fun c hc => by
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    · exact sliceK hpre h hc e0 h1 hm1 rg
    · exact sliceK hpre h hc e1 h2 hm1 rg
    · exact sliceK hpre h hc e2 h3 hm1 rg
  refine ⟨hpc1, ⟨(hm1.regs .rsp _ sp).trans (eval_ptr rfl 32), (keep_reg hm1 kp .rbp (by simp)).trans hB.rbp, hcf1,
    cst_keep hP hB.cst hf1 fun p hp => outLim (o := 96) (n := 40) (by decide) hp,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.lo, h.hi, hD.ge, hD.lt, ?_, ?_, hsl, fun t' ht' c hc w hw' => ?_,
    (hD.frame.trans hf1).mono fun p hp => ?_, prog_keep hpre (Nat.le_of_lt hD.lt) hD.prog hf1 hZ,
    fun task' t' j' h1 hg q hq => (grp_keep hpre hg hq hf1 hZ).trans (hD.grp task' t' j' h1 hg q hq),
    fun t' j' hg hb q hq => ?_⟩, by decide, (keep_reg hm1 kp .rbx (by simp)).trans h.rbx,
    (hm1.regs .r12 _ r12).trans rfl, (hm1.regs .r15 _ r15).trans (eval_ptr rfl 520)⟩
  · rw [hkw 136 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact c2.c136
  · rw [hkw 144 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact c2.c144
  · rw [hkw 152 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact c2.c152
  · rw [hkw 168 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact c2.c168
  · rw [hkw 184 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact c2.c184
  · rw [hkw 192 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact c2.c192
  · rw [hkw 200 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact c2.c200
  · rw [hkw 208 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact c2.c208
  · rw [hkw 216 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact c2.c216
  · rw [hw 48 (by decide), w48]
    exact h.rbx
  · rw [hw 160 (by decide), w160]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
    rw [h.rbx, addN]
  · rw [hkw _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact h.msg t' ht' c hc w hw'
  · rcases hp with hp | hp
    · rcases hp with hp | ⟨task', t, j, hlt, hg, hr⟩
      · exact .inl hp
      · exact .inr ⟨task', t, j, by omega, hg, hr⟩
    · exact .inl (.inr (.inr (hZ p hp)))
  · rcases hb with hb | ⟨hn, hr⟩
    · unfold Before at hb
      omega
    · rw [grp_keep hpre hg hq hf1 hZ]
      exact cur0 hpre hD hg hq hn hr

/-- **The task head**: each tree's chunk in the slices, tree 0's head. -/
theorem s58 {k : Nat} (hp : Placed code k) : S58 k := by
  intro m hpre b task st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := h.base.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := wfK hP hk
  have c144 := h.c2.c144
  have hm : Match (EK m st) SK st.data := by
    have h0 : Match (EK m st) (init [2368, 32, 32, 32] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨h.base.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial
        trivial trivial
    refine (((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias
      ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := viewsP m + BitVec.ofNat 64 (32 * 0)) (n := 32) rfl, ldG rfl hmG (by decide), c144]
      simp only [ofInt_natLit, add_ofNat_zero]
      rw [show 32 * 0 = 0 from rfl, add_ofNat_zero]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) ((Sym.load 0 144 8).eval (EK m st)) = _
      rw [Env.base_eq (b := viewsP m + BitVec.ofNat 64 (32 * 1)) (n := 32) rfl, ldG rfl hmG (by decide), c144,
        binAdd, ofInt_natLit, add_ofNat_zero, BitVec.add_comm]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (BitVec.ofNat 64 32)
        ((Sym.load 0 144 8).eval (EK m st))) = _
      rw [Env.base_eq (b := viewsP m + BitVec.ofNat 64 (32 * 2)) (n := 32) rfl, ldG rfl hmG (by decide), c144,
        binAdd, binAdd, ofInt_natLit, add_ofNat_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  refine walk_then hp wK hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · exact .done _ (kLeaf hpre h k0 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k1 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k2 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k3 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k4 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k5 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k6 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)
  · exact .done _ (kLeaf hpre h k7 hm1 hpc1 hc.2.2.1 hc.2.1 hc.1)

/-! ## A tree's head -/

/-- The frame words the cuts read but the messages slot (176), which a tree's head writes. -/
def Prot2 (m : MachineData) (p : BitVec 64) : Prop :=
  (G m).toNat + 48 ≤ p.toNat ∧ p.toNat < (G m).toNat + 56 ∨ (G m).toNat + 96 ≤ p.toNat ∧ p.toNat < (G m).toNat + 176 ∨
    (G m).toNat + 184 ≤ p.toNat ∧ p.toNat < (G m).toNat + 224 ∨
    (G m).toNat + 512 ≤ p.toNat ∧ p.toNat < (G m).toNat + 704 ∨
    (G m).toNat + 744 ≤ p.toNat ∧ p.toNat < (G m).toNat + 800

/-- `tc_keep`, writes to the messages slot allowed. -/
theorem tc_keep2 {m : MachineData} (hpre : PreX m) {b task t J : Nat} {d d' : MachineData} (h : TC m b task t J d)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ p, X p → (Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200 ∧ ¬ Prot2 m p)
    (hrsp : rspOf d' = G m + BitVec.ofNat 64 32) (hrbp : d'.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (hcf : CallFrame m (SA m) (svWs m) d') : TC m b task t J d' := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hZ : ∀ p, X p → InRange (Z m) 8200 p := fun p hp => by
    have := hX p hp
    rw [inRange_iff (by omega)]
    omega
  have hk : ∀ o, o + 8 ≤ 2368 → (48 ≤ o ∧ o + 8 ≤ 56 ∨ 96 ≤ o ∧ o + 8 ≤ 176 ∨ 184 ≤ o ∧ o + 8 ≤ 224 ∨
      512 ≤ o ∧ o + 8 ≤ 704 ∨ 744 ≤ o ∧ o + 8 ≤ 800) → fwd m d'.dmem o = fwd m d.dmem o := fun o ho hp =>
    fwd_keep hP hf ho fun p hq => by
      have := hX p hq
      unfold Prot2 at this
      omega
  have c2 := h.c2
  refine ⟨hrsp, hrbp, hcf, cst_keep hP h.cst hf fun p hp => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.lo, h.hi, h.ge,
    h.lt, ?_, ?_, fun t' ht' => ?_, fun t' ht' c hc w hw => ?_, (h.frame.trans hf).mono fun p hp => ?_,
    prog_keep hpre (Nat.le_of_lt h.lt) h.prog hf hZ, fun task' t' j' h1 hg q hq => ?_,
    fun t' j' hg hb q hq => ?_⟩
  · have := hX p hp
    unfold Prot2 at this
    omega
  · rw [hk 136 (by decide) (by omega)]; exact c2.c136
  · rw [hk 144 (by decide) (by omega)]; exact c2.c144
  · rw [hk 152 (by decide) (by omega)]; exact c2.c152
  · rw [hk 168 (by decide) (by omega)]; exact c2.c168
  · rw [hk 184 (by decide) (by omega)]; exact c2.c184
  · rw [hk 192 (by decide) (by omega)]; exact c2.c192
  · rw [hk 200 (by decide) (by omega)]; exact c2.c200
  · rw [hk 208 (by decide) (by omega)]; exact c2.c208
  · rw [hk 216 (by decide) (by omega)]; exact c2.c216
  · rw [hk 48 (by decide) (by omega)]; exact h.w48
  · rw [hk 160 (by decide) (by omega)]; exact h.w160
  · rw [hk (744 + 16 * t') (by omega) (by omega), hk (752 + 16 * t') (by omega) (by omega)]
    exact h.sl t' ht'
  · rw [hk (512 + 64 * t' + 16 * c + 8 * w) (by omega) (by omega)]
    exact h.msg t' ht' c hc w hw
  · exact hp.elim id fun hp => .inl (.inr (.inr (hZ p hp)))
  · rw [grp_keep hpre hg hq hf hZ]
    exact h.old task' t' j' h1 hg q hq
  · rw [grp_keep hpre hg hq hf hZ]
    exact h.cur t' j' hg hb q hq

/-- Back from `memset` (122): `acc` zero, the chunk's pointer and length in R15 and R14. -/
structure At122 (k : Nat) (m : MachineData) (b task t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 122)
  tc : TC m b task t 0 st.data
  t3 : t < 3
  w64 : fwd m st.data.dmem 64 = BitVec.ofNat 64 t
  w176 : fwd m st.data.dmem 176 = slot m t
  acc : AccIs m st.data.dmem fun _ => zA
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 task
  r14 : st.data.regs.get64 .r14 = chN m t task
  r15 : st.data.regs.get64 .r15 = chP m t task

/-- What `wT t`'s leaf must give. -/
def tOk (S : SState) (t : Nat) : Bool :=
  keeps S [.rbx, .rbp] && S.reg .rdx == some (.lit 1024) && S.reg .rsi == some (.lit 0) &&
    S.reg .rdi == some (.ptr 0 1312) && S.reg .rsp == some (.ptr 0 24) &&
    S.reg .r14 == some (.load 0 (752 + 16 * t) 8) && S.reg .r15 == some (.load 0 (744 + 16 * t) 8) &&
    loadSym S.mem 0 64 8 == .lit t && loadSym S.mem 0 176 8 == .reg .r15 &&
    writesWithin S [(0, 24, 32), (0, 64, 72), (0, 176, 184)] && S.regions == [2368]

omit [XHostV] in
theorem t0 : tOk wT0.S0 0 = true := by decide +kernel
omit [XHostV] in
theorem t1 : tOk wT1.S0 1 = true := by decide +kernel
omit [XHostV] in
theorem t2 : tOk wT2.S0 2 = true := by decide +kernel

/-- **A tree's head through `memset`**: its `acc` zero. -/
theorem tStep {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : PreX m) {b task t : Nat} {S : SState} {cs : List (SBool × Bool)}
    (hw : run code jumps cuts 109 ((init [2368] [(.rsp, .ptr 0 32), (.r12, .lit t)]).withAlign 0 5) =
      some [⟨cs, S, .call "memset" 122⟩]) (hok : tOk S t = true) (st : MachineState) (h : At109 k m b task t st) :
    Eventually (stepX) (At122 k m b task t) st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := h.tc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  let E := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) (Host.addrOf (k + 122)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E ((init [2368] [(.rsp, .ptr 0 32), (.r12, .lit t)]).withAlign 0 5) st.data := by
    have h0 : Match E (init [2368] [(.rsp, .ptr 0 32), (.r12, .lit t)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨h.tc.rsp.trans (eval_ptr rfl 32).symm, h.r12, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)
  refine walk_cases hp hw hwf (fun lf hlf => by simp only [List.mem_singleton] at hlf; subst hlf; rfl) h.pc hm
    fun lf hlf st1 hh => ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := hh
  unfold tOk at hok
  ok_split hok with kp dx si di sp r14 r15 w64 w176 ww rg
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) h.tc.cf
  have hw1 : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [rg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 24)
  have hk1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hdst : Memset.dst st1.data = G m + BitVec.ofNat 64 1312 := (hm1.regs .rdi _ di).trans (eval_ptr rfl 1312)
  have hlen : Memset.len st1.data = 1024 := by
    unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ dx]; rfl
  have hbyte : Memset.byte st1.data = 0 := by
    unfold Memset.byte; rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ si]
    show byteOf (BitVec.ofNat 64 0) 0 = 0
    decide
  have hz : (Memset.zone st1.data).toNat = (G m).toNat - 16 := by
    unfold Memset.zone
    rw [hsp1, BitVec.toNat_sub, g_add hP (by decide), BitVec.toNat_ofNat]
    omega
  have e1312 := g_add hP (o := 1312) (by decide)
  have hd := mapG hP hk1 (o := 1312) (n := 1024) (by decide)
  have hpm : Memset.Pre st1.data := by
    obtain ⟨hzm, hzn⟩ := part_ok hP.kMap hP.kNw hk1 (b := Memset.zone st1.data) (n := 48) (by omega) (by omega)
    refine ⟨?_, ?_, hzm, hzn, ?_, ?_, hm1.df.trans (h.tc.cf.df.trans hP.df)⟩
    · rw [hdst, hlen]; exact hd.1
    · rw [hdst, hlen]; exact hd.2
    · rw [hdst, hlen]; unfold Apart; rw [e1312, hz]; omega
    · rw [hsp1, g_add hP (by decide)]; omega
  have hXn : ∀ p, (InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p) →
      ((G m).toNat + 1312 ≤ p.toNat ∧ p.toNat < (G m).toNat + 2336) ∨
        ((G m).toNat - 16 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24) := by
    intro p hp
    rcases hp with hp | hp
    · rw [hdst, hlen, inRange_iff (by rw [e1312]; omega), e1312] at hp
      omega
    · rw [inRange_iff (by rw [hz]; omega), hz] at hp
      omega
  refine CallFrame.step hcf1 hpc1 hms hpm (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (fun p hp j hj h => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have := hXn _ h
    have := svWs_in hP p hp j hj
    omega
  obtain ⟨hbytes, -, hf2, hsv2⟩ := hq
  rw [hdst, hlen, hbyte] at hbytes
  have hfw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 1312) → 24 ≤ o → fwd m st2.data.dmem o = fwd m st1.data.dmem o :=
    fun o ho h1 h2 => fwd_keep hP hf2 ho fun p hp => by have := hXn p hp; omega
  have hld : ∀ o, o + 8 ≤ 2368 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have hsl := h.tc.sl t h.t3
  have ht := h.t3
  refine ⟨hpc2, tc_keep2 hpre h.tc (hf1.trans hf2) (fun p hp => ?_) (rsp_back hsp1 hsp2)
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans h.tc.rbp)) hcf2, h.t3, ?_, ?_,
    fun c hc e he c' hc' q hq => ?_, (hcs2 .rbx rfl).trans ((keep_reg hm1 kp .rbx (by simp)).trans h.rbx), ?_, ?_⟩
  · rcases hp with hp | hp
    · obtain ⟨q, hq, hq1, hq2⟩ := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      unfold Prot2
      rcases hq with rfl | rfl | rfl <;> simp only at hq1 hq2 <;> omega
    · have := hXn p hp
      unfold Prot2
      omega
  · rw [hfw 64 (by decide) (by decide) (by decide), hw1 64 (by decide), w64]
    rfl
  · rw [hfw 176 (by decide) (by decide) (by decide), hw1 176 (by decide), w176]
    exact h.r15
  · show word st2.data.dmem (G m + BitVec.ofNat 64 (1312 + (256 * c + GkrMsgModel.accOff e c' q))) = 0
    have ho : 256 * c + GkrMsgModel.accOff e c' q + 8 ≤ 1024 := by unfold GkrMsgModel.accOff; omega
    rw [← offG]
    exact word_zero_of hbytes (hd.1.of_kept hsv2.2.1) ho
  · rw [hcs2 .r14 rfl, hm1.regs .r14 _ r14, hld _ (by omega)]
    exact hsl.2
  · rw [hcs2 .r15 rfl, hm1.regs .r15 _ r15, hld _ (by omega)]
    exact hsl.1

omit [XHostV] in
theorem shl4N (c : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * c) := by
  rw [shl4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [XHostV] in
theorem wM_ok' : (keeps wM.S0 [.rbx, .rbp, .r13, .r15] && wM.S0.reg .rsp == some (.ptr 0 32) &&
    writesWithin wM.S0 [(0, 72, 80)] && wM.S0.regions == [2368] &&
    keeps wM.S1 [.rbx, .rbp, .r15] && wM.S1.reg .rdx == some (.lit 0) && wM.S1.reg .rsp == some (.ptr 0 32) &&
    wM.S1.reg .r13 == some (.bin .add .W64 (.load 0 168 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 64 8)
      (.bin .mul .W64 (.load 0 64 8) (.lit 2))) (.lit 4))) &&
    loadSym wM.S1.mem 0 88 8 == .bin .add .W64 (.load 0 168 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 64 8)
      (.bin .mul .W64 (.load 0 64 8) (.lit 2))) (.lit 4)) &&
    loadSym wM.S1.mem 0 72 8 == .bin .add .W64 (.reg .r15) (.bin .and .W64 (.bin .shl .W64 (.reg .r14) (.lit 4))
      (.lit 18446744073709550592)) &&
    writesWithin wM.S1 [(0, 72, 80), (0, 88, 96)] && wM.S1.regions == [2368]) = true := by
  decide +kernel

/-- **Back from `memset`**: the first group's head, or without groups the reduction. -/
theorem mStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreX m) {b task t : Nat} (st : MachineState)
    (h : At122 k m b task t st) :
    Eventually (stepX) (fun st' => At133 k m b task t 0 st' ∨ At300 k m b task t st') st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := h.tc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := wfF hP hk
  ok_split wM_ok' with a0kp a0sp a0ww a0rg a1kp a1dx a1sp a113 a188 a172 a1ww a1rg
  have hy : BinOp.apply .and .W64 (BinOp.apply .shl .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 18446744073709550592) = BitVec.ofNat 64 (1024 * nGr m t task) := by
    rw [h.r14, shl4, binAnd, show BitVec.ofNat 64 18446744073709550592 = BitVec.ofNat 64 (2 ^ 64 - 1024) from rfl,
      mask_eq]
  have hce : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.reg .r14) (.lit 4)) (.lit 18446744073709550592))
      (.lit 0)).eval (EF m st) = decide (nGr m t task = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shl .W64 (st.data.regs.get64 .r14)
      (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709550592)) (BitVec.ofNat 64 0) = _
    have := nGr_lt m t task
    rw [hy, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    exact decide_eq_decide.mpr (by omega)
  have hlim : ∀ (lim : List (Nat × Nat × Nat)), lim.all (fun q => decide (72 ≤ q.2.1) && decide (q.2.2 ≤ 96)) = true →
      ∀ p, LimX (G m).toNat lim p → (Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200 ∧ ¬ Prot m p :=
    fun lim hl p hp => by
      have := inLim hl hp
      unfold Prot
      omega
  have hacc := h.acc
  refine walk_then hp wM hwf (by walk_ret) h.pc (matchF hP h.tc.rsp) ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · have hn : nGr m t task = 0 := by
      have h1 := hc.1
      simp only [hce] at h1
      exact of_decide_eq_true h1
    obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf a0ww (by decide) h.tc.cf
    have hfw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 72 ∨ 80 ≤ o) → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
      fun o ho h1 => fwd_keep hP hf1 ho fun p hp => outLim (o := o) (n := 8) (by simp; omega) hp
    have tc1 := tc_keep hpre h.tc hf1 (hlim _ (by decide)) ((hm1.regs .rsp _ a0sp).trans (eval_ptr rfl 32))
      ((keep_reg hm1 a0kp .rbp (by simp)).trans h.tc.rbp) hcf1
    rw [← hn] at tc1
    refine .done _ (.inr ⟨hpc1, tc1, h.t3, (hfw 64 (by decide) (by decide)).trans h.w64,
      (hfw 176 (by decide) (by decide)).trans h.w176, fun c hc e he c' hc' q hq => ?_⟩)
    rw [hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega), hacc c hc e he c' hc' q hq, hn]
    rfl
  · have hn : nGr m t task ≠ 0 := by
      have h1 := hc.1
      simp only [hce] at h1
      exact of_decide_eq_false h1
    obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf a1ww (by decide) h.tc.cf
    have hfw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 72 ∨ 96 ≤ o) → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
      fun o ho h1 => fwd_keep hP hf1 ho fun p hp => by
        have := inLim (lo := 72) (hi := 96) (by decide) hp
        omega
    have hw1 : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym wM.S1.mem 0 o 8).eval (EF m st) :=
      fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [a1rg]; rfl) rfl ho
    have hld : ∀ o, o + 8 ≤ 2368 → (Sym.load 0 o 8).eval (EF m st) = fwd m st.data.dmem o :=
      fun o ho => ldG rfl hmG ho
    have htr : (Sym.bin .add .W64 (.load 0 168 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 64 8)
        (.bin .mul .W64 (.load 0 64 8) (.lit 2))) (.lit 4))).eval (EF m st) =
        treesP m + BitVec.ofNat 64 (48 * t) := by
      show BinOp.apply .add .W64 ((Sym.load 0 168 8).eval (EF m st)) (BinOp.apply .shl .W64
        (BinOp.apply .add .W64 ((Sym.load 0 64 8).eval (EF m st)) (BinOp.apply .mul .W64
          ((Sym.load 0 64 8).eval (EF m st)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
      rw [hld 168 (by decide), hld 64 (by decide), h.tc.c2.c168, h.w64, mulN, addN, shl4N, binAdd]
      congr 2
      omega
    have tc1 := tc_keep hpre h.tc hf1 (hlim _ (by decide)) ((hm1.regs .rsp _ a1sp).trans (eval_ptr rfl 32))
      ((keep_reg hm1 a1kp .rbp (by simp)).trans h.tc.rbp) hcf1
    refine .done _ (.inl ⟨hpc1, tc1, ⟨h.t3, by omega, (hfw 64 (by decide) (by decide)).trans h.w64, ?_, ?_,
      (hfw 176 (by decide) (by decide)).trans h.w176⟩, fun c hc e he c' hc' q hq => ?_,
      (keep_reg hm1 a1kp .rbx (by simp)).trans h.rbx, (hm1.regs .rdx _ a1dx).trans rfl,
      (hm1.regs .r13 _ a113).trans htr, (keep_reg hm1 a1kp .r15 (by simp)).trans ?_⟩)
    · rw [hw1 72 (by decide), a172]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BinOp.apply .and .W64 (BinOp.apply .shl .W64
        (st.data.regs.get64 .r14) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709550592)) = _
      rw [hy, h.r15, binAdd]
      rfl
    · rw [hw1 88 (by decide), a188]
      exact htr
    · rw [hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega), hacc c hc e he c' hc' q hq]
      rfl
    · show st.data.regs.get64 .r15 = _
      rw [h.r15]
      unfold grA
      rw [show 1024 * 0 = 0 from rfl, add_ofNat_zero]

/-- **A tree's head**: through `memset` to its first group's head, or without groups to the reduction. -/
theorem s109 {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) :
    S109 k := by
  intro m hpre b task t st h
  have ht := h.t3
  refine Eventually.bind (?_ : Eventually (stepX) (At122 k m b task t) st) fun st1 h1 => mStep hp hpre st1 h1
  obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · exact tStep hp hms hpre wT0 t0 st h
  · exact tStep hp hms hpre wT1 t1 st h
  · exact tStep hp hms hpre wT2 t2 st h

end

end

end X86.Pilot.NC13BodyK
