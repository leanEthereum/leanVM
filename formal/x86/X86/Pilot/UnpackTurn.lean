module

public import X86.Pilot.UnpackDefs

/-!
# `constraints::unpack`'s turn

From the head past the `DIV` for element `v` (`Head`), lane `j = v / width` below 8: the walk `fT j` writes element
`v`, then either reaches the next `DIV` (`div_ok` takes it to `Head (v + 1)`) or returns.
-/

namespace X86.Pilot.Unpack

open X86.Sym X86.Code.F.Constraints_unpack_f164af3b X86.Alloc X86.AllocModel X86.Pilot.UnpackWalks

@[expose] public section

theorem mod_next {v w : Nat} (hw : 0 < w) :
    (v + 2) % w = if (v + 1) % w + 1 = w then 0 else (v + 1) % w + 1 := by
  have h1 : (v + 2) % w = ((v + 1) % w + 1) % w := (Nat.mod_add_mod (v + 1) w 1).symm
  have h2 := Nat.mod_lt (v + 1) hw
  rw [h1]
  split
  · next h => rw [h, Nat.mod_self]
  · next h => exact Nat.mod_eq_of_lt (by omega)

/-- `v / width` is a lane: below the rows, at most 8. -/
theorem lane_lt {v w r : Nat} (hv : v < r * w) (hr : r ≤ 8) : v / w < 8 := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => by subst h; simp at hv
  have := (Nat.div_lt_iff_lt_mul hw).mpr hv
  omega

section
variable [XHostV] [AllocModel]

/-- A turn's environment: the frame, the pushes, `out`, `state[v % width]`, the output's element `v`. -/
abbrev ET (m : MachineData) (p : BitVec 64) (v : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(L m, 224), (PB m, 56), (outOf m, 24), (sptr m + BitVec.ofNat 64 (128 * (v % wOf m)), 128),
    (p + BitVec.ofNat 64 (128 * v), 128)] (fun _ => 0) 0

/-- The numbers a turn needs. -/
structure Nums (m : MachineData) (p : BitVec 64) (v : Nat) : Prop where
  geo : Geo m
  lt : v < nOf m
  w0 : 0 < wOf m
  c : v % wOf m < wOf m
  n57 : nOf m < 2 ^ 57
  bnw : p.toNat + 128 * nOf m ≤ 2 ^ 64
  enw : (sptr m).toNat + 128 * wOf m ≤ 2 ^ 64
  bT : Apart p (128 * nOf m) (T m) (stack + 312)
  bo : Apart p (128 * nOf m) (outOf m) 24
  be : Apart p (128 * nOf m) (sptr m) (128 * wOf m)
  bG : Apart p (128 * nOf m) base size
  src : (sptr m + BitVec.ofNat 64 (128 * (v % wOf m))).toNat = (sptr m).toNat + 128 * (v % wOf m)
  dst : (p + BitVec.ofNat 64 (128 * v)).toNat = p.toNat + 128 * v

theorem Head.nums {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {v : Nat} {st : MachineState}
    (hH : Head k m p v st) : Nums m p v := by
  have hF := hH.fresh
  have hlt := hH.lt
  have hb := hpre.nb
  have hw := hpre.w0
  have hn : 0 < 128 * nOf m := by omega
  have h1 := hF.1
  have h2 := hpre.eNw
  unfold NoWrap at h1 h2
  have hc := Nat.mod_lt v hw
  have hcw : 128 * (v % wOf m) ≤ 128 * wOf m := by omega
  refine ⟨hpre.geo, hlt, hw, hc, by omega, h1, h2,
    AllocZeroed.fresh_apart hF hn hpre.kMap (by omega) hpre.kNw,
    AllocZeroed.fresh_apart hF hn hpre.oMap (by decide) hpre.oNw,
    AllocZeroed.fresh_apart hF hn hpre.eMap (by omega) hpre.eNw, hF.2.2.2,
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)⟩

theorem ET_wf {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {v : Nat} {st : MachineState}
    (hH : Head k m p v st) : (ET m p v st.data).WF := by
  obtain ⟨⟨gpb, -, gl, gt, gtop⟩, hlt, hw, hc, -, bnw, enw, bT, bo, be, -, hsrc, hdst⟩ := hH.nums hpre
  have hk := hH.cf.kept
  have ok := hpre.ok
  have oe := hpre.oe
  have ek := hpre.ek
  have hl := hpre.kLo
  have onw := hpre.oNw
  unfold Apart at ok oe ek bT bo be
  unfold NoWrap at onw
  obtain ⟨m0, -⟩ := stk hpre hk (b := L m) (n := 224) (by omega) (by omega)
  obtain ⟨m1, -⟩ := stk hpre hk (b := PB m) (n := 56) (by omega) (by omega)
  have m2 := hpre.oMap.of_kept hk
  obtain ⟨m3, -⟩ := part_ok hpre.eMap hpre.eNw hk (b := sptr m + BitVec.ofNat 64 (128 * (v % wOf m))) (n := 128)
    (by omega) (by omega)
  obtain ⟨m4, -⟩ := part_ok hH.fresh.2.2.1 hH.fresh.1 (fun _ h => h) (b := p + BitVec.ofNat 64 (128 * v))
    (n := 128) (by omega) (by omega)
  env_wf

theorem ET_match {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {v : Nat} {st : MachineState}
    (hH : Head k m p v st) : Match (ET m p v st.data) (ST (v / wOf m)) st.data := by
  obtain ⟨⟨-, -, gl, -, -⟩, -, -, -, -, -, -, -, -, -, -, hsrc, hdst⟩ := hH.nums hpre
  have hal := hpre.sal
  have hpa := hH.al
  have h0 : Match (ET m p v st.data) (init [224, 56, 24, 128, 128] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40),
      (.rbx, .ptr 2 0), (.rsi, .ptr 4 16), (.rax, .lit (v / wOf m)), (.r9, .lit 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨hH.rsp.trans (eval_ptr rfl 32).symm, hH.rbp.trans (eval_ptr rfl 40).symm, hH.rbx.trans (ptr0 rfl).symm,
        hH.rsi.trans (eval_ptr rfl 16).symm, hH.rax, hH.r9, trivial⟩ trivial trivial trivial
  refine ((((h0.withAlign (by align_omega)).withAlign (by align_omega)).withAlign (by align_omega)).withAlias
    ?_).withVReg .mm0 hH.mm0
  show BinOp.apply .add .W64 (reg st.data .rdi) (BinOp.apply .shl .W64 (reg st.data .r11) (BitVec.ofNat 64 7)) =
    (ET m p v st.data).base 3 + BitVec.ofInt 64 0
  rw [hH.rdi, hH.r11, Env.base_eq rfl]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [hsrc, BitVec.toNat_add]
  have hc := Nat.mod_lt v hpre.w0
  have enw := hpre.eNw
  unfold NoWrap at enw
  have e1 : v % wOf m % 2 ^ 64 = v % wOf m := Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl,
    show shiftCount Width.W64 7#64 = 7 from rfl, Nat.shiftLeft_eq, e1]
  omega

/-- A turn's writes, by place: the frame from 56, `out`, the output's element `v`. -/
theorem inW3 {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {v : Nat} {st : MachineState}
    (hH : Head k m p v st) {q : BitVec 64}
    (h : ∃ pr ∈ [(0, 56, 192), (2, 0, 24), (4, 0, 128)], ∃ b sz, (ET m p v st.data).regions[pr.1]? = some (b, sz) ∧
      b.toNat + pr.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + pr.2.2) :
    ((L m).toNat + 56 ≤ q.toNat ∧ q.toNat < (L m).toNat + 192) ∨
      ((outOf m).toNat ≤ q.toNat ∧ q.toNat < (outOf m).toNat + 24) ∨
      (p.toNat + 128 * v ≤ q.toNat ∧ q.toNat < p.toNat + 128 * v + 128) := by
  have hdst := (hH.nums hpre).dst
  obtain ⟨pr, hpr, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact .inl ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact .inr (.inl ⟨h1, h2⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only at h1 h2
    rw [hdst] at h1 h2
    exact .inr (.inr ⟨h1, h2⟩)

/-- A turn's writes lie in `Wr` and miss the registry. -/
theorem w3_wr {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {v : Nat} {st : MachineState}
    (hH : Head k m p v st) {q : BitVec 64}
    (h : ((L m).toNat + 56 ≤ q.toNat ∧ q.toNat < (L m).toNat + 192) ∨
      ((outOf m).toNat ≤ q.toNat ∧ q.toNat < (outOf m).toNat + 24) ∨
      (p.toNat + 128 * v ≤ q.toNat ∧ q.toNat < p.toNat + 128 * v + 128)) : Wr m p q ∧ ¬InRange base size q := by
  obtain ⟨⟨gpb, -, gl, gt, gtop⟩, hlt, -, -, -, bnw, -, bT, bo, -, bG, -, -⟩ := hH.nums hpre
  have hl := hpre.kLo
  have kG := hpre.kG
  have oG := hpre.oG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  unfold Apart at kG oG bG
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨wr_T hpre p (by omega) (by omega), by rw [inRange_iff b0]; omega⟩
  · exact ⟨wr_O hpre p h1 h2, by rw [inRange_iff b0]; omega⟩
  · exact ⟨wr_B (by unfold NoWrap; omega) (by omega) (by omega), by rw [inRange_iff b0]; omega⟩

/-- Word `o` of `state[v % width]` at a turn: the caller's. -/
theorem src_word {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {v : Nat} {st : MachineState}
    (hH : Head k m p v st) {o : Nat} (ho : o + 8 ≤ 128) :
    word st.data.dmem (sptr m + BitVec.ofNat 64 (128 * (v % wOf m)) + BitVec.ofNat 64 o) =
      word m.dmem (sptr m + BitVec.ofNat 64 (128 * (v % wOf m) + o)) := by
  obtain ⟨⟨gpb, -, gl, gt, gtop⟩, hlt, -, hc, -, bnw, enw, bT, bo, be, bG, hsrc, -⟩ := hH.nums hpre
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine hH.frame.word fun i hi hx => ?_
  have ha : (sptr m + BitVec.ofNat 64 (128 * (v % wOf m) + o) + BitVec.ofNat 64 i).toNat =
      (sptr m).toNat + 128 * (v % wOf m) + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have ok := hpre.oe
  have ek := hpre.ek
  have eG := hpre.eG
  have b0 := base_nw (self := ‹AllocModel›)
  have onw := hpre.oNw
  have tnw := hpre.kNw
  unfold NoWrap at b0 onw tnw
  unfold Apart at ok ek eG be
  rcases hx with hx | hx | hx | hx
  · rw [inRange_iff hpre.oNw, ha] at hx; omega
  · rw [inRange_iff hH.fresh.1, ha] at hx; omega
  · rw [inRange_iff base_nw, ha] at hx; omega
  · have tn : NoWrap (T m) (stack + 304) := hpre.kNw.mono (Nat.add_le_add_left (by decide) _)
    rw [inRange_iff tn, ha] at hx; omega

/-- **After a turn's writes**: elements `0..v + 1` done, the frame within `Wr`, the registry kept. -/
theorem after {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {v : Nat} {st st' : MachineState}
    (hH : Head k m p v st) {S : SState} (hm : Match (ET m p v st.data) S st'.data)
    (he : elemOk S (v / wOf m) = true) (hr : S.regions = [224, 56, 24, 128, 128])
    (hww : writesWithin S [(0, 56, 192), (2, 0, 24), (4, 0, 128)] = true) :
    (∀ u < v + 1, ∀ h < 16, word st'.data.dmem (p + BitVec.ofNat 64 (128 * u + 8 * h)) = unpackW m u h) ∧
      SameOutside m.dmem st'.data.dmem (Wr m p) ∧ (∀ q, live st'.data.dmem q = live st.data.dmem q) ∧
      Kept st.data.dmem st'.data.dmem := by
  have hwf := ET_wf hpre hH
  have hf := hm.sameOutside_within hwf hww
  have hW : ∀ q, (∃ pr ∈ [(0, 56, 192), (2, 0, 24), (4, 0, 128)], ∃ b sz,
      (ET m p v st.data).regions[pr.1]? = some (b, sz) ∧ b.toNat + pr.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + pr.2.2) →
      Wr m p q ∧ ¬InRange base size q := fun q h => w3_wr hpre hH (inW3 hpre hH h)
  refine ⟨fun u hu h hh => ?_, (hH.frame.trans (hf.mono fun q h => (hW q h).1)).mono fun q h => h.elim id id,
    MallocKit.live_eq hf fun i hi hx => ?_, hm.kept hwf⟩
  · obtain ⟨⟨gpb, -, gl, gt, gtop⟩, hlt, hw, hc, -, bnw, enw, bT, bo, be, bG, hsrc, hdst⟩ := hH.nums hpre
    rcases Nat.lt_or_ge u v with huv | huv
    · rw [hf.word fun i hi hx => ?_]
      · exact hH.done u huv h hh
      have ha : (p + BitVec.ofNat 64 (128 * u + 8 * h) + BitVec.ofNat 64 i).toNat = p.toNat + 128 * u + 8 * h + i := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        omega
      have ok := hpre.ok
      unfold Apart at bT bo ok
      rcases inW3 hpre hH hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [ha] at h1 h2 <;> omega
    · obtain rfl : u = v := by omega
      have e : p + BitVec.ofNat 64 (128 * u + 8 * h) = p + BitVec.ofNat 64 (128 * u) + BitVec.ofNat 64 (8 * h) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hj := lane_lt hlt hpre.r8
      rw [e, hm.word hwf (r := 4) (sz := 128) (by rw [hr]; rfl) rfl (by omega)]
      have hx := List.all_eq_true.mp he h (List.mem_range.mpr hh)
      simp only [beq_iff_eq] at hx
      rw [hx]
      unfold unpackW shifted
      by_cases h2 : h < 2
      · simp only [h2, ↓reduceIte]
        obtain ⟨hmap, -⟩ := part_ok hpre.eMap hpre.eNw hH.cf.kept (b := sptr m + BitVec.ofNat 64 (128 * (u % wOf m)))
          (n := 128) (by omega) (by omega)
        show (ET m p u st.data).load 3 _ 8 = _
        rw [load_eq rfl hmap (by omega), src_word hpre hH (by omega)]
        unfold stW
        congr 3
        omega
      · simp only [h2, ↓reduceIte]
        rfl
  · have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    exact (hW _ hx).2 (by rw [inRange_iff b0, toNat_add_ofNat _ _ (by omega)]; omega)

/-- The loop's test `r13 != rcx + 1` at a turn: `v + 1 != n`. -/
theorem next_eval {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {v : Nat} {st : MachineState}
    (hH : Head k m p v st) : cNext.eval (ET m p v st.data) = !decide (v + 1 = nOf m) := by
  have N := hH.nums hpre
  have h57 := N.n57
  have hlt := N.lt
  show (!(CmpOp.apply .eq .W64 (reg st.data .r13) (BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1))) :
    Bool) = _
  rw [hH.r13, hH.rcx]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add, bv_beq_ofNat (by omega)]
  congr 1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact decide_eq_decide.mpr eq_comm

/-- **A turn's `DIV` leaf**: past the `DIV`, the head of element `v + 1`. -/
theorem turn_div {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {p : BitVec 64} {v : Nat}
    {st : MachineState} (hH : Head k m p v st) {l1 : Leaf} {S' : SState}
    (hc4 : l1.conds.head? = some (cNext, true)) (hdx : l1.S.reg .rdx = some (.lit 0))
    (hr14 : l1.S.reg .r14 = some (.reg .r14)) (hS' : divState .W64 .r14 l1.S = some S')
    (hD : tDiv (v / wOf m) S' = true) {d1 : MachineData}
    (hm1 : Match (ET m p v st.data) l1.S d1) (hc : CondsOk (ET m p v st.data) l1.conds) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Head k m p (v + 1) st') ⟨d1, Host.addrOf (k + 64)⟩ := by
  have N := hH.nums hpre
  have hwf := ET_wf hpre hH
  have hlt := N.lt
  have h57 := N.n57
  have hw := N.w0
  have hn : v + 1 ≠ nOf m := by
    have h := hc.of_mem (List.mem_of_mem_head? (Option.mem_def.mpr hc4))
    rw [next_eval hpre hH] at h
    simpa using h
  have hdp : (divD .W64 .r14 :: code.drop 65).IsInfixAt Host.prog (k + 64) :=
    List.IsInfixAt.trans (show (divD .W64 .r14 :: code.drop 65).IsInfixAt code 64 from ⟨[], by rfl⟩) hp.1
      (List.cons_ne_nil _ _)
  refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => .done _ (.inr ?_)
  · rw [get_low64, hm1.regs .rdx _ hdx]
    rfl
  · rw [get_low64, hm1.regs .r14 _ hr14]
    show (reg st.data .r14).toNat ≠ 0
    rw [hH.r14]
    exact Nat.pos_iff_ne_zero.mp hw
  have hD' := hD
  unfold tDiv headOk at hD'
  ok_split hD' with h9 hsp hbp hbx h13 h14 hmm hax hcx h11 h10 hsi hdi h8 hel hl40 hl48 hww hreg
  obtain ⟨hdone, hfr, hlv, hk'⟩ := after hpre hH hm2 hel hreg hww
  have hF := hH.fresh
  obtain ⟨⟨gpb, -, gl, gt, gtop⟩, -, -, -, -, bnw, -, bT, bo, -, -, -, hdst⟩ := N
  have hl := hpre.kLo
  obtain ⟨hLm, -⟩ := stk hpre hH.cf.kept (b := L m) (n := 224) (by omega) (by omega)
  have hv1 : v + 1 < 2 ^ 64 := by omega
  have hw64 : wOf m < 2 ^ 64 := (reg m .rdx).isLt
  refine ⟨hpc2.trans (congrArg Host.addrOf (Nat.add_assoc k 64 1)), by omega, ?_, ?_,
    (hm2.regs .r11 _ h11).trans hH.r10, ?_, hm2.regs .r9 _ h9, (hm2.regs .r14 _ h14).trans hH.r14,
    (hm2.regs .r13 _ h13).trans hH.r13, (hm2.regs .r8 _ h8).trans hH.r8, (hm2.regs .rdi _ hdi).trans hH.rdi, ?_,
    (hm2.regs .rbx _ hbx).trans (ptr0 rfl), (hm2.regs .rbp _ hbp).trans (eval_ptr rfl 40),
    (hm2.regs .rsp _ hsp).trans (eval_ptr rfl 32), (hm2.vregs .mm0 _ hmm).trans (zeroV_eval _ _),
    hH.cf.walk hm2 hwf hww (r := 1) (sz := 56) rfl rfl ?_, ?_, ?_, hH.p0, hH.al,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hH.adds.1, fun q hq => (hlv q).trans (hH.adds.2 q hq), hH.adds.3⟩, hdone, hfr⟩
  · refine (hm2.regs .rax _ hax).trans ?_
    show BinOp.apply .udiv .W64 (BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1)) (reg st.data .r14) = _
    rw [hH.rcx, hH.r14]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv1,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv1)]
    rfl
  · refine (hm2.regs .rcx _ hcx).trans ?_
    show BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
    rw [hH.rcx]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · refine (hm2.regs .r10 _ h10).trans ?_
    show (if CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (reg st.data .r10) (BitVec.ofNat 64 1)) (reg st.data .r14)
      then BitVec.ofNat 64 0 else BinOp.apply .add .W64 (reg st.data .r10) (BitVec.ofNat 64 1)) = _
    have hc := Nat.mod_lt (v + 1) hw
    rw [hH.r10, hH.r14]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    rw [bv_beq_ofNat (by omega), show v + 1 + 1 = v + 2 by omega, mod_next hw]
    simp only [decide_eq_true_eq]
    show (if (v + 1) % wOf m + 1 = wOf m then 0#64 else BitVec.ofNat 64 ((v + 1) % wOf m + 1)) = _
    by_cases hx : (v + 1) % wOf m + 1 = wOf m
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
  · refine (hm2.regs .rsi _ hsi).trans ((eval_ptr rfl 144).trans ?_)
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    congr 2
  · intro q hq hne b sz' hb
    have ok := hpre.ok
    have onw := hpre.oNw
    unfold Apart at ok bT bo ⊢
    unfold NoWrap at onw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      dsimp only
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      dsimp only
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      dsimp only
      rw [hdst]
      omega
  · rw [hm2.word hwf (r := 0) (sz := 224) (by rw [hreg]; rfl) rfl (by decide), hl40]
    exact (load_eq rfl hLm (by decide)).trans hH.l40
  · rw [hm2.word hwf (r := 0) (sz := 224) (by rw [hreg]; rfl) rfl (by decide), hl48]
    exact (load_eq rfl hLm (by decide)).trans hH.l48

omit [XHostV] in
/-- RSP past the return address, from the pushes' region. -/
theorem pb_ret {m : MachineData} (g : Geo m) (hl : 48 ≤ (rspOf m).toNat) :
    PB m + BitVec.ofNat 64 56 = rspOf m + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, g.pb, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  congr 1
  omega

/-- **The return after the last turn.** -/
theorem turn_ret {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {v : Nat}
    {st : MachineState} (hH : Head k m p v st) {l2 : Leaf}
    (hc7 : l2.conds.head? = some (cNext, false)) (hR : tRet (v / wOf m) l2.S = true) {st' : MachineState}
    (hm' : Match (ET m p v st.data) l2.S st'.data) (hc : CondsOk (ET m p v st.data) l2.conds)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 1 48 8).eval (ET m p v st.data))) : Ret m st' := by
  have N := hH.nums hpre
  have hwf := ET_wf hpre hH
  have hlt := N.lt
  have h57 := N.n57
  have hlast : v + 1 = nOf m := by
    have h := hc.of_mem (List.mem_of_mem_head? (Option.mem_def.mpr hc7))
    rw [next_eval hpre hH] at h
    simpa using h
  have hR' := hR
  unfold tRet at hR'
  ok_split hR' with hsp hpop ho0 ho8 ho16 hel hww hreg
  obtain ⟨hdone, hfr, hlv, hk'⟩ := after hpre hH hm' hel hreg hww
  have hF := hH.fresh
  have g := N.geo
  have hl := hpre.kLo
  have gl := g.l
  have gt := g.t
  have gpb := g.pb
  have gtop := g.top
  obtain ⟨hLm, -⟩ := stk hpre hH.cf.kept (b := L m) (n := 224) (by omega) (by omega)
  obtain ⟨hPm, -⟩ := stk hpre hH.cf.kept (b := PB m) (n := 56) (by omega) (by omega)
  have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym l2.S.mem 2 o 8).eval (ET m p v st.data) := fun o ho =>
    hm'.word hwf (r := 2) (sz := 24) (by rw [hreg]; rfl) rfl ho
  have hb : blk m st'.data = p := by
    unfold blk
    rw [hWo 8 (by decide), ho8]
    exact (load_eq rfl hLm (by decide)).trans hH.l48
  refine ⟨exit_ret (r := 1) rfl hPm (o := 48) (by decide) (hH.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' (r := 1) rfl hsp (k := 56) (pb_ret g (by omega)), ?_⟩
  unfold Post
  rw [hb]
  refine ⟨?_, ?_, fun h => absurd h (by omega), fun _ => ⟨hH.p0, hH.al,
      ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
      ⟨by rw [hlv]; exact hH.adds.1, fun q hq => (hlv q).trans (hH.adds.2 q hq), hH.adds.3⟩,
      fun u hu h hh => hdone u (by omega) h hh⟩, hfr,
    exit_saved hm' (r := 1) rfl hPm hpop (fun p hp => ?_) (fun q hq hn => ?_), hH.cf.kept.trans hk',
    hm'.df.trans hH.cf.df⟩
  · have h := hWo 0 (by decide)
    rw [BitVec.add_zero] at h
    rw [h, ho0]
    exact (load_eq rfl hLm (by decide)).trans hH.l40
  · rw [hWo 16 (by decide), ho16]
    show BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
    rw [hH.rcx, ← hlast]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

/-- **A turn**: the next head or the return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {p : BitVec 64} {v : Nat}
    (st : MachineState) (hH : Head k m p v st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Head k m p (v + 1) st') st := by
  have N := hH.nums hpre
  have hj := lane_lt N.lt hpre.r8
  obtain ⟨l0, l1, l2, S', hf, h1, h2, h3, h4, hdx, hr14, hS', hD, h6, h7, hR⟩ := fT_some hj
  have hwf := ET_wf hpre hH
  refine walk_cases hp hf hwf ?_ hH.pc (ET_match hpre hH) fun lf hlf st' ⟨hm', hc, hpc'⟩ => ?_
  · intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl
    · rw [h1]; trivial
    · rw [h3]; trivial
    · rw [h6]; trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · -- The bounds check: `v % width < width <= state.len()`.
    exfalso
    have h := hc.of_mem (List.mem_of_mem_head? (Option.mem_def.mpr h2))
    have hcw := N.c
    have hwl := hpre.wl
    have h' : (!(BitVec.ofNat 64 (v % wOf m)).ult (word m.dmem (hdr m + BitVec.ofNat 64 16))) = true := by
      rw [← hH.r11, ← hH.r8]
      exact h
    have hw64 : wOf m < 2 ^ 64 := (reg m .rdx).isLt
    unfold slen at hwl
    simp only [Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h'
    exact h' (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · obtain ⟨d1, pc1⟩ := st'
    simp only [Stop.Ok, h3] at hpc'
    subst hpc'
    exact turn_div hp hpre hH h4 hdx hr14 hS' hD hm' hc
  · simp only [Stop.Ok, h6] at hpc'
    exact .done _ (.inl (turn_ret hpre hH h7 hR hm' hc hpc'))

/-- **The loop**: from any head, the return. -/
theorem loop {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {p : BitVec 64} :
    ∀ (c v : Nat) (st : MachineState), nOf m - v = c → Head k m p v st → Eventually (stepX) (Ret m) st := by
  intro c
  refine Nat.strongRecOn c ?_
  intro c ih v st hc hH
  refine Eventually.bind (turn hp hpre st hH) fun st' h => ?_
  rcases h with h | h
  · exact .done _ h
  · exact ih (nOf m - (v + 1)) (by have := hH.lt; omega) (v + 1) st' rfl h

end

end

end X86.Pilot.Unpack
