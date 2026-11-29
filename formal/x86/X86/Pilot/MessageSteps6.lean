module

public import X86.Pilot.MessageSteps5

/-!
# The pool task of `constraints::message_joined`: a vector's rows and `ends`

`ends`' two bytes stored as one 2-byte word read back byte by byte (`ends_byte`, `ends_of`); the rows' bases at 224
and 232 (`rowB_ev`); from past the checks, the eight values loaded (`qstep`) or back from `partial` (`rstep`), to the
first sum's head.
-/

namespace X86.Pilot.MessageSteps6

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5

@[expose] public section

/-- `ends`' 2-byte word as the walks store it. -/
def two (en : Nat) : Sym := .un (.bytes 0 2) .W64 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load en 0 2)))

theorem two_ev [Labels] (E : Env) (en : Nat) : ((two en).eval E).toNat = ((Sym.load en 0 2).eval E).toNat % 65536 := by
  show (UnOp.apply _ _ (UnOp.apply _ _ (UnOp.apply _ _ ((Sym.load en 0 2).eval E)))).toNat = _
  simp only [UnOp.apply, X86.Sym.ext, X86.Sym.low, X86.Sym.bytesOf, BitVec.toNat_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMul]
  omega

theorem shl7 (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits, Nat.reducePow]
  omega

theorem shl4' (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits, Nat.reducePow]
  omega

/-- A row's base, `R + 128 RBX`. -/
theorem rowB_ev [Labels] {E : Env} {q : Reg64} {B : BitVec 64} {n : Nat} (hq : (Sym.reg q).eval E = B)
    (hb : (Sym.reg .rbx).eval E = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 (.reg q) (.bin .shl .W64 (.reg .rbx) (.lit 7))).eval E = B + BitVec.ofNat 64 (128 * n) := by
  rw [ev_add, hq]
  show B + BinOp.apply .shl .W64 ((Sym.reg .rbx).eval E) (BitVec.ofNat 64 7) = _
  rw [hb, shl7]

/-- A narrow read of a region after a walk. -/
theorem wordN_of_match [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {r o n sz sz' : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz) (hb : env.regions[r]? = some (b, sz'))
    (hle : o + n ≤ sz) (hn : n ≤ 8) : wordN m.dmem (b + BitVec.ofNat 64 o) n = (loadSym S.mem r o n).eval env := by
  have h := hm.read hwf hr hle hn
  rw [Env.base_eq hb] at h
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A 2-byte word is its two bytes. -/
theorem word2_bytes {d : DataMem} {a : BitVec 64} {o : Nat} (hm : Mapped d (a + BitVec.ofNat 64 o) 2) :
    (wordN d (a + BitVec.ofNat 64 o) 2).toNat = (wordN d (a + BitVec.ofNat 64 o) 1).toNat +
      256 * (wordN d (a + BitVec.ofNat 64 (o + 1)) 1).toNat ∧ (wordN d (a + BitVec.ofNat 64 o) 1).toNat < 256 ∧
      (wordN d (a + BitVec.ofNat 64 (o + 1)) 1).toNat < 256 := by
  have e1 : a + BitVec.ofNat 64 (o + 1) = a + BitVec.ofNat 64 o + BitVec.ofNat 64 1 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e1]
  generalize a + BitVec.ofNat 64 o = c at hm ⊢
  have hf : ∀ i < 2, d.get? (c + BitVec.ofNat 64 i) = some ((d.get? (c + BitVec.ofNat 64 i)).getD 0) := fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  have h2 := loadInt_of_get? d c 2 _ hf
  have h0 := loadInt_of_get? d c 1 (fun _ => (d.get? (c + BitVec.ofNat 64 0)).getD 0) fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hf 0 (by decide)
  have h1 := loadInt_of_get? d (c + BitVec.ofNat 64 1) 1 (fun _ => (d.get? (c + BitVec.ofNat 64 1)).getD 0)
    fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [BitVec.add_zero]
      exact hf 1 (by decide)
  unfold wordN
  rw [h2, h0, h1, show List.range 2 = [0, 1] from rfl, show List.range 1 = [0] from rfl]
  have l0 := ((d.get? (c + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have l1 := ((d.get? (c + BitVec.ofNat 64 1)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

/-- The eq values' offsets. -/
def eqO : List Nat := (List.range 16).map fun w => 1216 + 8 * w

theorem eq_keep {m : MachineData} (hg : (G m).toNat + 2144 ≤ 2 ^ 64) {b : Nat} {d d' : DataMem} (hE : EqAt m b d)
    {lim : List (Nat × Nat)} (hf : SameOutside d d' (FrL m lim)) (hav : avoidL eqO lim = true) : EqAt m b d' :=
  fun l hl h hh => by
    rw [word_keepL hg hf (avoidL_sub hav (List.mem_map.mpr ⟨2 * l + h, List.mem_range.mpr (by omega), by omega⟩))
      (by omega)]
    exact hE l hl h hh

theorem acc0 {m : MachineData} {t n : Nat} {d : DataMem} (h : AccAt m t (fun _ => n) d) :
    AccAt m t (fun e' => n + if e' < 0 then 1 else 0) d := by
  have e : (fun e' : Nat => n + if e' < 0 then 1 else 0) = fun _ => n := funext fun e' => by simp
  rw [e]
  exact h

section
variable [Host]

/-- A read-only input's narrow word, as the entry had it. -/
theorem ro_wordN {m d : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) (hB : Bs m i d) {a : BitVec 64}
    {n : Nat} (hr : Ro m a n) {o w : Nat} (ho : o + w ≤ n) :
    wordN d.dmem (a + BitVec.ofNat 64 o) w = wordN m.dmem (a + BitVec.ofNat 64 o) w := by
  obtain ⟨_, -, -, -, -, h5⟩ := gp hpre
  have hk := hr.k
  have hO := hr.o
  have hn := hr.nw
  have o0 := hpre.oNw
  unfold Apart at hk hO
  unfold NoWrap at hn o0
  have h48 : 48 * (i - sOf m) ≤ 48 * (eOf m - sOf m) := by omega
  refine hB.frame.wordN fun j hj hx => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  rcases hx with hx | hx
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega

/-- `ends` at 190 after a walk that stores its two bytes there. -/
theorem ends_of {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d d1 : MachineData} (hB : Bs m i d)
    (hk1 : Kept m.dmem d1.dmem) {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    (hm1 : Match (Env.ofMachine d R (fun _ => 0) ret) S d1) (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    (hr0 : S.regions[0]? = some 2144) (hR0 : R[0]? = some (G m, 2144)) {en : Nat}
    (hRe : R[en]? = some (endsP m, 2)) (h190 : loadSym S.mem 0 190 2 = two en) : EndsAt m d1.dmem := by
  have hmE := ro_map hB hpre.eC
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  have hd1 := frame_part hmG hnG (Kept.refl _) (o := 190) (n := 2) (by decide) (by decide)
  obtain ⟨x2, x0, x1⟩ := word2_bytes hd1.1
  have hX : wordN d1.dmem (G m + BitVec.ofNat 64 190) 2 = (two en).eval (Env.ofMachine d R (fun _ => 0) ret) := by
    rw [wordN_of_match hm1 hwf (o := 190) (n := 2) hr0 (by rw [Env.ofMachine_regions]; exact hR0) (by decide)
      (by decide), h190]
  have hY : (Sym.load en 0 2).eval (Env.ofMachine d R (fun _ => 0) ret) =
      wordN d.dmem (endsP m + BitVec.ofNat 64 0) 2 := load_eqN hRe hmE (by decide)
  obtain ⟨y2, y0, y1⟩ := word2_bytes (d := d.dmem) (a := endsP m) (o := 0) (by rw [BitVec.add_zero]; exact hmE)
  have hXY := two_ev (Env.ofMachine d R (fun _ => 0) ret) en
  rw [← hX, hY] at hXY
  have e0 := ro_wordN hpre hi hB hpre.eC (o := 0) (w := 1) (by decide)
  have e1 := ro_wordN hpre hi hB hpre.eC (o := 0 + 1) (w := 1) (by decide)
  intro e he
  unfold endsB
  apply BitVec.eq_of_toNat_eq
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · rw [← e0]
    show (wordN d1.dmem (G m + BitVec.ofNat 64 190) 1).toNat = _
    omega
  · rw [show endsP m + BitVec.ofNat 64 1 = endsP m + BitVec.ofNat 64 (0 + 1) from rfl, ← e1]
    omega

/-- The vector's words past its head, after a walk storing the rows' bases. -/
theorem vw_of {m : MachineData} {b : Nat} {d1 : DataMem} {E : Env} (h368 : word d1 (G m + BitVec.ofNat 64 368) =
      BitVec.ofNat 64 (b + 1))
    (h224 : word d1 (G m + BitVec.ofNat 64 224) =
      (Sym.bin .add .W64 (.reg .r15) (.bin .shl .W64 (.reg .rbx) (.lit 7))).eval E)
    (h232 : word d1 (G m + BitVec.ofNat 64 232) =
      (Sym.bin .add .W64 (.reg .r13) (.bin .shl .W64 (.reg .rbx) (.lit 7))).eval E)
    (h15 : (Sym.reg .r15).eval E = lowsP m) (h13 : (Sym.reg .r13).eval E = highsP m)
    (hbx : (Sym.reg .rbx).eval E = BitVec.ofNat 64 (wd m * b)) : WordsAt d1 (G m) (vbW m b) := by
  intro p hp
  simp only [vbW, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact h368
  · exact h224.trans (rowB_ev h15 hbx)
  · exact h232.trans (rowB_ev h13 hbx)

/-- **The eight values' load**: `eq`'s values at 1216, `ends` at 190, the rows' bases; the first sum's head. -/
theorem qstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t b : Nat} (st : MachineState)
    (hQ : Q120 k m i t b st) : Eventually (step1 Host.exe) (E147 k m i t b 0) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hQ.vb
  have hK := hV.tk
  have hi : i ≤ eOf m := Nat.le_of_lt hK.lt
  have hB := hK.bs
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := vb_nat hpre hV
  have hp8 := hQ.p8
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  have hmF := ro_map hB hpre.fC
  have hmE := ro_map hB hpre.eC
  have eqn := hpre.eq.nw
  have eqa := ro_apart hpre hpre.eq
  have eqp := (eqP m).isLt
  have qf := hpre.qf
  have qe := hpre.qe
  unfold NoWrap at eqn
  unfold Apart at eqa qf qe
  have hvn : (eqP m + BitVec.ofNat 64 (16 * (per m * b))).toNat = (eqP m).toNat + 16 * (per m * b) :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨hmQ, hnQ⟩ := part_ok hpre.eq.map hpre.eq.nw hk (b := eqP m + BitVec.ofNat 64 (16 * (per m * b)))
    (n := 128) (by rw [hvn]; omega) (by rw [hvn]; omega)
  have a1 : Apart (G m) 2144 (eqP m + BitVec.ofNat 64 (16 * (per m * b))) 128 := by unfold Apart; rw [hvn]; omega
  have a2 := ro_apart hpre hpre.fC
  have a3 := ro_apart hpre hpre.eC
  have a4 : Apart (eqP m + BitVec.ofNat 64 (16 * (per m * b))) 128 (fP m) 72 := by unfold Apart; rw [hvn]; omega
  have a5 : Apart (eqP m + BitVec.ofNat 64 (16 * (per m * b))) 128 (endsP m) 2 := by unfold Apart; rw [hvn]; omega
  have a6 := hpre.fe
  let E := Env.ofMachine st.data [(G m, 2144), (eqP m + BitVec.ofNat 64 (16 * (per m * b)), 128), (fP m, 72),
    (endsP m, 2)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmQ, hnQ⟩, ⟨hmF, hpre.fC.nw⟩, ⟨hmE, hpre.eC.nw⟩, trivial⟩
    (by simp [E, a1, a2, a3, a4, a5, a6])
  have hm : Match E SQ st.data := by
    have h0 : Match E (init [2144, 128, 72, 2] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hQ.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial
        trivial
    refine (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    · rw [Env.base_eq (b := eqP m + BitVec.ofNat 64 (16 * (per m * b))) (n := 128) rfl]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .shl .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 4)) = _
      rw [hQ.rsi, hQ.rcx, shl4']
      simp only [BinOp.apply, low_W64, ext_W64]
      simp
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl (hV.wk (216, fP m) (by simp [wkW]))
    · exact alias_ld (r0 := 2) (r := 3) rfl hmF (by decide) rfl (ro_word hpre hi hB hpre.fC (o := 64) (by decide))
  refine walk_then hp wQ hwf (by walk_ret) hQ.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  ok_split wQ_0 with hrows hdi hw16 hww hrg
  have r := hrows
  unfold rowsOk at r
  ok_split r with hcx hrk hsp hbp h256 h190 h224 h232
  have h13 : wQ.S0.reg .r13 = some (.reg .r13) := beq_iff_eq.mp (List.all_eq_true.mp hrk .r13 (by simp))
  have h15 : wQ.S0.reg .r15 = some (.reg .r15) := beq_iff_eq.mp (List.all_eq_true.mp hrk .r15 (by simp))
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wQ.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hV1 := vb_keep hpre hV hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf)
  have hk1 : Kept m.dmem st1.data.dmem := hV1.tk.bs.cf.kept
  refine ⟨hpc1, ⟨hV1, by decide, ?_, ?_, ?_, (hm1.regs .r15 _ h15).trans hQ.r15, (hm1.regs .r13 _ h13).trans hQ.r13,
      acc0 (acc_keep (by omega) hQ.acc hf1 (by decide))⟩,
    (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), hm1.regs .rcx _ hcx, (hm1.regs .rdi _ hdi).trans hQ.rdi, ?_⟩
  · refine vw_of (E := E) ?_ ((hw 224 (by decide)).trans (by rw [h224])) ((hw 232 (by decide)).trans (by rw [h232]))
      hQ.r15 hQ.r13 hQ.rbx
    rw [word_keepL (by omega) hf1 (by decide) (by decide)]
    exact hQ.w368
  · intro l hl h hh
    have hx := beq_iff_eq.mp (List.all_eq_true.mp hw16 (2 * l + h) (by simp; omega))
    rw [show 1216 + 16 * l + 8 * h = 1216 + 8 * (2 * l + h) by omega, hw _ (by omega), hx,
      show (Sym.load 1 (8 * (2 * l + h)) 8).eval E = E.load 1 (8 * (2 * l + h)) 8 from rfl,
      load_eq (r := 1) rfl hmQ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      show 16 * (per m * b) + 8 * (2 * l + h) = 16 * (per m * b + l) + 8 * h by omega,
      ro_word hpre hi hB hpre.eq (by omega)]
    simp only [eqW, show (8 ≤ per m ∨ l < per m) from Or.inl hp8, ↓reduceIte]
  · exact ends_of hpre hi hB hk1 hm1 hwf (by rw [hrg]; rfl) rfl rfl h190
  · rw [hw 256 (by decide), h256]
    rfl

/-- **Back from `partial`**: `ends` at 190, the rows' bases; the first sum's head. -/
theorem rstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t b : Nat} (st : MachineState)
    (hP : P134 k m i t b st) : Eventually (step1 Host.exe) (E147 k m i t b 0) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hP.vb
  have hK := hV.tk
  have hi : i ≤ eOf m := Nat.le_of_lt hK.lt
  have hB := hK.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmF := ro_map hB hpre.fC
  have hmE := ro_map hB hpre.eC
  have a1 := ro_apart hpre hpre.fC
  have a2 := ro_apart hpre hpre.eC
  have a3 := hpre.fe
  let E := Env.ofMachine st.data [(G m, 2144), (fP m, 72), (endsP m, 2)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmF, hpre.fC.nw⟩, ⟨hmE, hpre.eC.nw⟩, trivial⟩ (by simp [E, a1, a2, a3])
  have hm : Match E SR st.data := by
    have h0 : Match E (init [2144, 72, 2] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl (hV.wk (216, fP m) (by simp [wkW]))
    · exact alias_ld (r0 := 1) (r := 2) rfl hmF (by decide) rfl (ro_word hpre hi hB hpre.fC (o := 64) (by decide))
  refine walk_then hp wR hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  ok_split wR_0 with hrows hdi hww hrg
  have r := hrows
  unfold rowsOk at r
  ok_split r with hcx hrk hsp hbp h256 h190 h224 h232
  have h13 : wR.S0.reg .r13 = some (.reg .r13) := beq_iff_eq.mp (List.all_eq_true.mp hrk .r13 (by simp))
  have h15 : wR.S0.reg .r15 = some (.reg .r15) := beq_iff_eq.mp (List.all_eq_true.mp hrk .r15 (by simp))
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wR.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hV1 := vb_keep hpre hV hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf)
  have hk1 : Kept m.dmem st1.data.dmem := hV1.tk.bs.cf.kept
  refine ⟨hpc1, ⟨hV1, by decide, ?_, eq_keep (by omega) hP.eq hf1 (by decide),
      ends_of hpre hi hB hk1 hm1 hwf (by rw [hrg]; rfl) rfl rfl h190, (hm1.regs .r15 _ h15).trans hP.r15,
      (hm1.regs .r13 _ h13).trans hP.r13, acc0 (acc_keep (by omega) hP.acc hf1 (by decide))⟩,
    (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), hm1.regs .rcx _ hcx, ?_, ?_⟩
  · refine vw_of (E := E) ?_ ((hw 224 (by decide)).trans (by rw [h224])) ((hw 232 (by decide)).trans (by rw [h232]))
      hP.r15 hP.r13 hP.rbx
    rw [word_keepL (by omega) hf1 (by decide) (by decide)]
    exact hP.w368
  · rw [hm1.regs .rdi _ hdi]
    exact (load_eq (r := 0) (off := 192) rfl hmG (by decide)).trans (hV.wk (192, widthW m) (by simp [wkW]))
  · rw [hw 256 (by decide), h256]
    rfl

end

end

end X86.Pilot.MessageSteps6
