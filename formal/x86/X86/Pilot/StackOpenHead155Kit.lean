module

public import X86.Pilot.StackOpenHead155Defs
public import X86.Pilot.StackOpenHeadKit3
public import X86.Code.F.Sample_373eccbb
public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open_f2283302
public import X86.Sym
public import X86.Pilot.Memcpy
public import X86.Pilot.FieldMul
public import X86.Pilot.ReduceMap
public import X86.Pilot.StackOpenHead47Kit2
public import X86.Pilot.StackOpenHead62Kit

/-!
# `stack_open::open`'s head: a kit for `coordinate_weights` (155 to 281)

`Fix155.move` (the fixed part of the cuts through a step writing only the stack, the words it reads kept), `soG` and
`word_keepG` (a one-region walk's frame and the words it misses, as numbers), `ft_at` (`field::mul`'s table at a
cut), `b159` (the turn's basis element, decided over the 128 turns).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec

@[expose] public section

theorem atAdd (b : BitVec 64) (o j : Nat) : at' b o + BitVec.ofNat 64 j = at' b (o + j) := by
  simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [XHostV] [AllocModel]

theorem atG {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {o : Nat} (ho : o < 5424) :
    (at' (B m) o).toNat = (G m).toNat + (32 + o) := by
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre
  simp only [at']; rw [toNat_add_ofNat _ _ (by omega), hB, hG]; omega

/-- The frame words `Fix155` reads, which `coordinate_weights` never writes: the claims' `Vec` (168, 296, 936), the
challenges (304 to 560), the config (280, 288, 880 to 984), the frame's values (`frameWs`). -/
def KeepO (o : Nat) : Prop :=
  168 ≤ o ∧ o + 8 ≤ 176 ∨ 272 ≤ o ∧ o + 8 ≤ 560 ∨ 880 ≤ o ∧ o + 8 ≤ 984 ∨ 64 ≤ o ∧ o + 8 ≤ 72 ∨
    88 ≤ o ∧ o + 8 ≤ 168 ∨ 1056 ≤ o ∧ o + 8 ≤ 1088

/-- **`Fix155` through a step writing only the stack**, the words it reads and RBX, R14 kept. -/
theorem Fix155.move {C : Callees} {K : Nat} {m : MachineData} {ch : List V} {st st' : MachineState}
    (hpre : Pre C K m) (h : Fix155 C K m ch st) (hf : SameOutside st.data.dmem st'.data.dmem (InStk K m))
    (hk : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = B m)
    (hcf : CallFrame (mE m) (B m) (svWs m) st'.data)
    (kw : ∀ o, KeepO o → word st'.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o))
    (hbx : reg st'.data .rbx = reg st.data .rbx) (h14 : reg st'.data .r14 = reg st.data .r14) :
    Fix155 C K m ch st' := by
  obtain ⟨dg, hdg⟩ := h.sep
  have hl := live_stk hpre hf
  have hps : psOf st'.data.dmem (psP m) = psOf st.data.dmem (psP m) :=
    hdg.psOf hpre (hf.mono fun q h => inStk_stack hpre h)
  have hc := h.cont
  rw [← hps] at hc
  refine ⟨body_stk hpre h.bd hf hk hsp hcf, ?_, ?_, ⟨dg, hdg.keep hf fun q h => .inr (inStk_stack hpre h)⟩, ?_,
    hbx.trans h.rbx, h14.trans h.r14, hc, fw_keep h.fw fun o ho => kw o ?_⟩
  · refine CfgAt.move h.cfg (hf.mono fun q h => inStk_wb hpre h) hk (fun q _ => hl q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals exact kw _ (by unfold KeepO; omega)
  · refine ClV.keep h.clv (hf.mono fun q h => inStk_wb hpre h) hk (fun q _ => hl q) ?_ ?_ ?_
    all_goals exact kw _ (by unfold KeepO; omega)
  · rw [← h.chAt]
    refine esAt_congr fun o ho => ?_
    rw [atAdd]
    exact kw _ (by unfold KeepO; omega)
  · simp only [fwO, List.mem_cons, List.not_mem_nil, or_false] at ho
    unfold KeepO
    omega

omit [AllocModel] in
/-- **A one-region walk's frame**, as numbers. -/
theorem soG {E : Env} {S : SState} {st1 : MachineState} {d : DataMem} {lim : List (Nat × Nat × Nat)} {g : BitVec 64}
    {sz : Nat} (hm : Match E S st1.data) (hwf : E.WF) (hww : writesWithin S lim = true)
    (hr : E.regions = [(g, sz)]) (h0 : E.mem0 = d) :
    SameOutside d st1.data.dmem fun q => ∃ p ∈ lim, g.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < g.toNat + p.2.2 := by
  subst h0
  refine (hm.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz', hb, h1, h2⟩ => ⟨p, hp, ?_⟩
  rw [hr] at hb
  rcases p with ⟨r, lo, hi⟩
  cases r with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨h1, h2⟩
  | succ r => simp at hb

omit [AllocModel] in
/-- **A walk's frame in its region 0**, as numbers. -/
theorem soG' {E : Env} {S : SState} {st1 : MachineState} {d : DataMem} {lim : List (Nat × Nat × Nat)}
    {g : BitVec 64} {sz : Nat} (hm : Match E S st1.data) (hwf : E.WF) (hww : writesWithin S lim = true)
    (hr : E.regions[0]? = some (g, sz)) (hl : lim.all (fun p => p.1 == 0) = true) (h0 : E.mem0 = d) :
    SameOutside d st1.data.dmem fun q => ∃ p ∈ lim, g.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < g.toNat + p.2.2 := by
  subst h0
  refine (hm.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz', hb, h1, h2⟩ => ⟨p, hp, ?_⟩
  have h := List.all_eq_true.mp hl p hp
  rcases p with ⟨r, lo, hi⟩
  simp only [beq_iff_eq] at h
  subst h
  rw [hr] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨h1, h2⟩

omit [XHostV] [AllocModel] in
/-- **A word a frame misses.** -/
theorem word_keepG {d d' : DataMem} {lim : List (Nat × Nat × Nat)} {g a : BitVec 64} {o : Nat}
    (hf : SameOutside d d' fun q => ∃ p ∈ lim, g.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < g.toNat + p.2.2)
    (ha : a.toNat = g.toNat + o) (hn : g.toNat + o + 8 ≤ 2 ^ 64)
    (hd : lim.all (fun p => decide (p.2.2 ≤ o) || decide (o + 8 ≤ p.2.1)) = true) : word d' a = word d a :=
  hf.word fun j hj ⟨p, hp, h1, h2⟩ => by
    have := List.all_eq_true.mp hd p hp
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rw [toNat_add_ofNat _ _ (by omega), ha] at h1 h2
    omega

omit [XHostV] [AllocModel] in
/-- **`n` bytes of a region after a block**, as `wordN`. -/
theorem match_wordN [Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WF)
    {r o sz sz' n : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz) (hb : env.regions[r]? = some (b, sz'))
    (hle : o + n ≤ sz) (hn : n ≤ 8) : wordN d.dmem (b + BitVec.ofNat 64 o) n = (loadSym S.mem r o n).eval env := by
  have h := hm.read hwf hr hle hn
  rw [Env.base_eq hb] at h
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Region 0 (`G m`, 5456 bytes) is in the stack. -/
theorem stk_ofG {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => decide (p.2.2 ≤ 5456)) = true) (q : BitVec 64)
    (h : ∃ p ∈ lim, (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) : InStk K m q := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have := List.all_eq_true.mp hl p hp
  simp only [decide_eq_true_eq] at this
  obtain ⟨-, hG, -, -, h0, h8⟩ := geo hpre
  exact ⟨by omega, by omega⟩

/-- **The call frame through a one-region walk** below the saved registers. -/
theorem cf_keepG {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {st st1 : MachineState}
    {lim : List (Nat × Nat × Nat)} (hcf : CallFrame (mE m) (B m) (svWs m) st.data)
    (hf : SameOutside st.data.dmem st1.data.dmem
      (fun q => ∃ p ∈ lim, (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2))
    (hl : lim.all (fun p => decide (p.2.2 ≤ 5400)) = true) (hdf : st1.data.df = st.data.df)
    (hk : Kept st.data.dmem st1.data.dmem) : CallFrame (mE m) (B m) (svWs m) st1.data := by
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre
  refine hcf.keep hf (fun p hp j hj h => ?_) hdf hk
  obtain ⟨p', hp', h1, h2⟩ := h
  have := List.all_eq_true.mp hl p' hp'
  simp only [decide_eq_true_eq] at this
  simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), hB] at h1 h2
  omega

omit [XHostV] [AllocModel] in
/-- **A word a frame misses**, the frame by a numeric test. -/
theorem word_keepY {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) {a : BitVec 64}
    (hn : a.toNat + 8 ≤ 2 ^ 64) (hY : ∀ q, Y q → q.toNat < a.toNat ∨ a.toNat + 8 ≤ q.toNat) :
    word d' a = word d a :=
  hf.word fun j hj h => by
    have := hY _ h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- **The descriptors through a frame** missing frame 3336 to 3384. -/
theorem DescAt.keepY {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d d' : DataMem}
    {Y : BitVec 64 → Prop} (h : DescAt m d) (hf : SameOutside d d' Y)
    (hY : ∀ q, Y q → q.toNat < (G m).toNat + 3368 ∨ (G m).toNat + 3416 ≤ q.toNat) : DescAt m d' := by
  obtain ⟨-, hG, -, -, h0, h8⟩ := geo hpre
  have kw : ∀ o, 3336 ≤ o → o + 8 ≤ 3384 → word d' (at' (B m) o) = word d (at' (B m) o) := fun o h1 h2 =>
    word_keepY hf (by rw [atG hpre (by omega)]; omega) fun q hq => by have := hY q hq; rw [atG hpre (by omega)]; omega
  have kn : ∀ o, 3336 ≤ o → o + 8 ≤ 3384 → wordN d' (at' (B m) o) 4 = wordN d (at' (B m) o) 4 :=
    fun o h1 h2 =>
    hf.wordN fun i hi hq => by
      have := hY _ hq
      rw [atAdd, atG hpre (by omega)] at this
      omega
  exact ⟨by rw [kw _ (by decide) (by decide)]; exact h.p0, by rw [kw _ (by decide) (by decide)]; exact h.l0,
    by rw [kn _ (by decide) (by decide)]; exact h.q0, by rw [kw _ (by decide) (by decide)]; exact h.p1,
    by rw [kw _ (by decide) (by decide)]; exact h.l1, by rw [kn _ (by decide) (by decide)]; exact h.q1⟩

/-- **`field::mul`'s table at a cut**, from the image. -/
theorem ft_at {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {st : MachineState} (bd : Body K m st) :
    Mapped st.data.dmem FieldMul.tableAddr 16 ∧ word128 st.data.dmem FieldMul.tableAddr = gS := by
  obtain ⟨hM, hW⟩ := ImageFacts.fieldMul_table hpre.img
  have hro : RO K m FieldMul.tableAddr 16 := hpre.ro .ft trivial
  obtain ⟨-, rN, rS, rG, rP⟩ := hro
  obtain ⟨-, -, hS1, hS2, h0, h8⟩ := geo hpre
  have hSn : NoWrap (Stack K m).1 (Stack K m).2 := by unfold NoWrap; rw [hS1, hS2]; omega
  have hNW : ∀ i < 16, ¬Wr K m (FieldMul.tableAddr + BitVec.ofNat 64 i) := fun i hi hw => by
    rcases hw with h1 | h1 | h1 | h1 | h1 | h1
    · exact not_inRange_of_apart rP rN hpre.psN hi h1
    · exact not_inRange_of_apart rS rN hSn hi h1
    · exact not_inRange_of_apart rG rN base_nw hi h1
    · have := hM i hi; rw [h1] at this; exact absurd this (by decide)
    · exact (hpre.ftB _ (inRange_add rN hi)).2 h1
    · exact (hpre.ftB _ (inRange_add rN hi)).1 h1
  refine ⟨(mapped_mE hM fun i hi hx => ?_).of_kept bd.cf.kept, by rw [bd.fr.word128 hNW, hW]; rfl⟩
  have := hpre.ftB _ (inRange_add rN hi)
  exact hx.elim this.2 this.1

end

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem cOff_ge (s : Nat) : 304 ≤ cOff s ∧ cOff s ≤ 432 := by unfold cOff; split <;> omega

/-- **Coefficient `j` of stage `s`**, its two words in the frame. -/
theorem coef_at {C : Callees} {K : Nat} {m : MachineData} {ch : List V} {st : MachineState} {s j : Nat}
    (h : Fix155 C K m ch st) (hs : s < 2) (hj : j < 8) :
    pair (word st.data.dmem (at' (B m) (cOff s + 16 * j) + BitVec.ofNat 64 8))
      (word st.data.dmem (at' (B m) (cOff s + 16 * j))) = (csOf ch s).getD j 0 := by
  rw [← h.chAt, atAdd]
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · simp only [csOf, cOff, ite_true, esAt, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map,
      List.getElem?_range (show 8 + j < 16 by omega), Option.map_some, Option.getD_some, eAt]
    rw [atAdd, atAdd]
    congr 3 <;> omega
  · simp only [csOf, cOff, show (1 : Nat) ≠ 0 from by decide, ite_false, esAt, List.getD_eq_getElem?_getD,
      List.getElem?_take, List.getElem?_map, List.getElem?_range (show j < 16 by omega), Option.map_some,
      show j < 8 from hj, ite_true, Option.getD_some, eAt]
    rw [atAdd, atAdd]
    congr 3 <;> omega

end

theorem pairX (a b c d : BitVec 64) : pair (a ^^^ b) (c ^^^ d) = pair a c ^^^ pair b d := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [pair, BitVec.getLsbD_append, BitVec.getLsbD_xor]
  split <;> rfl

theorem esAt_len (d : DataMem) (p : BitVec 64) (n : Nat) : (esAt d p n).length = n := by
  simp only [esAt, List.length_map, List.length_range]

theorem csOf_len {ch : List V} (h : ch.length = 16) (s : Nat) : (csOf ch s).length = 8 := by
  unfold csOf; split <;> simp [h]

theorem cmp32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  show (low .W32 (BitVec.ofNat 64 a) == low .W32 (BitVec.ofNat 64 b)) = decide (a = b)
  by_cases h : a = b
  · subst h; simp
  · have hne : low .W32 (BitVec.ofNat 64 a) ≠ low .W32 (BitVec.ofNat 64 b) := fun e => by
      have := congrArg BitVec.toNat e
      rw [toNat_low, toNat_low, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show Width.W32.bits = 32 from rfl,
        Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact h this
    simp [h, hne]

theorem add16 (x : BitVec 64) (h : x.toNat + 16 < 2 ^ 64) : (BinOp.apply .add .W64 16#64 x).toNat = x.toNat + 16 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem flag_all : ∀ v : Fin 256,
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 v.val) 1#64) 0#64 = decide (v.val % 2 = 0) := by
  decide +kernel

/-- One byte loaded, the low byte of the word. -/
theorem wordN1_mod {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) :
    wordN d a 1 = BitVec.ofNat 64 ((word d a).toNat % 256) := by
  have h : word d a = BitVec.ofNat 64 (word d a).toNat := by simp
  have h1 := X86.Sym.loadInt_of_get? d a 1 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
    rw [hb]
    rfl
  have b0 := byteOf_word hm h (i := 0) (by decide)
  have u : ∀ x : Nat, (UInt8.ofNat x).toNat = x % 256 := fun x => by simp
  unfold wordN
  rw [h1, show List.range 1 = [0] from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [List.map_cons, List.map_nil, X86.Sym.ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast,
    Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, b0, u]
  omega

/-- **The flag test** of a word's low bit, through its low byte. -/
theorem flagW {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (wordN d a 1) 1#64) 0#64 = decide ((word d a).toNat % 2 = 0) := by
  rw [wordN1_mod hm]
  have := flag_all ⟨(word d a).toNat % 256, Nat.mod_lt _ (by decide)⟩
  simp only at this
  rw [this, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 256)]

/-- The low bit after `movb $1` into the low byte. -/
theorem merge1_odd (x : BitVec 64) : (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)).toNat % 2 = 1 := by
  have h := toNat_low .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1))
  have e : low .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)) = low .W8 (BitVec.ofNat 64 1) := by
    simp only [BinOp.apply, Gf2.low8_replaceLow]
  rw [e] at h
  change 1 = (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)).toNat % 256 at h
  omega

section
variable [XHostV] [AllocModel]

theorem Fix155.len {C : Callees} {K : Nat} {m : MachineData} {ch : List V} {st : MachineState}
    (h : Fix155 C K m ch st) : ch.length = 16 := by rw [← h.chAt, esAt_len]

/-- **`Fix155` through a step writing no memory.** -/
theorem Fix155.of_mem {C : Callees} {K : Nat} {m : MachineData} {ch : List V} {st st' : MachineState}
    (h : Fix155 C K m ch st) (hd : st'.data.dmem = st.data.dmem) (hsp : rspOf st'.data = rspOf st.data)
    (hdf : st'.data.df = st.data.df) (hbx : reg st'.data .rbx = reg st.data .rbx)
    (h14 : reg st'.data .r14 = reg st.data .r14) : Fix155 C K m ch st' :=
  ⟨Body.of_mem h.bd hd hsp hdf, by rw [hd]; exact h.cfg, by rw [hd]; exact h.clv, by rw [hd]; exact h.sep,
    by rw [hd]; exact h.chAt, hbx.trans h.rbx, h14.trans h.r14, by rw [hd]; exact h.cont, by rw [hd]; exact h.fw⟩

omit [XHostV] [AllocModel] in
/-- **`St155` through a step writing no memory.** -/
theorem St155.of_mem {m : MachineData} {w s : Nat} {st st' : MachineState} (h : St155 m w s st)
    (hd : st'.data.dmem = st.data.dmem) (h13 : reg st'.data .r13 = reg st.data .r13) : St155 m w s st' :=
  ⟨h.lt, h.ls, by rw [hd]; exact h.desc, by rw [hd]; exact h.w48, by rw [hd]; exact h.w56, by rw [hd]; exact h.w72,
    h13.trans h.r13⟩

end

/-! ## The basis element -/

/-- The turn's basis element as walk `w159` computes it from RCX (`shld`/`shlx`, then `cmov` on bit 6). -/
def b159 (c : BitVec 64) : V :=
  pair (if !(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 c (BitVec.ofNat 64 64)) (BitVec.ofNat 64 0)) then
      BinOp.apply .shl .W64 (BitVec.ofNat 64 1) c
    else TernOp.apply .shld .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) c)
    (if !(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 c (BitVec.ofNat 64 64)) (BitVec.ofNat 64 0)) then
      BitVec.ofNat 64 0 else BinOp.apply .shl .W64 (BitVec.ofNat 64 1) c)

theorem b159_all : ∀ w : Fin 128, b159 (BitVec.ofNat 64 w.val) = BitVec.ofNat 128 (2 ^ w.val) := by decide +kernel

theorem b159_eq {w : Nat} (hw : w < 128) : b159 (BitVec.ofNat 64 w) = BitVec.ofNat 128 (2 ^ w) :=
  b159_all ⟨w, hw⟩

end

end X86.Pilot.StackOpenHead
