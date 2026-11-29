module

public import X86.Pilot.MessageSteps

/-!
# The pool task of `constraints::message_joined`: an item's head, its tasks' range, its output

The read-only inputs as the walks read them (`ro_word`, `alias_ld`); from an item's head through `block` (`hstep`),
to the first task or past the item (`bstep`), and the output's store to the next item or the exit (`ostep`).
-/

namespace X86.Pilot.MessageSteps2

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps

@[expose] public section

/-- An alias of a loaded pointer: the word at offset `o` of region `r0` is region `r`'s base. -/
theorem alias_ld [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {r0 r : Nat} {B b : BitVec 64} {N n o : Nat} (h0 : R[r0]? = some (B, N)) (hmap : Mapped d.dmem B N)
    (ho : o + 8 ≤ N) (hr : R[r]? = some (b, n)) (hw : word d.dmem (B + BitVec.ofNat 64 o) = b) :
    (Sym.load r0 o 8).eval (Env.ofMachine d R vars ret) = (Env.ofMachine d R vars ret).base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hr, show (Sym.load r0 o 8).eval (Env.ofMachine d R vars ret) =
    (Env.ofMachine d R vars ret).load r0 o 8 from rfl, load_eq h0 hmap ho, hw]
  simp


theorem shl6 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem ofN_eq' {n : Nat} (hn : n < 2 ^ 64) (x : BitVec 64) : BitVec.ofNat 64 n = x ↔ n = x.toNat :=
  ⟨fun h => by rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn], fun h => by rw [h, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]⟩

theorem avoidL_sub {offs : List Nat} {lim : List (Nat × Nat)} (h : avoidL offs lim = true) {o : Nat} (ho : o ∈ offs) :
    avoidL [o] lim = true := by
  simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true]
  exact List.all_eq_true.mp h o ho

/-- A frame word a write misses. -/
theorem word_keepL {m : MachineData} (hg : (G m).toNat + 2144 ≤ 2 ^ 64) {d d' : DataMem} {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) {o : Nat} (hav : avoidL [o] lim = true) (ho : o + 8 ≤ 2144) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) := by
  have h := words_keepL hg (ws := [(o, word d (G m + BitVec.ofNat 64 o))]) (d' := d')
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; rfl) hf hav
    (by simp only [List.map, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]; omega)
  exact h _ (List.mem_singleton_self _)

/-- The sums' offsets. -/
def sumsO : List Nat := (List.range 6).map fun w => 384 + 8 * w

theorem sums_keep {m : MachineData} (hg : (G m).toNat + 2144 ≤ 2 ^ 64) {i k : Nat} {d d' : DataMem}
    (h : SumsAt m i k d) {lim : List (Nat × Nat)} (hf : SameOutside d d' (FrL m lim)) (hav : avoidL sumsO lim = true) :
    SumsAt m i k d' := fun e he c hc => by
  rw [word_keepL hg hf (avoidL_sub hav (List.mem_map.mpr ⟨2 * e + c, List.mem_range.mpr (by omega), by omega⟩))
    (by omega)]
  exact h e he c hc

section
variable [Host]

/-- A read-only input's word, as the entry had it. -/
theorem ro_word {m d : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) (hB : Bs m i d) {a : BitVec 64} {n : Nat}
    (hr : Ro m a n) {o : Nat} (ho : o + 8 ≤ n) : word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem
        (a + BitVec.ofNat 64 o) := by
  obtain ⟨_, -, -, -, -, h5⟩ := gp hpre
  have hk := hr.k
  have hO := hr.o
  have hn := hr.nw
  have o0 := hpre.oNw
  unfold Apart at hk hO
  unfold NoWrap at hn o0
  have h48 : 48 * (i - sOf m) ≤ 48 * (eOf m - sOf m) := by omega
  refine hB.frame.word fun j hj hx => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  rcases hx with hx | hx
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega

omit [Host] in
/-- A read-only input stays mapped. -/
theorem ro_map {m d : MachineData} {i : Nat} (hB : Bs m i d) {a : BitVec 64} {n : Nat} (hr : Ro m a n) :
    Mapped d.dmem a n := hr.map.of_kept hB.cf.kept

/-- A read-only input and the frame are apart. -/
theorem ro_apart {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hr : Ro m a n) : Apart (G m) 2144 a n := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have hk := hr.k
  unfold Apart at hk ⊢
  omega

/-- Through a callee that writes nothing. -/
theorem bs_eqd {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d d' : MachineData} (h : Bs m i d)
    (hd : d'.dmem = d.dmem) (hb : d'.regs.get64 .rbp = d.regs.get64 .rbp) (hdf : d'.df = d.df) : Bs m i d' :=
  bs_keep hpre hi h (lim := []) (fun p _ => by rw [hd]) rfl rfl hb hdf (by rw [hd]; exact fun _ h => h)

/-- **An item's head**: the sums zeroed, `block(i, n, blocks)`. -/
theorem hstep {k : Nat} (hp : Placed code k) (hbl : Spec (Labels.label blockL) Block.Pre Block.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} (st : MachineState) (hH : H22 k m i st) : Eventually (step1 Host.exe) (A34 k m i) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hi : i ≤ eOf m := Nat.le_of_lt hH.lt
  have hB := hH.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmN := ro_map hB hpre.nC
  have hmK := ro_map hB hpre.bC
  have aN := ro_apart hpre hpre.nC
  have aK := ro_apart hpre hpre.bC
  have aNK := hpre.nb
  let E := Env.ofMachine st.data [(G m, 2144), (cw m 8, 8), (cw m 16, 8)] (fun _ => 0) (Host.addrOf (k + 34)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmN, hpre.nC.nw⟩, ⟨hmK, hpre.bC.nw⟩, trivial⟩ (by simp [E, aN, aK, aNK])
  have hm : Match E SH st.data := by
    have h0 : Match E (init [2144, 8, 8] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl (hB.cst (280, cw m 8) (by simp [cstW]))
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl (hB.cst (272, cw m 16) (by simp [cstW]))
  ok_split wH_0 with hdi hsi hdx hsp hbp h296 hz hww hrg
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hB1 := bs_keep hpre hi hB hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf)
  have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wH.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 152 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 152)
  have hrsi : st1.data.regs.get64 .rsi = nW m := by
    have h0 := ro_word hpre hi hB hpre.nC (o := 0) (by decide)
    simp only [BitVec.add_zero] at h0
    rw [hm1.regs .rsi _ hsi, show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl, load_eq rfl hmN (by decide),
      BitVec.add_zero, h0]
    rfl
  have hrdx : st1.data.regs.get64 .rdx = bkW m := by
    have h0 := ro_word hpre hi hB hpre.bC (o := 0) (by decide)
    simp only [BitVec.add_zero] at h0
    rw [hm1.regs .rdx _ hdx, show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmK (by decide),
      BitVec.add_zero, h0]
    rfl
  have hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 i := (hm1.regs .rdi _ hdi).trans hH.rcx
  have hP : Block.Pre st1.data := by
    refine ⟨by rw [hrdx]; exact hpre.bk, ?_, ?_⟩
    · rw [hsp1]; exact (mapped_sub hmG hnG (by rw [g_add hpre (by decide)]; omega)
        (by rw [g_add hpre (by decide)]; omega)).of_kept (hm1.kept hwf)
    · unfold NoWrap; rw [hsp1, g_add hpre (by decide)]; omega
  refine CallFrame.step hB1.cf hpc1 hbl hP (X := fun _ => False) (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩)
    (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  have hB2 := bs_eqd hpre hi hB1 hd2 (hcs2 .rbp rfl) hsv2.2.2
  refine ⟨hpc2, hH.ge, hH.lt, hB2, by rw [rsp_back hsp1 hsp2], ?_, ?_, ?_, fun e he c hc => ?_⟩
  · rw [hax, hrsi, hrdi, hrdx]; rfl
  · rw [hdx2, hrsi, hrdi, hrdx]; rfl
  · rw [hd2, hw 296 (by decide), h296]; exact hH.rcx
  · rw [hd2, hw (384 + 16 * e + 8 * c) (by omega)]
    have := List.all_eq_true.mp hz (2 * e + c) (by simp; omega)
    rw [show 384 + 8 * (2 * e + c) = 384 + 16 * e + 8 * c by omega] at this
    rw [beq_iff_eq.mp this]
    rfl

/-- **Back from `block`**: the first task's head, or past the item when it has no tasks. -/
theorem bstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : A34 k m i st) : Eventually (step1 Host.exe) (fun st' => T52 k m i (loT m i) st' ∨ O467 k m i st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hi : i ≤ eOf m := Nat.le_of_lt hA.lt
  have hB := hA.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmS := ro_map hB hpre.svC
  have hmC := ro_map hB hpre.chC
  have hmV := ro_map hB hpre.vC
  have a1 := ro_apart hpre hpre.svC
  have a2 := ro_apart hpre hpre.chC
  have a3 := ro_apart hpre hpre.vC
  have a4 := hpre.sch
  have a5 := hpre.svv
  have a6 := hpre.chv
  let E := Env.ofMachine st.data [(G m, 2144), (svP m, 24), (sv m 0, 8), (sv m 8, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmS, hpre.svC.nw⟩, ⟨hmC, hpre.chC.nw⟩, ⟨hmV, hpre.vC.nw⟩, trivial⟩
    (by simp [E, a1, a2, a3, a4, a5, a6])
  have hsv : ∀ o, o + 8 ≤ 24 → word st.data.dmem (svP m + BitVec.ofNat 64 o) = sv m o :=
    fun o ho => ro_word hpre hi hB hpre.svC ho
  have hm : Match E SB st.data := by
    have h0 : Match E (init [2144, 24, 8, 8] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial
        trivial
    refine (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl (hB.cst (200, svP m) (by simp [cstW]))
    · exact alias_ld (r0 := 1) (r := 2) rfl hmS (by decide) rfl (hsv 0 (by decide))
    · exact alias_ld (r0 := 1) (r := 3) rfl hmS (by decide) rfl (hsv 8 (by decide))
  have hl2 : (Sym.load 2 0 8).eval E = chunkW m := by
    have h0 := ro_word hpre hi hB hpre.chC (o := 0) (by decide)
    simp only [BitVec.add_zero] at h0
    rw [show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmC (by decide), BitVec.add_zero, h0]
    rfl
  have hl3 : (Sym.load 3 0 8).eval E = vecW m := by
    have h0 := ro_word hpre hi hB hpre.vC (o := 0) (by decide)
    simp only [BitVec.add_zero] at h0
    rw [show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl, load_eq rfl hmV (by decide), BitVec.add_zero, h0]
    rfl
  have hlt : ∀ b : Bool, cB.eval E = b → (b = true ↔ hiT m i ≤ loT m i) := by
    intro b hb
    simp only [cB, SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rax).eval E = _ from hA.rax, show (Sym.reg .rdx).eval E = _ from hA.rdx]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp wB hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split wB_0 with hsp hbp h328 hww hrg
    have hle := (hlt _ hc1.1).mp rfl
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hB1 := bs_keep hpre hi hB hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df
      (hm1.kept hwf)
    refine ⟨hpc1, hA.ge, hA.lt, hB1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), ?_, ?_⟩
    · rw [word_keepL (by omega) hf1 (by decide) (by decide)]; exact hA.w296
    · rw [show hiT m i - loT m i = 0 by omega]
      exact sums_keep (by omega) hA.sums hf1 (by decide)
  · ok_split wB_1 with hsp hbp hax h328 h320 h312 h304 h208 hww hrg
    have hlo : loT m i < hiT m i := by
      have := hlt _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hB1 := bs_keep hpre hi hB hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df
      (hm1.kept hwf)
    have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wB.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 2144) (by rw [hrg]; rfl) rfl ho
    have hrax : st1.data.regs.get64 .rax = BitVec.ofNat 64 (loT m i) := (hm1.regs .rax _ hax).trans (hA.rax.trans
        (toN _))
    refine ⟨hpc1, ⟨hA.ge, hA.lt, hB1, Nat.le_refl _, hlo, fun p hp => ?_, ?_, ?_⟩,
      (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), hrax⟩
    · simp only [itW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · dsimp only
        rw [word_keepL (by omega) hf1 (by decide) (by decide)]; exact hA.w296
      · dsimp only
        rw [hw 328 (by decide), h328]; exact hA.rdx
      · dsimp only
        rw [hw 304 (by decide), h304]; show BinOp.apply .shl .W64 _ (BitVec.ofNat 64 6) = _; rw [hl2, shl6]
      · dsimp only
        rw [hw 312 (by decide), h312]; exact hl3
      · dsimp only
        rw [hw 320 (by decide), h320]; exact hl2
    · rw [hw 208 (by decide), h208]
      show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .rax) _) (BitVec.ofNat 64 6) = _
      rw [hl2, shl6, hA.rax, toN (loW m i)]
      rfl
    · rw [Nat.sub_self]
      exact sums_keep (by omega) hA.sums hf1 (by decide)

/-- **What every point keeps, past slot `i`'s store**: the frame's writes and slot `i`'s, its words the item's sums. -/
theorem bs_out {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) {d d' : MachineData}
    (h : Bs m i d) {lim : List (Nat × Nat)}
    (hf : SameOutside d.dmem d'.dmem (fun p => FrL m lim p ∨ InRange (outE m i) 48 p)) (hin : inFr lim = true)
    (hav : avoidL [288, 264, 280, 272, 200] lim = true)
    (hout : ∀ e < 3, ∀ c < 2, word d'.dmem (outE m i + BitVec.ofNat 64 (16 * e + 8 * c)) = outV m i e c)
    (hb : d'.regs.get64 .rbp = d.regs.get64 .rbp) (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) :
    Bs m (i + 1) d' := by
  obtain ⟨_, g1, g2, g3, g4, g5⟩ := gp hpre
  have oK := hpre.oK
  have o0 := hpre.oNw
  unfold Apart at oK
  unfold NoWrap at o0
  have hO := out_nat hpre h1 h2 (o := 0) (by decide)
  rw [BitVec.add_zero] at hO
  have hie : 48 * (i - sOf m) + 48 ≤ 48 * (eOf m - sOf m) := by omega
  have notO : ∀ p : BitVec 64, (T m).toNat ≤ p.toNat → p.toNat < (T m).toNat + 2232 → ¬InRange (outE m i) 48 p := by
    intro p hp1 hp2 hx
    rw [inRange_iff (by omega), hO] at hx
    omega
  refine ⟨h.cf.keep hf (fun p hp j hj hx => ?_) hdf hk, fun p hp => ?_, fun i' hi1 hi2 e he c hc => ?_,
    (h.frame.trans hf).mono fun p hp => ?_, hb.trans h.rbp⟩
  · have := ws_le p hp
    have ha : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (SA m).toNat + p.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx
    · have := inFr_mem hin hx
      omega
    · exact notO _ (by omega) (by omega) hx
  · have hp' : p ∈ cstW m := hp
    simp only [cstW, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hp8 : p.1 + 8 ≤ 2144 ∧ p.1 ∈ [288, 264, 280, 272, 200] := by
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    have hav' := avoidL_sub hav hp8.2
    refine (hf.word fun j hj hx => ?_).trans (h.cst p hp')
    have ha : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (G m).toNat + p.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with ⟨q, hq, hq1, hq2⟩ | hx
    · have := List.all_eq_true.mp (List.all_eq_true.mp hav' p.1 (List.mem_singleton_self _)) q hq
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      omega
    · exact notO _ (by omega) (by omega) hx
  · rcases Nat.lt_or_ge i' i with hlt | hge
    · rw [hf.word fun j hj hx => ?_]
      · exact h.done i' hi1 hlt e he c hc
      have ha := out_nat hpre hi1 (by omega) (o := 16 * e + 8 * c + j) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx
      · exact out_notT hpre hi1 (by omega) (o := 16 * e + 8 * c + j) (by omega) (frL_T hpre hin hx)
      · rw [inRange_iff (by omega), ha, hO] at hx
        have : 48 * (i' - sOf m) + 48 ≤ 48 * (i - sOf m) := by omega
        omega
    · obtain rfl : i' = i := by omega
      exact hout e he c hc
  · rcases hp with (hp | hp) | hp | hp
    · refine .inl ?_
      rw [inRange_iff (by omega)] at hp ⊢
      omega
    · exact .inr hp
    · exact .inr (frL_T hpre hin hp)
    · refine .inl ?_
      rw [inRange_iff (by omega)] at hp ⊢
      rw [hO] at hp
      omega

omit [Host] in
/-- The output's address, as the binary computes it. -/
theorem oA_val (x i : BitVec 64) :
    BinOp.apply .add .W64 x (BinOp.apply .shl .W64 (BinOp.apply .add .W64 i (BinOp.apply .mul .W64 i
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = x + BitVec.ofNat 64 (48 * i.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Width.bits]
  omega

/-- **The item's output**: its sums to slot `i`; the next item's head, or past the range. -/
theorem ostep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hO : O467 k m i st) : Eventually (step1 Host.exe) (fun st' => H22 k m (i + 1) st' ∨ X483 k m st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hO.bs
  have h1 := hO.ge
  have h2 := hO.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have oK := hpre.oK
  have o0 := hpre.oNw
  unfold Apart at oK
  unfold NoWrap at o0
  have hOn := out_nat hpre h1 h2 (o := 0) (by decide)
  rw [BitVec.add_zero] at hOn
  have hie : 48 * (i - sOf m) + 48 ≤ 48 * (eOf m - sOf m) := by omega
  have hmO : Mapped st.data.dmem (outE m i) 48 :=
    (mapped_sub hpre.oMap hpre.oNw (by omega) (by omega)).of_kept hB.cf.kept
  have hnO : NoWrap (outE m i) 48 := by unfold NoWrap; omega
  have a1 : Apart (G m) 2144 (outE m i) 48 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 2144), (outE m i, 48)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmO, hnO⟩, trivial⟩ (by simp [E, a1])
  have hld : ∀ o, o + 8 ≤ 2144 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have h64 : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hi64 : i < 2 ^ 64 := by unfold eOf at h2; omega
  have hm : Match E SO st.data := by
    have h0 : Match E (init [2144, 48] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hO.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    rw [Env.base_eq (b := outE m i) (n := 48) rfl]
    show BinOp.apply .add .W64 ((Sym.load 0 264 8).eval E) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
      ((Sym.load 0 296 8).eval E) (BinOp.apply .mul .W64 ((Sym.load 0 296 8).eval E) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 4)) = _
    rw [hld 264 (by decide), hld 296 (by decide), hO.w296, hB.cst (264, outP m) (by simp [cstW]),
      oA_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
    simp [outE]
  have hcond : ∀ b : Bool, cO.eval E = b → (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [cO, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [← hb, show E.load 0 296 8 = _ from hld 296 (by decide), show E.load 0 288 8 = _ from hld 288 (by decide),
      hO.w296, hB.cst (288, m.regs.get64 .rdx) (by simp [cstW]), ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro hne heq
      exact hne (by rw [heq]; exact (toN _).symm)
    · intro hne heq
      exact hne (by rw [(ofN_eq' (by unfold eOf at h2; omega) _).mp heq]; rfl)
  ok_split wO_0 with hcx hsp hbp hst hww hrg
  have after : ∀ st1 : MachineState, Match E wO.S0 st1.data → Bs m (i + 1) st1.data := by
    intro st1 hm1
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun p => FrL m [(1344, 1392)] p ∨ InRange (outE m i) 48 p) :=
      (hm1.sameOutside_within hwf hww).mono fun q ⟨p, hp, b', sz', hbq, hq1, hq2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ⟨(1344, 1392), List.mem_singleton_self _, hq1, hq2⟩
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          refine .inr ?_
          rw [inRange_iff (by omega)]
          simp only at hq1 hq2
          omega
    refine bs_out hpre h1 h2 hB hf1 (by decide) (by decide) (fun e he c hc => ?_) (hm1.regs .rbp _ (beq_iff_eq.mp hbp))
      hm1.df (hm1.kept hwf)
    rw [hm1.word hwf (r := 1) (o := 16 * e + 8 * c) (sz := 48) (by rw [hrg]; rfl) rfl (by omega)]
    have := List.all_eq_true.mp hst (2 * e + c) (by simp; omega)
    rw [show 8 * (2 * e + c) = 16 * e + 8 * c by omega] at this
    rw [beq_iff_eq.mp this, show (Sym.load 0 (384 + (16 * e + 8 * c)) 8).eval E = _ from hld _ (by omega),
      show 384 + (16 * e + 8 * c) = 384 + 16 * e + 8 * c by omega]
    exact hO.sums e he c hc
  refine walk_then hp wO hwf (by walk_ret) hO.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hne := (hcond _ hc1.1).mp rfl
    refine ⟨hpc1, by omega, by omega, after st1 hm1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), ?_⟩
    rw [hm1.regs .rcx _ hcx]
    show BinOp.apply .add .W64 ((Sym.load 0 296 8).eval E) (BitVec.ofNat 64 1) = _
    rw [hld 296 (by decide), hO.w296]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  · have he : i + 1 = eOf m := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hB1 := after st1 hm1
    rw [he] at hB1
    exact ⟨hpc1, hB1.cf, hB1.done, hB1.frame, hB1.rbp⟩

end

end

end X86.Pilot.MessageSteps2
