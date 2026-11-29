module

public import X86.Pilot.MessageSteps2
public import X86.Sym.ByteChain

/-!
# The pool task of `constraints::message_joined`: a task's head and its vectors' range

From a task's head through `memset` (`tstep`), to its first vector or past it when it has none (`mstep`).
-/

namespace X86.Pilot.MessageSteps3

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2

@[expose] public section

/-- A word of zero bytes is zero. -/
theorem word_zero {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8)
    (hz : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) : word d a = 0 := by
  rw [word_eq hm, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide),
    hz 4 (by decide), hz 5 (by decide), hz 6 (by decide), hz 7 (by decide), Option.getD_some]
  rfl

theorem zero_of_bytesOf {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some 0 := by
  intro i hi
  have e := congrArg (fun l => l[i]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_replicate, hi,
    ↓reduceIte, Option.some.injEq] at e
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
  rw [hb] at e ⊢
  simp only [Option.getD_some] at e
  rw [e]

theorem minA (x y : BitVec 64) : (if x.ult y = true then x else y) = BitVec.ofNat 64 (min x.toNat y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  simp only [BitVec.ult, decide_eq_true_eq]
  split <;> rename_i h <;> rw [Nat.mod_eq_of_lt (by have := x.isLt; have := y.isLt; omega)] <;> omega

theorem shr1 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x.toNat / 2) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  simp only [Width.bits] at *
  omega

/-- The accumulators' offsets. -/
def accO : List Nat := (List.range 96).map fun w => 1344 + 8 * w

theorem accOff_lt {el c q : Nat} (he : el < 8) (hc : c < 2) (hq : q < 2) : accOff el c q + 8 ≤ 256 := by
  unfold accOff
  omega

theorem accO_mem {e el c q : Nat} (he : e < 3) (hel : el < 8) (hc : c < 2) (hq : q < 2) :
    1344 + 256 * e + accOff el c q ∈ accO := by
  refine List.mem_map.mpr ⟨32 * e + 8 * (el / 2) + 4 * c + 2 * (el % 2) + q, List.mem_range.mpr ?_, ?_⟩
  · have := accOff_lt hel hc hq
    omega
  · unfold accOff
    omega

theorem acc_keep {m : MachineData} (hg : (G m).toNat + 2144 ≤ 2 ^ 64) {t : Nat} {n : Nat → Nat} {d d' : DataMem}
    (h : AccAt m t n d) {lim : List (Nat × Nat)} (hf : SameOutside d d' (FrL m lim)) (hav : avoidL accO lim = true) :
    AccAt m t n d' := fun e he el hel c hc q hq => by
  have := accOff_lt hel hc hq
  rw [word_keepL hg hf (avoidL_sub hav (accO_mem he hel hc hq)) (by omega)]
  exact h e he el hel c hc q hq

theorem avoidL_mono {offs offs' : List Nat} {lim : List (Nat × Nat)} (h : avoidL offs lim = true)
    (hs : ∀ o ∈ offs', o ∈ offs) : avoidL offs' lim = true :=
  List.all_eq_true.mpr fun o ho => List.all_eq_true.mp h o (hs o ho)

/-- The words a task keeps: the constants, the item's, `64 chunk t`, the sums. -/
def tkO : List Nat := [288, 264, 280, 272, 200, 296, 328, 304, 312, 320, 208] ++ sumsO

section
variable [Host]

/-- The words a callee's or a walk's frame misses: the pushes and the return address. -/
theorem ws_notFr {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat)} (hin : inFr lim = true) :
    ∀ p ∈ ws m, ∀ j < 8, ¬FrL m lim (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  intro p hp j hj hx
  have := ws_le p hp
  have hm := inFr_mem hin hx
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hm
  omega

/-- **What a task keeps**, through frame writes that miss its words. -/
theorem tkb_keep {m : MachineData} (hpre : Pre m) {i t : Nat} {d d' : MachineData} (h : TkB m i t d)
    {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim)) (hin : inFr lim = true)
    (hav : avoidL tkO lim = true) (hb : d'.regs.get64 .rbp = d.regs.get64 .rbp) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) : TkB m i t d' := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  refine ⟨h.ge, h.lt, bs_keep hpre (Nat.le_of_lt h.lt) h.bs hf hin (avoidL_mono hav (by decide)) hb hdf hk,
    h.t1, h.t2, words_keepL (by omega) h.it hf
    (by rw [show (itW m i).map Prod.fst = [296, 328, 304, 312, 320] from rfl]; exact avoidL_mono hav (by decide))
    (by simp [itW]), ?_,
    sums_keep (by omega) h.sums hf (avoidL_mono hav (by decide))⟩
  rw [word_keepL (by omega) hf (avoidL_mono hav (by decide)) (by decide)]
  exact h.w208

/-- **A task's head**: the accumulators zeroed by `memset`. -/
theorem tstep {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) {i t : Nat} (st : MachineState) (hT : T52 k m i t st) :
    Eventually (step1 Host.exe) (M59 k m i t) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hT.tk
  obtain ⟨hwf, hm⟩ := envF hpre hK.bs.cf.kept hT.rsp (Host.addrOf (k + 59)).toBitVec
  ok_split wT_0 with hdi hsi hdx hbx hsp hbp hww hrg
  refine walk_then hp wT hwf (by walk_ret) hT.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hK1 := tkb_keep hpre hK hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 152 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 152)
  have hdi1 : Memset.dst st1.data = G m + BitVec.ofNat 64 1344 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 1344)
  have hk1 : Kept m.dmem st1.data.dmem := hK1.bs.cf.kept
  have hz1 : Memset.zone st1.data = G m + BitVec.ofNat 64 112 := by
    unfold Memset.zone
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, g_add hpre (by decide), g_add hpre (by decide), BitVec.toNat_ofNat]
    omega
  have hlen : Memset.len st1.data = 768 := by
    unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  have hbyte : Memset.byte st1.data = 0 := by
    unfold Memset.byte; rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi]
    show byteOf (BitVec.ofNat 64 0) 0 = 0
    decide
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  have hd := frame_part hmG hnG (Kept.refl _) (o := 1344) (n := 768) (by decide) (by decide)
  have hzz := frame_part hmG hnG (Kept.refl _) (o := 112) (n := 48) (by decide) (by decide)
  have hP : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen, hdi1]; exact hd.1
    · rw [hlen, hdi1]; exact hd.2
    · rw [hz1]; exact hzz.1
    · rw [hz1]; exact hzz.2
    · rw [hlen, hdi1, hz1]; exact frame_apart hnG (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hsp1, g_add hpre (by decide)]; omega
    · exact hm1.df.trans (hK.bs.cf.df.trans hpre.df)
  have hX : ∀ p, (InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p) →
      FrL m [(1344, 2112), (112, 152)] p := by
    rintro p (h | h)
    · rw [hlen, hdi1] at h
      exact frL_mono (by simp) (frL_of_inRange (by omega) (by decide) h)
    · rw [hz1] at h
      exact frL_mono (by simp) (frL_of_inRange (by omega) (by decide) h)
  refine CallFrame.step hK1.bs.cf hpc1 hms hP (X := FrL m [(1344, 2112), (112, 152)])
    (fun d' hq => ⟨hq.2.2.1.mono hX, hq.2.2.2⟩) (ws_notFr hpre (by decide)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hbytes, -, hf2', hsv2⟩ := hq
  have hf2 := hf2'.mono hX
  have hK2 := tkb_keep hpre hK1 hf2 (by decide) (by decide) (hcs2 .rbp rfl) hsv2.2.2 hsv2.2.1
  refine ⟨hpc2, hK2, by rw [rsp_back hsp1 hsp2], (hcs2 .rbx rfl).trans ((hm1.regs .rbx _ hbx).trans hT.rax), ?_⟩
  intro e he el hel c hc q hq
  rw [hlen, hdi1, hbyte] at hbytes
  have hz := zero_of_bytesOf hbytes (hd.1.of_kept hsv2.2.1)
  have := accOff_lt hel hc hq
  rw [show G m + BitVec.ofNat 64 (1344 + 256 * e + accOff el c q) =
    G m + BitVec.ofNat 64 1344 + BitVec.ofNat 64 (256 * e + accOff el c q) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]]
  refine (word_zero ((hd.1.of_kept hsv2.2.1).shift (by omega)) fun j hj => ?_).trans rfl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hz _ (by omega)

omit [Host] in
/-- `64 + width (64 b)`, the vector's row offset as the binary computes it. -/
theorem r240_val (w b : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 64) (BinOp.apply .mul .W64 (BitVec.ofNat 64 w)
    (BitVec.ofNat 64 (64 * b))) = BitVec.ofNat 64 (64 * (w * b) + 64) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.mod_mul_mod, Nat.mul_mod_mod,
    Nat.add_mod_mod, Nat.mod_add_mod]
  rw [show w * (64 * b) = 64 * (w * b) from Nat.mul_left_comm _ _ _, Nat.add_comm]

/-- **Back from `memset`**: the task's first vector's head, or past the task when it has none. -/
theorem mstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t : Nat} (st : MachineState)
    (hM : M59 k m i t st) :
    Eventually (step1 Host.exe) (fun st' => B90 k m i t (bS m t) st' ∨ S402 k m i t st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hM.tk
  have hi : i ≤ eOf m := Nat.le_of_lt hK.lt
  have hB := hK.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmS := ro_map hB hpre.svC
  have hmF := ro_map hB hpre.fC
  have hmW := ro_map hB hpre.wC
  have a1 := ro_apart hpre hpre.svC
  have a2 := ro_apart hpre hpre.fC
  have a3 := ro_apart hpre hpre.wC
  have a4 := hpre.svf
  have a5 := hpre.svw
  have a6 := hpre.fwd
  let E := Env.ofMachine st.data [(G m, 2144), (svP m, 24), (fP m, 72), (fw m 0, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmS, hpre.svC.nw⟩, ⟨hmF, hpre.fC.nw⟩, ⟨hmW, hpre.wC.nw⟩, trivial⟩
    (by simp [E, a1, a2, a3, a4, a5, a6])
  have hm : Match E SM st.data := by
    have h0 : Match E (init [2144, 24, 72, 8] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial
        trivial
    refine (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl (hB.cst (200, svP m) (by simp [cstW]))
    · exact alias_ld (r0 := 1) (r := 2) rfl hmS (by decide) rfl (ro_word hpre hi hB hpre.svC (o := 16) (by decide))
    · exact alias_ld (r0 := 2) (r := 3) rfl hmF (by decide) rfl (ro_word hpre hi hB hpre.fC (o := 0) (by decide))
  have hld : ∀ o, o + 8 ≤ 2144 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hl3 : (Sym.load 3 0 8).eval E = widthW m := by
    have h0 := ro_word hpre hi hB hpre.wC (o := 0) (by decide)
    simp only [BitVec.add_zero] at h0
    rw [show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl, load_eq rfl hmW (by decide), BitVec.add_zero, h0]
    rfl
  have hl216 : (Sym.load 2 16 8).eval E = fw m 16 :=
    (load_eq (r := 2) rfl hmF (by decide)).trans (ro_word hpre hi hB hpre.fC (o := 16) (by decide))
  have hl116 : (Sym.load 1 16 8).eval E = fP m :=
    (load_eq (r := 1) rfl hmS (by decide)).trans (ro_word hpre hi hB hpre.svC (o := 16) (by decide))
  have h320 : (Sym.load 0 320 8).eval E = chunkW m := (hld 320 (by decide)).trans (hK.it (320, chunkW m)
      (by simp [itW]))
  have h312 : (Sym.load 0 312 8).eval E = vecW m := (hld 312 (by decide)).trans (hK.it (312, vecW m) (by simp [itW]))
  have hrbx : (Sym.reg .rbx).eval E = BitVec.ofNat 64 t := hM.rbx
  have hbs : bsS.eval E = BitVec.ofNat 64 (bS m t) := by
    show BinOp.apply .mul .W64 _ _ = _
    rw [h320, hrbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.mul_comm, bS, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hend : endS.eval E = BitVec.ofNat 64 (bE m t) := by
    have hc1 : c1S.eval E = BitVec.ofNat 64 (t + 1) * chunkW m := by
      show BinOp.apply .mul .W64 _ (BinOp.apply .add .W64 _ _) = _
      rw [h320, hrbx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.mul_comm, show (Sym.lit 1).eval E = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    show (if CmpOp.apply .ult .W64 _ _ = true then _ else _) = _
    rw [h312, hc1]
    simp only [CmpOp.apply, low_W64]
    rw [minA]
    rfl
  have hcond : ∀ b : Bool, cM.eval E = b → (b = true ↔ bE m t ≤ bS m t) := by
    intro b hb
    simp only [cM, SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, hbs, hend]
    have h1 : bE m t < 2 ^ 64 := by unfold bE; have := (vecW m).isLt; unfold vecs; omega
    have h2 : bS m t < 2 ^ 64 := (BitVec.ofNat 64 t * chunkW m).isLt
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt h2]
  have hacc : ∀ (st1 : MachineState) (lim : List (Nat × Nat)), SameOutside st.data.dmem st1.data.dmem (FrL m lim) →
      avoidL accO lim = true → AccAt m t (fun _ => 0) st1.data.dmem :=
    fun st1 lim hf hav => acc_keep (by omega) hM.acc hf hav
  refine walk_then hp wM hwf (by walk_ret) hM.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split wM_0 with hsp hbp h360 h336 hww hrg
    have hle := (hcond _ hc1.1).mp rfl
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hK1 := tkb_keep hpre hK hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df
      (hm1.kept hwf)
    have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wM.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 2144) (by rw [hrg]; rfl) rfl ho
    refine ⟨hpc1, hK1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), fun p hp => ?_, ?_⟩
    · simp only [tkW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hK1.w208
      · dsimp only
        rw [hw 336 (by decide), h336]
        show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) _ = _
        rw [hM.rbx]
        simp only [BinOp.apply, low_W64, ext_W64]
        exact (BitVec.ofNat_add t 1).symm
      · dsimp only
        rw [hw 360 (by decide), h360, hend]
    · rw [show bE m t - bS m t = 0 by omega]
      exact hacc st1 _ hf1 (by decide)
  · ok_split wM_1 with hsp hbp hcx hdi h360 h336 h192 h344 h240 h248 h352 h216 hww hrg
    have hlt : bS m t < bE m t := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hK1 := tkb_keep hpre hK hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df
      (hm1.kept hwf)
    have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wM.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 2144) (by rw [hrg]; rfl) rfl ho
    refine ⟨hpc1, ⟨hK1, Nat.le_refl _, hlt, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩,
      (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), (hm1.regs .rcx _ hcx).trans hbs,
      (hm1.regs .rdi _ hdi).trans hl3, ?_⟩
    · simp only [tkW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hK1.w208
      · dsimp only
        rw [hw 336 (by decide), h336]
        show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) _ = _
        rw [hM.rbx]
        simp only [BinOp.apply, low_W64, ext_W64]
        exact (BitVec.ofNat_add t 1).symm
      · dsimp only
        rw [hw 360 (by decide), h360, hend]
    · simp only [wkW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · dsimp only; rw [hw 192 (by decide), h192]; exact hl3
      · dsimp only; rw [hw 344 (by decide), h344]
        show BinOp.apply .shl .W64 _ (BitVec.ofNat 64 6) = _
        rw [hl3, shl6]; rfl
      · dsimp only; rw [hw 248 (by decide), h248]
        show BinOp.apply .shr .W64 _ (BitVec.ofNat 64 1) = _
        rw [hl3, shr1]; rfl
      · dsimp only; rw [hw 352 (by decide), h352]; exact hl216
      · dsimp only; rw [hw 216 (by decide), h216]; exact hl116
    · simp only [w240, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only
      rw [hw 240 (by decide), h240]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (BinOp.apply .mul .W64 _ _) = _
      rw [hl3, hld 208 (by decide), hK.w208, toN (widthW m), r240_val]
      rfl
    · rw [Nat.sub_self]
      exact hacc st1 _ hf1 (by decide)

end

end

end X86.Pilot.MessageSteps3
