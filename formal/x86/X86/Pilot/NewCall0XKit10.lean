module

public import X86.Pilot.NewCall0XKit4
public import X86.Pilot.STKAt
public import X86.Pilot.XmssTh
public import X86.Pilot.ImageFacts

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's `th` calls

`th_call`: from a walk (writing the frame away from `XB`'s words and the hints' header) to a call of `th(out, pp, tw,
payload)`, the output, the tweak and the payload in the frame, the public parameter the tuple's: back at the return
with `XB`, the hints, the callee-saved registers, the frame outside the output kept, and the output `thB` of the
parameter, the tweak's address and the payload (`th_bytes`). `cB_eval`: the path's select test as the index's bit.
-/

namespace X86.Pilot.NewCall0XKit10

open X86 X86.Sym X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.HasherModel
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)

@[expose] public section

/-! ## Bytes -/

theorem bytes8 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) : bytesOf d a 8 = lo8 (word d a) :=
  List.map_congr_left fun t ht => by rw [get?_of_word hm (List.mem_range.mp ht)]; rfl

theorem bytesOf_add (d : DataMem) (a : BitVec 64) (x y : Nat) :
    bytesOf d a (x + y) = bytesOf d a x ++ bytesOf d (a + BitVec.ofNat 64 x) y := by
  simp only [bytesOf, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, BitVec.add_assoc, BitVec.ofNat_add]

/-- **`th`'s output**: the two lanes as words are `thB` of the input. -/
theorem th_bytes {d : DataMem} {a : BitVec 64} {inp : List UInt8} (hm : Mapped d a 16)
    (h0 : word d a = (lane (keccak256L inp) 0).toBitVec)
    (h1 : word d (a + BitVec.ofNat 64 8) = (lane (keccak256L inp) 1).toBitVec) : bytesOf d a 16 = thB inp := by
  have hm8 : Mapped d (a + BitVec.ofNat 64 8) 8 := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm (8 + j) (by omega)
  rw [show 16 = 8 + 8 from rfl, bytesOf_add, bytes8 (fun j hj => hm j (by omega)), bytes8 hm8, h0, h1]
  rfl

theorem rcImg : ((X86.Code.image.find rcL).map fun p => usizes p.1) = some 192 := by decide +kernel

/-! ## The select's test -/

theorem and_pow_zero (j e : Nat) : (2 ^ j &&& e = 0) ↔ e / 2 ^ j % 2 = 0 := by
  constructor
  · intro h
    have h' : Nat.testBit (2 ^ j &&& e) j = Nat.testBit 0 j := by rw [h]
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.true_and, Nat.zero_testBit,
      Nat.testBit_eq_decide_div_mod_eq] at h'
    simp only [decide_eq_false_iff_not] at h'
    omega
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hij : j = i
    · subst hij
      simp only [decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, h]
      decide
    · simp only [hij, decide_false, Bool.false_and]

/-- **The path's select test** at level `lv`: bit `lv - 1` of the index clear. -/
theorem cB_eval (lv e : Nat) (h1 : 1 ≤ lv) (h2 : lv ≤ 16) (he : e < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
      (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 lv) (BitVec.ofNat 64 18446744073709551615))))
      (BitVec.ofNat 64 e)) (BitVec.ofNat 64 0) = decide ((e >>> (lv - 1)) % 2 = 0) := by
  have ha : BinOp.apply .add .W64 (BitVec.ofNat 64 lv) (BitVec.ofNat 64 18446744073709551615) =
      BitVec.ofNat 64 (lv - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, lv = j + 1 := ⟨lv - 1, by omega⟩
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, Nat.add_sub_cancel]
    rw [BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + BitVec.ofNat 64 18446744073709551615 = 0#64 from rfl, BitVec.add_zero]
  have hj : lv - 1 < 16 := by omega
  have ht : UnOp.apply .trunc .W32 (BitVec.ofNat 64 (lv - 1)) = BitVec.ofNat 64 (lv - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := lv - 1) (by omega_only [hj]), Nat.mod_eq_of_lt (a := lv - 1) (by omega_only [hj]),
      Nat.mod_eq_of_lt (a := lv - 1) (by omega_only [hj])]
  have hs : shiftCount .W64 (BitVec.ofNat 64 (lv - 1)) = lv - 1 := by
    simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_eq_of_lt (a := lv - 1) (by omega_only [hj]), Nat.mod_eq_of_lt (a := lv - 1) (by omega_only [hj]),
      Nat.mod_eq_of_lt (a := lv - 1) (by omega_only [hj])]
  rw [ha, ht]
  simp only [CmpOp.apply, BinOp.apply, hs]
  rw [Nat.shiftRight_eq_div_pow]
  have hp : 2 ^ (lv - 1) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_iff, ← and_pow_zero, ← BitVec.toNat_inj]
  simp only [ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat]
  have h64 : 2 ^ (lv - 1) < 2 ^ 64 := by omega_only [hp]
  have he64 : e < 2 ^ 64 := by omega_only [he]
  have hand : 2 ^ (lv - 1) &&& e < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left hp
  rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 64 = 1 from rfl, Nat.one_shiftLeft, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h64,
    Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt he64, Nat.mod_eq_of_lt he,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hand (by decide)), Nat.mod_eq_of_lt hand]

/-! ## A call of `th` -/

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- A walk's ranges miss the hints' header (`hat_walk`'s check). -/
def hdLim (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => decide (q.2.2 ≤ 3392) && (decide (q.2.2 ≤ 192) || decide (216 ≤ q.2.1))

/-- **A `th` call** from a walk's leaf: the output at frame `oo`, the tweak at `ot`, `n` bytes of payload at `op`. -/
theorem th_call {k ret : Nat} {env : Env}
    (hth : Spec (Labels.label X86.Code.F.Hash_th_f3ef5305.sym) XmssTh.Pre XmssTh.Post) (hpre : Pre m) (hx : PX m)
    (h0 : NewCall0XComp.M0 m i d0) {st st1 : MachineState} (hB : XB m i d0 st) {hs : List Strm}
    (hH : HAt d0 st.data.dmem (SP m + BitVec.ofNat 64 176) hs) {lim : List (Nat × Nat × Nat)}
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hl : xbLim lim = true) (hh : hdLim lim = true) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8)
    {oo ot op n : Nat} (hoo : 200 ≤ oo) (hoo' : oo + 32 ≤ 832) (hot : ot + 10 ≤ 3376) (hop : op + n < 3376)
    (hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 oo) (hrsi : reg st1.data .rsi = xT m i + BitVec.ofNat 64 16)
    (hrdx : reg st1.data .rdx = SP m + BitVec.ofNat 64 ot) (hrcx : reg st1.data .rcx = SP m + BitVec.ofNat 64 op)
    (hr8 : reg st1.data .r8 = BitVec.ofNat 64 n)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Hash_th_f3ef5305.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → XB m i d0 st2 →
      HAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 176) hs →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ o, 16 ≤ o → o < 3392 → (o < 16 + oo ∨ 32 + oo ≤ o) →
        st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st1.data.dmem.get? (R m + BitVec.ofNat 64 o)) →
      bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 oo) 16 =
        thB (ppB m.dmem (xT m i) ++ HashHasher.addrB st1.data ++
          bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 op) n) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hso : ∀ o, o + 16 < 3392 → (SP m + BitVec.ofNat 64 o).toNat = (R m).toNat + (16 + o) :=
    fun o ho => by rw [sp_r]; exact r_off hpre (by omega)
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 :=
      fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hF : inF lim = true := List.all_eq_true.mpr fun q hq => by
    have := hl' q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨this.1, this.2.1⟩
  have hF1 : (XmssTh.F st1.data).toNat = (R m).toNat + 8 - 1296 := by
    unfold XmssTh.F
    rw [hsp1, toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
  have kG := hpre.kG
  unfold Apart at kG
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk hpre hf1 hF
  have H1 := hat_walk hpre hB hH hf1 hh hlv1
  have hi := hB.rng
  obtain ⟨tM, tN, tZ, -, -⟩ := hx.tM i hi.1 hi.2
  have tN' := tN
  unfold NoWrap at tN'
  unfold Apart at tZ
  have hxo : (xT m i + BitVec.ofNat 64 16).toNat = (xT m i).toNat + 16 := toNat_add_ofNat _ _ (by omega_only [tN'])
  have hfr1 : Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq => by
    rcases hq with hq | ⟨p, hp, h1, h2⟩
    · exact hq
    · exact .inl (r_in_Z hpre (by omega_only [h1]) (by have := (hl' p hp).2.1; omega_only [h2, this]))
  have hrcZ : Apart (tbl rcL) 192 (Z m) (stack + KS + 8) :=
    ADEqT.apart_img rcImg (by decide) (by decide) hx.imgA (r := (Z m, stack + KS + 8))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hpre.kNw
      (by show 0 < stack + KS + 8; omega_only [hK])
  unfold Apart at hrcZ
  have hout : XmssTh.outOf st1.data = SP m + BitVec.ofNat 64 oo := hrdi
  have hpp : HashHasher.ppOf st1.data = xT m i + BitVec.ofNat 64 16 := hrsi
  have htw : HashHasher.twOf st1.data = SP m + BitVec.ofNat 64 ot := hrdx
  have hpl : XmssTh.plOf st1.data = SP m + BitVec.ofNat 64 op := hrcx
  have hn64 : n < 2 ^ 64 := by omega_only [hop]
  have hpn : XmssTh.plLen st1.data = n := by
    unfold XmssTh.plLen
    rw [show st1.data.regs.get64 .r8 = BitVec.ofNat 64 n from hr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hoN := hso oo (by omega_only [hoo'])
  have htN := hso ot (by omega_only [hot])
  have hpN : (SP m + BitVec.ofNat 64 op).toNat = (R m).toNat + (16 + op) := by
    rw [sp_r]; exact r_off hpre (by omega_only [hop])
  have hfr : ∀ {b : BitVec 64} {o : Nat}, b.toNat = (R m).toNat + o → o ≤ 3392 →
      Mapped st1.data.dmem b (3392 - o) ∧ NoWrap b (3392 - o) := fun hb ho =>
    part_ok hpre.kMap hpre.kNw hkm1 (by rw [hb]; omega_only [g0, g2, g3, hK])
      (by rw [hb]; omega_only [g0, g2, g3, hK, ho])
  have hsub : ∀ {b : BitVec 64} {N n' : Nat}, Mapped st1.data.dmem b N ∧ NoWrap b N → n' ≤ N →
      Mapped st1.data.dmem b n' ∧ NoWrap b n' := fun h hn =>
    ⟨fun j hj => h.1 j (by omega), by have := h.2; unfold NoWrap at this ⊢; omega⟩
  have hpre1 : XmssTh.Pre st1.data := by
    refine ⟨by rw [hsp1, hR8]; omega_only [g0, g3, hK], ?_, ?_, by rw [hsp1, hR8]; omega_only [g5],
      hdf1.trans (hB.cf.df.trans hpre.df), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      name_st hx hfr1 h0 rcImg (by decide) (ImageFacts.keccakF_tables hx.img).1 rcBytes_length, hx.rcN, ?_⟩
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hF1]; omega_only [g0, g2, g3, hK])
        (by rw [hF1]; omega_only [g0, g2, g3, hK])).1
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hF1]; omega_only [g0, g2, g3, hK])
        (by rw [hF1]; omega_only [g0, g2, g3, hK])).2
    · rw [hout]; exact (hsub (hfr hoN (by omega_only [hoo'])) (by omega_only [hoo'])).1
    · rw [hout]; exact (hsub (hfr hoN (by omega_only [hoo'])) (by omega_only [hoo'])).2
    · rw [hout]; unfold Apart; rw [hoN, hF1]; omega_only [g0, g3, hK]
    · rw [hpp]; exact (part_ok tM tN hkm1 (by rw [hxo]; omega_only []) (by rw [hxo]; omega_only [])).1
    · rw [hpp, hxo]; omega_only [tN']
    · rw [hpp]; unfold Apart; rw [hxo, hF1]; omega_only [tZ, g0, g2, g3, hK]
    · rw [htw]; exact (hsub (hfr htN (by omega_only [hot])) (by omega_only [hot])).1
    · rw [htw]; exact (hsub (hfr htN (by omega_only [hot])) (by omega_only [hot])).2
    · rw [htw]; unfold Apart; rw [htN, hF1]; omega_only [g0, g3, hK]
    · rw [hpl, hpn]; exact (hsub (hfr hpN (by omega_only [hop])) (by omega_only [hop])).1
    · rw [hpl, hpn, hpN]; omega_only [hop, g0, g3, g6, hK]
    · rw [hpl, hpn]; unfold Apart; rw [hpN, hF1]; omega_only [g0, g3, hK]
    · unfold Apart; rw [hF1]; omega_only [hrcZ, g0, g2, g3, hK]
  refine call_leaf hpc hth hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hw0, hw8, hf2, hcs, hk2, hdf2⟩ := hQ
  rw [hout] at hw0 hw8 hf2
  have hoNW : NoWrap (SP m + BitVec.ofNat 64 oo) 16 := by unfold NoWrap; rw [hoN]; omega_only [g0, g6, hoo']
  have hFNW : NoWrap (XmssTh.F st1.data) 1296 := by unfold NoWrap; rw [hF1]; omega_only [g0, g3, g6, hK]
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  -- The changes: the walk's (frame), the output (frame), the callee's stack (the window below the frame).
  have hfm : ∀ q, (R m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (d0.get? q).isSome :=
    fun q h1 h2 => STKAt.mapped_in (z_d0 hpre hB) (r_in_Z hpre h1 h2)
  have hY2 : ∀ q, (InRange (SP m + BitVec.ofNat 64 oo) 16 q ∨ InRange (XmssTh.F st1.data) 1296 q) →
      InRange (Z m) (stack + KS + 8) q ∧ q.toNat < (R m).toNat + 832 ∧
        (q.toNat < (R m).toNat + 192 ∨ (R m).toNat + 216 ≤ q.toNat) := fun q hq => by
    rcases hq with hq | hq
    · rw [inRange_iff hoNW, hoN] at hq
      exact ⟨r_in_Z hpre (by omega_only [hq]) (by omega_only [hq, hoo']), by omega_only [hq, hoo'],
        .inr (by omega_only [hq, hoo])⟩
    · rw [inRange_iff hFNW, hF1] at hq
      exact ⟨by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK], by omega_only [hq, g0, g3, hK],
        .inl (by omega_only [hq, g0, g3, hK])⟩
  have hlv2 : live st2.data.dmem = live st1.data.dmem := live_congr fun j hj => hf2 _ fun hq => by
    obtain ⟨hz, -, -⟩ := hY2 _ hq
    rw [inRange_iff g4, toNat_add_ofNat _ _ (by omega_only [hbnw, hj])] at hz
    omega_only [hz, kG, hj]
  have hB2 : XB m i d0 st2 := by
    refine xb_move hpre hB (hf1.trans hf2) (fun q hq => ?_) (fun q hq => ?_) (hk01.trans hk2)
      (hdf2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) (fun q _ => by rw [hlv2, hlv1])
    · rcases hq with ⟨p, hp, h1, h2⟩ | hq
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by have := (hl' p hp).2.1; omega_only [h2, this]))
      · exact .inl (hY2 q hq).1
    · intro o' ho'
      have h832 : 832 ≤ o' := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rcases hq with ⟨p, hp, h1, h2⟩ | hq
      · rcases (hl' p hp).2.2 o' ho' with h | h
        · exact .inl (by omega_only [h2, h])
        · exact .inr (by omega_only [h1, h])
      · exact .inl (by have := (hY2 q hq).2.1; omega_only [this, h832])
  have H2 : HAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 176) hs := by
    refine hat_move H1 hf2 (fun k hk hq => ?_) (fun q hq => ?_) fun q _ => by rw [hlv2]
    · have := (hY2 _ hq).2.2
      rw [sp_add, r_off hpre (by omega_only [hk])] at this
      omega_only [this, hk]
    · exact STKAt.mapped_in (z_d0 hpre hB) (hY2 q hq).1
  have hkf : ∀ o, 16 ≤ o → o < 3392 → (o < 16 + oo ∨ 32 + oo ≤ o) →
      st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st1.data.dmem.get? (R m + BitVec.ofNat 64 o) :=
    fun o h16 h3 hh' => hf2 _ fun hq => by
      have hq' : (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := r_off hpre h3
      rcases hq with hq | hq
      · rw [inRange_iff hoNW, hoN, hq'] at hq
        omega_only [hq, hh']
      · rw [inRange_iff hFNW, hF1, hq'] at hq
        omega_only [hq, h16, g0, g3, hK]
  have hm2 : Mapped st2.data.dmem (SP m + BitVec.ofNat 64 oo) 16 :=
    fun j hj => hk2 _ ((hsub (hfr hoN (by omega_only [hoo'])) (by omega_only [hoo'])).1 j hj)
  have hthb := th_bytes hm2 hw0 hw8
  have hppB : HashHasher.ppB st1.data = ppB m.dmem (xT m i) := by
    unfold HashHasher.ppB ppB bytesOf
    rw [hpp]
    refine List.map_congr_left fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      tup_st hpre hx hi hfr1 h0 (by have := List.mem_range.mp hj; omega_only [this])]
  have hinp : XmssTh.inp st1.data = ppB m.dmem (xT m i) ++ HashHasher.addrB st1.data ++
      bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 op) n := by
    unfold XmssTh.inp
    rw [hppB, hpl, hpn]
  rw [hinp] at hthb
  exact cont st2 hpc2 hB2 H2 hcs hkf hthb

end

end X86.Pilot.NewCall0XKit10
