module

public import X86.Pilot.NC28Steps4
public import X86.Pilot.Memset

/-!
# `Dense::table`'s pool task (`New_call_28`): the weights' rows and the accumulators zeroed

From back from the second lane through the weights' rows (their range checks refuted by `rowW`) and `memset` of the
accumulators (`mstep`).
-/

namespace X86.Pilot.NC28Steps5

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

theorem mulB (c s : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (c * s) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

theorem subB {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), show 2 ^ 64 - b + a = (a - b) + 2 ^ 64 by omega, Nat.add_mod_right]

theorem eqN {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- A weights' row check passes: `len < l * stride` and `len - l * stride < stride` fail. -/
theorem wchk {c s n : Nat} (hs : s < 2 ^ 64) (hn : n < 2 ^ 64) (h : (c + 1) * s ≤ n) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BinOp.apply .mul .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 s)) =
      false ∧
    (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 s) (BinOp.apply .sub .W64 (BitVec.ofNat 64 n)
        (BinOp.apply .mul .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 s))) &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 s) (BinOp.apply .sub .W64 (BitVec.ofNat 64 n)
        (BinOp.apply .mul .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 s)))) = false := by
  have h2 : (c + 1) * s = c * s + s := Nat.succ_mul c s
  have hcs : c * s ≤ n := by omega
  rw [mulB, subB hn hcs]
  simp only [CmpOp.apply, low_W64, ult_ofNat hn (show c * s < 2 ^ 64 by omega),
    ult_ofNat hs (show n - c * s < 2 ^ 64 by omega), eqN hs (show n - c * s < 2 ^ 64 by omega)]
  refine ⟨decide_eq_false (by omega), ?_⟩
  rcases Nat.lt_or_eq_of_le (show s ≤ n - c * s by omega) with h3 | h3
  · simp [h3]
  · simp [← h3]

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

/-- The second lane's pointer survives the weights' rows. -/
theorem wR2_w272 : (match wR2 with
    | some [_, _, _, _, l4] => loadSym l4.S.mem 0 272 8 == .load 0 272 8
    | _ => false) = true := by decide +kernel

section
variable [Host]

/-- The caller's words miss a frame walk's ranges. -/
theorem ws_notF {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (hin : limIn lim 0 3712 = true) :
    ∀ p ∈ ws m, ∀ j < 8, ¬limF m lim (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  intro p hp j hj hx
  have hx' := limI hin _ hx
  unfold inF at hx'
  have hp8 : p.1 + 8 ≤ 56 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hx'
  omega

/-- Two callee frame windows, as a walk's ranges. -/
theorem inR2 {m : MachineData} (hpre : Pre m) {a1 n1 a2 n2 : Nat} (h1 : a1 + n1 ≤ 3712) (h2 : a2 + n2 ≤ 3712)
    {p : BitVec 64} (hp : InRange (G m + BitVec.ofNat 64 a1) n1 p ∨ InRange (G m + BitVec.ofNat 64 a2) n2 p) :
    limF m [(0, a1, a1 + n1), (0, a2, a2 + n2)] p := by
  rcases hp with hp | hp
  · obtain ⟨q, hq, hx⟩ := inR_limF hpre h1 hp
    exact ⟨q, by simp only [List.mem_singleton] at hq; simp [hq], hx⟩
  · obtain ⟨q, hq, hx⟩ := inR_limF hpre h2 hp
    exact ⟨q, by simp only [List.mem_singleton] at hq; simp [hq], hx⟩

/-- **The weights' rows and the accumulators zeroed.** -/
theorem mstep {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState) (hR : R74 k m b t st) :
    Eventually (step1 Host.exe) (M99 k m b t) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hR.iv
  have hT := hV.it
  have hB := hT.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have hk := hB.fx.cf.kept
  have htN := tN hpre hB.lt hT.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmM := hpre.mMap.of_kept hk
  have hmV := hpre.vMap.of_kept hk
  have hmL := hpre.sMap.of_kept hk
  have nM := hpre.mNw
  have nV := hpre.vNw
  have nL := hpre.sNw
  have aM := hpre.mK
  have aV := hpre.vK
  have aL := hpre.sK
  have aMV := hpre.mv
  have aML := hpre.ms
  have aVL := hpre.vs
  unfold NoWrap at hnG hnS nM nV nL
  unfold Apart at aM aV aL aMV aML aVL
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (mP m, 40), (wvP m, 24), (lsP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 99)).toBitVec
  have hwf : E.WF := by env_auto
  have hmw : ∀ o, o + 8 ≤ 40 →
      word st.data.dmem (mP m + BitVec.ofNat 64 o) = word m.dmem (mP m + BitVec.ofNat 64 o) :=
    fun o ho => rdW hpre hb hB.dn.frame hpre.mNw hpre.mK hpre.mO ho
  have hvw : ∀ o, o + 8 ≤ 24 → (Sym.load 3 o 8).eval E = word m.dmem (wvP m + BitVec.ofNat 64 o) := fun o ho => by
    rw [show (Sym.load 3 o 8).eval E = E.load 3 o 8 from rfl, load_eq rfl hmV ho]
    exact rdW hpre hb hB.dn.frame hpre.vNw hpre.vK hpre.vO ho
  have hls : (Sym.load 4 0 8).eval E = BitVec.ofNat 64 (ls m) := by
    rw [show (Sym.load 4 0 8).eval E = E.load 4 0 8 from rfl, load_eq rfl hmL (by decide)]
    have h0 := rdW hpre hb hB.dn.frame hpre.sNw hpre.sK hpre.sO (o := 0) (by decide)
    rw [add0] at h0 ⊢
    exact h0.trans (toN _)
  have hm : Match E SR2 st.data := by
    have h0 : Match E (init [3712, 56, 40, 24, 8] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hR.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine (((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias
      ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := mP m) (n := 40) rfl]
      show st.data.regs.get64 .r12 = _
      rw [hR.r12]
      simp
    · exact alias_ld (r0 := 2) (r := 3) rfl hmM (by decide) rfl (hmw 16 (by decide))
    · exact alias_ld (r0 := 2) (r := 4) rfl hmM (by decide) rfl (hmw 24 (by decide))
  have hwn : (Sym.load 3 16 8).eval E = BitVec.ofNat 64 (wN m) := (hvw 16 (by decide)).trans (toN _)
  have h15 : (Sym.reg .r15).eval E = BitVec.ofNat 64 (2 * mm m t) := hR.r15
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (2 * mm m t + 1) := hR.r13
  have hsl : ls m < 2 ^ 64 := (word m.dmem (lsP m)).isLt
  have hwl : wN m < 2 ^ 64 := (word m.dmem (wvP m + BitVec.ofNat 64 16)).isLt
  have hrw : (2 * mm m t + 2) * ls m ≤ wN m := hpre.rowW t htN
  have k15 := wchk hsl hwl (c := 2 * mm m t) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hrw)
  have k13 := wchk hsl hwl (c := 2 * mm m t + 1) hrw
  have hcw1 : ∀ r : Reg64, (Sym.reg r).eval E = BitVec.ofNat 64 (2 * mm m t) ∨
      (Sym.reg r).eval E = BitVec.ofNat 64 (2 * mm m t + 1) → (cw1 r).eval E = false ∧ (cw2 r).eval E = false := by
    intro r hr
    show CmpOp.apply .ult .W64 ((Sym.load 3 16 8).eval E) (BinOp.apply .mul .W64 ((Sym.reg r).eval E)
      ((Sym.load 4 0 8).eval E)) = false ∧ (!CmpOp.apply .ult .W64 ((Sym.load 4 0 8).eval E)
      (BinOp.apply .sub .W64 ((Sym.load 3 16 8).eval E) (BinOp.apply .mul .W64 ((Sym.reg r).eval E)
      ((Sym.load 4 0 8).eval E))) && !CmpOp.apply .eq .W64 ((Sym.load 4 0 8).eval E)
      (BinOp.apply .sub .W64 ((Sym.load 3 16 8).eval E) (BinOp.apply .mul .W64 ((Sym.reg r).eval E)
      ((Sym.load 4 0 8).eval E)))) = false
    rw [hwn, hls]
    rcases hr with hr | hr
    · rw [hr]; exact k15
    · rw [hr]; exact k13
  have c15 := hcw1 .r15 (.inl h15)
  have c13 := hcw1 .r13 (.inr h13)
  have hw := wR2_ok
  split at hw
  rotate_left
  · exact absurd hw Bool.false_ne_true
  rename_i l0 l1 l2 l3 l4 heq
  ok_split hw with s0 s1 s2 s3 q0 q1 q2 q3 s4 hc hdi hsi hdx h12 h15' h13' hkp s264 s280 s256 hww hrg
  refine walk_then hp heq hwf ⟨by show Stop.RetOk E k l0.stop; rw [s0]; trivial,
    by show Stop.RetOk E k l1.stop; rw [s1]; trivial, by show Stop.RetOk E k l2.stop; rw [s2]; trivial,
    by show Stop.RetOk E k l3.stop; rw [s3]; trivial, by show Stop.RetOk E k l4.stop; rw [s4]; rfl, trivial⟩ hR.pc hm
    ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc0, _⟩ => ?_,
      fun _ ⟨_, hc0, _⟩ => ?_,
      fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · rw [q0] at hc0; exact absurd hc0.1 (by show ¬(cw1 .r15).eval E = true; rw [c15.1]; decide)
  · rw [q1] at hc0; exact absurd hc0.1 (by show ¬(cw2 .r15).eval E = true; rw [c15.2]; decide)
  · rw [q2] at hc0; exact absurd hc0.1 (by show ¬(cw1 .r13).eval E = true; rw [c13.1]; decide)
  · rw [q3] at hc0; exact absurd hc0.1 (by show ¬(cw2 .r13).eval E = true; rw [c13.2]; decide)
  rw [s4] at hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hV1 := iv_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hV (by decide) (by decide)
  have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym l4.S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have h272 : loadSym l4.S.mem 0 272 8 = .load 0 272 8 := by
    have := wR2_w272
    rw [heq] at this
    exact beq_iff_eq.mp this
  have hR1 : Rw m b t st1 := ⟨hV1,
    by rw [hw1 272 (by decide), h272]; exact (load_eq rfl hmG (by decide)).trans hR.w272,
    by rw [hw1 264 (by decide), s264]; exact hR.rax,
    by rw [hw1 280 (by decide), s280]; exact hR.rdx, by rw [hw1 256 (by decide), s256]; exact hls⟩
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hk1 : Kept m.dmem st1.data.dmem := hV1.it.bk.fx.cf.kept
  have hdi1 : Memset.dst st1.data = G m + BitVec.ofNat 64 2656 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 2656)
  have hz1 : Memset.zone st1.data = G m + BitVec.ofNat 64 80 := by
    unfold Memset.zone
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, g_add hpre (by decide), g_add hpre (by decide), BitVec.toNat_ofNat]
    omega
  have hlen : Memset.len st1.data = 1024 := by
    unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  have hbyte : Memset.byte st1.data = 0 := by
    unfold Memset.byte; rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi]
    show byteOf (BitVec.ofNat 64 0) 0 = 0
    decide
  obtain ⟨hmG1, hnG1⟩ := mapG hpre hk1
  have hd := frame_part hmG1 hnG1 (Kept.refl _) (o := 2656) (n := 1024) (by decide) (by decide)
  have hzz := frame_part hmG1 hnG1 (Kept.refl _) (o := 80) (n := 48) (by decide) (by decide)
  have hP : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen, hdi1]; exact hd.1
    · rw [hlen, hdi1]; exact hd.2
    · rw [hz1]; exact hzz.1
    · rw [hz1]; exact hzz.2
    · rw [hlen, hdi1, hz1]; exact frame_apart hnG1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hsp1, g_add hpre (by decide)]; omega
    · exact hm1.df.trans (hB.fx.cf.df.trans hpre.df)
  have hX : ∀ p, (InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p) →
      limF m [(0, 2656, 3680), (0, 80, 120)] p := by
    intro p h
    rw [hlen, hdi1, hz1] at h
    exact inR2 hpre (by decide) (by decide) h
  refine CallFrame.step hR1.iv.it.bk.fx.cf hpc1 hms hP (X := limF m [(0, 2656, 3680), (0, 80, 120)])
    (fun d' hq => ⟨hq.2.2.1.mono hX, hq.2.2.2⟩) (ws_notF hpre (by decide))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hbytes, -, hf2', hsv2⟩ := hq
  have hf2 := hf2'.mono hX
  refine ⟨hpc2, by rw [rsp_back hsp1 hsp2], ?_, ?_, ?_, ?_, ?_,
    rw_keep hpre hf2 (by decide) (hcs2 .rbp rfl) hsv2.2.2 hsv2.2.1 hR1 (by decide) (by decide) (by decide), ?_⟩
  · rw [hcs2 .rbx rfl, kp_reg hm1 hkp (by simp)]; exact hR.rbx
  · rw [hcs2 .r12 rfl, hm1.regs .r12 _ h12]
    show BinOp.apply .mul .W64 ((Sym.reg .r15).eval E) ((Sym.load 4 0 8).eval E) = _
    rw [h15, hls, mulB]
  · rw [hcs2 .r13 rfl, hm1.regs .r13 _ h13']; exact hvw 8 (by decide)
  · rw [hcs2 .r14 rfl, kp_reg hm1 hkp (by simp)]; exact hR.r14
  · rw [hcs2 .r15 rfl, hm1.regs .r15 _ h15']
    show BinOp.apply .mul .W64 ((Sym.reg .r13).eval E) ((Sym.load 4 0 8).eval E) = _
    rw [h13, hls, mulB]
  · intro i hi e he cc hcc h hh
    simp only [Nat.not_lt_zero, ↓reduceIte]
    rw [hlen, hdi1, hbyte] at hbytes
    have ho : 256 * i + accOff e cc h + 8 ≤ 1024 := by unfold accOff; omega
    unfold fw
    rw [show G m + BitVec.ofNat 64 (2656 + 256 * i + accOff e cc h) =
      G m + BitVec.ofNat 64 2656 + BitVec.ofNat 64 (256 * i + accOff e cc h) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]]
    exact (word_zero_of hbytes (hd.1.of_kept hsv2.2.1) ho).trans rfl

end

end

end X86.Pilot.NC28Steps5
