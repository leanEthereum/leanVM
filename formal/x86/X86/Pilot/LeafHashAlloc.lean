module

public import X86.Pilot.LeafHashExit

/-!
# `LeafHasher::hash`: the entry and `vec![0u8; n * image]`

The entry walk (the length assert, refuted from the precondition) to `from_elem_global`'s call, its contract with the
block it returns, and the state back at directive 24 (`AtV`): the vector in the frame, the block zero.
-/

namespace X86.Pilot.LeafHash

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ZeroedKit X86.Pilot.LeafHashWalks
  X86.Code.F.Hash_d0f4fd82 X86.Cfg

@[expose] public section

def feL : Label := "_RINvNtCsaWpKMZoDXGk_5alloc3vec16from_elem_globalhECs7AEUeLLfiuW_10stable_pcs"

theorem shl_nat (x : BitVec 64) {k : Nat} (hs : shiftCount .W64 (BitVec.ofNat 64 k) = k) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 k)).toNat = x.toNat * 2 ^ k % 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64, hs, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem mul_nat (x y : BitVec 64) : (BinOp.apply .mul .W64 x y).toNat = x.toNat * y.toNat % 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul]

section
variable [AllocModel] [XHostV]

/-- A part of the stack below the return address: mapped in any memory keeping the entry's, apart from the registry. -/
theorem kpart {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {a : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 3152) ≤ a.toNat) (h2 : a.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped d a n ∧ NoWrap a n ∧ Apart a n base size := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have kG := hpre.kG
  unfold Apart at kG
  obtain ⟨hm, hn⟩ := part_ok hpre.kMap hpre.kNw hk (b := a) (n := n) (by omega) (by omega)
  exact ⟨hm, hn, by unfold Apart; omega⟩

/-- Back from `from_elem` at directive 24: the vector at 56 in the frame, `self` at 48. -/
structure AtV (k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 24)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = nOf m
  r12 : st.data.regs.get64 .r12 = rwOf m
  r13 : st.data.regs.get64 .r13 = word m.dmem (sfOf m + BitVec.ofNat 64 200)
  r14 : st.data.regs.get64 .r14 = otOf m
  r15 : (st.data.regs.get64 .r15).toNat = 8 * (nwOf m).toNat
  rbp : st.data.regs.get64 .rbp = word m.dmem (sfOf m + BitVec.ofNat 64 208)
  cf : CallFrame m (B m) (ws m) st.data
  vw : WordsAt st.data.dmem (B m) [(48, sfOf m), (56, BitVec.ofNat 64 (lenL m)), (64, p),
    (72, BitVec.ofNat 64 (lenL m))]
  blk : Blk m p st.data.dmem
  zero : ∀ i < lenL m, st.data.dmem.get? (p + BitVec.ofNat 64 i) = some 0
  fr : SameOutside m.dmem st.data.dmem (Fr m p)

/-- The length assert holds: `8 w = row_bytes * n`, both below `2 ^ 63`. -/
theorem assert_ok {m : MachineData} (hpre : Pre m) :
    CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (nwOf m) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (word m.dmem (sfOf m + BitVec.ofNat 64 200)) (nOf m)) = true := by
  have e := hpre.eq
  have l := hpre.l63
  have r := hpre.rbI
  have : rbOf m.dmem (sfOf m) * (nOf m).toNat ≤ imOf m.dmem (sfOf m) * (nOf m).toNat := Nat.mul_le_mul_right _ r
  rw [eqN, shl_nat _ rfl, mul_nat]
  unfold rbOf at e this
  simp only [decide_eq_true_eq]
  omega

/-- **The entry and `from_elem`**: the state at directive 24. -/
theorem allocStep {k : Nat} (hp : Placed code k)
    (hfe : Spec (Labels.label feL) FromElemU8.Pre FromElemU8.Post) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => ∃ p, AtV k m p st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have s1 := hpre.sNw
  have sK := hpre.sK
  unfold NoWrap at s1 fn
  unfold Apart at sK
  have hL63 : lenL m < 2 ^ 63 := by have := hpre.l63; unfold lenL; omega
  let E := Env.ofMachine m [(B m, 136), (sfOf m, 216)] (fun _ => 0) (Host.addrOf (k + 24)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fm, by unfold NoWrap; omega⟩, ⟨hpre.sMap, hpre.sNw⟩, trivial⟩
    (List.pairwise_pair.mpr (show Apart (B m) 136 (sfOf m) 216 by unfold Apart; omega))
  have hm : Match E SE m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((b128 m).symm.trans (eval_ptr (sz := 136) rfl 128).symm), (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have h200 : E.load 1 200 8 = word m.dmem (sfOf m + BitVec.ofNat 64 200) := load_eq (r := 1) rfl hpre.sMap (by decide)
  have h208 : E.load 1 208 8 = word m.dmem (sfOf m + BitVec.ofNat 64 208) := load_eq (r := 1) rfl hpre.sMap (by decide)
  ok_split wE_ok with sp1 bx1 si1 di1 bp1 r121 r131 r141 r151 ra1 w48 w80 w88 w96 w104 w112 w120 ww1 rg1
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h : (!CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (nwOf m) (BitVec.ofNat 64 3))
        (BinOp.apply .mul .W64 (E.load 1 200 8) (nOf m))) = true := hc.1
    rw [h200, assert_ok hpre] at h
    exact absurd h (by decide)
  -- The call: `from_elem(B + 56, n * image)`.
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = B m := by
    exact (reg_of hm1 sp1).trans ((eval_ptr (sz := 136) rfl 0).trans (BitVec.add_zero _))
  have hdi1 : st1.data.regs.get64 .rdi = B m + BitVec.ofNat 64 56 := by
    exact (reg_of hm1 di1).trans (eval_ptr (sz := 136) rfl 56)
  have hsi1 : (st1.data.regs.get64 .rsi).toNat = lenL m := by
    rw [reg_of hm1 si1]
    show (BinOp.apply .mul .W64 (E.load 1 208 8) (nOf m)).toNat = _
    rw [mul_nat, h208]
    exact Nat.mod_eq_of_lt (by have := hL63; unfold lenL imOf at this; omega)
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (B m) 128) :=
    (frR hm1 hwf ww1 (r := 0) rfl (by decide)).mono fun q h => by
      obtain ⟨g, hg, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rw [inRange_iff (by omega)]
      rcases hg with rfl | rfl | rfl <;> simp at h1 h2 <;> omega
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    ⟨fun q hq => by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hm1.word hwf (r := 0) (sz' := 136) (by rw [rg1]; rfl) rfl (by simp), w80]; rfl
      · rw [hm1.word hwf (r := 0) (sz' := 136) (by rw [rg1]; rfl) rfl (by simp), w88]; rfl
      · rw [hm1.word hwf (r := 0) (sz' := 136) (by rw [rg1]; rfl) rfl (by simp), w96]; rfl
      · rw [hm1.word hwf (r := 0) (sz' := 136) (by rw [rg1]; rfl) rfl (by simp), w104]; rfl
      · rw [hm1.word hwf (r := 0) (sz' := 136) (by rw [rg1]; rfl) rfl (by simp), w112]; rfl
      · rw [hm1.word hwf (r := 0) (sz' := 136) (by rw [rg1]; rfl) rfl (by simp), w120]; rfl
      · rw [hf1.word fun i hi h => by rw [inRange_iff (by omega), b128, toNat_add_ofNat _ _ (by omega)] at h; omega,
          b128],
      hm1.df, hk1⟩
  have h48 : word st1.data.dmem (B m + BitVec.ofNat 64 48) = sfOf m := by
    rw [hm1.word hwf (r := 0) (sz' := 136) (by rw [rg1]; rfl) rfl (by decide), w48]
    exact (eval_ptr (sz := 216) rfl 0).trans (BitVec.add_zero _)
  -- `from_elem`'s precondition: its frame, the allocator's window and red zone below.
  have hWZ : (WZ 32 st1.data).toNat = (rspOf m).toNat - 128 - (stack + 64) := by
    unfold WZ; rw [hsp1, toNat_below (by rw [g1]; omega), g1]
  have hZZ : (ZZ 32 st1.data).toNat = (rspOf m).toNat - 128 - 104 := by
    unfold ZZ; rw [hsp1, toNat_below (by rw [g1]; omega), g1]
  obtain ⟨wM, wN, wG⟩ := kpart hpre hk1 (a := WZ 32 st1.data) (n := stack + 72) (by omega) (by omega)
  obtain ⟨zM, zN, zG⟩ := kpart hpre hk1 (a := ZZ 32 st1.data) (n := 48) (by omega) (by omega)
  have h56n : (B m + BitVec.ofNat 64 56).toNat = (rspOf m).toNat - 72 := by
    rw [toNat_add_ofNat _ _ (by omega), g1]; omega
  obtain ⟨oM, oN, oG⟩ := kpart hpre hk1 (a := B m + BitVec.ofNat 64 56) (n := 24) (by omega) (by omega)
  have hP : FromElemU8.Pre st1.data := by
    refine ⟨⟨by rw [hsp1, g1]; omega, by rw [hsp1, g1]; omega, by rw [hsp1, g1]; have := hpre.al; omega,
      wM, wN, wG, zM, zN, zG, hm1.df.trans hpre.df⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [FromElemU8.nOf, FromElemU8.outOf, reg, hsi1, hdi1]
    · omega
    · exact oM
    · exact oN
    · unfold Apart; rw [h56n, hWZ]; omega
    · unfold Apart; rw [h56n, hZZ]; omega
    · exact oG
  refine call_leaf hpc1 hfe hP fun st2 hpc2 hsp2 hq => .done _ ⟨FromElemU8.blk st1.data st2.data, ?_⟩
  obtain ⟨hcap, hlen, hz, hnz, hfr, hsv⟩ := hq
  simp only [FromElemU8.nOf, FromElemU8.outOf, reg, hsi1, hdi1] at hcap hlen hz hnz hfr
  have hblk : FromElemU8.blk st1.data st2.data = word st2.data.dmem (B m + BitVec.ofNat 64 64) := by
    unfold FromElemU8.blk FromElemU8.outOf
    rw [reg, hdi1, ← add_ofNat_add]
  generalize hp : FromElemU8.blk st1.data st2.data = p at hz hnz hfr hblk
  -- The block's place: not data memory at the call.
  have hFr : ∀ {q : BitVec 64}, (st1.data.dmem.get? q).isSome → ¬InRange p (lenL m) q := fun {q} hq h => by
    rcases Nat.eq_zero_or_pos (lenL m) with h0 | h0
    · unfold InRange at h; omega
    · exact RustAlloc.not_fresh (hnz (by omega)).2.1 hq h
  have hNX : ∀ a, (48 ≤ a ∧ a < 56 ∨ 80 ≤ a ∧ a < 136) → ¬(InRange (B m + BitVec.ofNat 64 56) 24
      (B m + BitVec.ofNat 64 a) ∨ InRange p (lenL m) (B m + BitVec.ofNat 64 a) ∨
      InRange base size (B m + BitVec.ofNat 64 a) ∨ InRange (WZ 32 st1.data) (stack + 64) (B m + BitVec.ofNat 64 a) ∨
      InRange (ZZ 32 st1.data) 40 (B m + BitVec.ofNat 64 a)) := by
    intro a ha hx
    have ea : (B m + BitVec.ofNat 64 a).toNat = (rspOf m).toNat - 128 + a := by
      rw [toNat_add_ofNat _ _ (by omega), g1]
    obtain ⟨-, -, fG⟩ := kpart hpre hk1 (a := B m) (n := 136) (by omega) (by omega)
    have hb := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hb
    unfold Apart at fG
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega), ea, h56n] at hx; omega
    · exact hFr (fm.of_kept hk1 a (by omega)) hx
    · rw [inRange_iff (by omega), ea] at hx; omega
    · rw [inRange_iff (by omega), ea, hWZ] at hx; omega
    · rw [inRange_iff (by omega), ea, hZZ] at hx; omega
  have hcf2 : CallFrame m (B m) (ws m) st2.data := hcf1.call hsv hfr fun q hq j hj hx => by
    have ho : 80 ≤ q.1 ∧ q.1 ≤ 128 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at hx
    exact hNX _ (by omega) hx
  have hli : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq hf1 fun i hi h => by
    obtain ⟨-, -, fG⟩ := kpart hpre hk1 (a := B m) (n := 136) (by omega) (by omega)
    have hb := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hb
    unfold Apart at fG
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (lenL m) := by
    apply BitVec.eq_of_toNat_eq
    rw [hsi1, lt64 (by omega)]
  refine ⟨hpc2, rsp_back (o := 0) (by rw [hsp1, BitVec.add_zero]) hsp2, (hsv.1 .rbx rfl).trans (reg_of hm1 bx1),
    (hsv.1 .r12 rfl).trans (reg_of hm1 r121), (hsv.1 .r13 rfl).trans ((reg_of hm1 r131).trans h200),
    (hsv.1 .r14 rfl).trans (reg_of hm1 r141), ?_, (hsv.1 .rbp rfl).trans ((reg_of hm1 bp1).trans h208), hcf2,
    fun q hq => ?_, ⟨fun h0 => ⟨(hz h0).1, fun q => ((hz h0).2 q).trans (hli q)⟩, fun h0 => ?_⟩,
    fun i hi => (hnz (by omega)).2.2.1 i hi, (hf1.trans hfr).mono fun q hq => ?_⟩
  · rw [hsv.1 .r15 rfl, reg_of hm1 r151]
    show (BinOp.apply .shl .W64 (nwOf m) (BitVec.ofNat 64 3)).toNat = _
    rw [shl_nat _ rfl]
    have e := hpre.eq
    have l := hpre.l63
    have r := hpre.rbI
    have : rbOf m.dmem (sfOf m) * (nOf m).toNat ≤ imOf m.dmem (sfOf m) * (nOf m).toNat :=
      Nat.mul_le_mul_right _ r
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (hfr.word (a := B m + BitVec.ofNat 64 48) fun t ht hx => hNX (48 + t) (by omega)
        (by rw [add_ofNat_add]; exact hx)).trans h48
    · show word st2.data.dmem (B m + BitVec.ofNat 64 56) = _
      rw [hcap, hrsi]
    · exact hblk.symm
    · show word st2.data.dmem (B m + BitVec.ofNat 64 72) = _
      rw [show B m + BitVec.ofNat 64 72 = B m + BitVec.ofNat 64 56 + BitVec.ofNat 64 16 by rw [← add_ofNat_add], hlen,
        hrsi]
  · obtain ⟨h1, hF, -, hadd⟩ := hnz h0
    refine ⟨h1, ⟨hF.1, fun i hi => ?_, hF.2.2.1, hF.2.2.2⟩, by rw [hadd.1],
      fun q hq => (hadd.2 q hq).trans (hli q), (hli _).symm.trans hadd.3⟩
    rcases h : m.dmem.get? (p + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk1 _ (by rw [h]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  · have kin : ∀ {a : BitVec 64} {n : Nat}, (rspOf m).toNat - (stack + 3152) ≤ a.toNat → a.toNat + n ≤ (rspOf m).toNat →
        InRange a n q → InRange (KOf (rspOf m)) (stack + 3152) q := fun {a n} h1 h2 h => by
      rw [inRange_iff (by omega_only [h2, g3])] at h
      rw [inRange_iff (by omega_only [g0, g2, g3]), g0]
      omega_only [h, h1, h2, g2]
    rcases hq with hq | hq | hq | hq | hq | hq
    · exact .inl (kin (by omega) (by omega) hq)
    · exact .inl (kin (by omega) (by omega) hq)
    · exact .inr (.inr hq)
    · exact .inr (.inl hq)
    · exact .inl (kin (by rw [hWZ]; omega) (by rw [hWZ]; omega) hq)
    · exact .inl (kin (by rw [hZZ]; omega) (by rw [hZZ]; omega) hq)

end

end

end X86.Pilot.LeafHash
