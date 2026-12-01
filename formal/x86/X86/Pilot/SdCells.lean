module

public import X86.Pilot.SdStep
public meta import X86.Code.F.Statement_statement_digest_33f03de4
public meta import X86.Sym

/-!
# `statement_digest`: the cells

From `A46`: `w46` then `defer.cells()` into `Z + 72` (`Cells.Post`): a vector of the cells (`cellsL`), its block new
and in the registry, the header's words and `out` kept (`A52`).
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4 X86.Pilot.SdWalks
open X86.Model.Keccak X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.PushKit
open X86.Pilot.HasherModel (keccak256L)

@[expose] public section

/-- The header's words. -/
theorem hdr_get (d : DataMem) (g ls : BitVec 64) (dw : Nat → BitVec 64) {t : Nat} (ht : t < 16) :
    (hdrW d g ls dw).getD t 0 = if t < 4 then word d (g + BitVec.ofNat 64 (128 + 8 * t)) else
      if t < 8 then (lane (keccak256L (lB d ls 0)) (t - 4)).toBitVec else
      if t < 12 then (lane (keccak256L (lB d ls 1)) (t - 8)).toBitVec else dw (t - 12) := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨
    t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

section
variable [AllocModel] [XHostV]

/-- What the memory outside the stack, the registry and new bytes keeps. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (K m) (stack + 2424) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- Back from `cells` at directive 52. -/
structure A52 (k : Nat) (m : MachineData) (dw : Nat → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 52)
  rsp : rspOf st.data = Z m + BitVec.ofNat 64 16
  cf : CallFrame m (Z m) (ws m) st.data
  out : word st.data.dmem (Z m + BitVec.ofNat 64 40) = outOf m
  hdr : ∀ t < 16, word st.data.dmem (Z m + BitVec.ofNat 64 (104 + 8 * t)) = (hdrW m.dmem (gOf m) (lsOf m) dw).getD t 0
  dok : DaOk m.dmem (daOf m) dw
  rbx : st.data.regs.get64 .rbx = Z m + BitVec.ofNat 64 72
  rbp : st.data.regs.get64 .rbp = Z m + BitVec.ofNat 64 72
  r12 : st.data.regs.get64 .r12 = Z m + BitVec.ofNat 64 72
  r13 : st.data.regs.get64 .r13 = Z m + BitVec.ofNat 64 232
  r14 : st.data.regs.get64 .r14 = Z m + BitVec.ofNat 64 104
  r15 : st.data.regs.get64 .r15 = Z m + BitVec.ofNat 64 72
  vec : VecAt st.data.dmem (Z m + BitVec.ofNat 64 72) 16
  len : lenAt st.data.dmem (Z m + BitVec.ofNat 64 72) = nC m + 1
  cells : elems st.data.dmem (ptrAt st.data.dmem (Z m + BitVec.ofNat 64 72)) 2 (nC m + 1) = cellsL m
  fresh : ∀ i < capAt st.data.dmem (Z m + BitVec.ofNat 64 72) * 16,
    m.dmem.get? (ptrAt st.data.dmem (Z m + BitVec.ofNat 64 72) + BitVec.ofNat 64 i) = none
  reg : ∀ q, q ≠ ptrAt st.data.dmem (Z m + BitVec.ofNat 64 72) →
    live st.data.dmem q = live m.dmem q ∨ live st.data.dmem q = none
  fr : SameOutside m.dmem st.data.dmem (Fr m)

/-- **The cells.** -/
theorem s46 {k : Nat} (hp : Placed code k)
    (hcl : Spec (Labels.label X86.Code.F.Cells_19d5c705.sym) Cells.Pre Cells.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : A46 k m st) :
    Eventually stepX (fun st' => ∃ dw, A52 k m dw st') st := by
  have g := geo hpre.sp hpre.kNw
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0; have e0 := g.e0
  have hal := hpre.al
  have hk := hA.cf.kept
  obtain ⟨dw, hdok, hdw⟩ := hA.dd
  obtain ⟨zM, zNw⟩ := kPart g hpre.kMap hk (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  let E := Env.ofMachine st.data [(Z m, 288)] (fun _ => 0) (Host.addrOf (k + 52)).toBitVec
  have hwf : E.WF := by env_with [⟨zM, zNw⟩] []
  have hm : Match E S46 st.data := by
    match_with using [S46] [hA.r12, hA.r14, hA.rbx, hA.rsp, hA.rbp] [hZ, hal, h0]
  ok_split w46_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  walk_open hp w46 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hf1 := frR hm1 hwf a12 (r := 0) rfl rfl
  have iv1 := ivWalk (m := m) (lo := 8) (hi := 16) (lim := [(0, 8, 16)]) (by decide)
  have hfr1 := frIv g hA.fr hf1 iv1 (by omega_only [hZ, h0]) (by omega_only []) (by omega_only [hZ, h0])
    (by omega_only [])
  have cf1 : CallFrame m (Z m) (ws m) st1.data :=
    hA.cf.walk hm1 hwf a12 (r := 0) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hsp1 : rspOf st1.data = Z m + BitVec.ofNat 64 8 := (reg_of hm1 a6).trans (eval_ptr rfl 8)
  have z8 := zN g (a := 8) (by omega_only [])
  have z72 := zN g (a := 72) (by omega_only [])
  have hout : Cells.outOf st1.data = Z m + BitVec.ofNat 64 72 := (reg_of hm1 a4).trans (eval_ptr rfl 72)
  have hsrc : Cells.srcOf st1.data = dfOf m := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 a3]
    show E.load 0 24 8 = _
    rw [load_eq (r := 0) rfl zM (by decide)]
    exact hA.sv (24, dfOf m) (by simp [sv])
  have sN := hpre.sN; have sK := hpre.sK
  have hnC : Cells.nC st1.data = nC m := by
    unfold Cells.nC nC; rw [hsrc, wordK g hfr1 hpre.sN hpre.sK (o := 16) (by decide)]
  have heP : Cells.eP st1.data = cP m := by
    unfold Cells.eP cP; rw [hsrc, wordK g hfr1 hpre.sN hpre.sK (o := 8) (by decide)]
  have hW : (MallocKit.W 296 st1.data).toNat = (Z m).toNat - (stack + 288) := by
    unfold MallocKit.W
    rw [hsp1, toNat_below (by rw [z8]; omega_only [hZ, h0]), z8]
    omega_only [hZ, h0]
  have kG := hpre.kG; have eK := hpre.eK
  unfold Apart at kG sK eK
  unfold NoWrap at sN
  obtain ⟨wM, wN⟩ := kPart g hpre.kMap hk1 (b := MallocKit.W 296 st1.data) (n := stack + 304)
    (by rw [hW]; omega_only [hZ, hK, h0]) (by rw [hW]; omega_only [hZ, hK, h0, k0])
  obtain ⟨oM, oN⟩ := kPart g hpre.kMap hk1 (b := Z m + BitVec.ofNat 64 72) (n := 24)
    (by omega_only [z72, hZ, hK, h0]) (by omega_only [z72, hZ, hK, h0, k0])
  have hP : Cells.Pre st1.data := by
    refine ⟨⟨by rw [hsp1, z8]; omega_only [hZ, h0], wM, wN, by unfold Apart; rw [hW]; omega_only [kG, hZ, hK, h0],
      (hm1.df.trans hA.cf.df).trans hpre.df⟩, by rw [hsp1, z8]; omega_only [hZ, h0, hal], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsrc]; exact hpre.sM.of_kept hk1
    · rw [hsrc]; exact hpre.sN
    · rw [hsrc]; exact hpre.sG
    · rw [hsrc]; unfold Apart; rw [hW]; omega_only [sK, hZ, hK, h0]
    · rw [hout]; exact oM
    · rw [hout]; exact oN
    · rw [hout]; unfold Apart; rw [z72]; omega_only [kG, hZ, hK, h0]
    · rw [hout]; unfold Apart; rw [z72, hW]; omega_only [hZ, h0]
    · rw [hnC]; exact hpre.n16
    · rw [heP, hnC]; exact hpre.eM.of_kept hk1
    · rw [heP, hnC]; exact hpre.eN
    · rw [heP, hnC]; exact hpre.eG
    · rw [heP, hnC]; unfold Apart; rw [hW]; omega_only [eK, hZ, hK, h0]
    · rw [hnC]; exact hpre.fit
  -- what `cells` changes
  let X : BitVec 64 → Prop := fun q => InRange (Z m + BitVec.ofNat 64 72) 24 q ∨ st1.data.dmem.get? q = none ∨
    InRange base size q ∨ InRange (MallocKit.W 296 st1.data) (stack + 296) q
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  -- a frame byte above `Z + 8` off the vector's header misses `X`
  have hZX : ∀ o, 8 ≤ o → o < 288 → (o < 72 ∨ 96 ≤ o) → ¬X (Z m + BitVec.ofNat 64 o) := fun o h1 h2 h3 hx => by
    have e := zN g (a := o) h2
    rcases hx with hx | hx | hx | hx
    · rw [inRange_iff (by rw [z72]; omega_only [hZ, h0, e0]), z72, e] at hx; omega
    · have := hm1.kept hwf _ (zM o h2)
      rw [hx] at this
      exact absurd this (by decide)
    · rw [inRange_iff b0, e] at hx; omega_only [hx, kG, hZ, hK, h0, h1, h2]
    · rw [inRange_iff (by rw [hW]; omega_only [hZ, h0, e0]), hW, e] at hx; omega_only [hx, hZ, h0, h1]
  have hXof : ∀ d', Cells.Post st1.data d' → SameOutside st1.data.dmem d'.dmem X := fun d' hq =>
    (hq.2.2.2.2.1).mono fun q hq' => by
      rw [hout] at hq'
      rcases hq' with h | h | h | h
      · exact .inl h
      · have hfr := hq.2.2.1
        rw [hout] at hfr
        exact .inr (.inl (none_of_in hfr h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
  refine CallFrame.step cf1 hpc1 hcl hP (X := X) (fun d' hq => ⟨hXof d' hq, hq.2.2.2.2.2⟩)
    (fun p hp j hj hx => by
      have hp1 : 232 ≤ p.1 ∧ p.1 ≤ 280 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [← add_ofNat_add] at hx
      exact hZX (p.1 + j) (by omega) (by omega) (by omega) hx)
    fun st2 hpc2 hsp2 hq cf2 hcs2 => .done _ ⟨dw, ?_⟩
  have hf2 := hXof _ hq
  -- a frame word through the walk and the call
  have hkw : ∀ o, 16 ≤ o → o + 8 ≤ 288 → (o + 8 ≤ 72 ∨ 96 ≤ o) →
      word st2.data.dmem (Z m + BitVec.ofNat 64 o) = word st.data.dmem (Z m + BitVec.ofNat 64 o) := fun o h1 h2 h3 => by
    rw [hf2.word fun j hj hx => by rw [← add_ofNat_add] at hx; exact hZX (o + j) (by omega) (by omega) (by omega) hx,
      keepIv g hf1 iv1 h2 (by omega_only [hZ, h0, h1]) (by omega_only [hZ, h0, h1])]
  obtain ⟨hv, hel, hfr, hrg, -, -⟩ := hq
  rw [hout] at hv hel hfr hrg
  have hlen : lenAt st2.data.dmem (Z m + BitVec.ofNat 64 72) = nC m + 1 := by
    have := congrArg List.length hel
    simp only [elems, Cells.xsOf, List.length_map, List.length_range, List.length_append, List.length_cons,
      List.length_nil] at this
    rw [this, hnC]
  have hgb : ∀ i < size, ¬InRange (K m) (stack + 2424) (base + BitVec.ofNat 64 i) := fun i hi hx => by
    rw [inRange_iff (by omega_only [hK, k0]), toNat_add_ofNat _ _ (by omega)] at hx
    omega_only [hx, kG, hK, h0, hi]
  have hlv1 : ∀ q, live st1.data.dmem q = live m.dmem q := MallocKit.live_eq hfr1 hgb
  have hr13 : st1.data.regs.get64 .r13 = Z m + BitVec.ofNat 64 232 := by
    rw [reg_of hm1 a8]
    show BinOp.apply .add .W64 ((Sym.ptr 0 104).eval E) (st.data.regs.get64 .r15) = _
    have e104 : (Sym.ptr 0 104 : Sym).eval E = Z m + BitVec.ofNat 64 104 := eval_ptr rfl 104
    rw [e104, hA.r15]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨hpc2, rsp_back (o := 8) hsp1 hsp2, cf2, ?_, fun t ht => ?_, hdok,
    (hcs2 .rbx rfl).trans ((reg_of hm1 a2).trans (eval_ptr rfl 72)),
    (hcs2 .rbp rfl).trans ((reg_of hm1 a5).trans (eval_ptr rfl 72)),
    (hcs2 .r12 rfl).trans ((reg_of hm1 a7).trans (eval_ptr rfl 72)), (hcs2 .r13 rfl).trans hr13,
    (hcs2 .r14 rfl).trans ((reg_of hm1 a9).trans (eval_ptr rfl 104)),
    (hcs2 .r15 rfl).trans ((reg_of hm1 a10).trans (eval_ptr rfl 72)), hv, hlen, ?_,
    fun i hi => none_of_kept hk1 (hfr i hi), fun q hq => by rw [← hlv1 q]; exact hrg q hq, ?_⟩
  · rw [hkw 40 (by decide) (by decide) (by decide)]
    exact hA.sv (40, outOf m) (by simp [sv])
  · rw [hkw (104 + 8 * t) (by omega) (by omega) (by omega), hdr_get _ _ _ _ ht]
    by_cases h4 : t < 4
    · simp only [h4, ↓reduceIte]; exact hA.seed t h4
    by_cases h8 : t < 8
    · simp only [h4, h8, ↓reduceIte]
      rw [show 104 + 8 * t = 136 + 8 * (t - 4) by omega]; exact hA.d0 (t - 4) (by omega)
    by_cases h12 : t < 12
    · simp only [h4, h8, h12, ↓reduceIte]
      rw [show 104 + 8 * t = 168 + 8 * (t - 8) by omega]; exact hA.d1 (t - 8) (by omega)
    · simp only [h4, h8, h12, ↓reduceIte]
      rw [show 104 + 8 * t = 200 + 8 * (t - 12) by omega]; exact hdw (t - 12) (by omega)
  · rw [hlen] at hel
    rw [hel]
    unfold Cells.xsOf Cells.x0 Cells.x1 cellsL
    rw [heP, hnC, hsrc, wordK g hfr1 hpre.sN hpre.sK (o := 24) (by decide),
      wordK g hfr1 hpre.sN hpre.sK (o := 32) (by decide)]
    congr 1
    exact elems_keep hfr1 fun i hi => outK g hpre.eN hpre.eK (by omega)
  · refine (hfr1.trans hf2).mono fun q hq => ?_
    rcases hq with hq | hq | hq | hq | hq
    · exact .inl hq
    · have := zr g (o := 72) (by decide) hq
      exact .inl (inK g (by omega_only [this, hZ, h0]) (by omega_only [this]))
    · exact .inr (.inr (none_of_kept hk1 hq))
    · exact .inr (.inl hq)
    · rw [inRange_iff (by rw [hW]; omega_only [hZ, h0, e0]), hW] at hq
      exact .inl (inK g (by omega_only [hq, hZ, h0]) (by omega_only [hq, hZ, h0]))

end

end

end X86.Pilot.Sd
