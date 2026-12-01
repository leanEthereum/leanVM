module

public import X86.Cfg.SpecWKeccakOutputsA
public meta import X86.Code.F.New_call_b9e235f4
public meta import X86.Sym
public meta import X86.Pilot.KeccakOutputs

/-!
# `keccak_outputs`' pool task, every step's writes confined: the remainder loop, a chunk's groups

The pilot's `rem_turn`, `rems`, `chunk_a` over `wstep W`, `W` holding the states and the frame (`hW`): `keccak_f`'s
window the current state and the frame.
-/

namespace X86.Pilot.KeccakOutputs

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_b9e235f4
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

sym_walk rAL := run code jumps cutsR 123 SR
sym_walk rBL := run code jumps cutsR 127 SR2
theorem rAL_ok : (rAL.S0.reg .rdi == some (.ptr 0 0) && rAL.S0.reg .r15 == some (.ptr 0 200) &&
    rAL.S0.reg .rsp == some (.ptr 1 1016) && rAL.S0.reg .r14 == some (.reg .r14) &&
    rAL.S0.reg .rbx == some (.reg .rbx) && rAL.S0.reg .r13 == some (.reg .r13) &&
    rAL.S0.reg .rbp == some (.reg .rbp)) = true := by decide +kernel
theorem rAL_ww : writesWithin rAL.S0 [(1, 1016, 1024)] = true := by decide +kernel
theorem rBL_ok : (rBL.S0.reg .rdi == some (.ptr 0 200) && rBL.S0.reg .rsp == some (.ptr 1 1024) &&
    rBL.S0.reg .r14 == some (.bin .add .W64 (.lit 18446744073709551416) (.reg .r14)) &&
    rBL.S0.reg .rbx == some (.reg .rbx) && rBL.S0.reg .r13 == some (.reg .r13) &&
    rBL.S0.reg .rbp == some (.reg .rbp)) = true := by decide +kernel
theorem rBL_mem : rBL.S0.mem = [] := by decide +kernel

sym_walk cAL := run code jumps cutsC 30 SC
theorem cAL_mem : (cAL.S0.mem == cAL.S1.mem && (loadSym cAL.S0.mem 0 1032 8 == gsS && loadSym cAL.S0.mem 0 1040 8 ==
    cbS &&
    loadSym cAL.S0.mem 0 1088 8 == cl1S && loadSym cAL.S0.mem 0 1096 8 == cl2S &&
    loadSym cAL.S0.mem 0 1104 8 == .reg .rdi && loadSym cAL.S0.mem 0 1112 8 == .reg .rsi)) = true := by decide +kernel
theorem cAL_ww : (writesWithin cAL.S0 [(0, 1032, 1048), (0, 1088, 1120)] &&
    writesWithin cAL.S1 [(0, 1032, 1048), (0, 1088, 1120)]) = true := by decide +kernel
theorem cAL_regs : (cAL.S1.reg .r12 == some cbS && cAL.S1.reg .r14 == some (.load 0 1024 8) &&
    cAL.S1.reg .r15 == some gsS && cAL.S1.reg .rsp == some (.ptr 0 1024) && cAL.S0.reg .rsp == some (.ptr 0 1024) &&
    cAL.S0.reg .rbx == some (.reg .rbx) && cAL.S1.reg .rbx == some (.reg .rbx) &&
    cAL.S0.reg .r13 == some (.reg .r13) && cAL.S1.reg .r13 == some (.reg .r13) &&
    cAL.S0.reg .rbp == some (.reg .rbp) && cAL.S1.reg .rbp == some (.reg .rbp)) = true := by decide +kernel

section
variable [XHostV]

/-- **One turn of the remainder loop**: the current state becomes Keccak-f[1600] of itself. -/
theorem rem_turnW {k : Nat} (hp : Placed code k) (hkf : SpecW (Labels.label kfL) Permute.Pre Permute.Wt Permute.Post)
    {m : MachineData} {F rb : BitVec 64} {r : Nat} (hM : MemR F rb r m.dmem) {q : Nat} (st : MachineState)
    (hH : RHead k m F rb r q st) {W : BitVec 64 → Prop}
    (hW : ∀ p, InRange rb (200 * r) p ∨ InRange F 2080 p → W p) :
    Eventually (wstep (W)) (fun st' => (q + 1 < r ∧ RHead k m F rb r (q + 1) st') ∨
      (q + 1 = r ∧ RDone k m F rb r st')) st := by
  have hlt := hH.lt
  have s0 := hM.sNw
  have f0 := hM.fNw
  have r0 := hM.rcNw
  have aF := hM.sF
  have aR := hM.sRc
  have aFR := hM.fRc
  unfold NoWrap at s0 f0 r0
  unfold Apart at aF aR aFR
  have hk0 : Kept m.dmem st.data.dmem := hH.kept
  obtain ⟨cur, hcur⟩ : ∃ c, c = rb + BitVec.ofNat 64 (200 * q) := ⟨_, rfl⟩
  have hc0 : cur.toNat = rb.toNat + 200 * q := by rw [hcur, toNat_add_ofNat _ _ (by omega)]
  have hcNw : NoWrap cur 200 := by unfold NoWrap; omega
  have hcF : Apart cur 200 F 2080 := by unfold Apart; omega
  have hWc : ∀ p, InRange cur 200 p ∨ InRange F 2080 p → W p := by
    rintro p (h | h)
    · rw [hcur] at h
      exact hW p (.inl (h.widen (by omega) hM.sNw (by omega)))
    · exact hW p (.inr h)
  have hwf : ∀ (d : MachineData) (ret : BitVec 64), Kept m.dmem d.dmem → (ER F cur d ret).WF := fun d ret hk =>
    Env.wf_of ⟨⟨hcur ▸ (hM.sMap.shift (by omega)).of_kept hk, hcNw⟩, ⟨hM.fMap.of_kept hk, hM.fNw⟩, trivial⟩
      (by simp [hcF])
  have hm0 : Match (ER F cur st.data (Host.addrOf (k + 127)).toBitVec) SR st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rdi.trans (hcur.symm.trans ((BitVec.add_zero _).symm.trans
      (eval_ptr rfl 0).symm)), hH.rsp.trans (eval_ptr rfl 1024).symm, trivial⟩ trivial trivial trivial
  have hA := rAL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hA
  obtain ⟨⟨⟨⟨⟨⟨hA1, hA2⟩, hA3⟩, hA4⟩, hA5⟩, hA6⟩, hA7⟩ := hA
  refine walk_thenW hp rAL (hwf _ _ hk0) (by walk_ret)
    (allWithin_cov rAL rA_w (covPair hcNw hM.fNw hWc rfl rfl)) hH.pc hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans (hm1.kept (hwf _ _ hk0))
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F + BitVec.ofNat 64 1016) 8) :=
    (hm1.sameOutside_within (hwf _ _ hk0) rAL_ww).mono fun q' ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp only [ER, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact (inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
        ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have hsp1 : rspOf st1.data = F + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hA3).trans (eval_ptr rfl 1016)
  have ha1 : X86.Pilot.KeccakF.a st1.data = cur := (hm1.regs .rdi _ hA1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero
      _))
  have hG1 : Permute.G st1.data = F + BitVec.ofNat 64 728 := by
    unfold Permute.G
    rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 728 + BitVec.ofNat 64 288 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hrc1 : BytesAt st1.data.dmem (tbl rcL) rcBytes :=
    (hM.rcAt.of_sameOutside hH.frame fun i hi => by rw [rcBytes_length] at hi; unfold Lo; range_omega).of_sameOutside
      hf1 fun i hi => by rw [rcBytes_length] at hi; range_omega
  have hpreK : Permute.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hrc1, hM.rcNw, ?_, ?_⟩ <;> try simp only [ha1, hG1]
    · exact hcur ▸ (hM.sMap.shift (by omega)).of_kept hk1
    · exact hcNw
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hM.fMap.shift (by omega)).of_kept hk1
    · exact hM.fNw.shift (by omega) (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hWk : ∀ p, Permute.Wt st1.data p → W p := by
    rintro p (h | h)
    · rw [ha1] at h
      exact hWc p (.inl h)
    · rw [hG1] at h
      exact hWc p (.inr (h.widen (by decide) hM.fNw (by decide)))
  refine call_leafW hpc1 hkf hpreK hWk fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hout, hf2, hsv2⟩ := hQ
  simp only [ha1, hG1] at hf2
  simp only [X86.Pilot.KeccakF.A, ha1] at hout
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hlan : lanesAt st1.data.dmem cur = lanesAt m.dmem (rb + BitVec.ofNat 64 (200 * q)) := by
    unfold lanesAt
    congr 1
    funext j
    congr 1
    rw [hf1.word fun i hi => by have := j.isLt; range_omega, hcur, add_ofNat]
    exact hH.rest q (Nat.le_refl _) hlt j.val j.isLt
  have hsp2' : rspOf st2.data = F + BitVec.ofNat 64 1024 := hsp2.trans (by rw [hsp1, add_ofNat])
  have h15 : st2.data.regs.get64 .r15 = cur + BitVec.ofNat 64 200 :=
    (hsv2.1 .r15 rfl).trans ((hm1.regs .r15 _ hA2).trans (eval_ptr rfl 200))
  have hm2 : Match (ER F cur st2.data 0) SR2 st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h15.trans (eval_ptr rfl 200).symm, hsp2'.trans (eval_ptr rfl 1024).symm,
        trivial⟩
      trivial trivial trivial
  have hB := rBL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hB
  obtain ⟨⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB5⟩, hB6⟩ := hB
  have hr14 : st2.data.regs.get64 .r14 = BitVec.ofNat 64 (200 * (r - q)) :=
    (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ hA4).trans hH.r14)
  have fin : ∀ st3 : MachineState, Match (ER F cur st2.data 0) rBL.S0 st3.data →
      BitVec.ofNat 64 18446744073709551416 + BitVec.ofNat 64 (200 * (r - q)) = BitVec.ofNat 64 (200 * (r - (q + 1))) ∧
      st3.data.regs.get64 .rdi = rb + BitVec.ofNat 64 (200 * (q + 1)) ∧
      st3.data.regs.get64 .r14 = BitVec.ofNat 64 (200 * (r - (q + 1))) ∧
      rspOf st3.data = F + BitVec.ofNat 64 1024 ∧ st3.data.regs.get64 .rbx = m.regs.get64 .rbx ∧
      st3.data.regs.get64 .r13 = m.regs.get64 .r13 ∧ st3.data.regs.get64 .rbp = m.regs.get64 .rbp ∧
      st3.data.df = m.df ∧
      (∀ t < q + 1, ∀ j < 25, word st3.data.dmem (rb + BitVec.ofNat 64 (200 * t + 8 * j)) =
        (lane (keccakF1600 (lanesAt m.dmem (rb + BitVec.ofNat 64 (200 * t)))) j).toBitVec) ∧
      (∀ t, q + 1 ≤ t → t < r → ∀ j < 25, word st3.data.dmem (rb + BitVec.ofNat 64 (200 * t + 8 * j)) =
        word m.dmem (rb + BitVec.ofNat 64 (200 * t + 8 * j))) ∧
      (SameOutside m.dmem st3.data.dmem fun p => InRange rb (200 * r) p ∨ Lo F p) ∧ Kept m.dmem st3.data.dmem := by
    intro st3 hm3
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 (hwf _ _ hk2) rBL_mem
    have hsub : BitVec.ofNat 64 18446744073709551416 + BitVec.ofNat 64 (200 * (r - q)) =
        BitVec.ofNat 64 (200 * (r - (q + 1))) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hframe : SameOutside m.dmem st3.data.dmem fun p => InRange rb (200 * r) p ∨ Lo F p := by
      intro p hp
      have hn2 : ¬(InRange cur 200 p ∨ InRange (F + BitVec.ofNat 64 728) 288 p) := by
        rintro (h | h)
        · rw [hcur] at h
          exact hp (.inl (h.widen (by omega) hM.sNw (by omega)))
        · exact hp (.inr (lo_of_inRange hM.fNw h (by decide) (by omega)))
      have hn1 : ¬InRange (F + BitVec.ofNat 64 1016) 8 p := fun h =>
        hp (.inr (lo_of_inRange hM.fNw h (by decide) (by omega)))
      rw [hd3, hf2 p hn2, hf1 p hn1, hH.frame p hp]
    refine ⟨hsub, (hm3.regs .rdi _ hB1).trans ((eval_ptr rfl 200).trans (by rw [hcur, add_ofNat]; congr 2)),
      (hm3.regs .r14 _ hB3).trans ?_, (hm3.regs .rsp _ hB2).trans (eval_ptr rfl 1024),
      (hm3.regs .rbx _ hB4).trans ((hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hA5).trans hH.rbx)),
      (hm3.regs .r13 _ hB5).trans ((hsv2.1 .r13 rfl).trans ((hm1.regs .r13 _ hA6).trans hH.r13)),
      (hm3.regs .rbp _ hB6).trans ((hsv2.1 .rbp rfl).trans ((hm1.regs .rbp _ hA7).trans hH.rbp)),
      hm3.df.trans (hsv2.2.2.trans (hm1.df.trans hH.df)), fun t ht j hj => ?_, fun t ht1 ht2 j hj => ?_, hframe,
      hd3 ▸ hk2⟩
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ER, Env.ofMachine]
      rw [hr14, hsub]
    · rw [hd3]
      by_cases htq : t < q
      · rw [hf2.word fun i hi h => h.elim (fun h => absurd h (by rw [hcur]; range_omega)) (fun h => absurd h
          (by range_omega)),
          hf1.word fun i hi => by range_omega]
        exact hH.done t htq j hj
      · obtain rfl : t = q := by omega
        rw [← add_ofNat, ← hcur, hout j hj, hlan, hcur]
    · rw [hd3, hf2.word fun i hi h => h.elim (fun h => absurd h (by rw [hcur]; range_omega)) (fun h => absurd h
        (by range_omega)),
        hf1.word fun i hi => by range_omega]
      exact hH.rest t (by omega) ht2 j hj
  refine walk_thenW hp rBL (hwf _ _ hk2) (by walk_ret) (allWithin_cov rBL rB_w (covPair hcNw hM.fNw hWc rfl rfl)) hpc2
      hm2
    ⟨fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ ?_, trivial⟩
  · obtain ⟨hsub, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := fin st3 hm3
    walk_conds at hc3
    rw [hr14, hsub] at hc3
    have hq1 : q + 1 < r := by
      rcases Nat.lt_or_ge (q + 1) r with h | h
      · exact h
      · exact absurd (by rw [show r - (q + 1) = 0 by omega]) hc3
    exact .inl ⟨hq1, hpc3, hq1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · obtain ⟨hsub, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := fin st3 hm3
    walk_conds at hc3
    rw [hr14, hsub] at hc3
    have hq1 : q + 1 = r := by
      have := congrArg BitVec.toNat hc3
      have h4' : 200 * (r - (q + 1)) < 2 ^ 64 := by omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4', Nat.zero_mod] at this
      omega
    exact .inr ⟨hq1, hpc3, h3, h4, h5, h6, h7, hq1 ▸ h8, h10, h11⟩

/-- **The remainder loop**: from its head with no state done, the `r` states are Keccak-f[1600] of themselves. -/
theorem remsW {k : Nat} (hp : Placed code k) (hkf : SpecW (Labels.label kfL) Permute.Pre Permute.Wt Permute.Post)
    {m : MachineData} {F rb : BitVec 64} {r : Nat} (hM : MemR F rb r m.dmem) (st : MachineState)
    (h0 : RHead k m F rb r 0 st) {W : BitVec 64 → Prop}
    (hW : ∀ p, InRange rb (200 * r) p ∨ InRange F 2080 p → W p) : Eventually (wstep (W)) (RDone k m F rb r) st :=
  Sym.loop (tr := wstep (W)) (Q := RDone k m F rb r) (fun j st => ∃ q, j = r - q ∧ RHead k m F rb r q st)
    (fun _ st ⟨q, hj, hH⟩ => Eventually.monoW (rem_turnW hp hkf hM st hH hW) fun st' h =>
      h.elim (fun ⟨hq, hH'⟩ => .inr ⟨r - (q + 1), by omega, q + 1, rfl, hH'⟩) fun ⟨_, hD⟩ => .inl hD)
    ⟨0, rfl, h0⟩

/-! ## A chunk: its length, groupsW and remainder, from the chunk loop's slots -/

theorem cA_postW {F base : BitVec 64} {w len i cl : Nat} {d d' : MachineData} {S : SState} (hF : NoWrap F 2080)
    (hwf : (EC F d).WF) (hm : Match (EC F d) S d') (hS : S.mem = cAL.S0.mem) (hr : S.regions = [2080])
    (hw : writesWithin S [(0, 1032, 1048), (0, 1088, 1120)] = true)
    (hc1 : cl1S.eval (EC F d) = BitVec.ofNat 64 cl) (hc2 : cl2S.eval (EC F d) = BitVec.ofNat 64 cl)
    (hgs : gsS.eval (EC F d) = BitVec.ofNat 64 (4 * (cl / 4)))
    (hcb : cbS.eval (EC F d) = base + BitVec.ofNat 64 (200 * (i * w)))
    (hrdi : d.regs.get64 .rdi = BitVec.ofNat 64 (len - i * w)) (hrsi : d.regs.get64 .rsi = BitVec.ofNat 64 i) :
    CAPost F base w len i cl d d' := by
  have hmem := cAL_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hmem
  obtain ⟨-, ⟨⟨⟨⟨⟨h1032, h1040⟩, h1088⟩, h1096⟩, h1104⟩, h1112⟩⟩ := hmem
  have hr0 : S.regions[0]? = some 2080 := by rw [hr]; rfl
  have hfr := frame_EC hwf hF hm hw (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hfr.mono fun q ⟨p, hp, h⟩ => ?_, hm.kept hwf⟩
  · rw [hm.word hwf hr0 rfl (by decide), hS, h1032, hgs]
  · rw [hm.word hwf hr0 rfl (by decide), hS, h1040, hcb]
  · rw [hm.word hwf hr0 rfl (by decide), hS, h1088, hc1]
  · rw [hm.word hwf hr0 rfl (by decide), hS, h1096, hc2]
  · rw [hm.word hwf hr0 rfl (by decide), hS, h1104]; exact hrdi
  · rw [hm.word hwf hr0 rfl (by decide), hS, h1112]; exact hrsi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inl h
    · exact .inr h

/-- **A chunk's groups**: from the chunk loop's head to the remainder's test, the chunk's groups done. -/
theorem chunk_aW {k : Nat} (hp : Placed code k)
    (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    {m : MachineData} {F base : BitVec 64} {w len e s i : Nat} (hw : 0 < w) (hw64 : w < 2 ^ 64) (hlen : len < 2 ^ 56)
    (he : (e - 1) * w < len) (hM : MemC F base len (s * w) (min (e * w) len) m.dmem)
    (st : MachineState)
    (hH : CHead k m F base w len e s i st) {W : BitVec 64 → Prop}
    (hW : ∀ p, Rg base (s * w) (min (e * w) len) p ∨ InRange F 2080 p → W p) :
    Eventually (wstep (W)) (C114 k m F base w len e s i) st := by
  have hlt := hH.lt
  have hiw : i * w < len := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right w (by omega : i ≤ e - 1)) he
  have hsw : s * w ≤ i * w := Nat.mul_le_mul_right w hH.ge
  have hiw1 : i * w + w ≤ e * w := by
    have := Nat.mul_le_mul_right w (show i + 1 ≤ e by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  obtain ⟨cl, hcl⟩ : ∃ c, c = min w (len - i * w) := ⟨_, rfl⟩
  have hcl1 : cl ≤ len - i * w := hcl ▸ Nat.min_le_right _ _
  have hfx := hH.fix
  have hMs : MemC F base len (s * w) (min (e * w) len) st.data.dmem := hM.of_sameOutside hfx.frame hfx.kept
  have f0 := hM.fNw
  have s0 := hM.sNw
  have aSF := hM.sFn
  unfold NoWrap at f0 s0
  have hwf : (EC F st.data).WF := Env.wf_of ⟨⟨hMs.fMap, hMs.fNw⟩, trivial⟩ (by simp)
  have hm : Match (EC F st.data) SC st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, trivial⟩ trivial trivial trivial
  have hev := chunk_eval (E := EC F st.data) hw hw64 hiw hlen hH.rsi hH.r8 hH.rdi
    ((load_eq (r := 0) rfl hMs.fMap (by decide)).trans hfx.s32) ((load_eq (r := 0) rfl hMs.fMap (by decide)).trans
        hfx.s48)
  rw [← hcl] at hev
  obtain ⟨hc1, hc2, hgs, hcb⟩ := hev
  have hww := cAL_ww
  simp only [Bool.and_eq_true] at hww
  have hrg := cAL_regs
  simp only [Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR12, hR14⟩, hR15⟩, hRsp1⟩, hRsp0⟩, hRbx0⟩, hRbx1⟩, hR130⟩, hR131⟩, hRbp0⟩, hRbp1⟩ := hrg
  have hS01 : cAL.S1.mem = cAL.S0.mem := by
    have hmem := cAL_mem
    simp only [Bool.and_eq_true, beq_iff_eq] at hmem
    exact hmem.1.symm
  -- What the chunk's step keeps, after the walk.
  have hkeep : ∀ d : MachineData, CAPost F base w len i cl st.data d → rspOf d = F + BitVec.ofNat 64 1024 →
      d.regs.get64 .rbx = st.data.regs.get64 .rbx → d.regs.get64 .r13 = st.data.regs.get64 .r13 →
      d.regs.get64 .rbp = st.data.regs.get64 .rbp → d.df = st.data.df → CFix m F base w len e s i d ∧
      CDone m base (min (e * w) len) (s * w) (i * w) d := by
    intro d hP hsp hbx h13 hbp hdf
    have hw' := fun o (ho : o + 8 ≤ 2080 ∧ (o + 8 ≤ 1032 ∨ (1048 ≤ o ∧ o + 8 ≤ 1088) ∨ 1120 ≤ o)) =>
      hP.frame.word (a := F + BitVec.ofNat 64 o)
      fun t ht h => by rcases h with h | h <;> revert h <;> range_omega
    refine ⟨⟨hsp, hbx.trans hfx.rbx, h13.trans hfx.r13, hbp.trans hfx.rbp, hdf.trans hfx.df,
      (hw' 1024 (by omega)).trans hfx.s0, (hw' 1048 (by omega)).trans hfx.s24, (hw' 1056 (by omega)).trans hfx.s32,
      (hw' 1064 (by omega)).trans hfx.s40, (hw' 1072 (by omega)).trans hfx.s48, (hw' 1080 (by omega)).trans hfx.s56,
      fun q hq => (hP.frame q fun h => hq (.inr (h.elim (fun h => h.widen (by omega) hM.fNw (by omega))
        (fun h => h.widen (by omega) hM.fNw (by omega))))).trans (hfx.frame q hq), hfx.kept.trans hP.kept⟩,
      fun t hlo ht j hj => ?_, fun t ht1 ht2 j hj => ?_⟩
    · rw [hP.frame.word fun i hi h => by rcases h with h | h <;> revert h <;> range_omega]
      exact hH.cdone.done t hlo ht j hj
    · rw [hP.frame.word fun i hi h => by rcases h with h | h <;> revert h <;> range_omega]
      exact hH.cdone.rest t ht1 ht2 j hj
  have hgs0 : ∀ d : MachineData, gsS.eval (EC F st.data) = 0 ↔ cl / 4 = 0 := fun _ => by
    rw [hgs]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at this
      omega
    · intro h; rw [h]; rfl
  refine walk_thenW hp cAL hwf (by walk_ret)
    (allWithin_box cAL cA_w (r := 0) (lo := 0) (hi := 2080) rfl (by decide) (covFr hM.fNw fun p h => hW p (.inr h)))
        hH.pc hm
    ⟨fun st1 ⟨hm1, hcc, hpc1⟩ => .done _ ?_, fun st1 ⟨hm1, hcc, hpc1⟩ => ?_, trivial⟩
  · -- No group.
    have hc : (SBool.cmp .eq .W64 gsS (.lit 0)).eval (EC F st.data) = true := hcc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq] at hc
    have hn0 : cl / 4 = 0 := (hgs0 st.data).mp (hc.trans rfl)
    have hP := cA_postW hM.fNw hwf hm1 rfl rfl hww.1 hc1 hc2 hgs hcb hH.rdi hH.rsi
    obtain ⟨hfix, hcd⟩ := hkeep st1.data hP ((hm1.regs .rsp _ hRsp0).trans (eval_ptr rfl 1024))
      (hm1.regs .rbx _ hRbx0) (hm1.regs .r13 _ hR130) (hm1.regs .rbp _ hRbp0) hm1.df
    subst hcl
    exact ⟨hpc1, hlt, hH.ge, hfix, by rw [hn0, Nat.mul_zero, Nat.add_zero]; exact hcd, hP.s8, hP.s16, hP.s64, hP.s72,
      hP.s80, hP.s88⟩
  · -- The groups.
    have hc : (SBool.cmp .eq .W64 gsS (.lit 0)).eval (EC F st.data) = false := hcc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq] at hc
    have hn0 : cl / 4 ≠ 0 := fun h => hc (((hgs0 st.data).mpr h).trans rfl)
    have hP := cA_postW hM.fNw hwf hm1 hS01 rfl hww.2 hc1 hc2 hgs hcb hH.rdi hH.rsi
    have hbx1 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := hm1.regs .rbx _ hRbx1
    have h131 : st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 := hm1.regs .r13 _ hR131
    have hbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := hm1.regs .rbp _ hRbp1
    have hsp1 : rspOf st1.data = F + BitVec.ofNat 64 1024 := (hm1.regs .rsp _ hRsp1).trans (eval_ptr rfl 1024)
    obtain ⟨hfix, hcd⟩ := hkeep st1.data hP hsp1 hbx1 h131 hbp1 hm1.df
    obtain ⟨n, hn⟩ : ∃ n, n = cl / 4 := ⟨_, rfl⟩
    have hn4 : i * w + 4 * n ≤ min (e * w) len := by omega
    have hnp : 0 < n := by omega
    have hMN : MemN F (base + BitVec.ofNat 64 (200 * (i * w))) n st1.data.dmem :=
      (hM.of_sameOutside hfix.frame hfix.kept).memN hsw hn4 hnp
    have hG0 : GHead k st1.data F (base + BitVec.ofNat 64 (200 * (i * w))) n 0 st1 := by
      refine ⟨hpc1, hnp, ⟨hsp1, ?_, ?_, hbx1.trans hfx.rbx, h131.trans hfx.r13, hm1.df.trans hfx.df⟩, ?_, rfl,
        fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩
      · rw [hm1.regs .r12 _ hR12, hcb, add_ofNat, Nat.mul_zero, Nat.add_zero]
      · rw [hm1.regs .r14 _ hR14, show (Sym.load 0 1024 8).eval (EC F st.data) = (EC F st.data).load 0 1024 8 from rfl,
          load_eq (r := 0) rfl hMs.fMap (by decide), hfx.s0, add_ofNat, add_ofNat]
        congr 2
        omega
      · rw [hm1.regs .r15 _ hR15, hgs, hn, Nat.sub_zero]
    refine Eventually.monoW (groupsW hp hms hpm (by omega) hMN st1 hG0
      fun p h => hW p (h.elim (fun h => .inl (rg_of hM.sNw hM.hiLe (by omega) (by omega) h)) .inr)) fun st2 hD => ?_
    have hfr2 := hD.frame
    have hnot : ∀ o, o + 8 ≤ 2080 → 1024 ≤ o → o + 8 ≤ 1120 → word st2.data.dmem (F + BitVec.ofNat 64 o) =
        word st1.data.dmem (F + BitVec.ofNat 64 o) := fun o h1 h2 h3 =>
      hfr2.word fun t ht h => by unfold Lo at h; rcases h with h | h | h <;> revert h <;> range_omega
    subst hcl
    refine ⟨hD.pc, hlt, hH.ge, ⟨hD.regs.rsp, hD.regs.rbx, hD.regs.r13, hD.rbp.trans hfix.rbp, hD.regs.df,
      (hnot 1024 (by omega) (by omega) (by omega)).trans hfix.s0, (hnot 1048 (by omega) (by omega) (by omega)).trans
      hfix.s24, (hnot 1056 (by omega) (by omega) (by omega)).trans hfix.s32,
      (hnot 1064 (by omega) (by omega) (by omega)).trans hfix.s40, (hnot 1072 (by omega) (by omega) (by omega)).trans
      hfix.s48, (hnot 1080 (by omega) (by omega) (by omega)).trans hfix.s56, fun q hq => (hfr2 q fun h => hq (h.elim
        (fun h => .inl (rg_of hM.sNw hM.hiLe hsw (by omega) h))
        (fun h => .inr (frame_of_lo hM.fNw h)))).trans (hfix.frame q hq), hfix.kept.trans hD.kept⟩,
      ⟨fun t hlo ht j hj => ?_, fun t ht1 ht2 j hj => ?_⟩, (hnot 1032 (by omega) (by omega) (by omega)).trans
      (hn ▸ hP.s8), (hnot 1040 (by omega) (by omega) (by omega)).trans hP.s16,
      (hnot 1088 (by omega) (by omega) (by omega)).trans hP.s64, (hnot 1096 (by omega) (by omega) (by omega)).trans
      hP.s72, (hnot 1104 (by omega) (by omega) (by omega)).trans hP.s80,
      (hnot 1112 (by omega) (by omega) (by omega)).trans hP.s88⟩
    · by_cases hti : t < i * w
      · rw [hfr2.word fun i' hi' h => by unfold Lo at h; rcases h with h | h | h <;> revert h <;> range_omega]
        exact hcd.done t hlo hti j hj
      · have hd := hD.done (t - i * w) (by omega) j hj
        rw [add_ofNat, show 200 * (i * w) + (200 * (t - i * w) + 8 * j) = 200 * t + 8 * j by omega] at hd
        have hl : lanesAt st1.data.dmem (base + BitVec.ofNat 64 (200 * (i * w)) + BitVec.ofNat 64 (200 * (t - i * w))) =
            lanesAt m.dmem (base + BitVec.ofNat 64 (200 * t)) := by
          unfold lanesAt
          congr 1
          funext j'
          congr 1
          rw [add_ofNat, add_ofNat, add_ofNat,
            show 200 * (i * w) + (200 * (t - i * w) + 8 * j'.val) = 200 * t + 8 * j'.val by omega]
          exact hcd.rest t (by omega) (by omega) j'.val j'.isLt
        rw [hd, hl]
    · rw [hfr2.word fun i' hi' h => by unfold Lo at h; rcases h with h | h | h <;> revert h <;> range_omega]
      exact hcd.rest t (by omega) ht2 j hj

end

end

end X86.Pilot.KeccakOutputs
