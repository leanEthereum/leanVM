module

public import X86.Cfg.SpecWMapSumsA

/-!
# `kernels::map_sums`, every step's writes confined: the contract

The pilot's `final`, `to0`, `fromM`, `spec` over `wstep (Wt m)`: the last walk writes the frame and the output (`covO`),
the `DIV` the frame (`wM_s1`).
-/

namespace X86.Pilot.MapSums

open X86 X86.Sym X86.Cfg X86.Code.F.Kernels_map_sums_ea3dd269 X86.Pilot.MapSumsWalks X86.Pilot.Gf2Affine X86.Pilot.VecBytes

@[expose] public section

section
variable [XHostV] {k : Nat} {m : MachineData}

/-- **The copy out and the return.** -/
theorem finalW (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k m 6472 cT (XM m) (PT m) g st) :
    Eventually (wstep (Wt m)) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data)
      st := by
  have hn := hpre.nums
  have hF := hn.F
  have hO := hn.O
  have hfx := hA.fixed
  have hb0 : (cT.envAt k g st.data).regions[0]? = some (Fb m, 6480) := by rw [← fb17 hfx]; rfl
  have hb1 : (cT.envAt k g st.data).regions[1]? = some (outA m, 1024) := by rw [← out9 hfx]; rfl
  have hal : ((cT.envAt k g st.data).base 0).toNat % 2 ^ 4 = 0 := by
    rw [Env.base_eq hb0]
    exact (fb_al hpre).1
  refine walk_thenW hp wT hA.wf (by walk_ret) (NC15Model.cov2 wT wT_w hb0 hb1 (covF hn) (covO hn)) hA.pc
      (hA.m.withAlign hal)
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  obtain ⟨hpc2, hsp2, hsv, hso⟩ := hA.exit hm' hpc' okT
  have hreg := wI_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hreg
  have hmv := movedT
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hmv
  refine ⟨hpc2, hsp2, fun nn hnn b hb => ?_, hso.mono fun a h => ?_, hsv⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro t ht
    have h := region_bitF hm' hA.wf (r := 1) (o := 16 * nn + b) (sz := 1024) (by rw [hreg.2]; rfl) (by omega)
      (hmv (16 * nn + b) (by omega) t ht) ht
    rw [Env.base_eq hb1] at h
    rw [h, sumByte_bit _ _ _ ht]
    simp only [NF.eval, xorAll, Atom.eval, Bool.false_xor, Bool.xor_false]
    rw [Env.base_eq hb0, show 5376 + (16 * nn + b) = 5376 + 16 * nn + b by omega]
    exact hA.p nn hnn b hb t ht
  · rcases h with h | ⟨q, hq, B, sz, hbq, h1, h2⟩
    · exact h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [hb0, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        left
        rw [inRange_iff (by omega)]
        simp only at h1 h2
        omega
      · rw [hb1, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        right
        rw [inRange_iff (by omega)]
        simp only at h1 h2
        omega

/-- **The first head**: after the `DIV`, quarter 0's first turn. -/
theorem to0W (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hD : At k m 6472 c23 (XM m) (P23 m) g st) :
    Eventually (wstep (Wt m)) (fun st2 => ∃ g', At k m 6472 (cI 0) (XM m) (PI m 0) g' st2) st := by
  have hn := hpre.nums
  have hfx := hD.fixed
  obtain ⟨hq, hn0⟩ := hD.p
  have hb0 : (c23.envAt k g st.data).regions[0]? = some (Fb m, 6480) := by rw [← fb17 hfx]; rfl
  refine hD.walkW hp w23 (by walk_ret)
    (allWithin_box w23 w23_w (r := 0) (lo := 0) (hi := 6472) hb0 (by decide) (covF hn)) ⟨fun st' ⟨hm', _, hpc'⟩ =>
        .done _ ⟨gOf σ0 (c23.envAt k g st.data), ?_⟩,
    trivial⟩
  let E := c23.envAt k g st.data
  have h3 : g 3 = wordsA m := hfx.regs .rdx
  have h5 : g 5 = mapsA m := hfx.regs .rdi
  have h2 : (g 2).toNat = lenOf m := by rw [show g 2 = m.regs.get64 .rcx from hfx.regs .rcx]; rfl
  have hs8 := g8 hfx
  have e17 : gOf σ0 E 17 = Fb m := (show gOf σ0 E 17 = g 17 from rfl).trans (fb17 hfx)
  have e9 : gOf σ0 E 9 = outA m := (show gOf σ0 E 9 = g 9 from rfl).trans (out9 hfx)
  have e22 : gOf σ0 E 22 = BitVec.ofNat 64 0 := rfl
  have hi0 : iOf (gOf σ0 E) = 0 := by
    show (gOf σ0 E 22).toNat / 128 = 0
    rw [e22]
    rfl
  have e20 : gOf σ0 E 20 = BitVec.ofNat 64 (lenOf m + sOf m - sOf m * 0) := by
    show BinOp.apply .add .W64 (g 8) (g 2) = _
    apply BitVec.eq_of_toNat_eq
    rw [add_toNat, hs8, h2, BitVec.toNat_ofNat]
    have := hn.s32
    have := hn.l32
    omega
  have e21 : gOf σ0 E 21 = mapsA m + BitVec.ofNat 64 (24 + 32 * 0) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 5) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h5, BitVec.add_comm]
  have e23 : gOf σ0 E 23 = wordsA m + BitVec.ofNat 64 (32 + 8 * sOf m * 0) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 3) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h3, BitVec.add_comm, Nat.mul_zero, Nat.add_zero]
  have e24 : gOf σ0 E 24 = wordsA m + BitVec.ofNat 64 (8 * sOf m * 0) := by
    show g 3 = _
    rw [h3, Nat.mul_zero, BitVec.add_zero]
  have e25 : gOf σ0 E 25 = mapsA m + BitVec.ofNat 64 (128 * 0 + 32 * 0) := by
    show g 5 = _
    rw [h5, BitVec.add_zero]
  have hPn : PI m 0 (gOf σ0 E) st'.data := by
    refine ⟨hq, by rw [hi0, e22]; rfl, by rw [hi0]; omega, by rw [hi0]; exact e20, e21, by rw [hi0]; exact e23,
      by rw [hi0]; exact e24, by rw [hi0]; exact e25, fun f hf h hh p hp => ?_, fun r hr => absurd hr (by omega)⟩
    rw [hm'.vregs _ _ (zeros_at zeros23 hf hh), zero_bit, hi0]
    rfl
  have hfr := fresh_head hpre (o := 0) (by omega) hn0 e17 e9 (by rw [e24, Nat.mul_zero, Nat.mul_zero])
    (by rw [e25]) 0
  have h23 : gOf σ0 E 23 = gOf σ0 E 24 + BitVec.ofNat 64 32 := by
    rw [e23, e24, addr_add]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  have h21 : gOf σ0 E 21 + gOf σ0 E 22 = gOf σ0 E 25 + BitVec.ofNat 64 24 := by
    rw [e21, e22, e25, BitVec.add_zero, addr_add]
  have hpc2 : st'.pc = Host.addrOf (k + (cI 0).i) := hpc'
  have hal : ∀ q ∈ (cI 0).aliases, q.1.eval ((cI 0).envAt k (gOf σ0 E) st'.data) =
      ((cI 0).envAt k (gOf σ0 E) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    aliases_head h23 h21
  exact hD.next hm' hpc2 ok0 hfr hal xm_nil hPn

/-- **Back from `memset`**: with no maps, `transpose_bytes` of the zero sums; else the `DIV` and the first head. -/
theorem fromMW (hp : Placed code k) (htb : SpecW (Labels.label tbL) TransposeBytes.Pre TransposeBytes.Wt
    TransposeBytes.Post)
    (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState} (hM : At k m 6472 cM (XM m) (PM m) g st) :
    Eventually (wstep (Wt m)) (fun st2 => (∃ g', At k m 6472 cT (XM m) (PT m) g' st2) ∨
      ∃ g', At k m 6472 (cI 0) (XM m) (PI m 0) g' st2) st := by
  have hn := hpre.nums
  have hF := hn.F
  have hfx := hM.fixed
  have hs8 := g8 hfx
  have hb0 : (cM.envAt k g st.data).regions[0]? = some (Fb m, 6480) := by rw [← fb17 hfx]; rfl
  have hr := wM_regs
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨htbS, hdx⟩, hr14⟩ := hr
  have key : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 4) (.var 4)) (.lit 0)).eval
      (cM.envAt k g st.data) = b → (b = true ↔ nOf m = 0) := by
    intro b hb
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 4) (g 4)) (BitVec.ofNat 64 0) = b at hb
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq, ← BitVec.toNat_inj, g4 hfx]
    rfl
  refine hM.walkW hp wM (by walk_ret)
    (allWithin_box wM wM_w (r := 0) (lo := 0) (hi := 6472) hb0 (by decide) (covF hn)) ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
        fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hz : nOf m = 0 := (key _ hc1.1).mp rfl
    have hww : writesWithin wM.S0 [(0, 4312, 4320)] = true := by
      have := okM0
      simp only [callOk, Bool.and_eq_true] at this
      exact this.2
    have hso := (hM.leaf hm1 hww).2
    refine Eventually.monoW (callTW hpre htb hM hb0 hm1 hpc1 htbS okM0 (by decide) fun r hr b hb t ht => ?_) fun _ h =>
        .inl h
    rw [memByte_same hso fun h => ?_, show 4320 + 64 * r + b = 4320 + (64 * r + b) by omega,
      hM.p (64 * r + b) (by omega), hz]
    · simp [sumBit_zero]
    · obtain ⟨q, hq, B, sz, hbq, -, h2⟩ := h
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb0, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, -⟩ := hbq
      simp only at h2
      rw [toN (by omega)] at h2
      omega
  · have hnz : nOf m ≠ 0 := fun h => absurd ((key _ hc1.1).mpr h) (by decide)
    simp only [Stop.Ok] at hpc1
    have hdp : (divD .W32 .r14 :: code.drop 23).IsInfixAt Host.prog (k + 22) :=
      List.IsInfixAt.trans (show (divD .W32 .r14 :: code.drop 23).IsInfixAt code 22 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hd0 : (st1.data.regs.get (.low .rdx .W32)).toNat = 0 := by
      rw [hm1.getR hdx]
      rfl
    have hd1 : (st1.data.regs.get (.low .r14 .W32)).toNat ≠ 0 := by
      rw [hm1.getR hr14]
      show ((g 8).setWidth 32).toNat ≠ 0
      rw [BitVec.toNat_setWidth, hs8]
      have := hn.s0
      have := hn.s32
      omega
    have hst : st1 = ⟨st1.data, Host.addrOf (k + 22)⟩ := by rw [← hpc1]
    rw [hst]
    refine Eventually.bindW (div_okW rfl hdp hM.wf hm1 divSD hd0 hd1 (written_box wM_s1 (r := 0) hb0 (by decide) (covF
        hn))) fun st2 ⟨hm2, hpc2⟩ => ?_
    have hD : At k m 6472 c23 (XM m) (P23 m) (gOf σD (cM.envAt k g st.data)) st2 := by
      refine hM.next hm2 (by rw [hpc2, Nat.add_assoc]; rfl) okD (fresh_none (by decide))
        (fun q hq => absurd hq (by simp [c23])) xm_nil
        ⟨?_, by omega⟩
      show (BinOp.apply .udiv .W32 (UnOp.apply .trunc .W32 (g 2)) (g 8)).toNat = _
      simp only [BinOp.apply, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_udiv]
      rw [show g 2 = m.regs.get64 .rcx from hfx.regs .rcx, hs8]
      have h2 : (m.regs.get64 .rcx).toNat = lenOf m := rfl
      rw [h2]
      have := hn.s32
      have := hn.l32
      simp only [Width.bits]
      have e1 : lenOf m % 2 ^ 64 = lenOf m := Nat.mod_eq_of_lt (by omega)
      have e2 : lenOf m % 2 ^ 32 = lenOf m := Nat.mod_eq_of_lt (by omega)
      have e3 : sOf m % 2 ^ 32 = sOf m := Nat.mod_eq_of_lt (by omega)
      simp only [e1, e2, e3]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
    exact Eventually.monoW (to0W hp hpre hD) fun _ h => .inr h

/-- **The contract**: placed anywhere, with `memset`'s and `transpose_bytes`', `map_sums` writes each output byte as
the sum of its row's images. -/
theorem specW (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (htb : SpecW (Labels.label tbL) TransposeBytes.Pre TransposeBytes.Wt TransposeBytes.Post) : SpecW (Host.addrOf k)
        Pre Wt Post := by
  intro m hpre
  have hmem := wI_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hmem
  obtain ⟨⟨⟨⟨⟨⟨⟨m0, m1⟩, m2⟩, m3⟩, s0r⟩, s1r⟩, s2r⟩, -⟩ := hmem
  have h3 := wI3_regs
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨tb3, s3r⟩ := h3
  have t0 := stores0
  have t1 := stores1
  have t2 := stores2
  simp only [Bool.and_eq_true] at t0 t1 t2
  have hw3 : writesWithin wI3.S3 [(0, 4312, 4320), (0, 5088, 5344)] = true := by
    have := okX3
    simp only [callOk, Bool.and_eq_true] at this
    exact this.2
  have q3 : ∀ g st, At k m 6472 (cI 3) (XM m) (PI m 3) g st → Eventually (wstep (Wt m)) (Ret m) st :=
    fun g st hA => quarterW hp hpre (by decide) wI3' (wI_w 3 (by decide)) vregs3 m3 okC3 (fun _ _ => rfl)
      (fun g st hA st' hh hl => by
        have hb0 : ((cI 3).envAt k g st.data).regions[0]? = some (Fb m, 6480) := by rw [← fb17 hA.fixed]; rfl
        exact Eventually.bindW (callTW hpre htb hA hb0 hh.1 hh.2.2 tb3 okX3 (by decide)
          (sums_after hpre (by decide) hA hh.1 stores3 s3r hw3 (lo3 hb0) hl))
          fun st2 ⟨_, hT⟩ => finalW hp hpre hT) hA
  have q2 : ∀ g st, At k m 6472 (cI 2) (XM m) (PI m 2) g st → Eventually (wstep (Wt m)) (Ret m) st :=
    fun g st hA => quarterW hp hpre (by decide) wI2' (wI_w 2 (by decide)) vregs2 m2 okC2 (fun _ _ => trivial)
      (fun g st hA st' hh hl => q3 _ _ (exitQ hpre (o := 2) (by decide) t2.1 t2.2 s2r okX2 hA hh hl)) hA
  have q1 : ∀ g st, At k m 6472 (cI 1) (XM m) (PI m 1) g st → Eventually (wstep (Wt m)) (Ret m) st :=
    fun g st hA => quarterW hp hpre (by decide) wI1' (wI_w 1 (by decide)) vregs1 m1 okC1 (fun _ _ => trivial)
      (fun g st hA st' hh hl => q2 _ _ (exitQ hpre (o := 1) (by decide) t1.1 t1.2 s1r okX1 hA hh hl)) hA
  have q0 : ∀ g st, At k m 6472 (cI 0) (XM m) (PI m 0) g st → Eventually (wstep (Wt m)) (Ret m) st :=
    fun g st hA => quarterW hp hpre (by decide) wI0' (wI_w 0 (by decide)) vregs0 m0 okC0 (fun _ _ => trivial)
      (fun g st hA st' hh hl => q1 _ _ (exitQ hpre (o := 0) (by decide) t0.1 t0.2 s0r okX0 hA hh hl)) hA
  refine Eventually.bindW (toMW hp hms hpre) fun st1 ⟨_, hM⟩ => ?_
  refine Eventually.bindW (fromMW hp htb hpre hM) fun st2 h2 => ?_
  rcases h2 with ⟨_, hT⟩ | ⟨_, hI⟩
  · exact finalW hp hpre hT
  · exact q0 _ _ hI

end

end

end X86.Pilot.MapSums
