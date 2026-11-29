module

public import X86.Pilot.MapSumsSteps

/-!
# Pilot: `stable_keccak_gkr::kernels::map_sums`

The entry to `memset` and back (`toM`); with no maps, straight to `transpose_bytes`; else the `DIV` and the first head
(`toI`); the four quarters (`quarter`, `exitQ`); `transpose_bytes` from the last quarter or with no maps (`callT`);
the copy out and the return (`final`).
-/

namespace X86.Pilot.MapSums

open X86 X86.Sym X86.Cfg X86.Code.F.Kernels_map_sums X86.Pilot.MapSumsWalks X86.Pilot.Gf2Affine X86.Pilot.VecBytes

@[expose] public section

/-- `transpose_bytes`' label. -/
def tbL : Label := "_RNvNtNtNtCs6oLncNRssAI_17stable_primitives5field5lanes3x8615transpose_bytes"

theorem inLim_mem {E : Env} {lim : List (Nat × Nat × Nat)} {r lo hi : Nat} (hq : (r, lo, hi) ∈ lim)
    {B : BitVec 64} {sz : Nat} (hb : E.regions[r]? = some (B, sz)) {a : BitVec 64} (h1 : B.toNat + lo ≤ a.toNat)
    (h2 : a.toNat < B.toNat + hi) : InLim E lim a :=
  ⟨_, hq, B, sz, hb, h1, h2⟩

theorem inRange_off {B a : BitVec 64} {lo n : Nat} (hnw : B.toNat + lo + n ≤ 2 ^ 64)
    (h : InRange (B + BitVec.ofNat 64 lo) n a) :
    B.toNat + lo ≤ a.toNat ∧ a.toNat < B.toNat + lo + n := by
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h'
    · exact absurd h (Nat.not_lt_zero _)
    · exact h'
  rw [inRange_iff (by rw [toN (by omega)]; omega), toN (by omega)] at h
  exact h

theorem xm_frame3 {m : MachineData} {g g' : Nat → BitVec 64} {E : Env} (hb : E.regions[0]? = some (Fb m, 6480))
    (hn : Nums m) {lim clim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 6472)) = true)
    (hc : clim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 6472)) = true) :
    ∀ a, XM m g a ∨ InLim E lim a ∨ InLim E clim a → XM m g' a :=
  fun a h => h.elim id fun h => h.elim (fun h => xm_frame (g := g) hb hn hl a (.inr h))
    fun h => xm_frame (g := g) hb hn hc a (.inr h)

section
variable [Host] {k : Nat} {m : MachineData}

theorem fb_al (hpre : Pre m) : (Fb m).toNat % 16 = 0 ∧ (Fb m).toNat = (rspOf m).toNat - 6472 := by
  have h1 := hpre.sp
  have h2 := hpre.al
  have : (Fb m).toNat = (rspOf m).toNat - 6472 := by
    unfold Fb
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  omega

omit [Host] in
theorem fb_sub {o c : Nat} (hc : c ≤ o) (hn : (Fb m).toNat + o < 2 ^ 64) :
    Fb m + BitVec.ofNat 64 o - BitVec.ofNat 64 c = Fb m + BitVec.ofNat 64 (o - c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toN hn, toN (by omega), BitVec.toNat_ofNat]
  omega

/-- **To `memset` and back**: the sums zero. -/
theorem toM (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At k m 6472 cM (XM m) (PM m) g st) ⟨m, Host.addrOf k⟩ := by
  have hn := hpre.nums
  have hF := hn.F
  obtain ⟨hal, -⟩ := fb_al hpre
  have hwf : (cE.envAt k (fixedG m 6472) m).WF :=
    Env.wf_of ⟨⟨hpre.fMap, hpre.fNw⟩, ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr hpre.oF.symm)
  have hE := At.entry (X := XM m) (P := fun _ _ => True) (k := k) hwf trivial
  have hb0 : (cE.envAt k (fixedG m 6472) m).regions[0]? = some (Fb m, 6480) := rfl
  refine hE.walk hp wE (by walk_ret) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hr := wE_regs
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := hr
  have hdi : Memset.dst st1.data = Fb m + BitVec.ofNat 64 4320 :=
    (hm1.regs .rdi (.ptr 0 4320) r1).trans (eval_ptr hb0 4320)
  have hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 4312 :=
    (hm1.regs .rsp (.ptr 0 4312) r2).trans (eval_ptr hb0 4312)
  have hdx : Memset.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = 1024
    rw [hm1.regs .rdx (.lit 1024) r3]
    rfl
  have hsi : st1.data.regs.get64 .rsi = 0#64 := hm1.regs .rsi (.lit 0) r4
  have hz : Memset.zone st1.data = Fb m + BitVec.ofNat 64 4272 := by
    unfold Memset.zone
    rw [hsp, fb_sub (by omega) (by omega)]
  have hpm : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (hm1.df.trans rfl).trans hpre.df⟩
    · rw [hdi, hdx]; exact (hpre.fMap.shift (by omega)).of_kept hk1
    · rw [hdi, hdx]; exact hpre.fNw.shift (by omega) (by omega)
    · rw [hz]; exact (hpre.fMap.shift (by omega)).of_kept hk1
    · rw [hz]; exact hpre.fNw.shift (by omega) (by omega)
    · rw [hdi, hdx, hz]; unfold Apart; rw [toN (by omega), toN (by omega)]; omega
    · rw [hsp, toN (by omega)]; omega
  refine (hE.call (X' := XM m) (P' := PM m) hm1 hpc1 hms hpm (clim := [(0, 4272, 4312), (0, 4320, 5344)])
    (fun d2 hq => ⟨?_, hq.2.2.2⟩) rfl okM fun st2 hq =>
      ⟨fresh_none (by decide), fun q hq => absurd hq (by simp [cM]), ?_, ?_⟩).mono fun st2 h => ⟨_, h⟩
  · refine hq.2.2.1.mono fun a h => ?_
    rcases h with h | h
    · rw [hdi, hdx] at h
      obtain ⟨h1, h2⟩ := inRange_off (by omega) h
      exact inLim_mem (r := 0) (lo := 4320) (hi := 5344) (by simp) hb0 h1 (by omega)
    · rw [hz] at h
      obtain ⟨h1, h2⟩ := inRange_off (by omega) h
      exact inLim_mem (r := 0) (lo := 4272) (hi := 4312) (by simp) hb0 h1 (by omega)
  · exact xm_frame3 hb0 hn (by decide) (by decide)
  · intro j hj
    have h := congrArg (fun l => l[j]?) hq.1
    simp only [bytesOf, hdi, hdx, List.getElem?_map, List.getElem?_range hj, List.getElem?_replicate, hj,
      ite_true, Option.map_some, Option.some.injEq] at h
    unfold VecBytes.memByte
    rw [addr_add] at h
    rw [h]
    unfold Memset.byte
    rw [show reg st1.data .rsi = 0#64 from hsi]
    rfl


/-- **`transpose_bytes`**: with every row's sums in the frame, its columns. -/
theorem callT (hpre : Pre m) (htb : Spec (Labels.label tbL) TransposeBytes.Pre TransposeBytes.Post) {A : Cut}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k m 6472 A (XM m) P g st) (hb0 : (A.envAt k g st.data).regions[0]? = some (Fb m, 6480))
    {S : SState} {st1 : MachineState} (hm1 : Match (A.envAt k g st.data) S st1.data)
    (hpc1 : Stop.Ok (A.envAt k g st.data) k st1 (.call tbL 96)) (htbS : tbOk S = true)
    {lim : List (Nat × Nat × Nat)} (hok : callOk [] [] A cT 2 S lim climT = true)
    (hlim : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 6472)) = true)
    (hrows : ∀ r < 16, ∀ b < 64, ∀ t < 8,
      (memByte st1.data.dmem (Fb m + BitVec.ofNat 64 (4320 + 64 * r + b))).getLsbD t = sumBit m (nOf m) r b t) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At k m 6472 cT (XM m) (PT m) g' st2) st1 := by
  have hn := hpre.nums
  have hF := hn.F
  have hO := hn.O
  have hr := htbS
  simp only [tbOk, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨r1, r2⟩, r3⟩ := hr
  have hww : writesWithin S lim = true := by
    simp only [callOk, Bool.and_eq_true] at hok
    exact hok.2
  have hrow : TransposeBytes.rowsOf st1.data = Fb m + BitVec.ofNat 64 4320 :=
    (hm1.regs .rsi _ r1).trans (eval_ptr hb0 4320)
  have hout : TransposeBytes.outOf st1.data = Fb m + BitVec.ofNat 64 5376 :=
    (hm1.regs .rdi _ r2).trans (eval_ptr hb0 5376)
  have hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 4312 := (hm1.regs .rsp _ r3).trans (eval_ptr hb0 4312)
  have hW : TransposeBytes.W st1.data = Fb m + BitVec.ofNat 64 8 := by
    unfold TransposeBytes.W
    rw [hsp, fb_sub (by omega) (by omega)]
  have hk1 : Kept m.dmem st1.data.dmem := hA.kept.trans (hm1.kept hA.wf)
  have hso : SameOutside m.dmem st1.data.dmem (fun a => XM m g a ∨ InLim (A.envAt k g st.data) lim a) :=
    hA.frame.trans (hA.leaf hm1 hww).2
  have hkeep : ∀ {T : BitVec 64} {n : Nat}, Apart T n (Fb m) 6480 → Apart T n (outA m) 1024 → NoWrap T n →
      ∀ i < n, st1.data.dmem.get? (T + BitVec.ofNat 64 i) = m.dmem.get? (T + BitVec.ofNat 64 i) := by
    intro T n h1 h2 h3 i hi
    refine hso _ fun h => ?_
    unfold Apart NoWrap at *
    have ht : (T + BitVec.ofNat 64 i).toNat = T.toNat + i := toN (by omega)
    rcases xm_frame3 (g' := g) hb0 hn hlim (by decide : ([] : List (Nat × Nat × Nat)).all _ = true) _
      (h.elim .inl fun h => .inr (.inl h)) with h | h
    · rw [inRange_iff (by omega)] at h
      omega
    · rw [inRange_iff (by omega)] at h
      omega
  have hpc : TransposeBytes.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsp, toN (by omega)]; omega
    · rw [hW]; exact (hpre.fMap.shift (by omega)).of_kept hk1
    · rw [hW]; exact hpre.fNw.shift (by omega) (by omega)
    · rw [hrow]; exact (hpre.fMap.shift (by omega)).of_kept hk1
    · rw [hrow]; exact hpre.fNw.shift (by omega) (by omega)
    · rw [hout]; exact (hpre.fMap.shift (by omega)).of_kept hk1
    · rw [hout]; exact hpre.fNw.shift (by omega) (by omega)
    · rw [hrow, hW]; unfold Apart; rw [toN (by omega), toN (by omega)]; omega
    · rw [hout, hW]; unfold Apart; rw [toN (by omega), toN (by omega)]; omega
    · intro i hi
      rw [hkeep hpre.t1F hpre.t1O hpre.t1Nw i hi]
      exact hpre.t1At i hi
    · exact hpre.t1Nw
    · exact hpre.t1Al
    · rw [hW]; have := hpre.t1F; unfold Apart at this ⊢; rw [toN (by omega)]; omega
    · intro i hi
      rw [hkeep hpre.t2F hpre.t2O hpre.t2Nw i hi]
      exact hpre.t2At i hi
    · exact hpre.t2Nw
    · rw [hW]; have := hpre.t2F; unfold Apart at this ⊢; rw [toN (by omega)]; omega
    · exact hpre.t12
    · exact (hm1.df.trans hA.df).trans hpre.df
  refine (hA.call (X' := XM m) (P' := PT m) hm1 hpc1 htb hpc (clim := climT) (fun d2 hq => ⟨?_, hq.2.2⟩) rfl hok
    fun st2 hq => ⟨fresh_none (by decide), fun q hq => absurd hq (by simp [cT]), xm_frame3 hb0 hn hlim (by decide),
      ?_⟩).mono fun st2 h => ⟨_, h⟩
  · refine hq.2.1.mono fun a h => ?_
    rcases h with h | h
    · rw [hout] at h
      obtain ⟨h1, h2⟩ := inRange_off (by omega) h
      exact inLim_mem (r := 0) (lo := 5376) (hi := 6400) (by simp [climT]) hb0 h1 (by omega)
    · rw [hW] at h
      obtain ⟨h1, h2⟩ := inRange_off (by omega) h
      exact inLim_mem (r := 0) (lo := 8) (hi := 4312) (by simp [climT]) hb0 h1 (by omega)
  · intro nn hnn b hb t ht
    have h := hq.1 nn hnn b hb
    rw [hout, hrow, addr_add, addr_add] at h
    rw [show 5376 + 16 * nn + b = 5376 + (16 * nn + b) by omega, h,
      show 4320 + (64 * b + nn) = 4320 + 64 * b + nn by omega]
    exact hrows b hb nn hnn t ht

omit [Host] in
theorem sumByte_bit (c r b : Nat) {t : Nat} (ht : t < 8) : (sumByte m c r b).getLsbD t = sumBit m c r b t := by
  rw [sumByte, VecLanes.getLsbD_ofLanes _ (by decide) ht (by omega)]
  simp [Nat.mod_one]

/-- **The copy out and the return.** -/
theorem final (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k m 6472 cT (XM m) (PT m) g st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data)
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
  refine walk_then hp wT hA.wf (by walk_ret) hA.pc (hA.m.withAlign hal)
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
theorem to0 (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hD : At k m 6472 c23 (XM m) (P23 m) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At k m 6472 (cI 0) (XM m) (PI m 0) g' st2) st := by
  have hn := hpre.nums
  have hfx := hD.fixed
  obtain ⟨hq, hn0⟩ := hD.p
  refine hD.walk hp w23 (by walk_ret) ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨gOf σ0 (c23.envAt k g st.data), ?_⟩,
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
theorem fromM (hp : Placed code k) (htb : Spec (Labels.label tbL) TransposeBytes.Pre TransposeBytes.Post)
    (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState} (hM : At k m 6472 cM (XM m) (PM m) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At k m 6472 cT (XM m) (PT m) g' st2) ∨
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
  refine hM.walk hp wM (by walk_ret) ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hz : nOf m = 0 := (key _ hc1.1).mp rfl
    have hww : writesWithin wM.S0 [(0, 4312, 4320)] = true := by
      have := okM0
      simp only [callOk, Bool.and_eq_true] at this
      exact this.2
    have hso := (hM.leaf hm1 hww).2
    refine (callT hpre htb hM hb0 hm1 hpc1 htbS okM0 (by decide) fun r hr b hb t ht => ?_).mono fun _ h => .inl h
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
    refine Eventually.bind (div_ok rfl hdp hM.wf hm1 divSD hd0 hd1) fun st2 ⟨hm2, hpc2⟩ => ?_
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
    exact (to0 hp hpre hD).mono fun _ h => .inr h


/-- Where the contract returns. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The last quarter's writes: the return address of `transpose_bytes` and the quarter's rows. -/
theorem lo3 {g : Nat → BitVec 64} {d : MachineData} (hb0 : ((cI 3).envAt k g d).regions[0]? = some (Fb m, 6480))
    (a : BitVec 64) (h : InLim ((cI 3).envAt k g d) [(0, 4312, 4320), (0, 5088, 5344)] a) :
    a.toNat < (Fb m).toNat + 4320 ∨ (Fb m).toNat + 4320 + 256 * 3 ≤ a.toNat := by
  obtain ⟨q, hq, B, sz, hbq, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rw [hb0, Option.some.injEq, Prod.mk.injEq] at hbq <;> obtain ⟨rfl, -⟩ := hbq <;>
    simp only at h1 h2 <;> omega

/-- **The contract**: placed anywhere, with `memset`'s and `transpose_bytes`', `map_sums` writes each output byte as
the sum of its row's images. -/
theorem spec (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (htb : Spec (Labels.label tbL) TransposeBytes.Pre TransposeBytes.Post) : Spec (Host.addrOf k) Pre Post := by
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
  have q3 : ∀ g st, At k m 6472 (cI 3) (XM m) (PI m 3) g st → Eventually (step1 Host.exe) (Ret m) st :=
    fun g st hA => quarter hp hpre (by decide) wI3' vregs3 m3 okC3 (fun _ _ => rfl)
      (fun g st hA st' hh hl => by
        have hb0 : ((cI 3).envAt k g st.data).regions[0]? = some (Fb m, 6480) := by rw [← fb17 hA.fixed]; rfl
        exact (callT hpre htb hA hb0 hh.1 hh.2.2 tb3 okX3 (by decide)
          (sums_after hpre (by decide) hA hh.1 stores3 s3r hw3 (lo3 hb0) hl)).bind
          fun st2 ⟨_, hT⟩ => final hp hpre hT) hA
  have q2 : ∀ g st, At k m 6472 (cI 2) (XM m) (PI m 2) g st → Eventually (step1 Host.exe) (Ret m) st :=
    fun g st hA => quarter hp hpre (by decide) wI2' vregs2 m2 okC2 (fun _ _ => trivial)
      (fun g st hA st' hh hl => q3 _ _ (exitQ hpre (o := 2) (by decide) t2.1 t2.2 s2r okX2 hA hh hl)) hA
  have q1 : ∀ g st, At k m 6472 (cI 1) (XM m) (PI m 1) g st → Eventually (step1 Host.exe) (Ret m) st :=
    fun g st hA => quarter hp hpre (by decide) wI1' vregs1 m1 okC1 (fun _ _ => trivial)
      (fun g st hA st' hh hl => q2 _ _ (exitQ hpre (o := 1) (by decide) t1.1 t1.2 s1r okX1 hA hh hl)) hA
  have q0 : ∀ g st, At k m 6472 (cI 0) (XM m) (PI m 0) g st → Eventually (step1 Host.exe) (Ret m) st :=
    fun g st hA => quarter hp hpre (by decide) wI0' vregs0 m0 okC0 (fun _ _ => trivial)
      (fun g st hA st' hh hl => q1 _ _ (exitQ hpre (o := 0) (by decide) t0.1 t0.2 s0r okX0 hA hh hl)) hA
  refine Eventually.bind (toM hp hms hpre) fun st1 ⟨_, hM⟩ => ?_
  refine Eventually.bind (fromM hp htb hpre hM) fun st2 h2 => ?_
  rcases h2 with ⟨_, hT⟩ | ⟨_, hI⟩
  · exact final hp hpre hT
  · exact q0 _ _ hI

end

end

end X86.Pilot.MapSums
