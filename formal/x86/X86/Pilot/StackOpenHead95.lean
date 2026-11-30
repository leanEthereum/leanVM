module

public import X86.Pilot.StackOpenHead62Kit
public import X86.Pilot.StackOpenHead47a

/-!
# `stack_open::open`'s head: the ring points' lengths (`h95`)

Walks `StackOpenWalksI.wPz` (the first point), `wPs` (point `t > 0`, against the first), `wPx` (the exit, to the claims'
loop): no memory written; each length `q_keccak_vars` by `Pre.ck.pts`.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksI X86.Code.F.Stack_open_open

@[expose] public section

theorem sub24 (n : Nat) (h : 24 ≤ n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n - 24) := by
  rw [addN]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show 18446744073709551592 + n = n - 24 + 2 ^ 64 by omega, Nat.add_mod_right]

theorem rsi_ne {N t : Nat} (ht : t < N) (hN : N ≤ 512) : (BitVec.ofNat 64 (24 * (N - t))).toNat ≠ 0 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem cnt_ne {N : Nat} (h0 : 0 < N) (hN : N ≤ 512) : (BitVec.ofNat 64 N).toNat ≠ 0 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

section
variable [XHost] [AllocModel]

/-- `At95Fix` through a step writing no memory and keeping its registers. -/
theorem At95Fix.move {K : Nat} {m : MachineData} {st st' : MachineState} (h : At95Fix K m st)
    (hd : st'.data.dmem = st.data.dmem) (hsp : rspOf st'.data = rspOf st.data) (hdf : st'.data.df = st.data.df)
    (e : ∀ r ∈ [Reg64.rax, .r10, .r12, .r11, .r15, .r14], reg st'.data r = reg st.data r) : At95Fix K m st' := by
  have ea := e .rax (by simp)
  refine ⟨Body.of_mem h.bd hd hsp hdf, by rw [hd]; exact h.cfg, by rw [hd, ea]; exact h.cb, by rw [hd, ea]; exact h.ood,
    (e .r10 (by simp)).trans h.r10, (e .r12 (by simp)).trans h.r12, (e .r11 (by simp)).trans h.r11,
    (e .r15 (by simp)).trans h.r15, (e .r14 (by simp)).trans h.r14, by rw [hd]; exact h.w96, by rw [hd]; exact h.w144,
    by rw [hd]; exact h.ws, by rw [hd]; exact h.psb, by rw [hd]; exact h.kp,
    by rw [hd]; exact h.ri⟩

/-- Point `t`'s length is `q_keccak_vars`. -/
theorem pt_len {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {t : Nat} (ht : t < nPts m) :
    lenAt m.dmem (at' (ptsP m) (24 * t)) = lenAt m.dmem (ptsP m) := by
  have hmem : vecE m.dmem (at' (ptsP m) (24 * t)) ∈ (ringOf m).points :=
    List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
  have := hpre.ck.pts _ hmem
  rw [vecE_length, qv_pos (by omega)] at this
  exact this

theorem nPts_le {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) : nPts m ≤ 512 := by
  have := hpre.ck.max
  simp only [ringOf, List.length_map, List.length_range] at this
  exact Nat.le_trans (Nat.le_add_right _ _) this

/-- **Point `t > 0`.** -/
theorem h95s {C : Callees} {K k : Nat} (hp : Placed code k) :
    ∀ m, Pre C K m → ∀ t st, At95 C K k m t st → 0 < t → t < nPts m → Eventually stepX (At95 C K k m (t + 1)) st := by
  intro m hpre t st a ht0 ht
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.kp
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hpts := nPts_le hpre
  have oP : RO K m (ptsP m) (24 * nPts m) := hpre.ro .ringPts trivial
  obtain ⟨pM, pN, pS, -, -⟩ := oP
  have pN' := pN
  unfold NoWrap at pN'
  have eP : (at' (ptsP m) (24 * t)).toNat = (ptsP m).toNat + 24 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨tM, tN⟩ := part_ok pM pN hk (b := at' (ptsP m) (24 * t)) (n := 24) (by omega) (by omega)
  obtain ⟨zM, zN⟩ := part_ok pM pN hk (b := ptsP m) (n := 24) (by omega) (by omega)
  have hSn := stack_nw' hpre
  have hin : ∀ {b : BitVec 64}, (ptsP m).toNat ≤ b.toNat → b.toNat + 24 ≤ (ptsP m).toNat + 24 * nPts m →
      ∀ q, InRange b 24 q → InRange (ptsP m) (24 * nPts m) q := fun h1 h2 q h => by
    rw [inRange_iff (by omega)] at h
    rw [inRange_iff pN]
    omega
  have aG1 := apart_G hpre (a := at' (ptsP m) (24 * t)) (n := 24) (by decide) fun q h =>
    notIn_of_apart pS pN hSn (hin (by omega) (by omega) q h)
  have aG2 := apart_G hpre (a := ptsP m) (n := 24) (by decide) fun q h =>
    notIn_of_apart pS pN hSn (hin (by omega) (by omega) q h)
  unfold Apart at aG1 aG2
  let E := Env.ofMachine st.data [(G m, 5456), (at' (ptsP m) (24 * t), 24), (ptsP m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨tM, tN⟩, ⟨zM, zN⟩] [hG, h0, h8, eP, pN', ht0, ht, hpts, aG1, aG2]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hrcx : st.data.regs.get64 .rcx = at' (ptsP m) (24 * t) := a.rcx
  have hm : Match E SA95s st.data := by
    match_with using [SA95s] [hrsp, hrcx] [hG, hal, h0, h8, hGa, eP, pN', ht0, ht, hpts]
    rw [show E.base 2 = ptsP m from Env.base_eq rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show E.load 0 176 8 = ptsP m
    rw [load_eq rfl (gM.of_kept hk) (by decide)]
    have := fx.w144
    rwa [aG hpre] at this
  have hr15 : E.regs .r15 = BitVec.ofNat 64 (nPts m) := fx.r15
  have hrsi : E.regs .rsi = BitVec.ofNat 64 (24 * (nPts m - t)) := a.rsi
  walk_keep hp wPs hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exact absurd (hrsi ▸ hc1) (rsi_ne ht hpts)
  · exact absurd (hr15 ▸ hc1.2.1) (cnt_ne (by omega) hpts)
  · exact absurd (hr15 ▸ hc1.2.1) (cnt_ne (by omega) hpts)
  rotate_left
  · exfalso
    apply hc1.1
    rw [load_eq rfl tM (by decide), load_eq rfl zM (by decide)]
    have e1 := ro_word hpre fx.bd (o := .ringPts) trivial trivial (off := 24 * t + 16)
      (by show 24 * t + 16 + 8 ≤ 24 * nPts m; omega)
    have e2 := ro_word hpre fx.bd (o := .ringPts) trivial trivial (off := 16)
      (by show 16 + 8 ≤ 24 * nPts m; omega)
    have e3 : at' (ptsP m) (24 * t) + BitVec.ofNat 64 16 = ptsP m + BitVec.ofNat 64 (24 * t + 16) := by
      simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e3]
    refine congrArg BitVec.toNat (e1.trans (Eq.trans ?_ e2.symm))
    have := pt_len hpre ht
    simp only [lenAt] at this
    show word m.dmem (ptsP m + BitVec.ofNat 64 (24 * t + 16)) = word m.dmem (ptsP m + BitVec.ofNat 64 16)
    rw [← e3]
    exact BitVec.eq_of_toNat_eq this
  -- the next point
  ok_split wPs_ok with kp0 cx0 dx0 si0 sp0 mm0 rg0
  have hww : writesWithin wPs.S2 [] = true := by simp only [writesWithin, mm0, List.all_nil]
  have hd : st1.data.dmem = st.data.dmem :=
    dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
  have hsp : rspOf st1.data = rspOf st.data := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp0]
    exact (eval_ptr rfl 32).trans hrsp.symm
  have hc := a.cont
  rw [← hd] at hc
  refine .done _ ⟨hpc1, fx.move hd hsp hm1.df fun r hr => ?_, by omega, ?_, ?_, hc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reg_all hm1 kp0 (by simp)
  · refine (reg_of hm1 cx0).trans ?_
    simp only [Sym.eval]
    rw [show E.regs .rcx = at' (ptsP m) (24 * t) from hrcx]
    simp only [BinOp.apply, low_W64, ext_W64, at']
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  · refine (reg_of hm1 si0).trans ?_
    simp only [Sym.eval]
    rw [hrsi, sub24 _ (by omega)]
    congr 1
    omega

/-- **The first point.** -/
theorem h95z {C : Callees} {K k : Nat} (hp : Placed code k) :
    ∀ m, Pre C K m → ∀ st, At95 C K k m 0 st → 0 < nPts m → Eventually stepX (At95 C K k m 1) st := by
  intro m hpre st a ht
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.kp
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hpts := nPts_le hpre
  have oP : RO K m (ptsP m) (24 * nPts m) := hpre.ro .ringPts trivial
  obtain ⟨pM, pN, pS, -, -⟩ := oP
  have pN' := pN
  unfold NoWrap at pN'
  obtain ⟨zM, zN⟩ := part_ok pM pN hk (b := ptsP m) (n := 24) (by omega) (by omega)
  have hSn := stack_nw' hpre
  have aG2 := apart_G hpre (a := ptsP m) (n := 24) (by decide) fun q h => notIn_of_apart pS pN hSn (by
    rw [inRange_iff (by omega)] at h
    rw [inRange_iff pN]
    omega)
  unfold Apart at aG2
  let E := Env.ofMachine st.data [(G m, 5456), (ptsP m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨zM, zN⟩] [hG, h0, h8, pN', ht, hpts, aG2]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hrcx : st.data.regs.get64 .rcx = ptsP m := a.rcx.trans (by
    show ptsP m + BitVec.ofNat 64 (24 * 0) = ptsP m
    rw [Nat.mul_zero]; exact BitVec.add_zero _)
  have hm : Match E SA95z st.data := by
    match_with using [SA95z] [hrsp, hrcx] [hG, hal, h0, h8, hGa, pN', ht, hpts]
    all_goals first
      | (rw [show E.base 1 = ptsP m from Env.base_eq rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
         show E.load 0 176 8 = ptsP m
         rw [load_eq rfl (gM.of_kept hk) (by decide)]
         have := fx.w144
         rwa [aG hpre] at this)
      | (rw [show E.base 1 = ptsP m from Env.base_eq rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
         exact hrcx)
  have hr15 : E.regs .r15 = BitVec.ofNat 64 (nPts m) := fx.r15
  have hrsi : E.regs .rsi = BitVec.ofNat 64 (24 * (nPts m - 0)) := a.rsi
  walk_keep hp wPz hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exact absurd (hrsi ▸ hc1) (rsi_ne ht hpts)
  · exact absurd (hr15 ▸ hc1.2.1) (cnt_ne ht hpts)
  · exact absurd (hr15 ▸ hc1.2.1) (cnt_ne ht hpts)
  rotate_left
  · exact absurd trivial hc1.1
  ok_split wPz_ok with kp0 cx0 dx0 si0 sp0 mm0 rg0
  have hww : writesWithin wPz.S2 [] = true := by simp only [writesWithin, mm0, List.all_nil]
  have hd : st1.data.dmem = st.data.dmem :=
    dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
  have hsp : rspOf st1.data = rspOf st.data := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp0]
    exact (eval_ptr rfl 32).trans hrsp.symm
  have hc := a.cont
  rw [← hd] at hc
  refine .done _ ⟨hpc1, fx.move hd hsp hm1.df fun r hr => ?_, by omega, ?_, ?_, hc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reg_all hm1 kp0 (by simp)
  · refine (reg_of hm1 cx0).trans ?_
    simp only [Sym.eval]
    rw [show E.regs .rcx = ptsP m from hrcx]
    simp only [BinOp.apply, low_W64, ext_W64, at']
  · refine (reg_of hm1 si0).trans ?_
    simp only [Sym.eval]
    rw [hrsi, sub24 _ (by omega)]
    congr 1
    omega

/-- **The points' loop's exit.** -/
theorem h95x {C : Callees} {K k : Nat} (hp : Placed code k) :
    ∀ m, Pre C K m → ∀ st, At95 C K k m (nPts m) st → Eventually stepX (At118 C K k m 0) st := by
  intro m hpre st a
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.kp
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hrsi : st.data.regs.get64 .rsi = 0#64 := a.rsi.trans (by rw [Nat.sub_self])
  have hm : Match E SA95x st.data := by match_with using [SA95x] [hrsp, hrsi] [hG, hal, h0, h8, hGa]
  walk_keep hp wPx hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split wPx_ok with kp0 cx0 dx0 si0 sp0 r90 mm0 rg0
  have hww : writesWithin wPx.S0 [] = true := by simp only [writesWithin, mm0, List.all_nil]
  have hd : st1.data.dmem = st.data.dmem :=
    dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
  have hsp : rspOf st1.data = rspOf st.data := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp0]
    exact (eval_ptr rfl 32).trans hrsp.symm
  have hc := a.cont
  rw [← hd] at hc
  have hw : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq rfl (gM.of_kept hk) ho
  have hlog := hpre.sh
  refine .done _ ⟨hpc1, fx.move hd hsp hm1.df fun r hr => ?_, Nat.zero_le _, (reg_of hm1 si0).trans rfl, ?_, ?_,
    (reg_of hm1 r90).trans rfl, hc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reg_all hm1 kp0 (by simp)
  · refine (reg_of hm1 dx0).trans ?_
    simp only [Sym.eval]
    rw [hw 128 (by decide)]
    have := fx.w96
    rw [aG hpre] at this
    rw [this, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, mulN, addN]
    congr 1
    omega
  · refine (reg_of hm1 cx0).trans ?_
    simp only [Sym.eval]
    rw [hw 120 (by decide)]
    have := fx.ws (88, word m.dmem (at' (comP m) 96)) (by simp [headWs])
    rw [show B m + BitVec.ofNat 64 88 = G m + BitVec.ofNat 64 120 from aG hpre 88] at this
    rw [this, shl1 (by show logN m < 64; omega)]
    rfl

/-- **A point's length checked**, or after the last to the claims' loop. -/
theorem h95 {C : Callees} {K k : Nat} (hp : Placed code k) : H95 C K k := fun m hpre t st a => by
  rcases Nat.lt_or_ge t (nPts m) with ht | ht
  · rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      exact Eventually.mono (h95z hp m hpre st a ht) fun _ h => .inl h
    · exact Eventually.mono (h95s hp m hpre t st a h0 ht) fun _ h => .inl h
  · have e : t = nPts m := Nat.le_antisymm a.le ht
    subst e
    exact Eventually.mono (h95x hp m hpre st a) fun _ h => .inr h

end

end

end X86.Pilot.StackOpenHead
