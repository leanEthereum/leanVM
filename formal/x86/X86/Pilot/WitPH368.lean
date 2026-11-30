module

public import X86.Pilot.WitPH357S

/-!
# `Witness::prove`'s head: a table's `malloc` (walk `w368`, cut 368 to 371)

The zero-size branch refuted, `malloc(16 tl m i)`: the block joins the owned ones (`qMl`), `MB`.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept seg8)

@[expose] public section

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- The blocks `Q343` owns are data memory, not wrapping. -/
theorem qMap {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} {seg rl : List V}
    {rs : List (BitVec 64 × Nat)} {st : MachineState} (a : Q343 C R K m seg rl rs st)
    (hrs : ∀ r ∈ rs, r.2 ≠ 0 → Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2) :
    ∀ r ∈ (rs ++ ob343 m st.data.dmem) ++ old m st.data.dmem, r.2 ≠ 0 →
      Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
  intro r hr
  simp only [List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · exact hrs r hr
  · simp only [ob343, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · intro h0
      obtain ⟨-, -, wM, wN, -⟩ := a.kt.words.1.own (by simp only at h0; omega)
      exact ⟨wM, wN⟩
    · intro h0
      obtain ⟨-, -, wM, wN, -⟩ := a.kt.wws.1.own (by simp only at h0; omega)
      exact ⟨wM, wN⟩
    · exact vecAt_map a.kt.kp.claim.1.1
    · have e : vb st.data.dmem (ab m 1464) = vb st.data.dmem (at' (ab m 1440) 24) := by rw [ab_add]
      rw [e]
      exact vecAt_map a.kt.kp.claim.2.1.1
  · simp only [old, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact vecAt_map a.hk.seg.1
    · exact vecAt_map a.hk.rl.1

/-- **`Q343` through a walk to `malloc` and the call**, the new block owned. -/
theorem qMl {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {rs : List (BitVec 64 × Nat)} {st st1 st2 : MachineState} (a : Q343 C R K m seg rl rs st)
    (h : CS m 8 st st1) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m 32 0 stack st1.data))
    (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data)
    (hrbp : st2.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hrs : ∀ r ∈ rs, r.2 ≠ 0 → Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2) {p : BitVec 64} {N : Nat}
    (hnone : ∀ i < N, st1.data.dmem.get? (p + BitVec.ofNat 64 i) = none) :
    Q343 C R K m seg rl ((p, N) :: rs) st2 := by
  have hx : CXOk K 32 0 stack := ⟨by decide, by decide, by omega⟩
  have q2 := qCall hK hpre a h hx (.inl ⟨rfl, rfl⟩) hsp2 hf hk hlv hcf2 hrbp
  have bd := a.hk.bd
  have kf : ∀ x, (x = 784 ∨ x = 792 ∨ x = 808 ∨ x = 816) ∨ (x = 400 ∨ x = 408 ∨ x = 128 ∨ x = 416 ∨ x = 1440 ∨
      x = 1448 ∨ x = 1464 ∨ x = 1472) → fw m st2.data.dmem x = fw m st.data.dmem x := fun x hx' =>
    hcFw hK hpre bd h hx hf (by omega) (by omega) (by omega)
  refine ⟨q2.hk, q2.tr, q2.kt, ?_⟩
  rw [old_eq fun o ho => kf o (.inl ho), ob343_eq fun x hx => kf x (.inr hx)]
  exact ownB_alloc hpre bd a.hk.sep a.tr.2 h.k1 a.ob (qMap a hrs) hnone (hcPsSame hK hpre bd a.hk.sep h hx hf)

omit [XHost] in
/-- The first table's block (second turn) is data memory, not wrapping. -/
theorem tbsMap {m : MachineData} {i : Nat} {d : DataMem} [XHost] (t : T343 m i d) :
    ∀ r ∈ tbs m d i, r.2 ≠ 0 → Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 := by
  intro r hr
  unfold tbs at hr
  split at hr
  · rename_i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact vecAt_map (t.t0 hi).1
  · simp at hr

/-- **A table's `malloc`** (368 to 371). -/
theorem s368 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hml : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {i : Nat} {st : MachineState} (a : M368 C R K k m seg rl i st) :
    Eventually stepX (fun st2 => ∃ p, M371 C R K k m seg rl i p st2) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.q.hk.bd
  have hs := szOk hpre a.t.lt
  obtain ⟨-, -, -, hpos, hlt⟩ := hs
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 371)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E SF343 st.data := by match_with using [SF343] [hrsp] [hg, h0, h8, a1, a2, hga]
  have hrdi : E.regs .rdi = BitVec.ofNat 64 (16 * tl m i) := a.rdi
  walk_keep hp w368 hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hrdi] at hc1
    rw [show BinOp.apply .and .W64 (BitVec.ofNat 64 (16 * tl m i)) (BitVec.ofNat 64 (16 * tl m i)) =
      BitVec.ofNat 64 (16 * tl m i) by simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]] at hc1
    have := congrArg BitVec.toNat hc1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  ok_split w368_ok with kp sp l24 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide))
      (by decide)
  have h : CS m 8 st st1 :=
    ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
  have hr : ∀ r ∈ [Reg64.rbx, .rdi, .rbp, .r12, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_all hm1 kp (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hdn : (reg st1.data .rdi).toNat = 16 * tl m i := by
    rw [show reg st1.data .rdi = reg st.data .rdi from hr .rdi (by simp), a.rdi, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hx : CXOk K 32 0 stack := ⟨by decide, by decide, by omega⟩
  refine mlCall hK hml hpre bd h (by rw [hdn]; omega) hpc1
    fun st2 hpc2 hsp2 hf hk hlv hcf2 hcs2 hr0 hF _ hAd => .done _ ⟨reg st2.data .rax, ?_⟩
  rw [hdn] at hF hAd
  have hnone : ∀ j < 16 * tl m i, st1.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 j) = none := hF.2.1
  have kf : ∀ x, 32 ≤ x → 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    hcFw hK hpre bd h hx hf (by omega) h2 (.inr (by omega))
  have hrbp : st2.data.regs.get64 .rbp = st.data.regs.get64 .rbp := (hcs2 .rbp rfl).trans (hr .rbp (by simp))
  have q2 := qMl hK hpre a.q h hsp2 hf hk hlv hcf2 hrbp (tbsMap a.t) hnone
  have e : tbs m st2.data.dmem i = tbs m st.data.dmem i :=
    tbs_eq (kf 8224 (by decide) (by decide)) (kf 8232 (by decide) (by decide))
  have lr : LR m i st2 := by
    refine ⟨(hcs2 .r15 rfl).trans ((hr .r15 (by simp)).trans a.lr.r15), ?_⟩
    rw [show reg st2.data .r12 = reg st.data .r12 from (hcs2 .r12 rfl).trans (hr .r12 (by simp))]
    exact a.lr.r12
  refine ⟨hpc2, ⟨e ▸ q2, ⟨hr0, hAd.1, hF.2.2.1, hF.1, hF.2.2.2, fun j hj => bd_gone bd (none_of_kept h.k1
    (hnone j hj))⟩, tCall hK hpre bd a.t h hx (by decide) hf hk hlv, lr,
    (hcs2 .r14 rfl).trans ((hr .r14 (by simp)).trans a.r14), (kf 59456 (by decide) (by decide)).trans a.z0,
    (kf 59464 (by decide) (by decide)).trans a.z8⟩, rfl, (hcs2 .rbx rfl).trans ((hr .rbx (by simp)).trans a.rbx)⟩

end

end

end X86.Pilot.WitPHead
