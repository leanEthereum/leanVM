module

public import X86.Pilot.WitPH265A

/-!
# `Witness::prove`'s head: the slices' block (walk `w281`, `malloc`, cut 281 to 287)

Walk `w281` (the empty case's stops at 308 and 317 need no chunk, refuted), `malloc(16 * 2 ^ slot_log)` by libc's
contract (`mlCall`), cut 287 (`m287_of`: `SB` with the new block, `sbMl`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

/-- The slices' block size, 16 bytes per chunk. -/
theorem size281 {s : Nat} (hs : s ≤ 10) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 (2 ^ s)) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (2 ^ s * 16) := by
  have : ∀ s < 11, BinOp.apply .shl .W64 (BitVec.ofNat 64 (2 ^ s)) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (2 ^ s * 16) := by decide +kernel
  exact this s (by omega)

section
variable [XHost] [AllocModel]

/-- **`SB` through a walk to `malloc` and the call**, the new block owned. -/
theorem sbMl {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 st2 : MachineState} (a : SB C R K m seg rl [] st) (h : CS m 8 st st1)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m 32 0 stack st1.data))
    (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data)
    (hrbp : st2.data.regs.get64 .rbp = st.data.regs.get64 .rbp) {p : BitVec 64} {N : Nat}
    (hnone : ∀ i < N, st1.data.dmem.get? (p + BitVec.ofNat 64 i) = none) :
    SB C R K m seg rl [(p, N)] st2 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have bd := a.hk.bd
  have hx : CXOk K 32 0 stack := ⟨by decide, by decide, by omega⟩
  have kf : ∀ x, 32 ≤ x → 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    hcFw hK hpre bd h hx hf (by omega) h2 (.inr (by omega))
  have own : ∀ v xs, 64 ≤ v → v + 24 ≤ 87936 → OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs →
      OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs := fun v xs h1 h2 hO =>
    hcOwn hK hpre bd h hx hf hk hlv (by omega) h2 (.inr (by omega)) hO
  obtain ⟨cp, cw, cmu⟩ := a.kp.claim
  have cp' : OwnV m st.data.dmem (at' (B m) 1440) _ := cp
  have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) _ := cw
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [aG] at cp'
  rw [e1464] at cw'
  have hps2 := hcPsSame hK hpre bd a.hk.sep h hx hf
  have hc := ecnt (cn_le hpre).2
  have wO := a.wws.1.own (by rw [hc]; have := cn_pos m; omega)
  rw [hc] at wO
  have w128 := kf 128 (by decide) (by decide)
  refine ⟨hkCall hK hpre a.hk h (by decide) hx (.inr ⟨rfl, rfl⟩) hsp2 hf hk hlv hcf2 hrbp,
    hcTr hK hpre bd a.hk.sep h hx hf hk hlv a.tr,
    ⟨(kf 544 (by decide) (by decide)).trans a.kp.o544, (kf 536 (by decide) (by decide)).trans a.kp.t536, ?_, ?_,
      ?_⟩, ?_, ?_⟩
  · show OwnV m st2.data.dmem (at' (B m) 1440) _
    rw [aG]; exact own _ _ (by decide) (by decide) cp'
  · show OwnV m st2.data.dmem (at' (at' (B m) 1440) 24) _
    rw [e1464]; exact own _ _ (by decide) (by decide) cw'
  · rw [← cmu]
    show esAt st2.data.dmem (at' (at' (B m) 1440) 48) 16 = esAt st.data.dmem (at' (at' (B m) 1440) 48) 16
    rw [e1488]
    refine StackOpenHead.esAt_congr fun x hx' => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcWord hK hpre bd h hx hf (by omega) (by omega) (.inr (by omega))
  · rw [w128]
    refine ownS_keep a.wws (fun i hi => ?_) fun _ => ?_
    · rw [hc] at hi
      exact hcFresh hK hpre h hx hf (h.k1 _ (wO.2.2.1 i hi)) (a.wws.2 (by rw [hc]; have := cn_pos m; omega) i
        (by rw [hc]; exact hi)) (not_inRange_of_apart wO.2.2.2.2 wO.2.2.2.1 base_nw hi)
    · have h0' := wO.2.2.1 0 (by have := cn_pos m; omega)
      rw [BitVec.add_zero] at h0'
      rw [hlv _ (h.k1 _ h0'), hcWalkLive hK hpre h]
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 1440 (by decide) (by decide)) (kf 1448 (by decide) (by decide)),
      vb_fw (kf 1464 (by decide) (by decide)) (kf 1472 (by decide) (by decide)), w128]
    have hm' : ∀ r ∈ ([] ++ [(fw m st.data.dmem 128, cn m * 16), vb st.data.dmem (ab m 1440),
        vb st.data.dmem (ab m 1464)]) ++ old m st.data.dmem, r.2 ≠ 0 →
        Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
      intro r hr
      simp only [old, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact fun _ => ⟨wO.2.2.1, wO.2.2.2.1⟩
      · exact vecAt_map cp.1
      · have e : vb st.data.dmem (ab m 1464) = (ptrAt st.data.dmem (G m + BitVec.ofNat 64 1496),
            capAt st.data.dmem (G m + BitVec.ofNat 64 1496) * 16) := by
          unfold vb ab; rw [aG]
        rw [e]
        exact vecAt_map cw'.1
      · exact vecAt_map a.hk.seg.1
      · exact vecAt_map a.hk.rl.1
    exact ownB_alloc hpre bd a.hk.sep a.tr.2 h.k1 a.ob hm' hnone hps2

/-- **The slices' block** (281 to 287). -/
theorem s281 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hml : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st : MachineState} (a : M281 C R K k m seg rl st) :
    Eventually stepX (fun st' => ∃ p, M287 C R K k m seg rl p st') st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.sb.hk.bd
  obtain ⟨hsl, hcl⟩ := cn_le hpre
  have hc := ecnt hcl
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 287)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E SF265 st.data := by match_with using [SF265] [hrsp] [hg, h0, h8, a1, a2, hga]
  have hr12 : E.regs .r12 = cnt m := a.r12
  have hc0 : cnt m ≠ 0#64 := fun he => by
    have := congrArg BitVec.toNat he
    rw [hc] at this
    have := cn_pos m
    simp at *
    omega
  have hand : BinOp.apply .and .W64 (cnt m) (cnt m) = cnt m := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  walk_keep hp w281 hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hr12] at hc1
    rw [hand] at hc1
    exact hc0 hc1.2
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hr12] at hc1
    rw [hand] at hc1
    exact hc0 hc1.2
  ok_split w281_ok with kp di sp r14 l24 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide))
      (by decide)
  have h : CS m 8 st st1 :=
    ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
  have hdn : (reg st1.data .rdi).toNat = cn m * 16 := by
    have e : reg st1.data .rdi = BitVec.ofNat 64 (cn m * 16) := by
      refine (reg_of hm1 di).trans ?_
      show BinOp.apply .shl .W64 (E.regs .r12) (BitVec.ofNat 64 4) = _
      rw [hr12]
      exact size281 hsl
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hr : ∀ r ∈ [Reg64.rbx, .rdx, .rbp, .r12, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_all hm1 kp (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)
  have hx : CXOk K 32 0 stack := ⟨by decide, by decide, by omega⟩
  refine mlCall hK hml hpre bd h (by rw [hdn]; have := cn_pos m; omega) hpc1
    fun st2 hpc2 hsp2 hf hk hlv hcf2 hcs2 hr0 hF _ hAd => .done _ ⟨reg st2.data .rax, ?_⟩
  rw [hdn] at hF hAd
  have hnone : ∀ i < cn m * 16, st1.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = none := hF.2.1
  have kf : ∀ x, 32 ≤ x → 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    hcFw hK hpre bd h hx hf (by omega) h2 (.inr (by omega))
  refine ⟨hpc2, sbMl hK hpre a.sb h hsp2 hf hk hlv hcf2 ((hcs2 .rbp rfl).trans (hr .rbp (by simp))) hnone,
    ⟨hr0, hAd.1, hF.2.2.1, hF.1, hF.2.2.2, fun i hi => bd_gone bd (none_of_kept h.k1 (hnone i hi))⟩, rfl,
    (hcs2 .r12 rfl).trans ((hr .r12 (by simp)).trans a.r12), ?_,
    (hcs2 .r15 rfl).trans ((hr .r15 (by simp)).trans a.r15),
    (kf 416 (by decide) (by decide)).trans a.w416, (kf 120 (by decide) (by decide)).trans a.w120⟩
  exact (hcs2 .r14 rfl).trans ((reg_of hm1 r14).trans a.rdx)

end

end

end X86.Pilot.WitPHead
