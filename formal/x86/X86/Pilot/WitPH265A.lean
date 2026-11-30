module

public import X86.Pilot.WitPH265Kit

/-!
# `Witness::prove`'s head: the chunks' count (walks `w265c` and `w280`, cut 265 to 280 to 281)

Walk `w265c` computes `2 ^ n_log` (RCX), the committed length rounded down to it (R15) and the chunks' count (R12,
`2 ^ slot_log`: the trap past `2 ^ 59 - 1` refuted), and stores the word weights' capacity at 416; walk `w280`
stores `2 ^ n_log` at 120.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept run_ok)

@[expose] public section

/-- `1 << n`, the committed length rounded down to it, the chunks' count. -/
theorem cnk : ∀ s < 11, ∀ n < 64, n + s < 64 →
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ n) ∧
    BinOp.apply .and .W64 (UnOp.apply .neg .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n)))
      (BitVec.ofNat 64 (2 ^ (n + s))) = BitVec.ofNat 64 (2 ^ n * 2 ^ s) ∧
    BinOp.apply .shr .W64 (BinOp.apply .and .W64 (UnOp.apply .neg .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
      (BitVec.ofNat 64 n))) (BitVec.ofNat 64 (2 ^ (n + s)))) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ s) := by
  decide +kernel

section
variable [XHost] [AllocModel]

/-- **The shape's words**: `instance.len()` is `n_log`, the committed length `2 ^ stack_log`. -/
theorem shWords {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) :
    ilen m = BitVec.ofNat 64 (shapeOf m).nLog ∧ reg m .r8 = BitVec.ofNat 64 (2 ^ ((shapeOf m).nLog +
      (shapeOf m).slotLog)) ∧ (shapeOf m).nLog + (shapeOf m).slotLog < 64 ∧ (shapeOf m).slotLog ≤ 10 := by
  have hok := run_ok hpre
  have hst := hpre.sh.stack
  unfold Shape.stackLog at hst hok
  have hsl := (cn_le hpre).1
  refine ⟨?_, ?_, hst, hsl⟩
  · unfold ilen
    rw [← hok.1]
    unfold instN
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hst)]
    exact hok.2

/-- **`SB` at cut 265.** -/
theorem sb265 {C : Callees} {R : Rep C} {K k : Nat} {m : MachineData} (hpre : Pre C R K m) {seg rl : List V}
    {st : MachineState} (a : H265 C R K k m seg rl st) : SB C R K m seg rl [] st := by
  have ob := a.ob
  rw [ecnt (cn_le hpre).2] at ob
  exact ⟨a.hk, a.tr, a.kp, a.wws, ob⟩

/-- **The chunks' count** (265 to 280). -/
theorem s265a {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {st : MachineState} (a : H265 C R K k m seg rl st) :
    Eventually stepX (M280 C R K k m seg rl) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.hk.bd
  obtain ⟨hil, hr8, hst, hsl⟩ := shWords hpre
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 280)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E SF265 st.data := by match_with using [SF265] [hrsp] [hg, h0, h8, a1, a2, hga]
  have hrbx : E.regs .rbx = BitVec.ofNat 64 (shapeOf m).nLog := a.rbx.trans hil
  have hr14 : E.regs .r14 = BitVec.ofNat 64 576460752303423488 := a.r14
  have hl : E.load 0 224 8 = BitVec.ofNat 64 (2 ^ ((shapeOf m).nLog + (shapeOf m).slotLog)) := by
    rw [load_eq (r := 0) rfl gM (by decide), ← hr8, ← a.hk.args.cmn]
    exact congrArg (word st.data.dmem) (aG m 192).symm
  obtain ⟨c1, c2, c3⟩ := cnk _ (by omega) _ (by omega) hst
  walk_keep hp w265c hwf a.pc hm as st1 hm1 hc1 hpc1
  · ok_split w265c_ok with kp ax cx dx sp r12 r15 l448 ww rg
    have hw : WS m 448 8 st st1 :=
      ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
        hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 448) (hi := 456) rfl (gN.mono (by decide))
          (by decide), hm1.df, by decide, by decide⟩
    have hr : ∀ r ∈ [Reg64.rbx, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr => reg_all hm1 kp (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp)
    refine .done _ ⟨hpc1, sbWS hK hpre (sb265 hpre a) hw (.inr (by decide)) (hr .rbp (by simp)),
      (hr .rbx (by simp)).trans a.rbx, ?_, (reg_of hm1 dx).trans a.r12, ?_, ?_, ?_⟩
    · refine (reg_of hm1 cx).trans ?_
      show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (E.regs .rbx) = _
      rw [hrbx, c1]; rfl
    · refine (reg_of hm1 r12).trans ?_
      show BinOp.apply .shr .W64 (BinOp.apply .and .W64 (UnOp.apply .neg .W64 (BinOp.apply .shl .W64
        (BitVec.ofNat 64 1) (E.regs .rbx))) (E.load 0 224 8)) (E.regs .rbx) = _
      rw [hrbx, hl, c3]; rfl
    · refine (reg_of hm1 r15).trans ?_
      show BinOp.apply .and .W64 (UnOp.apply .neg .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (E.regs .rbx)))
        (E.load 0 224 8) = _
      rw [hrbx, hl, c2]; rfl
    · unfold fw
      rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l448]
      exact a.r13
  · exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, hrbx, hr14, hl] at hc1
    simp [CmpOp.apply] at hc1
    have hs11 : (shapeOf m).slotLog < 11 := by omega
    have hn64 : (shapeOf m).nLog < 64 := by omega
    generalize (shapeOf m).nLog = n at hc1 hst hn64
    generalize (shapeOf m).slotLog = s at hc1 hst hs11
    revert hc1 hst
    revert hn64 n
    revert hs11 s
    decide +kernel

/-- **`2 ^ n_log` stored at 120** (280 to 281). -/
theorem s280 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {st : MachineState} (a : M280 C R K k m seg rl st) :
    Eventually stepX (M281 C R K k m seg rl) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.sb.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 281)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E SF265 st.data := by match_with using [SF265] [hrsp] [hg, h0, h8, a1, a2, hga]
  walk_keep hp w280 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w280_ok with kp sp l152 ww rg
  have hw : WS m 152 8 st st1 :=
    ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 152) (hi := 160) rfl (gN.mono (by decide))
        (by decide), hm1.df, by decide, by decide⟩
  have hr : ∀ r ∈ [Reg64.rbx, .rcx, .rdx, .rbp, .r12, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_all hm1 kp (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  refine .done _ ⟨hpc1, sbWS hK hpre a.sb hw (.inl (by decide)) (hr .rbp (by simp)),
    (hr .rbx (by simp)).trans a.rbx, (hr .rdx (by simp)).trans a.rdx, (hr .r12 (by simp)).trans a.r12,
    (hr .r15 (by simp)).trans a.r15, (hwFw hK hpre hw (by decide) (.inr (by decide))).trans a.w416, ?_⟩
  unfold fw
  rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l152]
  exact a.rcx

end

end

end X86.Pilot.WitPHead
