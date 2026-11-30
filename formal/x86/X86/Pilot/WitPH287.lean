module

public import X86.Pilot.WitPH281

/-!
# `Witness::prove`'s head: into the slices' loop (walk `w287c`, cut 287 to 308)

Walk `w287c` (the null check refuted, `2 ^ n_log` past the committed length refuted) stores the word weights'
length at 424 and enters the loop at turn 0: RDX the committed words, RCX a chunk's bytes.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

/-- Unsigned comparisons of small numbers' words. -/
theorem leB {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) ∧
      (BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b) := by
  have ea : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  have eb : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  refine ⟨?_, ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  · unfold BitVec.ult; rw [ea, eb]
  · have := congrArg BitVec.toNat h; rw [ea, eb] at this; exact this

/-- A word times 8. -/
theorem mul8 (a : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (a * 8) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.ofNat_mul_ofNat a 8

/-- A block through writes that keep the registry and data memory. -/
theorem NB.keep [AllocModel] {m : MachineData} {d d' : DataMem} {p : BitVec 64} {N : Nat} (h : NB m d p N)
    (hk : Kept d d') (hl : live d' p = live d p) : NB m d' p N :=
  ⟨h.ne, by rw [hl]; exact h.lv, h.map.of_kept hk, h.nw, h.g, h.fr⟩

/-- `2 ^ n_log` and the committed length as numbers. -/
theorem nvBounds {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} [XHost] [AllocModel] (hpre : Pre C R K m) :
    nv m * cn m < 2 ^ 64 ∧ nv m ≤ nv m * cn m ∧ 0 < nv m ∧ nn m = BitVec.ofNat 64 (nv m) := by
  obtain ⟨-, -, hst, -⟩ := shWords hpre
  have h1 : nv m * cn m < 2 ^ 64 := by
    unfold nv cn; rw [← Nat.pow_add]; exact Nat.pow_lt_pow_right (by decide) hst
  exact ⟨h1, Nat.le_mul_of_pos_right _ (cn_pos m), Nat.two_pow_pos _, rfl⟩

section
variable [XHost] [AllocModel]

/-- **Into the slices' loop** (287 to 308). -/
theorem s287 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {p : BitVec 64} {st : MachineState} (a : M287 C R K k m seg rl p st) :
    Eventually stepX (L308 C R K k m seg rl p 0) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.sb.hk.bd
  obtain ⟨hb1, hb2, hb3, hnn⟩ := nvBounds hpre
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 308)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E SF265 st.data := by match_with using [SF265] [hrsp] [hg, h0, h8, a1, a2, hga]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have hl152 : E.load 0 152 8 = BitVec.ofNat 64 (nv m) := by
    rw [hld 152 (by decide), ← hnn, ← a.w120]; exact congrArg (word st.data.dmem) (aG m 120).symm
  have hrax : E.regs .rax = p := a.rax
  have hr15 : E.regs .r15 = BitVec.ofNat 64 (nv m * cn m) := a.r15
  have hc := leB (Nat.lt_of_le_of_lt hb2 hb1) hb1
  walk_keep hp w287c hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hrax] at hc1
    have hand : BinOp.apply .and .W64 p p = p := by simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [hand] at hc1
    exact a.blk.ne hc1
  · ok_split w287c_ok with kp ax bx cx dx sp r8 r13 l456 ww rg
    have hw : WS m 456 8 st st1 :=
      ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
        hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 456) (hi := 464) rfl (gN.mono (by decide))
          (by decide), hm1.df, by decide, by decide⟩
    have hr : ∀ r ∈ [Reg64.rbp, .r12, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr => reg_all hm1 kp (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp)
    refine .done _ ⟨hpc1, sbWS hK hpre a.sb hw (.inr (by decide)) (hr .rbp (by simp)),
      a.blk.keep hw.k1 (hwLive hK hpre hw _), (hwFw hK hpre hw (by decide) (.inl (by decide))).trans a.w416,
      (hwFw hK hpre hw (by decide) (.inl (by decide))).trans a.w120, ?_, cn_pos m, fun i hi => absurd hi (by omega),
      ?_, (reg_of hm1 bx).trans (hl152.trans hnn.symm), ?_, ?_, reg_of hm1 r8, (hr .r12 (by simp)).trans a.r12,
      (reg_of hm1 r13).trans hrax, ?_⟩
    · unfold fw
      rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l456]
      exact a.r14
    · refine (reg_of hm1 ax).trans ?_
      show BinOp.apply .add .W64 (E.regs .rax) (BitVec.ofNat 64 8) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hrax]
    · refine (reg_of hm1 cx).trans ?_
      show BinOp.apply .mul .W64 (E.load 0 152 8) (BitVec.ofNat 64 8) = _
      rw [hl152, mul8]
    · refine (reg_of hm1 dx).trans ?_
      show E.load 0 240 8 = _
      rw [hld 240 (by decide), Nat.mul_zero, BitVec.add_zero, ← a.sb.hk.args.cmp]
      exact congrArg (word st.data.dmem) (aG m 208).symm
    · exact ((hr .r15 (by simp)).trans a.r15).trans (by rw [Nat.sub_zero])
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hl152, hr15, hc.1, hc.2] at hc1
    omega

end

end

end X86.Pilot.WitPHead
