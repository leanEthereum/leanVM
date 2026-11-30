module

public import X86.Pilot.WitPH236

/-!
# `Witness::prove`'s head: the block at frame 128 (walk `w240`, cut 240 to 250 or 259)

Walk `w240` stores the block at frame 128; one entry (`slot_log = 0`) goes to 259, more to the loop's head 250
with the second entry's addresses.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

/-- R12 at the loop's head: the bytes past the first entry, less 16. -/
theorem r12_240 {s : Nat} (hs : s ≤ 10) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600)
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 (64 * 2 ^ s)) (BitVec.ofNat 64 4)) =
      BitVec.ofNat 64 (1024 * (2 ^ s - 1) + 1008) := by
  have : ∀ s < 11, BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600)
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 (64 * 2 ^ s)) (BitVec.ofNat 64 4)) =
      BitVec.ofNat 64 (1024 * (2 ^ s - 1) + 1008) := by decide +kernel
  exact this s (by omega)

/-- One entry goes to 259. -/
theorem c240a : ∀ s < 11, ((BinOp.add.apply Width.W64 (BinOp.shl.apply Width.W64 (BitVec.ofNat 64 (64 * 2 ^ s))
    (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709550591)).ult (BitVec.ofNat 64 18446744073709550606) = false ∧
    ¬BinOp.add.apply Width.W64 (BinOp.shl.apply Width.W64 (BitVec.ofNat 64 (64 * 2 ^ s)) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 18446744073709550591) = BitVec.ofNat 64 18446744073709550606) → s = 0 := by
  decide +kernel

/-- More go to the loop. -/
theorem c240b : ∀ s < 11, ((BinOp.add.apply Width.W64 (BinOp.shl.apply Width.W64 (BitVec.ofNat 64 (64 * 2 ^ s))
    (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709550591)).ult (BitVec.ofNat 64 18446744073709550606) = false →
    BinOp.add.apply Width.W64 (BinOp.shl.apply Width.W64 (BitVec.ofNat 64 (64 * 2 ^ s)) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 18446744073709550591) = BitVec.ofNat 64 18446744073709550606) → s ≠ 0 := by
  decide +kernel

section
variable [XHost] [AllocModel]

/-- **The block's entries kept** through a walk writing the frame. -/
theorem wrWS {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {p : BitVec 64} {st st1 : MachineState} (a : CK C R K m seg rl p st) {lo n : Nat}
    (h : WS m lo n st st1) : ∀ i < cn m, eAt st1.data.dmem p i = eAt st.data.dmem p i :=
  blkSame fun i hi => hwHeap hK hpre h (fresh_stk hK hpre (a.blk.fr i (by omega)))

/-- **The block at frame 128** (240 to 259 or 250). -/
theorem s240 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {p : BitVec 64} {st : MachineState} (a : M240 C R K k m seg rl p st) :
    Eventually stepX (fun st' => (cn m = 1 ∧ M259 C R K k m seg rl p st') ∨
      (1 < cn m ∧ L250 C R K k m seg rl p 1 st')) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have ck := a.ck
  have bd := ck.hk.bd
  obtain ⟨hsl, hc⟩ := cn_le hpre
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 240)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E S240 st.data := by match_with using [S240] [hrsp] [hg, h0, h8, a1, a2, hga]
  have hr12 : E.regs .r12 = BitVec.ofNat 64 (64 * 2 ^ (shapeOf m).slotLog) := a.r12
  have hWS : ∀ {st1 : MachineState} {S : SState}, Match E S st1.data → S.reg .rsp = some (.ptr 0 32) →
      writesWithin S [(0, 160, 168)] = true → S.regions = [87936] → WS m 160 8 st st1 := fun hm1 sp ww rg =>
    ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 160) (hi := 168) rfl (gN.mono (by decide))
        (by decide), hm1.df, by decide, by decide⟩
  walk_keep hp w240 hwf a.pc hm as st1 hm1 hc1 hpc1
  · -- one entry: to 259
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hr12] at hc1
    have h0 : (shapeOf m).slotLog = 0 := c240a _ (by omega) hc1
    have hcn : cn m = 1 := by unfold cn; rw [h0]
    ok_split w240_ok0 with kp rdx sp l160 ww rg
    have hw := hWS hm1 sp ww rg
    have w128 : fw m st1.data.dmem 128 = p := by
      unfold fw; rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l160]; exact a.rax
    have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr => reg_all hm1 kp (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)
    refine .done _ (.inl ⟨hcn, hpc1, ckWS hK hpre ck hw hr, fun i hi => ?_, w128, ?_⟩)
    · rw [hcn] at hi
      exact (wrWS hK hpre ck hw i (by omega)).trans (a.wr i hi)
    · rw [hcn]; exact reg_of hm1 rdx
  · -- more: to the loop's head
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hr12] at hc1
    have h0 : (shapeOf m).slotLog ≠ 0 := c240b _ (by omega) hc1
    have hcn : 1 < cn m := Nat.one_lt_two_pow h0
    ok_split w240_ok1 with kp rax rcx rdx sp r12 l160 ww rg
    have hw := hWS hm1 sp ww rg
    have w128 : fw m st1.data.dmem 128 = p := by
      unfold fw; rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l160]; exact a.rax
    have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr => reg_all hm1 kp (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)
    have f8232 : fw m st1.data.dmem 8232 = fw m st.data.dmem 8232 := hwFw hK hpre hw (by decide) (.inr (by decide))
    refine .done _ (.inr ⟨hcn, hpc1, ckWS hK hpre ck hw hr, Nat.le_refl 1, hcn,
      fun i hi => (wrWS hK hpre ck hw i (by omega)).trans (a.wr i hi), w128, ?_, ?_, reg_of hm1 rdx, ?_⟩)
    · refine (reg_of hm1 rax).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .rax) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .rax = p from a.rax]
      exact BitVec.add_comm _ _
    · refine (reg_of hm1 rcx).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1032) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .r15 = fw m st.data.dmem 8232 from ck.r15, f8232]
    · refine (reg_of hm1 r12).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600)
        (BinOp.apply .shl .W64 (E.regs .r12) (BitVec.ofNat 64 4)) = _
      rw [hr12, r12_240 hsl]
      rfl

end

end

end X86.Pilot.WitPHead
