module

public import X86.Pilot.WitPH343Mid
public import X86.Pilot.WitPHWalks343

/-!
# `Witness::prove`'s head: the tables' lengths (walk `w343c`, cut 343 to 357 at turn 0)

`tabW`: `((2 ^ n_log >> 9) * 3200) << seg_log` is `tabLen`, its half the second table's. `s343` stores both at 3040
and 3048 and zeroes XMM0.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept seg8)

@[expose] public section

/-- The tables' lengths as the code computes them. -/
theorem tabW : ∀ s ≤ 5, ∀ n < 64, 9 ≤ n → n + s ≤ 58 →
    BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ n))
      (BitVec.ofNat 64 9)) (BitVec.ofNat 64 3200)) (BitVec.ofNat 64 s) =
        BitVec.ofNat 64 (3200 * (2 ^ n / 512) * 2 ^ s) ∧
    BinOp.apply .shr .W64 (BitVec.ofNat 64 (3200 * (2 ^ n / 512) * 2 ^ s)) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 (3200 * (2 ^ n / 512) * 2 ^ s / 2) := by
  decide +kernel

/-- `seg_log + 5 ≤ slot_log`, `seg_log ≤ 5`. -/
theorem segSlot {s : Shape} (h : s.Ok) : s.segLog + 5 ≤ s.slotLog ∧ s.segLog ≤ 5 := by
  unfold Shape.segLog Shape.slotLog
  rcases seg8 h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

/-- The shape's bounds for the tables: `9 ≤ n_log`, `n_log + seg_log ≤ 58`, `seg_log ≤ 5`. -/
theorem tabB {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} [XHost] [AllocModel] (hpre : Pre C R K m) :
    9 ≤ (shapeOf m).nLog ∧ (shapeOf m).nLog + (shapeOf m).segLog ≤ 58 ∧ (shapeOf m).segLog ≤ 5 ∧
      (shapeOf m).nLog < 64 := by
  have h1 := hpre.sh.nLog
  have h2 := hpre.sh.stack
  have h3 := segSlot hpre.sh
  unfold Shape.stackLog at h2
  omega

/-- The tables' lengths at 3040 and 3048. -/
theorem tabL {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} [XHost] [AllocModel] (hpre : Pre C R K m) :
    BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (nn m) (BitVec.ofNat 64 9))
      (BitVec.ofNat 64 3200)) (BitVec.ofNat 64 (shapeOf m).segLog) = BitVec.ofNat 64 (tl m 0) ∧
    BinOp.apply .shr .W64 (BitVec.ofNat 64 (tl m 0)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (tl m 1) := by
  obtain ⟨b1, b2, b3, b4⟩ := tabB hpre
  exact tabW _ b3 _ b4 b1 b2

section
variable [XHost] [AllocModel]

/-- `Q343` at cut 343. -/
theorem q343_of {C : Callees} {R : Rep C} {K k : Nat} {m : MachineData} {seg rl : List V} {st : MachineState}
    (a : H343 C R K k m seg rl st) : Q343 C R K m seg rl (tbs m st.data.dmem 0) st :=
  ⟨a.hk, a.tr, ⟨a.kp.kp.kp, a.kp.kp.wws, a.kp.kp.n120, a.kp.words⟩, a.ob⟩

/-- **The tables' lengths** (343 to 357, turn 0). -/
theorem s343 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {st : MachineState} (a : H343 C R K k m seg rl st) :
    Eventually stepX (L357 C R K k m seg rl 0) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 357)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hr15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 8256 := a.r15.trans (aG m 8224)
  have hm : Match E SF328 st.data := by match_with using [SF328] [hrsp, hr15] [hg, h0, h8, a1, a2, hga]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have hrbx : E.regs .rbx = nn m := a.kp.kp.rbx
  have hl64 : E.load 0 64 8 = BitVec.ofNat 64 (shapeOf m).segLog := by
    rw [hld 64 (by decide), ← a.hk.sg]; unfold fw; rw [aG]
  obtain ⟨t0, t1⟩ := tabL hpre
  walk_keep hp w343c hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w343c_ok with kp bx cx dx sp r12 r15 l3080 l3072 ww rg vm
  have hw : WS m 3072 16 st st1 :=
    ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 3072) (hi := 3088) rfl (gN.mono (by decide))
        (by decide), hm1.df, by decide, by decide⟩
  have hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 kp (by simp)
  have q1 := qWS hK hpre (q343_of a) hw (.inr (.inr (.inr (by decide)))) (.inr (.inr (.inr (by decide)))) hrbp
  have w0 : fw m st1.data.dmem 3040 = BitVec.ofNat 64 (tl m 0) := by
    unfold fw
    rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l3072]
    show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (E.regs .rbx) (BitVec.ofNat 64 9))
      (BitVec.ofNat 64 3200)) (E.load 0 64 8) = _
    rw [hrbx, hl64, t0]
  have w1 : fw m st1.data.dmem 3048 = BitVec.ofNat 64 (tl m 1) := by
    unfold fw
    rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l3080]
    show BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (E.regs .rbx)
      (BitVec.ofNat 64 9)) (BitVec.ofNat 64 3200)) (E.load 0 64 8)) (BitVec.ofNat 64 1) = _
    rw [hrbx, hl64, t0, t1]
  refine .done _ ⟨hpc1, q1, ⟨by decide, w0, w1, fun h => absurd h (by decide)⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (reg_of hm1 r15).trans ((eval_ptr rfl 8256).trans (aG m 8224).symm)
  · show BitVec.setWidth 8 (st1.data.regs.get64 .r12) = 1#8
    rw [reg_of hm1 r12]
    exact X86.Sym.Gf2.low8_replaceLow _ _
  · exact (reg_of hm1 bx).trans ((eval_ptr rfl 3072).trans (aG m 3040).symm)
  · exact reg_of hm1 cx
  · exact reg_of hm1 dx
  · rw [hm1.vregs .mm0 zL vm, zL, VSym.eval]
    simp only [Sym.eval]
    decide +kernel

end

end

end X86.Pilot.WitPHead
