module

public import X86.Pilot.WitPH317R

/-!
# `Witness::prove`'s head: `eq_sums` (walk `w317`, the call, cut 317 to 324)

Walk `w317` passes the output slot (frame 8224), the instance (frame 160 and the stack argument), the slices' block
and their count; `eq_sums` by its contract (`esPre`, `esX`), cut 324 by `post317`.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept run_ok)

@[expose] public section

/-- `eq_sums`' label. -/
def esL : Label := X86.Code.F.Multilinear_eq_sums.sym

section
variable [XHost] [AllocModel]

/-- **`eq_sums`** (317 to 324). -/
theorem s317 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {D : Nat}
    (hD : D + 1000 ≤ K) (hes : Spec (Labels.label esL) (EqSums.Pre D) (EqSums.Post D))
    (hz32 : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hz39 : (Labels.label EqSumsWalks.taskL).toBitVec.toNat < 2 ^ 32) {m : MachineData} (hpre : Pre C R K m)
    (hargB : ∀ q, InRange (at' (rspOf m) 8) 8 q → ¬PsBlocks m q) {seg rl : List V} {p : BitVec 64}
    {st : MachineState} (a : M317 C R K k m seg rl p st) : Eventually stepX (H324 C R K k m seg rl) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have pb := gm.pb
  have bd := a.sb.hk.bd
  obtain ⟨hil, -, hst, -⟩ := shWords hpre
  have hcl := (cn_le hpre).2
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  obtain ⟨pM, pN⟩ := pbMap hpre hK hargB bd
  have e40 : (PB m + BitVec.ofNat 64 40).toNat = (PB m).toNat + 40 := toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(G m, 87936), (PB m + BitVec.ofNat 64 40, 24)] (fun _ => 0)
    (Host.addrOf (k + 324)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩, ⟨pM, pN⟩] [hg, h0, h8, a1, a2, pb, e40]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hrbp : st.data.regs.get64 .rbp = PB m + BitVec.ofNat 64 40 := a.sb.hk.rbp
  have hm : Match E S317 st.data := by
    match_with using [S317] [hrsp, hrbp] [hg, h0, h8, a1, a2, hga, pb, e40]
  walk_keep hp w317 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w317_ok with kp cx dx si di sp r15 l24 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide))
      (by decide)
  have h : CS m 8 st st1 :=
    ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
  have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r8, .r12, .r13], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_all hm1 kp (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)
  have hdi : EqSums.outOf st1.data = G m + BitVec.ofNat 64 8256 := (reg_of hm1 di).trans (eval_ptr rfl 8256)
  have hsi : EqSums.pP st1.data = instP m :=
    (reg_of hm1 si).trans ((load_eq (r := 0) rfl gM (by decide)).trans
      ((congrArg (word st.data.dmem) (aG m 160)).symm.trans a.sb.hk.args.inst))
  have hdx : EqSums.nOf st1.data = (shapeOf m).nLog := by
    have hilen : E.load 1 16 8 = ilen m := by
      rw [load_eq (r := 1) rfl pM (by decide)]; exact ilenAt hpre hK hargB bd
    have e : reg st1.data .rdx = ilen m := (reg_of hm1 dx).trans hilen
    unfold EqSums.nOf; rw [e, hil, BitVec.toNat_ofNat]; omega
  have hcx : EqSums.cP st1.data = p := (reg_of hm1 cx).trans a.r13
  have hr8 : EqSums.cN st1.data = cn m := by
    unfold EqSums.cN reg
    rw [hr .r8 (by simp)]
    have := a.r8
    unfold reg at this
    rw [this, BitVec.toNat_ofNat]; omega
  have hx : CXOk K 8256 24 (stack + D + 944) := ⟨by decide, by decide, by omega⟩
  refine CallFrame.step (hcCf hK hpre bd h) hpc1 hes (esPre hK hD hpre a h hdi hsi hdx hcx hr8 hz32 hz39)
    (X := CX m 8256 24 (stack + D + 944) st1.data) (fun d' hq => ⟨esX hq hdi h.sp, hq.2.2.2.2.2.2⟩)
    (hcWs hK hpre bd h hx) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  exact post317 hK hD hpre a h hdi hsi hdx hcx hr8
    (fun r hr' => hr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢
      rcases hr' with rfl | rfl | rfl | rfl <;> simp)) ((reg_of hm1 r15).trans (eval_ptr rfl 8256)) hq hpc2 hsp2 hcf2

end

end

end X86.Pilot.WitPHead
