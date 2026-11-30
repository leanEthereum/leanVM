module

public import X86.Pilot.SOCS48e
public import X86.Pilot.GFrGrind
public import X86.Code.F.Grind

/-!
# `stack_open::commit`: `grind(15)` (`S52`), the walk and the precondition

Walk `w52`: `grind(ps, 15)`; the machine at the call (`C52`) and `grind`'s precondition with `grind_from`'s extras
there (`pre52`): `dispatch`'s `D` bytes within the callee's `KG`, the passing nonce from `Pre.gx`, `Reg0` from the cut's
`Alloc.RegInv`, the tables from the image and the precondition.
-/

namespace X86.Pilot.SOCS52

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

/-- `grind`'s label. -/
def grL : Label := X86.Code.F.Grind.sym

theorem m0In : (X86.Code.image.find m0L).any (fun p => decide (32 ≤ usizes p.1)) = true := by decide +kernel
theorem m1In : (X86.Code.image.find m1L).any (fun p => decide (32 ≤ usizes p.1)) = true := by decide +kernel

section
variable [XHost] [AllocModel]

/-- The machine at `grind`'s call. -/
structure C52 (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  rdi : reg d .rdi = psA m
  rsi : reg d .rsi = BitVec.ofNat 64 15
  kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], reg d r = reg st.data r
  rbp : reg d .rbp = B m + BitVec.ofNat 64 64
  cf : CallFrame st.data (B m) (ws m) d
  fr : SameOutside st.data.dmem d.dmem (InRange (B m + BitVec.ofNat 64 16) 8)
  lv : ∀ q, live d.dmem q = live st.data.dmem q

/-- **The walk to `grind`'s call.** -/
theorem walk52 {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre K m) {st : MachineState}
    (a52 : A52 K k m st) {R : MachineState → Prop}
    (cont : ∀ st1, C52 m st st1.data → st1.pc = Labels.label grL ∧ retOf st1.data = Host.addrOf (k + 55) →
      Eventually stepX R st1) : Eventually stepX R st := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_map hpre a52.bd.cf
  let E := Env.ofMachine st.data [(B m, 232)] (fun _ => 0) (Host.addrOf (k + 55)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 24 := a52.rsp
  have hrbp : st.data.regs.get64 .rbp = B m + BitVec.ofNat 64 64 := a52.rbp
  have hm : Match E SOCWalks.S52 st.data := by
    match_with using [SOCWalks.S52] [hrsp, hrbp] [hB, h0, h8]
  refine walk_then hp SOCWalks.w52 hwf (by walk_ret) a52.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => cont st1 ?_ hpc1,
    trivial⟩
  ok_split SOCWalks.w52_ok with kp si di bp sp ra ww rg
  have hf1 := hm1.sameOutside_range hwf ww (r := 0) (sz := 232) (lo := 16) (hi := 24) rfl (fN.mono (by decide))
    (by decide)
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  refine ⟨(reg_of hm1 sp).trans (eval_ptr rfl 16), (reg_of hm1 di).trans a52.bd.r12, (reg_of hm1 si).trans rfl,
    fun r hr => reg_of hm1 (keeps_reg kp hr), (reg_of hm1 bp).trans (eval_ptr rfl 64), ?_, hf1,
    live_eq hf1 fun i hi h => not_both fG fN base_nw (h.widen (by decide) fN (by decide)) (inR hi)⟩
  exact (cf_start a52.bd.cf).keep hf1 (fun p hp j hj h => by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [eB 16 (by decide)]; omega),
      eB 16 (by decide), toNat_add_ofNat _ _ (by omega), hB] at h
    omega) hm1.df (hm1.kept hwf)

/-- `ps`'s 280 bytes at the call are the cut's. -/
theorem ps52c {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} {d : MachineData}
    (c : C52 m st d) : ∀ q, InRange (psA m) 280 q → d.dmem.get? q = st.data.dmem.get? q :=
  fun q hq => c.fr q fun h => not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq
    (frame_stk hpre (by decide) (by decide) h)

/-- The stream's header at the call is the cut's. -/
theorem hdr52 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} {d : MachineData}
    (c : C52 m st d) : ptrAt d.dmem (strV m) = ptrAt st.data.dmem (strV m) ∧
      capAt d.dmem (strV m) = capAt st.data.dmem (strV m) ∧ lenAt d.dmem (strV m) = lenAt st.data.dmem (strV m) ∧
      word d.dmem (strV m) = word st.data.dmem (strV m) := by
  have h280 := ps52c hpre c
  have hw : word d.dmem (strV m) = word st.data.dmem (strV m) := word_in (a := psA m) (o := 232) (by decide) h280
  exact ⟨(hdr_in (a := psA m) (o := 232) (by decide) h280).1, by unfold capAt; rw [hw],
    (hdr_in (a := psA m) (o := 232) (by decide) h280).2, hw⟩

/-- The prover state at the call is the cut's. -/
theorem psd52 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (bd : Body K m st) {d : MachineData}
    (c : C52 m st d) : psOf d.dmem (psA m) = psOf st.data.dmem (psA m) :=
  StackOpenPs.psOf_congr fun q hq => c.fr q fun h => by
    have hs := frame_stk hpre (by decide) (by decide) h
    rcases hq with hq | hq | hq | hq
    · exact not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq hs
    · have hq' : (q - ptrAt st.data.dmem (strV m)).toNat < 16 * lenAt st.data.dmem (strV m) := hq
      have hle : lenAt st.data.dmem (strV m) ≤ capAt st.data.dmem (strV m) := bd.psOk.stream.le
      have hb : SB m st.data.dmem q := by
        unfold SB blkAt InRange
        split
        · omega
        · omega
      exact (kO bd (stk_m hpre hs) (stk_notB hpre hs)).2 hb
    · exact (hpre.psR q (SOCKit.mk_sub ((SOCCall.mk_congr bd.mkE q).mp (.inr (.inl hq))))).2.1 hs
    · exact (hpre.psR q (SOCKit.mk_sub ((SOCCall.mk_congr bd.mkE q).mp (.inr (.inr hq))))).2.1 hs

end

end

end X86.Pilot.SOCS52
