module

public import X86.Pilot.SOCCallKit
public import X86.Pilot.AddScalarsDefs
public import X86.Code.F.Add_scalars

/-!
# `stack_open::commit`: `add_scalars` of the root (`S48`), the walk and the precondition

Walk `w48`: `add_scalars(ps, frame 64, 2)`; the machine at the call (`C48`) and `add_scalars`' precondition there
(`pre48`): the root's two scalars at frame 64, the stream's block the entry's.
-/

namespace X86.Pilot.SOCS48

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

/-- `add_scalars`' label. -/
def asL : Label := X86.Code.F.Add_scalars.sym

section
variable [XHost] [AllocModel]

/-- `add_scalars`' contract keeping the registry's invariant. -/
def ASPost (m m' : MachineData) : Prop := AddScalars.Post m m' ∧ (RegInv m.dmem → RegInv m'.dmem)

/-- The machine at `add_scalars`' call. -/
structure C48 (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  rdi : reg d .rdi = psA m
  rsi : reg d .rsi = B m + BitVec.ofNat 64 64
  rdx : reg d .rdx = BitVec.ofNat 64 2
  kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], reg d r = reg st.data r
  rbp : reg d .rbp = B m + BitVec.ofNat 64 64
  cf : CallFrame st.data (B m) (ws m) d
  fr : SameOutside st.data.dmem d.dmem (InRange (B m + BitVec.ofNat 64 16) 8)
  lv : ∀ q, live d.dmem q = live st.data.dmem q

/-- **The walk to `add_scalars`' call.** -/
theorem walk48 {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre K m) {st : MachineState}
    (a48 : A48 K k m st) {R : MachineState → Prop}
    (cont : ∀ st1, C48 m st st1.data → st1.pc = Labels.label asL ∧ retOf st1.data = Host.addrOf (k + 52) →
      Eventually stepX R st1) : Eventually stepX R st := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_map hpre a48.bd.cf
  let E := Env.ofMachine st.data [(B m, 232)] (fun _ => 0) (Host.addrOf (k + 52)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 24 := a48.rsp
  have hrbp : st.data.regs.get64 .rbp = B m + BitVec.ofNat 64 64 := a48.rbp
  have hm : Match E SOCWalks.S48 st.data := by
    match_with using [SOCWalks.S48] [hrsp, hrbp] [hB, h0, h8]
  refine walk_then hp SOCWalks.w48 hwf (by walk_ret) a48.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => cont st1 ?_ hpc1,
    trivial⟩
  ok_split SOCWalks.w48_ok with kp dx si di bp sp ra ww rg
  have hf1 := hm1.sameOutside_range hwf ww (r := 0) (sz := 232) (lo := 16) (hi := 24) rfl (fN.mono (by decide))
    (by decide)
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  refine ⟨(reg_of hm1 sp).trans (eval_ptr rfl 16), (reg_of hm1 di).trans a48.bd.r12,
    (reg_of hm1 si).trans (eval_ptr rfl 64), (reg_of hm1 dx).trans rfl,
    fun r hr => reg_of hm1 (keeps_reg kp hr), (reg_of hm1 bp).trans (eval_ptr rfl 64), ?_, hf1,
    live_eq hf1 fun i hi h => not_both fG fN base_nw (h.widen (by decide) fN (by decide)) (inR hi)⟩
  exact (cf_start a48.bd.cf).keep hf1 (fun p hp j hj h => by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [eB 16 (by decide)]; omega),
      eB 16 (by decide), toNat_add_ofNat _ _ (by omega), hB] at h
    omega) hm1.df (hm1.kept hwf)

end

end

end X86.Pilot.SOCS48
