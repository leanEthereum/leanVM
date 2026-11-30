module

public import X86.Pilot.SOCS55d
public import X86.Pilot.SOCKeep
public import X86.Code.F.Multilinear_eq_sums

/-!
# `stack_open::commit`: `eq_sums(&low_point, &[stack])` (`S60`), the walk

Walk `w60`: the column header (the stack's pointer and length) at frame 160, `eq_sums` into frame 64; the machine at
the call (`C60`).
-/

namespace X86.Pilot.SOCS60

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE)

@[expose] public section

/-- `eq_sums`' label. -/
def esL : Label := X86.Code.F.Multilinear_eq_sums.sym

section
variable [XHost] [AllocModel]

/-- The machine at `eq_sums`' call. -/
structure C60 (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  rdi : reg d .rdi = B m + BitVec.ofNat 64 64
  rsi : reg d .rsi = word st.data.dmem (B m + BitVec.ofNat 64 48)
  rdx : reg d .rdx = word st.data.dmem (B m + BitVec.ofNat 64 56)
  rcx : reg d .rcx = B m + BitVec.ofNat 64 160
  r8 : reg d .r8 = BitVec.ofNat 64 1
  kr : ∀ r ∈ [Reg64.rbx, .r9, .r10, .r11, .r12, .r14, .r15], reg d r = reg st.data r
  r13 : reg d .r13 = B m + BitVec.ofNat 64 64
  rbp : reg d .rbp = B m + BitVec.ofNat 64 40
  w160 : word d.dmem (B m + BitVec.ofNat 64 160) = stP m
  w168 : word d.dmem (B m + BitVec.ofNat 64 168) = reg m .rcx
  cf : CallFrame st.data (B m) (ws m) d
  fr : SameOutside st.data.dmem d.dmem
    (fun q => InRange (B m + BitVec.ofNat 64 16) 8 q ∨ InRange (B m + BitVec.ofNat 64 160) 16 q)
  lv : ∀ q, live d.dmem q = live st.data.dmem q

/-- **The walk to `eq_sums`' call.** -/
theorem walk60 {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre K m) {st : MachineState}
    (a60 : A60 K k m st) {R : MachineState → Prop}
    (cont : ∀ st1, C60 m st st1.data → st1.pc = Labels.label esL ∧ retOf st1.data = Host.addrOf (k + 70) →
      Eventually stepX R st1) : Eventually stepX R st := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_map hpre a60.bd.cf
  let E := Env.ofMachine st.data [(B m, 232)] (fun _ => 0) (Host.addrOf (k + 70)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 24 := a60.rsp
  have hrbp : st.data.regs.get64 .rbp = B m + BitVec.ofNat 64 40 := a60.rbp
  have hm : Match E SOCWalks.S60 st.data := by
    match_with using [SOCWalks.S60] [hrsp, hrbp] [hB, h0, h8]
  refine walk_then hp SOCWalks.w60 hwf (by walk_ret) a60.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => cont st1 ?_ hpc1,
    trivial⟩
  ok_split SOCWalks.w60_ok with kp ax cx dx si di bp sp r8 r13 ra l168 l160 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem
      (fun q => InRange (B m + BitVec.ofNat 64 16) 8 q ∨ InRange (B m + BitVec.ofNat 64 160) 16 q) :=
    (X86.Match.sameOutside_lim hm1 hwf ww (r := 0) (b := B m) (sz := 232) rfl fN (by decide)).mono
      fun q ⟨p, hp, hq⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact .inl hq
        · exact .inr hq
  have hw1 : ∀ o, o + 8 ≤ 232 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym SOCWalks.w60.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 232) (by rw [rg]; rfl) rfl ho
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  refine ⟨(reg_of hm1 sp).trans (eval_ptr rfl 16), (reg_of hm1 di).trans (eval_ptr rfl 64),
    (reg_of hm1 si).trans (load_eq (r := 0) rfl fM (by decide)),
    (reg_of hm1 dx).trans (load_eq (r := 0) rfl fM (by decide)), (reg_of hm1 cx).trans (eval_ptr rfl 160),
    (reg_of hm1 r8).trans rfl, fun r hr => reg_of hm1 (keeps_reg kp hr), (reg_of hm1 r13).trans (eval_ptr rfl 64),
    (reg_of hm1 bp).trans (eval_ptr rfl 40), ?_, ?_, ?_, hf1, live_eq hf1 fun i hi h => ?_⟩
  · rw [hw1 160 (by decide), l160]
    exact (load_eq (r := 0) rfl fM (by decide)).trans a60.bd.w32
  · rw [hw1 168 (by decide), l168]
    exact a60.r13
  · exact (cf_start a60.bd.cf).keep hf1 (fun p hp j hj h => by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rcases h with h | h
      · rw [inRange_iff (by rw [eB 16 (by decide)]; omega), eB 16 (by decide), toNat_add_ofNat _ _ (by omega),
          hB] at h
        omega
      · rw [inRange_iff (by rw [eB 160 (by decide)]; omega), eB 160 (by decide), toNat_add_ofNat _ _ (by omega),
          hB] at h
        omega) hm1.df (hm1.kept hwf)
  · rcases h with h | h
    · exact not_both fG fN base_nw (h.widen (by decide) fN (by decide)) (inR hi)
    · exact not_both fG fN base_nw (h.widen (by decide) fN (by decide)) (inR hi)

end

end

end X86.Pilot.SOCS60
