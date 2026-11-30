module

public import X86.Pilot.Prove2BodyKit
public import X86.Pilot.Prove2Calls
public import X86.Pilot.Prove2WalksE
public import X86.Pilot.Prove2XiWalks
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`'s `XiOk`, first part: `xi_form_base`, the grind, `xi` (518 to 541)

From cut 518: walk `w518` and `xi_form_base` (RAX 2), `w519x` and the grind at zero bits, `w539` and `sample`, to
`Mid541`: back from `sample` with RSP at the body's, the challenge in RDX:RAX one `Mv.sampleE` from the cut's
transcript, only the stack below the body's RSP, frame 88 and the prover state's first 232 bytes written (`W541`).
-/

namespace X86.Pilot.Prove2XiA

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.Prove2Model X86.Pilot.Prove2Defs X86.Pilot.Prove2Cuts X86.Pilot.Prove2Kit X86.Pilot.Prove2BodyKit
  X86.Pilot.Prove2Calls X86.Code.F.Prove_2
open X86.Pilot.StackOpenModel hiding Callees
open X86.Pilot.StackOpenDefs (at' psOf PSOk)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- What `XiOk` writes before `sample`: the stack below the body's RSP, frame 88. -/
def W539 (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  ((B m).toNat - (stack + K) ≤ q.toNat ∧ q.toNat < (B m).toNat) ∨
    ((B m).toNat + 88 ≤ q.toNat ∧ q.toNat < (B m).toNat + 96)

/-- What `XiOk`'s first part writes: `W539`, the prover state's first 232 bytes. -/
def W541 (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  W539 K m q ∨ ((B m).toNat + 1536 ≤ q.toNat ∧ q.toNat < (B m).toNat + 1768)

/-- **Back from `sample`** (directive 541), from the cut-518 state `st0`. -/
structure Mid541 (K k : Nat) (m : MachineData) (st0 st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 541)
  rsp : rspOf st.data = B m
  cf : CallFrame m (B m) (svWs m) st.data
  fr : SameOutside st0.data.dmem st.data.dmem (W541 K m)
  kp : Kept st0.data.dmem st.data.dmem
  lv : ∀ q, live st.data.dmem q = live st0.data.dmem q
  rbx : reg st.data .rbx = at' (B m) 1536
  r15 : reg st.data .r15 = BitVec.ofNat 64 5
  run : Runs Mv.sampleE (psOf st0.data.dmem (at' (B m) 1536)) (pair (reg st.data .rdx) (reg st.data .rax))
    (psOf st.data.dmem (at' (B m) 1536))
  heap : PsHeap K m st.data.dmem (at' (B m) 1536)
  ok : PSOk st.data.dmem (at' (B m) 1536)

theorem xiA {C : Callees} {Rp : Rep C} {K k : Nat} (hp : Placed code k) (hK : 656 ≤ K) (hc : Calls)
    {m : MachineData} (hpre : Pre C Rp K m) {e : C.Ex} {cm : C.Cm} {bu : C.Bu} {st : MachineState}
    (h : At518 C Rp K k m e cm bu st) : Eventually stepX (Mid541 K k m st) st := by
  have hK16 : 16 ≤ K := by omega
  have bd := h.bd
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre hK16
  obtain ⟨bL, bH⟩ := bLo hpre hK16
  have eG : (G m).toNat = (B m).toNat - 16 := by omega
  have eB : B m = G m + BitVec.ofNat 64 16 := by
    have := aG hpre hK16 0
    simp only [at', add_ofNat_zero] at this
    exact this
  have hk0 : Kept m.dmem st.data.dmem := bd.cf.kept
  have hreg := stk_reg hpre hK16
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have gN16 : NoWrap (G m) 2464 := by unfold NoWrap; omega
  -- `w518`: the call to `xi_form_base`
  let E := Env.ofMachine st.data [(G m, 2464)] (fun _ => 0) (Host.addrOf (k + 519)).toBitVec
  have hwf : E.WF := envB_wf hpre hK16 hk0 _
  have hm : Match E Prove2WalksE.S518 st.data := envB_match hpre hK16 bd.rsp h.rbx _
  ok_split Prove2WalksE.w518_ok0 with kp bx sp ra ww rg
  refine walk_then hp Prove2WalksE.w518 hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (W539 K m) :=
    (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      change some (G m, 2464) = some (b, sz) at hb
      cases hb
      dsimp only at h1 h2
      exact .inl ⟨by omega, by omega⟩
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := (reg_of hm1 sp).trans (eval_ptr rfl 8)
  have hbx1 : st1.data.regs.get64 .rbx = at' (B m) 1536 := (reg_of hm1 bx).trans ((eval_ptr rfl 1552).trans
    (aG hpre hK16 1536).symm)
  have hW : ∀ q, W541 K m q → q.toNat < (B m).toNat + 2392 := fun q hq => by
    rcases hq with (hq | hq) | hq <;> omega
  have hW9 : ∀ q, W539 K m q → q.toNat < (B m).toNat + 2392 := fun q hq => hW q (.inl hq)
  have hcf1 : CallFrame m (B m) (svWs m) st1.data := bd.cf.keep hf1 (sv_out hpre hK16 hW9) hm1.df hk1
  have hz : XiFormBase.zoneOf st1.data = G m := by
    unfold XiFormBase.zoneOf
    rw [hsp1]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨zM, zN, -⟩ := stkPart hpre hK16 (hk0.trans hk1) (b := G m) (n := 16) (by omega) (by omega)
  have hP1 : XiFormBase.Pre st1.data := ⟨by rw [hsp1, gNat hpre hK16 (by decide)]; omega, by rw [hz]; exact zM,
    by rw [hz]; exact zN⟩
  have hX1 : ∀ q, InRange (XiFormBase.zoneOf st1.data) 8 q → W539 K m q := fun q hq => by
    rw [hz, inRange_iff (by omega), eG] at hq
    exact .inl ⟨by omega, by omega⟩
  refine CallFrame.step hcf1 hpc1 hc.xfb hP1 (fun d' hq => ⟨hq.2.1, hq.2.2⟩)
    (sv_out hpre hK16 fun q hq => hW9 q (hX1 q hq)) fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq2.2.2.2.1
  have hf2 : SameOutside st.data.dmem st2.data.dmem (W539 K m) :=
    (hf1.trans hq2.2.1).mono fun q hq => hq.elim id (hX1 q)
  have hsp2' : rspOf st2.data = B m := by
    rw [hsp2, hsp1, BitVec.add_assoc, eB]
    rfl
  have hbx2 : st2.data.regs.get64 .rbx = at' (B m) 1536 := (hcs2 .rbx rfl).trans hbx1
  -- `w519x`: the grind's arguments
  let E2 := Env.ofMachine st2.data [(G m, 2464)] (fun _ => 0) (Host.addrOf (k + 539)).toBitVec
  have hwf2 : E2.WF := envB_wf hpre hK16 (hk0.trans hk2) _
  have hm2 : Match E2 Prove2XiWalks.S519x st2.data := by
    have hrsp : st2.data.regs.get64 .rsp = G m + BitVec.ofNat 64 16 := hsp2'.trans eB
    have hrbx : st2.data.regs.get64 .rbx = G m + BitVec.ofNat 64 1552 := hbx2.trans (aG hpre hK16 1536)
    have hrax : st2.data.regs.get64 .rax = BitVec.ofNat 64 2 := hq2.1
    match_with using [Prove2XiWalks.S519x] [hrsp, hrbx, hrax] [hG, hal, h0, h8, hGa]
  ok_split Prove2XiWalks.w519x_ok with kp2 bx2 si2 di2 sp2 r152 ra2 ww2 rg2
  refine walk_then hp Prove2XiWalks.w519x hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hk3 : Kept st.data.dmem st3.data.dmem := hk2.trans (hm3.kept hwf2)
  have hf3w : SameOutside st2.data.dmem st3.data.dmem (W539 K m) :=
    (hm3.sameOutside_within hwf2 ww2).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> change some (G m, 2464) = some (b, sz) at hb <;> cases hb <;> dsimp only at h1 h2
      · exact .inl ⟨by omega, by omega⟩
      · exact .inr ⟨by omega, by omega⟩
  have hf3 : SameOutside st.data.dmem st3.data.dmem (W539 K m) := (hf2.trans hf3w).mono fun q hq => hq.elim id id
  have hsp3 : rspOf st3.data = G m + BitVec.ofNat 64 8 := (reg_of hm3 sp2).trans (eval_ptr rfl 8)
  have hbx3 : st3.data.regs.get64 .rbx = at' (B m) 1536 := (reg_of hm3 bx2).trans ((eval_ptr rfl 1552).trans
    (aG hpre hK16 1536).symm)
  have h153 : st3.data.regs.get64 .r15 = BitVec.ofNat 64 5 := reg_of hm3 r152
  have hcf3 : CallFrame m (B m) (svWs m) st3.data := hcf2.keep hf3w (sv_out hpre hK16 hW9) hm3.df (hm3.kept hwf2)
  -- the grind at zero bits
  have eSt : (GrindZero.St st3.data).toNat = (B m).toNat - 656 := by
    unfold GrindZero.St
    rw [toNat_below (by rw [hsp3, gNat hpre hK16 (by decide)]; omega), hsp3, gNat hpre hK16 (by decide)]
    omega
  obtain ⟨gM, gN, -⟩ := stkPart hpre hK16 (hk0.trans hk3) (b := GrindZero.St st3.data) (n := 656) (by omega)
    (by omega)
  have hP3 : GrindZero.Pre st3.data := ⟨by
    show (st3.data.regs.get64 .rsi).toNat % _ = 0
    rw [reg_of hm3 si2]
    rfl, gM, gN⟩
  have hX3 : ∀ q, InRange (GrindZero.St st3.data) 648 q → W539 K m q := fun q hq => by
    rw [inRange_iff (by omega), eSt] at hq
    exact .inl ⟨by omega, by omega⟩
  refine CallFrame.step hcf3 hpc3 hc.g0 hP3 (fun d' hq => ⟨hq.1, hq.2⟩)
    (sv_out hpre hK16 fun q hq => hW9 q (hX3 q hq)) fun st4 hpc4 hsp4 hq4 hcf4 hcs4 => ?_
  have hk4 : Kept st.data.dmem st4.data.dmem := hk3.trans hq4.2.2.1
  have hf4 : SameOutside st.data.dmem st4.data.dmem (W539 K m) :=
    (hf3.trans hq4.1).mono fun q hq => hq.elim id (hX3 q)
  have hsp4' : rspOf st4.data = B m := by
    rw [hsp4, hsp3, BitVec.add_assoc, eB]
    rfl
  have hbx4 : st4.data.regs.get64 .rbx = at' (B m) 1536 := (hcs4 .rbx rfl).trans hbx3
  have h154 : st4.data.regs.get64 .r15 = BitVec.ofNat 64 5 := (hcs4 .r15 rfl).trans h153
  -- `w539`: the call to `sample`
  let E4 := Env.ofMachine st4.data [(G m, 2464)] (fun _ => 0) (Host.addrOf (k + 541)).toBitVec
  have hwf4 : E4.WF := envB_wf hpre hK16 (hk0.trans hk4) _
  have hm4 : Match E4 Prove2WalksE.S539 st4.data := envB_match hpre hK16 hsp4' hbx4 _
  ok_split Prove2WalksE.w539_ok0 with kp4 bx4 di4 sp4 ra4 ww4 rg4
  refine walk_then hp Prove2WalksE.w539 hwf4 (by walk_ret) hpc4 hm4 ⟨fun st5 ⟨hm5, _, hpc5⟩ => ?_, trivial⟩
  have hk5 : Kept st.data.dmem st5.data.dmem := hk4.trans (hm5.kept hwf4)
  have hf5w : SameOutside st4.data.dmem st5.data.dmem (W539 K m) :=
    (hm5.sameOutside_within hwf4 ww4).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      change some (G m, 2464) = some (b, sz) at hb
      cases hb
      dsimp only at h1 h2
      exact .inl ⟨by omega, by omega⟩
  have hf5 : SameOutside st.data.dmem st5.data.dmem (W539 K m) := (hf4.trans hf5w).mono fun q hq => hq.elim id id
  have hsp5 : rspOf st5.data = G m + BitVec.ofNat 64 8 := (reg_of hm5 sp4).trans (eval_ptr rfl 8)
  have hself : Sample.selfOf st5.data = at' (B m) 1536 := (reg_of hm5 di4).trans ((eval_ptr rfl 1552).trans
    (aG hpre hK16 1536).symm)
  have hbx5 : st5.data.regs.get64 .rbx = at' (B m) 1536 := (reg_of hm5 bx4).trans ((eval_ptr rfl 1552).trans
    (aG hpre hK16 1536).symm)
  have h155 : st5.data.regs.get64 .r15 = BitVec.ofNat 64 5 :=
    (reg_all hm5 kp4 (by simp)).trans h154
  have hcf5 : CallFrame m (B m) (svWs m) st5.data := hcf4.keep hf5w (sv_out hpre hK16 hW9) hm5.df (hm5.kept hwf4)
  -- `sample`'s precondition
  have eS : (at' (B m) 1536).toNat = (B m).toNat + 1536 := toNat_add_ofNat _ _ (by omega)
  have eF : (Sample.F st5.data).toNat = (B m).toNat - 312 := by
    unfold Sample.F
    rw [toNat_below (by rw [hsp5, gNat hpre hK16 (by decide)]; omega), hsp5, gNat hpre hK16 (by decide)]
    omega
  obtain ⟨sM, sN, -⟩ := stkPart hpre hK16 (hk0.trans hk5) (b := at' (B m) 1536) (n := 232) (by omega) (by omega)
  obtain ⟨fM, fN, -⟩ := stkPart hpre hK16 (hk0.trans hk5) (b := Sample.F st5.data) (n := 312) (by omega)
    (by omega)
  have hrc : BytesAt st5.data.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes := by
    have hb := (ImageFacts.keccakF_tables hpre.img).1
    have hl : KeccakF.rcBytes.length = 192 := by decide +kernel
    have hM : Mapped m.dmem (KeccakF.tbl KeccakF.rcL) 192 := hl ▸ Mapped.of_bytesAt hb
    have hk := tbl_keep hpre hK16 hpre.rcT hM (bd.fr.trans hf5) fun q hq => by
      rcases hq with hq | hq <;> omega
    intro i hi
    rw [hk i (hl ▸ hi)]
    exact hb i hi
  have hP5 : Sample.Pre st5.data := by
    refine ⟨?_, ?_, by rw [hsp5, gNat hpre hK16 (by decide)]; omega, fM, fN, ?_, hrc, hpre.rcT.1, ?_,
      tbl_apart hpre hK16 hpre.rcT (by omega) (by omega)⟩
    · rw [hself]; exact sM
    · rw [hself]; exact sN
    · rw [hself]; unfold Apart; rw [eS, eF]; omega
    · rw [hself]; exact tbl_apart hpre hK16 hpre.rcT (by omega) (by omega)
  have sfr : ∀ d', Sample.Post st5.data d' → SameOutside st5.data.dmem d'.dmem
      (fun q => InRange (Sample.selfOf st5.data) 232 q ∨ InRange (Sample.F st5.data) 304 q) ∧ Saved st5.data d' :=
    fun d' hq => by
      obtain ⟨-, hH, hN, hsv⟩ := hq
      refine ⟨?_, hsv⟩
      rcases Nat.mod_two_eq_zero_or_one (Sample.tagOf st5.data) with h | h
      · exact (hN h).2.2.2.2.2
      · exact (hH h).2.2.mono fun q hq => .inl (Nat.lt_of_lt_of_le hq (by decide))
  have hX6 : ∀ q, (InRange (Sample.selfOf st5.data) 232 q ∨ InRange (Sample.F st5.data) 304 q) → W541 K m q :=
    fun q hq => by
      rcases hq with hq | hq
      · rw [hself, inRange_iff (by omega), eS] at hq
        exact .inr ⟨by omega, by omega⟩
      · rw [inRange_iff (by omega), eF] at hq
        exact .inl (.inl ⟨by omega, by omega⟩)
  refine CallFrame.step hcf5 hpc5 hc.smp hP5 sfr (sv_out hpre hK16 fun q hq => hW q (hX6 q hq))
    fun st6 hpc6 hsp6 hq6 hcf6 hcs6 => .done _ ?_
  have hk56 : Kept st5.data.dmem st6.data.dmem := hq6.2.2.2.2.1
  have hf6 : SameOutside st.data.dmem st6.data.dmem (W541 K m) :=
    (hf5.trans (sfr _ hq6).1).mono fun q hq => hq.elim .inl (hX6 q)
  have hk6 : Kept st.data.dmem st6.data.dmem := hk5.trans hk56
  -- the prover state
  have hSt : ∀ q, W541 K m q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq => by
    rw [inS hpre hK16]
    rcases hq with (hq | hq) | hq <;> omega
  have hdr : ∀ q, InRange (at' (at' (B m) 1536) 232) 48 q ↔ (B m).toNat + 1768 ≤ q.toNat ∧
      q.toNat < (B m).toNat + 1816 := fun q => by
    rw [ConstraintsProvePs.at_at', inF hpre hK16 (by decide) (by decide)]
  have hp1 : ∀ q, InRange (at' (B m) 1536) 232 q → ¬InRange (at' (at' (B m) 1536) 232) 48 q := fun q h1 h2 => by
    rw [inF hpre hK16 (by decide) (by decide)] at h1
    rw [hdr] at h2
    omega
  have hp2 : ∀ q, InRange (at' (B m) 1536) 232 q → InRange (Stack K m).1 (Stack K m).2 q := fun q h1 => by
    rw [inF hpre hK16 (by decide) (by decide)] at h1
    rw [inS hpre hK16]
    omega
  obtain ⟨heap5, s5, k5⟩ := psHeap_keep h.tr.2.2 hf5 (fun q hq => by
    refine .inr (.inr (.inr ⟨hSt q (.inl hq), fun hh => ?_⟩))
    rw [hdr] at hh
    rcases hq with hq | hq <;> omega) hp1 hp2 hk5
  obtain ⟨heap6, s6, k6⟩ := psHeap_keep heap5 (sfr _ hq6).1 (fun q hq => by
    rcases hq with hq | hq
    · rw [hself] at hq
      exact .inr (.inr (.inl hq))
    · refine .inr (.inr (.inr ⟨hSt q (hX6 q (.inr hq)), fun hh => ?_⟩))
      rw [inRange_iff (by omega), eF] at hq
      rw [hdr] at hh
      omega) hp1 hp2 hk56
  have hps5 : psOf st5.data.dmem (at' (B m) 1536) = psOf st.data.dmem (at' (B m) 1536) :=
    StackOpenHead.psOf_eq (fun q hq => hf5 q fun hx => by
      rw [inF hpre hK16 (by decide) (by decide)] at hq
      rcases hx with hx | hx <;> omega) s5 k5
  have hlv : ∀ q, live st6.data.dmem q = live st.data.dmem q :=
    live_eq hf6 fun i hi hx => hreg i hi (hSt _ hx)
  have hrun := StackOpenHead.sample_runs2 hself (sM.mono (by decide)) sN hq6 s6 k6
  rw [hps5] at hrun
  refine ⟨hpc6, ?_, hcf6, hf6, hk6, hlv, (hcs6 .rbx rfl).trans hbx5, (hcs6 .r15 rfl).trans h155, hrun, heap6,
    StackOpenHead.psOk_keep2 h.tr.2.1 (fun q hq => hf6 q fun hx => by
      rw [hdr] at hq
      rcases hx with (hx | hx) | hx <;> omega) hk6 fun q _ => hlv q⟩
  rw [hsp6, hsp5, BitVec.add_assoc, eB]
  rfl
end

end

end X86.Pilot.Prove2XiA
