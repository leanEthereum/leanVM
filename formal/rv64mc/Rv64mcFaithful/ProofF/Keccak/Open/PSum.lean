/-
  Rv64mcFaithful.ProofF.Keccak.Open.PSum

  **`keccak::open`'s `sumcheck` and the equalities' free** (labels 69 to 100, the first half of `SumGoal`).
  `sumcheck` (T's `SumcheckC`) is called on the equalities `vec![None; slot_bits]` with the slot at `sp + 0x2f0`: on
  `Err` to label 1851 (`ErrAt`, with `SumcheckC`'s `¬ sumcheckFail`), on `Ok` to label 84 (`S84`); its stop is
  `open`'s (`¬ Room` at the peak, or `openFail`). Then the equalities are freed (the inlined `__rust_dealloc`), `used`
  lowered, and `claim.point[pack_bits..]`'s bound checked (`slice_index_fail` is excluded by `OpenPre`), to label 101
  (`S101`).

  ## Main definitions

  * `S84`, `S101`

  ## Main results

  * `hi_post`, `tslotO`, `callW_fr`, `evec_step`, `claim_at`, `claim_plen_word`
  * `sumA`, `sumB`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.PEntry
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PR
import Rv64mcFaithful.ProofF.Keccak.Open.POk

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT hi_ge_bottom offFree_mono)
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}

/-- `Fr` reads only `sp` of the register file. -/
theorem Fr.regs {X : Ctx} {r r' : Reg → Word} {M : MachineState} (h : Fr X r M) (h2 : r' .x2 = X.sp) : Fr X r' M :=
  ⟨h2, h.2⟩

/-- **A call's new top**: at most its entry bound plus its drift (`PostRel.hi_le`, or the heap's end). -/
theorem hi_post {ae : AllocEnv} {g g' : LHeap} {lv lv' : List Hole} {τ D : Nat} {M M' : MachineState}
    (hA : AllocAt ae M g lv) (hhi : g.list.hi ≤ τ) (hA' : AllocAt ae M' g' lv') (hr : PostRel lv [] τ D lv')
    (hbt : ae.bottom ≤ ae.top) : g'.list.hi ≤ τ + D := by
  by_cases hroom : τ + D ≤ ae.top
  · exact PostRel.hi_le hA.1 hhi hA'.1 hr hroom (le_trans (hi_ge_bottom hA.1 hbt) hhi)
  · have h1 := hA'.1.2.2.1.hi_le_top
    have h2 := hA'.1.2.1
    omega

/-- **The transcript's `TranscSlotPre`** for a transcript callee entered at `sp`, its slot at `sp + off`. -/
theorem tslotO {X : Ctx} (G : Geo X) {M : MachineState} {t : Model.TState}
    (hT : TranscriptAtH X.env M (X.regs .x11) t X.bs)
    (hq : proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11)) {live : List Hole}
    (hlv : ∀ b ∈ X.live, b ∈ live) (hal : X.top.toNat % 16 = 0) {off n : Nat} (ho : off + n ≤ 0x770)
    (h8 : off % 8 = 0) (hn : 0 < n) : TranscSlotPre X.env live X.bs X.sp (X.regs .x11) (X.at_ off) n t M := by
  obtain ⟨-, ⟨hbl, ⟨-, hdT, hrq, hapB⟩, hoffT, hoffP, -⟩, -, -, h11, h11', -⟩ := G.pre
  rw [G.x2] at h11 hrq hdT
  have hsp := G.sp
  have hlo := G.lo
  have hhi := G.hi
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hst := X.env.stat_le_stack
  have t : (X.at_ off).toNat = X.sp.toNat + off := G.at (by omega)
  unfold ReadOk at hrq
  simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize] at hrq h11' ⊢
  refine ⟨fun b hb => hlv b (hbl b hb), ⟨hT, ?_, ?_, hapB⟩, offFree_mono hoffT hlv,
    by rw [hq]; exact offFree_mono hoffP hlv, .inr (.inl ⟨by omega, by omega⟩), by omega,
    .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩), .inl (by omega), ?_, fun b hb => ?_⟩
  · rcases hdT with h | ⟨h1, h2⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨by omega, h2⟩)
    · exact .inr (.inr h)
  · rw [hq]; unfold ReadOk
    rcases hrq with h0 | ⟨hw, h3 | h3⟩
    · exact .inl h0
    · exact .inr ⟨hw, .inl h3⟩
    · exact .inr ⟨hw, .inr (by omega)⟩
  · rw [hq]
    unfold Spec.Transcript.Apart
    simp only [GenF.Layouts.Proof.byteSize]
    rcases hrq with h0 | ⟨-, h3 | h3⟩
    · simp at h0
    · right; omega
    · left; omega
  · have := hT.proof.heap b hb
    unfold InHeapB at this
    unfold Spec.Transcript.Apart
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    left; omega

/-! ## `sumcheck` (labels 69 to 83) -/

/-- **Label 84, `sumcheck` returned `Ok`**: its `Vec` and value at `0x2f0`, its words in `x18`, `x9`, `x8`, the
transcript at `t'`, the slot's buffer `bS` new beside the equalities' block `eqb`, still to free. -/
def S84 (X : Ctx) (slot : List E) (v' : E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Al X M ∧ r .x22 = X.regs .x14 ∧ r .x23 = X.regs .x12 ∧
    (Model.TM.sumcheck X.v 3 (List.replicate X.sb none)).run X.t = some ((slot, v'), t') ∧
    TranscriptAtH X.env M (X.regs .x11) t' X.bs ∧ proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11) ∧
    r .x18 = M.getMem (X.at_ 0x2f0) ∧ r .x9 = M.getMem (X.at_ 0x2f8) ∧ r .x8 = M.getMem (X.at_ 0x300) ∧
    EAtH M (X.at_ 0x308) (Model.limbs v') ∧
    ∃ eqb bS, eqb.addr = (r .x27).toNat ∧ eqb.size = X.a24 ∧ eqb ∉ X.live ∧
      r .x25 = BitVec.ofNat 64 (24 * X.sb) ∧
      EVecAtH M (X.at_ 0x2f0) (slot.map Model.limbs) bS ∧ (∀ b ∈ bS, b ∉ eqb :: X.live) ∧
      (∀ b ∈ bS, b.stop ≤ X.τ + X.a24 + scD X.sb) ∧ Hp X M (bS ++ eqb :: X.live) (X.a24 + scD X.sb)

/-- **A callee's write set at `sp`**, its `Out` a slot of the frame clear of `Fr`'s or the transcript, lies in the
call's write set, off the static data and off `Fr`'s slots. -/
theorem callW_fr {X : Ctx} (G : Geo X) {lv : List Hole} (hlv : ∀ b ∈ X.live, b ∈ lv) {Out : Word → Prop}
    {o n : Nat} (ho : 0x88 ≤ o) (hon : o + n ≤ 0x708)
    (hO : ∀ a, Out a → (X.sp.toNat + o ≤ a.toNat ∧ a.toNat < X.sp.toNat + o + n) ∨ TrOut (X.regs .x11) a)
    {a : Word}
    (h : MayWriteH X.env.stackLimit X.env.alloc lv [] X.sp Out a) : X.Wr a ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) ∧
      ∀ o', o' < 0x770 → (o' < 0x88 ∨ 0x708 ≤ o') → a ≠ X.at_ o' := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  obtain ⟨-, -, -, -, h11, -⟩ := G.pre
  rw [G.x2] at h11
  have hat : ∀ o', o' < 0x770 → (X.at_ o').toNat = X.sp.toNat + o' := fun o' ho' => G.at ho'
  rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact ⟨.inl ⟨h1, by rw [G.x2]; omega⟩, .inr (by omega), fun o' ho' _ e => by
      rw [e, hat o' ho'] at h2; omega⟩
  · rcases hO a h with ⟨h1, h2⟩ | h
    · exact ⟨.inl ⟨by omega, by rw [G.x2]; omega⟩, .inr (by omega), fun o' ho' hs e => by
        rw [e, hat o' ho'] at h1 h2; omega⟩
    · have h' := h
      unfold TrOut at h'
      exact ⟨.inr (.inl (.inr h)), .inr (by omega), fun o' ho' _ e => by rw [e, hat o' ho'] at h'; omega⟩
  · exact ⟨.inr (.inr (.inl ⟨h1, h2⟩)), by omega, fun o' ho' _ e => by rw [e, hat o' ho'] at h2; omega⟩
  · refine ⟨.inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, hlv b hb, by simp, hm⟩⟩)),
      .inl (by omega),
      fun o' ho' _ e => by rw [e, hat o' ho'] at h2; omega⟩

set_option rv_sym.heap true in
theorem sumA {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    {r : Reg → Word} {M : MachineState} (hS : SumAt X r M)
    (hkS : ∀ slot v' t' r M, S84 X slot v' t' r M → AtO p i Q ret X.top rest 168 r M)
    (hkE : ∀ r M, ErrAt X r M → AtO p i Q ret X.top rest 3702 r M) : AtO p i Q ret X.top rest 138 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨hFr, hAl, hKp, hTr, ⟨eqb, hEq⟩, hOpt, hCl⟩ := hS
  obtain ⟨ha, hs, hnl, ⟨g, hat, hhi⟩, hapT, hapP, h26, h25, hb1, hb2⟩ := hEq
  have hp := F.hp
  have hL := F.hL
  have hSc := F.hS
  have hsb := slotBits_le (shapeOf X.regs)
  have hsb' : X.sb ≤ 10 := hsb
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have htop : 0x770 ≤ X.top.toNat := top_ge F
  have hroom := F.roomS
  have hal16 : X.top.toNat % 16 = 0 := F.al
  have hspn : X.sp.toNat = X.top.toNat - 0x770 := G.sp
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hstkS : X.env.stackLimit.toNat + nS ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := hWM.callee (by omega)
  have hts : True → TranscSlotPre X.env (eqb :: X.live) X.bs X.sp (X.regs .x11) (X.at_ 0x2f0) 40 X.t M :=
    fun _ => tslotO G hTr.1 hTr.2 (fun b hb => List.mem_cons_of_mem _ hb) hal16 (by norm_num) (by norm_num)
      (by norm_num)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv1, hv2, -⟩ := G.pre
  have hbh := block_heap ⟨g, hat, hhi⟩ (List.mem_cons_self ..)
  have h27a : (r .x27).toNat % 8 = 0 := by rw [← ha]; exact hbh.2.2
  have hx27a : (r .x27).toNat / 8 * 8 = (r .x27).toNat := by omega
  have hsz : 24 * X.sb ≤ X.a24 := le_alignSize _
  obtain ⟨-, -, -, -, h11x, -⟩ := G.pre
  rw [G.x2] at h11x
  have hl := X.env.layout
  have hR := hFr.1
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr0 X M := fun _ => hTr
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [168, 3702] with [hL] using [hSc X.t X.bs X.v (List.replicate X.sb none) (eqb :: X.live) []
    (X.τ + X.a24)]
  · exact (hFr trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  all_goals try (rw [hKp.2.2.2.2])
  · exact (hts trivial).1
  · exact (hts trivial).2.1.1
  · exact (hts trivial).2.1.2.1
  · exact (hts trivial).2.1.2.2.1
  · exact (hts trivial).2.1.2.2.2
  · exact (hts trivial).2.2.1
  · exact (hts trivial).2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.2
  all_goals try simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
  · rw [h26, List.length_replicate]
  · rw [hx27a, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact .inr ⟨hWM.heap (by omega) (by simp only [List.length_replicate, GenF.Layouts.OptionE.byteSize]; omega),
      .inl (by simp only [List.length_replicate, GenF.Layouts.OptionE.byteSize]; omega)⟩
  · exact .inr (.inr ⟨eqb, List.mem_cons_self .., by omega, by
      simp only [List.length_replicate, GenF.Layouts.OptionE.byteSize]; omega⟩)
  · right; unfold Spec.Transcript.Apart
    simp only [List.length_replicate, GenF.Layouts.OptionE.byteSize]; left; omega
  · exact .inr h27a
  · intro k hk
    simp only [List.length_replicate] at hk
    have := hOpt.2 k (by simpa using hk)
    simpa [Spec.Transcript.OptionEAt, OptEAtH] using this
  · exact ⟨g, hat, by simp, hhi⟩
  · intro fr st r' m' hs hacc
    refine hst fr st r' m' ⟨hs.1, ?_⟩ hacc
    rw [h26] at hs
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hs
    rw [Nat.mod_eq_of_lt (show X.sb < 18446744073709551616 by omega)] at hs
    rcases hs.2 with hr | hf
    · left; intro hroom; apply hr
      unfold Room at hroom ⊢
      unfold openP at hroom
      have e1 : X.a24 = alignSize (24 * (shapeOf X.regs).slotBits) := rfl
      rw [show X.sb = (shapeOf X.regs).slotBits from rfl]
      simp only [scP] at hroom
      omega
    · exact .inr hf
  all_goals
    rw [hKp.2.2.2.2] at hret1_14 hret1_16
    obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    rw [show (3#64 : Word).toNat = 3 from rfl] at hm
    rw [h26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hr
    have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by have := X.env.alloc_ok; unfold AllocEnv.Ok at this; omega
    have hW := fun a (h : MayWriteH X.env.stackLimit X.env.alloc (eqb :: X.live) [] X.sp
        (fun a => ((X.sp + 752#64).toNat ≤ a.toNat ∧ a.toNat < (X.sp + 752#64).toNat + 40) ∨
          TrOut (X.regs .x11) a) a) =>
      callW_fr (G trivial) (lv := eqb :: X.live) (fun b hb => List.mem_cons_of_mem _ hb) (o := 0x2f0) (n := 40)
        (by norm_num) (by norm_num) (fun a ha => by
          rw [show (X.sp + 752#64).toNat = X.sp.toNat + 752 from (G trivial).at (o := 752) (by norm_num)] at ha
          exact ha) h
    have hF : FrameW (fun a => MayWriteH X.env.stackLimit X.env.alloc (eqb :: X.live) [] X.sp
        (fun a => ((X.sp + 752#64).toNat ≤ a.toNat ∧ a.toNat < (X.sp + 752#64).toNat + 40) ∨
          TrOut (X.regs .x11) a) a) M m1 := fun a ha => hret1_14 a fun hw => ha (by
        simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw; exact hw)
    have hFr' := Fr.keep_slots (r' := fun _ => X.sp) (hFr trivial) hF
      (fun a h => let w := hW a h; ⟨w.1, w.2.1, fun o' ho' hs => w.2.2 o' ho' (by omega)⟩) hret1_17 rfl
    have hAl' : Al X m1 := ⟨(hF _ fun h => (hW _ h).2.2 0x38 (by norm_num) (by norm_num) rfl).trans hAl.1,
      (hF _ fun h => (hW _ h).2.2 0x40 (by norm_num) (by norm_num) rfl).trans hAl.2⟩
  · -- `Ok`
    rcases hmod : (Model.TM.sumcheck X.v 3 (List.replicate X.sb none)).run X.t with _ | ⟨⟨slot, v'⟩, t'⟩
    · rw [hmod] at hm
      simp only [GenF.Layouts.ResultVecEE.tagOffset, BitVec.add_zero] at hm
      exact absurd hm.2.1 hc
    rw [hmod] at hm
    obtain ⟨bufs, hp, hfr, hev, hea, hT', hq'⟩ := hm
    have e0 : X.sp + 752#64 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0 = X.at_ 0x2f0 := by
      unfold Ctx.at_; simp only [GenF.Layouts.VecEE.f0, BitVec.add_zero]
    have e1 : X.sp + 752#64 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1 = X.at_ 0x308 := by
      unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
    rw [e0] at hev
    rw [e1] at hea
    refine hkS slot v' t' _ _ ⟨hFr'.regs rfl, hAl',
      hKp.2.2.1, hKp.2.2.2.1, hmod, hT', hq'.trans (hTr trivial).2, rfl, rfl, rfl, hea, eqb, bufs, ha, hs, hnl,
      h25, hev, hfr, fun b hb => ?_, h', BytecodeNew.AllocAt.perm hA' hp, ?_⟩
    · have := hr.2 b (hp.mem_iff.2 (List.mem_append_left _ hb)) (hfr b hb); simp only [scD]; omega
    · have := hi_post hat hhi hA' hr hbt; simp only [scD]; omega
  · -- `Err`
    rcases hmod : (Model.TM.sumcheck X.v 3 (List.replicate X.sb none)).run X.t with _ | ⟨⟨slot, v'⟩, t'⟩
    · rw [hmod] at hm
      obtain ⟨hp, -, hnf⟩ := hm
      have hr0 : PostRel (eqb :: X.live) [] (X.τ + X.a24) 0 live' :=
        ⟨fun b hb _ => hp.mem_iff.2 hb, fun b hb hbl => absurd (hp.mem_iff.1 hb) hbl⟩
      refine hkE _ _ ⟨hFr'.regs rfl, hAl',
        ⟨eqb, ha, hs, hnl, ⟨h', BytecodeNew.AllocAt.perm hA' hp, by have := hi_post hat hhi hA' hr0 hbt; omega⟩,
          hapT, hapP, h26, h25, hb1, hb2⟩, hmod, hnf, rfl⟩
    · rw [hmod] at hm
      obtain ⟨bufs, -, -, hev, -⟩ := hm
      obtain ⟨cap, ptr, buf, hcw, -, -, -, -, hpc, -⟩ := VerifyLayer.evec_elems hev
      simp only [GenF.Layouts.VecEE.f0, GenF.Layouts.Vec.cap, BitVec.add_zero] at hcw
      rw [hcw] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat] at this
      simp only [GenF.Layouts.E.byteSize] at hpc
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
      rw [h64] at this hpc
      have : (18446744073709551615#64 : Word).toNat = 18446744073709551615 := rfl
      omega

/-! ## The equalities freed (labels 84 to 100) -/

/-- **Label 101**: the equalities freed, `sumcheck`'s value in `x19`, `x20`, `pack_bits` and the point's length in
`x10`, `x11`; the slot's buffer `bS` the only block new since the entry. -/
def S101 (X : Ctx) (slot : List E) (v' : E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Al X M ∧ r .x22 = X.regs .x14 ∧
    (Model.TM.sumcheck X.v 3 (List.replicate X.sb none)).run X.t = some ((slot, v'), t') ∧
    TranscriptAtH X.env M (X.regs .x11) t' X.bs ∧ proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11) ∧
    r .x18 = M.getMem (X.at_ 0x2f0) ∧ r .x9 = M.getMem (X.at_ 0x2f8) ∧ r .x8 = M.getMem (X.at_ 0x300) ∧
    r .x19 = (Model.limbs v').1 ∧ r .x20 = (Model.limbs v').2 ∧ r .x10 = BitVec.ofNat 64 X.pb ∧
    r .x11 = BitVec.ofNat 64 X.c.point.length ∧
    ∃ bS, EVecAtH M (X.at_ 0x2f0) (slot.map Model.limbs) bS ∧
      (∀ b ∈ bS, b ∉ X.live ∧ b.stop ≤ X.τ + X.a24 + scD X.sb) ∧ Hp X M (bS ++ X.live) (X.a24 + scD X.sb)

/-- **The claim's point's length word.** -/
theorem claim_plen_word {M : MachineState} {a : Word} {c : KeccakClaim} {bs : List Hole}
    (h : KeccakClaimAtH M a c bs) : M.getMem (a + 40#64) = BitVec.ofNat 64 c.point.length := by
  obtain ⟨bm, bp, bw, -, -, hpv, -, -⟩ := h
  obtain ⟨_, _, _, _, -, -, hl', -⟩ := hpv
  rw [show a + 40#64 = a + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.point +
    BitVec.ofNat 64 Layouts.Vec.len by rw [BitVec.add_assoc]; rfl, hl']
  simp

/-- **A `Vec<E>` headed in the frame, its buffer in use, kept by a step at `sp`** (a callee's stack, the allocator's
static, the heap outside the blocks in use). -/
theorem evec_step {X : Ctx} (G : Geo X) {M M' : MachineState} {lv : List Hole} {o : Nat} (ho : o + 24 ≤ 0x770)
    {xs : List (Word × Word)} {bs : List Hole} (hs : ∀ b ∈ bs, b ∈ lv)
    (hbh : ∀ b ∈ bs, X.env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ X.env.alloc.top)
    (h : EVecAtH M (X.at_ o) xs bs) (hk : FrameW (StepW X.env lv X.sp) M M') : EVecAtH M' (X.at_ o) xs bs := by
  have hsp := G.sp
  have hlo := G.lo
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hst := X.env.stat_le_stack
  have hl := X.env.layout
  have hn : ∀ k, k < 24 → ¬ StepW X.env lv X.sp (X.at_ o + BitVec.ofNat 64 k) := fun k hk' hw => by
    have e := G.at_off (o := o) (k := k) (by omega)
    rcases hw with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · rw [e] at h2; omega
    · exact h.elim
    · rw [e] at h2; omega
    · rw [e] at h2; omega
  refine EVecAtH.keep h hk ⟨hn 0 (by decide), hn 8 (by decide), hn 16 (by decide)⟩ fun b hb x h1 h2 hw => ?_
  have hb' := hbh b hb
  rcases hw with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
  · omega
  · exact h.elim
  · omega
  · exact h5 ⟨b, hs b hb, by simp, ⟨h1, by simp only [Hole.stop]; omega⟩⟩

/-- **A word of the claim's header**: in a window, 8-aligned, its address without wrap. -/
theorem claim_at {X : Ctx} (G : Geo X) (hW : WindowsH X.env X.top X.m) {o : Nat} (ho : o + 8 ≤ 88)
    (h8 : o % 8 = 0) : (X.regs .x14 + BitVec.ofNat 64 o).toNat = (X.regs .x14).toNat + o ∧
      inWindow (X.regs .x14 + BitVec.ofNat 64 o) 8 = true ∧ (X.regs .x14 + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  have hCl : Drop.Claim.HdrAtN X.live [] X.top (X.regs .x14).toNat GenF.Layouts.KeccakClaim.byteSize :=
    G.x2 ▸ G.pre.2.2.2.2.2.2.2.2.1
  have hclw : (0x10000000 ≤ (X.regs .x14).toNat ∧ (X.regs .x14).toNat + 88 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (X.regs .x14).toNat ∧ (X.regs .x14).toNat + 88 ≤ 0xc0000000) := by
    obtain ⟨h, hat, -⟩ := G.heap
    have := X.env.layout
    have hwX := hW.winFacts
    unfold WinFacts at hwX
    rcases hCl.2 with ⟨h1, h2⟩ | ⟨b, hb, -, h1, h2⟩
    · right; have := G.lo; have := hW.stackLimit_ge; simp only [GenF.Layouts.KeccakClaim.byteSize] at h2; omega
    · left
      have hk := hat.1.2.2.1.block b hb
      have e1 := hat.1.1
      have e2 := hat.1.2.1
      have := X.env.alloc_ok
      unfold AllocEnv.Ok at this
      simp only [Hole.stop, GenF.Layouts.KeccakClaim.byteSize] at hk h2
      have := hW.alloc_ge
      omega
  have hcl8 : (X.regs .x14).toNat % 8 = 0 := hCl.1
  have e : (X.regs .x14 + BitVec.ofNat 64 o).toNat = (X.regs .x14).toNat + o :=
    Rv64mc.toNat_add_ofNat (by omega)
  exact ⟨e, by rw [inWindow_iff, e]; omega, by rw [e]; omega⟩

set_option rv_sym.heap true in
theorem sumB (hTK : TrKeepT) {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret)
    {slot : List E} {v' : E} {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hS : S84 X slot v' t' r M)
    (hk : ∀ r M, S101 X slot v' t' r M → AtO p i Q ret X.top rest 202 r M) : AtO p i Q ret X.top rest 168 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨hFr, hAl, h22, h23, hmod, hT, hq, h18, h9, h8, hea, eqb, bS, ha, hs, hnl, h25, hev, hfr, hst, g, hat,
    hhi⟩ := hS
  have hp := F.hp
  have hL := F.hL
  have hsb := slotBits_le (shapeOf X.regs)
  have hsb' : X.sb ≤ 10 := hsb
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have htop : 0x770 ≤ X.top.toNat := top_ge F
  have hroom := F.roomD
  have hal16 : X.top.toNat % 16 = 0 := F.al
  have hspn : X.sp.toNat = X.top.toNat - 0x770 := G.sp
  have hWs : WindowsH X.env X.sp M := hWM.callee (by omega)
  have hbe : eqb ∈ bS ++ eqb :: X.live := List.mem_append_right _ (List.mem_cons_self ..)
  have hFree := Drop.VecVecForm.free_contract hae F.hD g (bS ++ eqb :: X.live) eqb
  have h40 : M.getMem (X.sp + 64#64) = 0xa0002010#64 := hAl.2
  have h38 : M.getMem (X.sp + 56#64) = 0xa0002008#64 := hAl.1
  have h13x : alignSize (r .x25).toNat = eqb.size := by
    rw [h25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hs]; rfl
  have hR := hFr.1
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [202, 3760] with [hL] using [hFree]
  · exact (hFr trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [h40]
    exact Drop.VecVecForm.freePre_intro hat hbe rfl ha.symm rfl h13x
  all_goals
    obtain ⟨i1, -, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
    have hF1 : FrameW (StepW X.env (bS ++ X.live) X.sp) M m1 := fun a hna => hret1_14 a fun hw => hna (by
      have := Auto.deallocW_stepW (offs_of_image hae) hat hbe
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h40, i1]; rfl)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact ha.symm)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h13x) a hw
      rw [List.erase_append_right _ (fun h => hfr eqb h (List.mem_cons_self ..)), List.erase_cons_head] at this
      exact this)
    have hFr1 : Fr X (fun _ => X.sp) m1 := Fr.keep_gen (G trivial) (hFr trivial) hF1
      (fun a h => stepW_fr (G trivial) (h.mono (fun b hb => List.mem_append_right _ hb) le_rfl)) hret1_17 rfl
    have hCl1 := claim_fr (G trivial) hFr1
    have hpl := claim_plen_word hCl1
    have hm56 : m1.getMem (X.sp + 56#64) = 0xa0002008#64 := by
      rw [hF1 _ fun hw => ?_]; exact h38
      have := (stepW_fr (G trivial) (hw.mono (fun b hb => List.mem_append_right _ hb) le_rfl)).2.1
      rw [fr_toNat htop (by norm_num)] at this; omega
    have hls := (hE' trivial).logSteps
    have h10 : X.regs .x12 + 18446744073709551612#64 = BitVec.ofNat 64 X.pb := by
      apply BitVec.eq_of_toNat_eq
      rw [Heap.toNat_neg (k := 4) rfl hls.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Ctx.pb; omega)]; rfl
    try rw [hm56]
    try rw [h22]
    try rw [h23]
    try rw [h10]
  · decide
  · decide
  · exact (claim_at (G trivial) hwin (o := 40) (by norm_num) (by norm_num)).2.1
  · exact (claim_at (G trivial) hwin (o := 40) (by norm_num) (by norm_num)).2.2
  · decide
  · decide
  · exact (hwin.after (hret1_17.trans hcode)).noCodeAt (by decide) (by decide)
  · -- label 101
    obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hae) hat (b := eqb) hbe
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h40, i1]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact ha.symm)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h13x)
      hret1_14 hret1_16 (a := 0xa0002008#64) (by rw [i1]; rfl) rfl
    have hne : eqb ∉ bS := fun h => hfr eqb h (List.mem_cons_self ..)
    rw [List.erase_append_right _ hne, List.erase_cons_head] at hA4 hF4
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    have hl : ∀ b ∈ X.live, b ∈ bS ++ X.live := fun b hb => List.mem_append_right _ hb
    have hFr4 := Fr.keep_gen (G trivial) (hFr trivial) hF4 (fun a h => stepW_fr (G trivial) (h.mono hl le_rfl))
      (by rw [MachineState.code_setMem, hret1_17]) (r' := fun _ => X.sp) rfl
    have sk : ∀ o, o + 8 ≤ 0x770 →
        (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)).getMem (X.at_ o) = M.getMem (X.at_ o) :=
      fun o ho => hF4 _ fun hw => by
      have := (stepW_fr (G trivial) (hw.mono hl le_rfl)).2.1
      rw [(G trivial).at (by omega)] at this
      have := (G trivial).sp
      omega
    have hea' := hea
    unfold EAtH at hea'
    refine hk _ _ ⟨hFr4.regs rfl,
      ⟨(sk 0x38 (by norm_num)).trans hAl.1, (sk 0x40 (by norm_num)).trans hAl.2⟩, rfl, hmod,
      (tr_stepO hTK (G trivial) hae hT hq hF4 hl).1, (tr_stepO hTK (G trivial) hae hT hq hF4 hl).2,
      h18.trans (sk 0x2f0 (by norm_num)).symm, h9.trans (sk 0x2f8 (by norm_num)).symm,
      h8.trans (sk 0x300 (by norm_num)).symm, ?_, ?_, rfl, ?_, bS,
      evec_step (G trivial) (by norm_num) (fun b hb => List.mem_append_left _ hb)
        (fun b hb => let h := block_heap ⟨g, hat, hhi⟩ (List.mem_append_left _ hb); ⟨h.1, h.2.1⟩) hev hF4,
      fun b hb => ⟨fun h => hfr b hb (List.mem_cons_of_mem _ h), hst b hb⟩,
      ⟨_, hA4, (free_hi hat.1 hbe hd).trans hhi⟩⟩
    · rw [show X.sp + 776#64 = X.at_ 0x308 + BitVec.ofNat 64 GenF.Layouts.E.c0 by
        unfold Ctx.at_; simp only [GenF.Layouts.E.c0, BitVec.add_zero]]
      exact hea'.1
    · rw [show X.sp + 784#64 = X.at_ 0x308 + BitVec.ofNat 64 GenF.Layouts.E.c1 by
        unfold Ctx.at_; rw [BitVec.add_assoc]; rfl]
      exact hea'.2
    · exact hpl
  · exfalso
    obtain ⟨bm, bp, bw, -, -, hpv, -, -⟩ := hCl1
    obtain ⟨_, _, _, _, -, -, -, hle, hlt, -⟩ := hpv
    simp only [List.length_map] at hle
    rw [h22, hpl, h23, h10, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    unfold Ctx.pb at hc
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
    omega

end Rv64mc.ProofF.Keccak.Open
