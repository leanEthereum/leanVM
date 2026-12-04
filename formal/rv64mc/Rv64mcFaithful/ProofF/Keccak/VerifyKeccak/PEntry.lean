/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PEntry

  **Part A of `verify_keccak`** (`EntryGoal`, labels 0 to 149): the prologue, the shapes' `require` (its `Err` to
  the epilogue), `grind_check(0)` (its `Err` dead: nothing to grind at one segment bit) to `C109` (`entryA`), then
  the segment's buffer and sample to `C149` (`PSeg.segA`).

  ## Main definitions

  * `proMem15`, `proMem`: the prologue's stores

  ## Main results

  * `entry_proof`: `EntryGoal`
  * `entryA`, `c109_mk`, `fr_pro`, `heap0_keep`, `req_test`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PSeg
import Mathlib.Tactic.IntervalCases

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-! ## The prologue (labels 0 to 28) -/

/-- **The prologue's stores up to the `require`'s test**: the thirteen saved registers and the shape at `0x90`,
`0x98`. -/
def proMem15 (X : Ctx) : MachineState :=
  ((((((((((((((X.m.setMem
    (X.top + 18446744073709551608#64) (X.regs .x1)).setMem
    (X.top + 18446744073709551600#64) (X.regs .x8)).setMem
    (X.top + 18446744073709551592#64) (X.regs .x9)).setMem
    (X.top + 18446744073709551584#64) (X.regs .x18)).setMem
    (X.top + 18446744073709551576#64) (X.regs .x19)).setMem
    (X.top + 18446744073709551568#64) (X.regs .x20)).setMem
    (X.top + 18446744073709551560#64) (X.regs .x21)).setMem
    (X.top + 18446744073709551552#64) (X.regs .x22)).setMem
    (X.top + 18446744073709551544#64) (X.regs .x23)).setMem
    (X.top + 18446744073709551536#64) (X.regs .x24)).setMem
    (X.top + 18446744073709551528#64) (X.regs .x25)).setMem
    (X.top + 18446744073709551520#64) (X.regs .x26)).setMem
    (X.top + 18446744073709551512#64) (X.regs .x27)).setMem
    (X.top + 18446744073709549120#64) (X.regs .x12)).setMem
    (X.top + 18446744073709549128#64) 12#64

/-- The prologue's stores past the `require`: `output`'s pointer at `0x80`. -/
def proMem (X : Ctx) : MachineState := (proMem15 X).setMem (X.top + 18446744073709549104#64) (X.regs .x16)

/-- A word `top + c`, `c` within the frame below zero, lies in the frame. -/
theorem Geo.inFrame {X : Ctx} (G : Geo X) (c : Word) (hc : 2 ^ 64 - 0xa50 ≤ c.toNat) :
    X.sp.toNat ≤ (X.top + c).toNat ∧ (X.top + c).toNat < X.top.toNat := by
  have hlo := G.lo
  have hsp := G.sp
  have := toNat_neg (t := X.top) (c := c) (k := 2 ^ 64 - c.toNat) (by have := c.isLt; omega) (by omega)
  have := c.isLt
  omega

theorem pro15_frame {X : Ctx} (G : Geo X) :
    FrameW (fun a => X.sp.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) X.m (proMem15 X) := by
  unfold proMem15
  repeat' refine FrameW.setMem ?_ (G.inFrame _ (by decide))
  exact FrameW.refl _ _

theorem pro_frame {X : Ctx} (G : Geo X) :
    FrameW (fun a => X.sp.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) X.m (proMem X) :=
  (pro15_frame G).setMem (G.inFrame _ (by decide))

/-- **`Fr` from the prologue's saved registers**, the frame changed only inside. -/
theorem fr_of_saved {X : Ctx} (G : Geo X) {r : Reg → Word} {M : MachineState}
    (hfr : FrameW (fun a => X.sp.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) X.m M) (hc : M.code = X.m.code)
    (h2 : r .x2 = X.sp)
    (s1 : M.getMem (X.top + 18446744073709551608#64) = X.regs .x1)
    (s8 : M.getMem (X.top + 18446744073709551600#64) = X.regs .x8)
    (s9 : M.getMem (X.top + 18446744073709551592#64) = X.regs .x9)
    (s18 : M.getMem (X.top + 18446744073709551584#64) = X.regs .x18)
    (s19 : M.getMem (X.top + 18446744073709551576#64) = X.regs .x19)
    (s20 : M.getMem (X.top + 18446744073709551568#64) = X.regs .x20)
    (s21 : M.getMem (X.top + 18446744073709551560#64) = X.regs .x21)
    (s22 : M.getMem (X.top + 18446744073709551552#64) = X.regs .x22)
    (s23 : M.getMem (X.top + 18446744073709551544#64) = X.regs .x23)
    (s24 : M.getMem (X.top + 18446744073709551536#64) = X.regs .x24)
    (s25 : M.getMem (X.top + 18446744073709551528#64) = X.regs .x25)
    (s26 : M.getMem (X.top + 18446744073709551520#64) = X.regs .x26)
    (s27 : M.getMem (X.top + 18446744073709551512#64) = X.regs .x27) : Fr X r M := by
  have hsp := G.sp
  have hlo := G.lo
  have k : ∀ o (c v : Word), 18446744073709548976#64 + BitVec.ofNat 64 o = c →
      M.getMem (X.top + c) = v → M.getMem (X.at_ o) = v := fun o c v h hv => by
    unfold Ctx.at_ Ctx.sp; rw [BitVec.add_assoc, h]; exact hv
  refine ⟨⟨G.x2, G.pre⟩, h2, fun j hj => ?_, fun a ha => hfr a fun h => ha (.inl ⟨by omega, by rw [G.x2]; omega⟩),
    X.env.static_frameW G.st hfr fun a h => .inr (by have := X.env.layout; omega), hc⟩
  have hj' : j < 13 := by simpa [savedRegs] using hj
  interval_cases j
  exacts [k _ _ _ rfl s1, k _ _ _ rfl s8, k _ _ _ rfl s9, k _ _ _ rfl s18, k _ _ _ rfl s19, k _ _ _ rfl s20,
    k _ _ _ rfl s21, k _ _ _ rfl s22, k _ _ _ rfl s23, k _ _ _ rfl s24, k _ _ _ rfl s25, k _ _ _ rfl s26,
    k _ _ _ rfl s27]

theorem fr_pro15 {X : Ctx} (G : Geo X) {r : Reg → Word} (h2 : r .x2 = X.sp) : Fr X r (proMem15 X) := by
  refine fr_of_saved G (pro15_frame G) (by simp only [proMem15, MachineState.code_setMem]) h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals unfold proMem15; rv_mem; rfl

theorem fr_pro {X : Ctx} (G : Geo X) {r : Reg → Word} (h2 : r .x2 = X.sp) : Fr X r (proMem X) := by
  refine fr_of_saved G (pro_frame G) (by simp only [proMem, proMem15, MachineState.code_setMem]) h2 ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals unfold proMem proMem15; rv_mem; rfl

/-- **The heap at the entry, kept** by a change in the stack below `top` and the transcript. -/
theorem heap0_keep {X : Ctx} (G : Geo X) {M : MachineState}
    (hk : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) ∨ TrOut X.tr a) X.m M) :
    Heap X [] 0 M := by
  obtain ⟨g, hat, -, hhi⟩ := G.heap
  obtain ⟨-, -, -, ⟨htr, -⟩, -⟩ := G.pre
  rw [G.x2] at htr
  have htr' : X.top.toNat ≤ X.tr.toNat := htr
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hW : ∀ a, (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) ∨ TrOut X.tr a → X.Wr a := by
    rintro a (h | h)
    · exact .inl ⟨h.1, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; exact h.2⟩
    · exact .inr (.inl (.inr h))
  refine ⟨⟨g, allocAt_frame hat hk fun a ha => keepA_out hat.1 ⟨.inr ?_, .inr ?_⟩, by simpa using hhi⟩,
    List.nodup_nil, fun b hb => absurd hb List.not_mem_nil, live_keep G (hk.mono hW)⟩ <;>
    rcases ha with h | h <;> (try unfold TrOut at h) <;> omega

/-! ## The shapes' `require` and label 109 -/

/-- **The `require`'s test** (labels 17 to 20): zero exactly where `instance.len() == log_steps` and
`log_steps >= 4`. -/
theorem req_test {a b : Word} : (BinOp.ult.eval 0#64 (a ^^^ b) ||| BinOp.ult.eval b 4#64) = 0#64 ↔
    a = b ∧ 4 ≤ b.toNat := by
  have e : ∀ x y : Word, BinOp.ult.eval x y = if x.toNat < y.toNat then 1#64 else 0#64 := by
    intro x y; simp [BinOp.eval, BitVec.ult]
  rw [e, e]
  have hx : a ^^^ b = 0#64 ↔ a = b := by
    constructor
    · intro hx
      have := congrArg (· ^^^ b) hx
      simpa [BitVec.xor_assoc] using this
    · rintro rfl; exact BitVec.xor_self
  have h0 : (a ^^^ b).toNat = 0 ↔ a ^^^ b = 0#64 :=
    ⟨fun h => BitVec.eq_of_toNat_eq (by simpa using h), fun h => by rw [h]; rfl⟩
  have e4 : (4#64 : Word).toNat = 4 := rfl
  have e0 : (0#64 : Word).toNat = 0 := rfl
  rw [e4, e0]
  by_cases h1 : 0 < (a ^^^ b).toNat <;> by_cases h2 : b.toNat < 4 <;> simp only [h1, h2, ite_true, ite_false]
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd (h0.2 (hx.2 h.1)) (by omega)⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · exact ⟨fun _ => ⟨hx.1 (h0.1 (by omega)), by omega⟩, fun _ => rfl⟩

/-- **`ReqOk` from the registers' test**. -/
theorem reqOk_of {X : Ctx} (G : Geo X) (h : X.regs .x15 = X.regs .x12) (h4 : 4 ≤ (X.regs .x12).toNat) :
    ReqOk X := by
  obtain ⟨-, -, -, -, -, ⟨⟨hlen, hel, -⟩, -⟩, hout, -⟩ := G.pre
  have hn := hel.1
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hn
  refine ⟨?_, hout, h4⟩
  unfold Ctx.ls
  rw [← h, hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The `require` failed**: the Model's run is `none`, without a panic. -/
theorem mnone_req {X : Ctx} (h : ¬ ReqOk X) : MNone X := by
  refine ⟨?_, fun hf => h hf.1⟩
  unfold Model.verifyKeccakRust
  exact bind_none (by simp only [Model.TM.require, StateT.run]; exact ite_eq_right_iff.2 fun h' => absurd h' h)

/-- **Label 109** from `grind_check`'s return: its frame over the prologue's memory, the transcript it leaves. -/
theorem c109_mk {X : Ctx} (G : Geo X) {r : Reg → Word} {M : MachineState}
    (hfr : FrameW (StackW X.env X.sp (TrOut X.tr)) (proMem X) M) (hc : M.code = (proMem X).code)
    (hT : TranscriptAtH X.env M X.tr X.t X.bs) (hq : proofAddr M X.tr = proofAddr (proMem X) X.tr)
    (hreq : ReqOk X) (h2 : r .x2 = X.sp) (h18 : r .x18 = 1#64) (h21 : r .x21 = X.regs .x15)
    (h26 : r .x26 = X.ip) (h24 : r .x24 = 12#64) (h22 : r .x22 = X.tr) (h25 : r .x25 = X.res) :
    C109 X X.t r M := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hd : X.regs .x13 = 12#64 := G.pre.2.2.2.2.1
  obtain ⟨-, -, -, ⟨htr, -⟩, -⟩ := G.pre
  rw [G.x2] at htr
  have htr' : X.top.toNat ≤ X.tr.toNat := htr
  have hW : ∀ a, StackW X.env X.sp (TrOut X.tr) a → X.Wr a ∧ (a.toNat < X.sp.toNat + 0x9e8 ∨ X.top.toNat ≤ a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := by
    rintro a (⟨h1, h2⟩ | h)
    · exact ⟨.inl ⟨h1, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega), .inr (by omega)⟩
    · unfold TrOut at h
      exact ⟨.inr (.inl (.inr h)), .inr (by omega), .inr (by omega)⟩
  have hFr : Fr X r M := Fr.keep_gen G (fr_pro G h2) hfr hW hc h2
  have hsl : ∀ o, o < 0xa50 → M.getMem (X.at_ o) = (proMem X).getMem (X.at_ o) := fun o ho => hfr _ fun h => by
    have := G.at ho
    rcases h with ⟨-, h⟩ | h
    · omega
    · unfold TrOut at h; omega
  have hR : Run1 X X.t := ⟨hreq, by rw [Ctx.gbits, sbits_eq hd, grindBits6]; rfl⟩
  have k : ∀ o (c v : Word), 18446744073709548976#64 + BitVec.ofNat 64 o = c →
      (proMem X).getMem (X.top + c) = v → (proMem X).getMem (X.at_ o) = v := fun o c v h hv => by
    unfold Ctx.at_ Ctx.sp; rw [BitVec.add_assoc, h]; exact hv
  refine ⟨hFr, heap0_keep G fun a ha => (hfr a fun h => ha ?_).trans (pro_frame G a fun h => ha ?_), hR,
    ⟨hT, hq.trans ?_⟩, cont109 hR, ⟨?_, ?_⟩, ?_, instH_of G hFr.2.2.2.1, outH_of G hFr.2.2.2.1, h18, h21, h26, h24,
    h22, h25⟩
  · rcases h with ⟨h1, h2⟩ | h
    · exact .inl ⟨h1, by omega⟩
    · exact .inr h
  · exact .inl ⟨by omega, h.2⟩
  · unfold proofAddr
    refine pro_frame G _ fun h => ?_
    simp only at h
    have hnw := hT.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hnw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    simp only [GenF.Layouts.Transcript.proof] at h
    omega
  · exact (hsl _ (by norm_num)).trans (k _ 18446744073709549120#64 _ rfl (by unfold proMem proMem15; rv_mem; rfl))
  · exact (hsl _ (by norm_num)).trans (k _ 18446744073709549128#64 _ rfl (by unfold proMem proMem15; rv_mem; rfl))
  · exact (hsl _ (by norm_num)).trans (k _ 18446744073709549104#64 _ rfl (by unfold proMem proMem15; rv_mem; rfl))

set_option rv_sym.heap true in
theorem entryA {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hk : Rets X p Q ret rest) (k109 : ∀ t1 r M, C109 X t1 r M → AtO p i Q ret X.top rest 218 r M) :
    AtO p i Q ret X.top rest 0 X.regs X.m := by
  have G := Geo.of he F hE
  subst he
  have hp := F.hp
  have hL := F.hL
  have hG := F.hG
  have hnG : X.env.stackLimit.toNat + n.grind + 0xa50 ≤ X.top.toNat := by
    have := F.room n.grind (by simp [Needs.all]); omega
  have hd : X.regs .x13 = 12#64 := G.pre.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have hS0 : X.env.Static X.m := G.st
  obtain ⟨-, -, ⟨hbl, ⟨hT, hdst, hrq, hap⟩, -⟩, -⟩ := G.pre
  rw [G.x2] at hdst hrq
  have hTp : Tr X X.t (proMem X) := tr_keep G ⟨hT, rfl⟩ (pro_frame G) fun a h => ⟨by omega, h.2⟩
  have hR := And.intro G.x2 hd
  replace G : True → Geo X := fun _ => G
  have hE' : True → Entry X need ret := fun _ => hE
  replace hTp : True → Tr X X.t (proMem X) := fun _ => hTp
  replace hdst : True → _ := fun _ => hdst
  replace hrq : True → _ := fun _ => hrq
  replace hap : True → _ := fun _ => hap
  clear hE hT hbl
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [182, 218] with [hL, hnG] using [hG X.t X.bs]
  · refine ret91 rfl F (hE' trivial) hk (fr_pro15 (G trivial) rfl)
      (heap0_keep (G trivial) ((pro15_frame (G trivial)).mono fun a h => .inl ⟨by omega, h.2⟩))
      (mnone_req fun hr => hc ?_) rfl rfl
    obtain ⟨h15, h4⟩ := regs_of_req (G trivial) hr
    exact req_test.2 ⟨h15, h4⟩
  · exact (hTp trivial).1
  · exact (hdst trivial).of_sp_le (show X.sp.toNat ≤ X.top.toNat by omega)
  · have e := (hTp trivial).2
    simp only [proMem, proMem15, Ctx.tr] at e
    rw [e]; exact (hrq trivial).of_sp_le (show X.sp.toNat ≤ X.top.toNat by omega)
  · exact hap trivial
  · rintro fr st r' m' ⟨-, hgf⟩
    exact absurd rfl hgf.1
  · have hg0 : StateT.run (Model.TM.grindCheck (0#64).toNat) X.t = some ((), X.t) := rfl
    rw [hg0] at hret1_16
    obtain ⟨-, hT1, hq1⟩ := hret1_16
    obtain ⟨h15, h4⟩ := req_test.1 hc_1
    refine k109 X.t _ _ (c109_mk (G trivial) hret1_14 hret1_17 hT1 hq1 (reqOk_of (G trivial) h15 h4) ?_ ?_ ?_ ?_
      ?_ ?_ ?_)
    all_goals rfl
  · have hg0 : StateT.run (Model.TM.grindCheck (0#64).toNat) X.t = some ((), X.t) := rfl
    rw [hg0] at hret1_16
    exact absurd hret1_16.1 hc

/-- **`EntryGoal`**: the prologue to label 109, then the segment's sample to label 149. -/
theorem entry_proof : EntryGoal env p i L n need :=
  fun _ _ _ _ he F hE hst hk k149 => entryA he F hE hk fun _ _ _ hC => segA he F hE hst hC k149

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.entry_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.entry_proof
