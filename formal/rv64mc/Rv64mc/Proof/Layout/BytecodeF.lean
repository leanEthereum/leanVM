/-
  Rv64mc.Proof.Layout.BytecodeF

  `Flushes::bytecode(&mut self, count, opcode, operands)` returns `Model.FlushesRust.bytecode` at `pc = 0` (the
  binary inlines the Model's `pc`, which is `0`): `BytecodeT`'s total contract with `self` holding `fl`
  (`PairW.FlushesIn`) and `operands` holding `ops` (`ConcatFormF.SliceV` of its pointer and length, every buffer
  below `NEXT`) in its precondition, and `self` holding `bytecode fl 0 count opcode ops` in its postcondition.

  The proof is `BytecodeT.total`'s run with values. `constant(g^opcode)`'s block holds `[constant(gpow(opcode))]`
  (`CountedF.sliceV_one`) and the operands keep theirs (`ops_at`). Both `spec_extend`s run in one segment, so they
  are taken by one functional contract whose source list the vector's length chooses (`SEPreS`, `SEPostS`,
  `se_specS`: `[constant(gpow(opcode))]` on the empty vector, `ops` after); the vector at `sp + 0x48` holds the
  `Form`s pushed so far above its buffer (`ConcatFormF.AccV`, `accV_stepT`). `counted` is taken by its functional
  contract and `CountedFootT`'s together (`KPre2`, `KPost2`, `HoldsT.and_both`), its prefix
  `[constant(SEP_BYTECODE), col(0, 0)]`, its counter `col(count, 1)` and its suffix the vector (`kvals`).

  ## Main definitions

  * `PreF`, `PostF`, `SpecF`, `specW`, `sfx`, `SEPreS`, `SEPostS`, `KPre2`, `KPost2`

  ## Main results

  * `bytecode_eq`, `se_specS`, `accV_stepT`, `kvals`, `ops_at`, `at68F`, `at52F`, `totalF`
-/

import Rv64mc.Proof.Layout.BytecodeT
import Rv64mc.Proof.Layout.ConcatFormF
import Rv64mc.Proof.Layout.CountedF

namespace Rv64mc.Proof.Layout.BytecodeF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.ConcatFormT (Acc Slots Saved SliceFT buf_live out_cases keepM)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV AccV formIn_lo srcEx_of)
open Rv64mc.Proof.Layout.FormInKeep (formIn_keep)
open Rv64mc.Proof.Layout.AddScaledVals (add_add formIn_mono)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.BytecodeT (PreT PostT preS_eq PreS cnt_pre postF post7 blk out_of thru)
open Rv64mc.Gen.Verifier.Layout.Flushes.Bytecode (Link tmpl d_c8_d6dfd6bc_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The functional precondition**: `BytecodeT.PreT`, `self` holding `fl`, `operands` holding `ops`, every buffer
    below `NEXT`. -/
def PreF (env : Env) (fl : Flushes) (ops : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ FlushesIn env m (regs .x10) fl ∧
    SliceV env m (m.getMem (regs .x13 + 8#64)) (m.getMem (regs .x13 + 16#64)) ops

/-- **The functional postcondition**: `BytecodeT.PostT`, `self` holding `bytecode fl 0 count opcode ops`. -/
def PostF (env : Env) (fl : Flushes) (ops : List Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧
    FlushesIn env m' (regs .x10) (Model.FlushesRust.bytecode fl 0 (regs .x11).toNat (regs .x12).toNat ops)

/-- **The functional total contract of `Flushes::bytecode`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl ops, HoldsT env p i need (PreF env fl ops) (PostF env fl ops) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl ops, HoldsW env p i need (PreF env fl ops) (PostF env fl ops) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fl ops => (h fl ops).holds_abort_code

/-- The suffix `[constant(gpow(opcode))] ++ operands`. -/
def sfx (g : Word) (ops : List Form) : List Form := [Model.constantRust (Model.gpowRust g)] ++ ops

/-- `bytecode` at the binary's registers is `counted` of the prefix, the counter and `sfx`. -/
theorem bytecode_eq (fl : Flushes) (c g : Word) (ops : List Form) :
    Model.FlushesRust.bytecode fl 0 c.toNat g.toNat ops =
      Model.FlushesRust.counted fl [Model.constantRust Model.sepBytecodeRust, Model.colRust 0 0]
        (Model.colRust c.toNat 1) c.toNat (sfx g ops) := by
  unfold Model.FlushesRust.bytecode sfx
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## `spec_extend`, its source chosen by the vector's length -/

/-- `spec_extend`'s functional precondition, its source `f1` on an empty vector and `f2` otherwise, sealed. -/
@[irreducible] def SEPreS (env : Env) (f1 f2 : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  SpecExtendFormF.PreF env (if (vecLen m (regs .x10)).toNat = 0 then f1 else f2) regs m

/-- `spec_extend`'s functional postcondition, its source chosen as in `SEPreS`, sealed. -/
@[irreducible] def SEPostS (env : Env) (f1 f2 : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  SpecExtendFormF.PostF env (if (vecLen m (regs .x10)).toNat = 0 then f1 else f2) regs m r' m'

theorem se_specS {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecExtendFormF.SpecF env p i need)
    (f1 f2 : List Form) :
    HoldsT env p i need (SEPreS env f1 f2) (SEPostS env f1 f2) SpecExtendFormT.OutT AbortStop := by
  unfold SEPreS SEPostS
  exact fun Q ret top rest regs m hpre hstop hk => h _ Q ret top rest regs m hpre hstop hk

/-- **After a `spec_extend`** from any stack pointer on the vector at `H = top - 88` by `fs`: the vector holds
    `acc ++ fs` (`ConcatFormF.accV_step` for a call from `t`). -/
theorem accV_stepT {m M M' : MachineState} {top H t : Word} {n c : Nat} {R r' : Reg → Word} {acc fs : List Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hA : Acc env m M H n c) (hV : AccV env M H c acc) (hacc : acc.length = n) (hH : H.toNat = top.toNat - 88)
    (r10 : R .x10 = H) (hcnt : SpecExtendFormT.cnt R = fs.length) (hroom : n + fs.length ≤ c)
    (hF : env.Frame top Tactic.F m M) (hFs : env.Frame t (SpecExtendFormT.OutT R M) M M')
    (hP : SpecExtendFormF.PostF env fs R M r' M') : AccV env M' H c (acc ++ fs) := by
  have hout := out_cases hA (by omega) hH r10
  rw [hcnt] at hout
  obtain ⟨hV0, hn, hc, hc0, -, -⟩ := hA
  obtain ⟨⟨-, -, -, hp', -, -, -⟩, hnew⟩ := hP
  rw [r10] at hp' hnew
  rw [hn] at hnew
  have hlay := env.layout
  have := hW.top_le
  have hx := hW.next_ge
  have hbl := buf_live hV0
  rw [hc] at hbl
  have nM := hF.1
  have xM := hF.2.1
  have nM' := hFs.1
  have xM' := hFs.2.1
  have kS : ∀ x : Word, x.toNat < (env.next M).toNat → ¬ ((vecPtr M H).toNat + 24 * n ≤ x.toNat ∧
      x.toNat < (vecPtr M H).toNat + 24 * (n + fs.length)) → M'.getMem x = M.getMem x :=
    fun x hx' hx2 => hFs.2.2 x fun hw => by
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hx'; omega
      · rcases hout x hw with h | h
        · omega
        · exact hx2 h
  unfold AccV
  rw [hp']
  rcases Nat.eq_zero_or_pos c with c0 | c0
  · have : acc = [] ∧ fs = [] := ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨by simpa using BitVec.isLt _, fun k hk => absurd hk (by simp)⟩
  rcases hbl with h0 | ⟨hb1, hb2⟩
  · omega
  have eC : (vecPtr M H + BitVec.ofNat 64 (24 * c)).toNat = (vecPtr M H).toNat + 24 * c := toNat_add_ofNat (by omega)
  have hlen : (acc ++ fs).length = n + fs.length := by simp [hacc]
  refine ⟨by rw [hlen]; omega, fun k hk => ?_⟩
  rw [hlen] at hk
  rcases Nat.lt_or_ge k n with hk' | hk'
  · rw [List.getElem_append_left (by omega)]
    have hk2 : k < acc.length := by omega
    refine formIn_mono (formIn_keep (hV.2 k hk2) (fun j hj => kS _ ?_ ?_) fun x h1 h2 => kS x h2 ?_) nM'
    · rw [add_add, toNat_add_ofNat (by omega)]; omega
    · rw [add_add, toNat_add_ofNat (by omega)]; omega
    · omega
  · rw [List.getElem_append_right (by omega)]
    have hk2 : k - acc.length < fs.length := by omega
    have h2 := hnew.2 (k - acc.length) hk2
    rw [add_add, ← Nat.mul_add, show n + (k - acc.length) = k by omega] at h2
    exact formIn_lo h2 (by rw [eC]; omega)

/-! ## `counted`, with its functional and its footprint contracts -/

/-- `counted`'s functional precondition and its total one, sealed so that the executor leaves it as one goal. -/
@[irreducible] def KPre2 (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  CountedF.PreF env fl pre counter suffix regs m ∧ CountedT.PreT env regs m

/-- `counted`'s functional postcondition and its footprint one, sealed so that the executor keeps it as one
    hypothesis. -/
@[irreducible] def KPost2 (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form)
    (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CountedF.PostF env fl pre counter suffix regs m r' m' ∧ CountedFootT.PostF env regs m r' m'

theorem kspec {p : Lprog (Op Reg) Reg} {i need : Nat} (h : CountedF.SpecF env p i need)
    (h' : CountedFootT.SpecF env p i need) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form) :
    HoldsT env p i need (KPre2 env fl pre counter suffix) (KPost2 env fl pre counter suffix) OutT AbortStop := by
  unfold KPre2 KPost2; exact (h fl pre counter suffix).and_both h'

theorem kPost2_foot {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : KPost2 env fl pre counter suffix regs m r' m') :
    BytecodeT.KPostF env regs m r' m' := by
  unfold KPost2 at h; unfold BytecodeT.KPostF; exact h.2

theorem kPost2_flushes {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : KPost2 env fl pre counter suffix regs m r' m') {a : Word} (ha : regs .x10 = a)
    {k : Nat} (hk : (regs .x13).toNat = k) :
    FlushesIn env m' a (Model.FlushesRust.counted fl pre counter k suffix) := by
  unfold KPost2 at h; rw [← ha, ← hk]; exact h.1.2

/-- **`counted`'s values at its call** (`BytecodeT.cnt_pre`'s states): `self` holding `fl`; the prefix at
    `top - 160` and `top - 136`, the counter at `top - 112`, the suffix the vector at `top - 88` holding `acc`. -/
theorem kvals {m M m1 m2 m3 m4 m5 M0 : MachineState} {top : Word} {regs R3 R4 R5 : Reg → Word} {n c : Nat}
    {fl : Flushes} {acc : List Form} {f3 f4 f5 : Form}
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (hA : Acc env M0 M (top + 18446744073709551528#64) n c) (hV : AccV env M (top + 18446744073709551528#64) c acc)
    (hn : acc.length = n) (hFl : FlushesIn env m (regs .x10) fl)
    (d1 : env.Frame (top + 18446744073709551456#64) (fun _ => False) M m1)
    (d2 : env.Frame (top + 18446744073709551456#64) (fun _ => False) m1 m2)
    (d3 : env.Frame (top + 18446744073709551456#64) (Spec.Layout.Term.Out R3 m2) m2 m3)
    (e3 : FormIn (env.next m2) (env.next m3) m3 (top + 18446744073709551456#64) f3)
    (r3 : R3 .x10 = top + 18446744073709551456#64)
    (d4 : env.Frame (top + 18446744073709551456#64) (Spec.Layout.Term.Out R4 m3) m3 m4)
    (e4 : FormIn (env.next m3) (env.next m4) m4 (top + 18446744073709551480#64) f4)
    (r4 : R4 .x10 = top + 18446744073709551480#64)
    (d5 : env.Frame (top + 18446744073709551456#64) (Spec.Layout.Term.Out R5 m4) m4 m5)
    (e5 : FormIn (env.next m4) (env.next m5) m5 (top + 18446744073709551504#64) f5)
    (r5 : R5 .x10 = top + 18446744073709551504#64) :
    ∀ R' : Reg → Word, R' .x10 = regs .x10 → R' .x11 = top + 18446744073709551456#64 →
      R' .x12 = top + 18446744073709551504#64 → R' .x14 = M.getMem (top + 18446744073709551536#64) →
      R' .x15 = M.getMem (top + 18446744073709551544#64) →
      FlushesIn env m5 (R' .x10) fl ∧ CountedF.ArgsV env [f3, f4] f5 acc R' m5 := by
  intro R' s10 s11 s12 s14 s15
  obtain ⟨⟨hV1, hV2, ⟨ha1, ha2⟩, -⟩, -, -, -, -⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have hge := hW.next_ge
  have htl := hW.top_le
  have t160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
  have t136 := top_sub (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have o3 := out_of (M := m2) (k := 160) rfl (by omega) r3
  have o4 := out_of (M := m3) (k := 136) rfl (by omega) r4
  have o5 := out_of (M := m4) (k := 112) rfl (by omega) r5
  have n1 := d1.1
  have n2 := d2.1
  have n3 := d3.1
  have n4 := d4.1
  have n5 := d5.1
  have x5 := d5.2.1
  have x4 := d4.2.1
  have nM := hF.1
  have k1 := thru d1 hlim (fun _ h => h.elim)
  have k2 := thru d2 hlim (fun _ h => h.elim)
  have k3 := thru d3 hlim fun y hy => by have := o3 y hy; omega
  have k4 := thru d4 hlim fun y hy => by have := o4 y hy; omega
  have k5 := thru d5 hlim fun y hy => by have := o5 y hy; omega
  have kM : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ top.toNat - 88 ≤ x.toNat) → m5.getMem x = M.getMem x :=
    fun x hx => by
      rw [k5 x (by omega), k4 x (by omega), k3 x (by omega), k2 x (by omega), k1 x hx]
  have F5 : env.Frame top Tactic.F m m5 := by
    have F1 := hF.trans d1 (by omega) fun _ h => h.elim
    have F2 := F1.trans d2 (by omega) fun _ h => h.elim
    have F3 := F2.trans d3 (by omega) fun x hx => .inl (by have := o3 x hx; omega)
    have F4 := F3.trans d4 (by omega) fun x hx => .inl (by have := o4 x hx; omega)
    exact F4.trans d5 (by omega) fun x hx => .inl (by have := o5 x hx; omega)
  have k0 := keepM (by omega) F5
  have kd : ∀ {N N' : MachineState} {out : Word → Prop}, env.Frame (top + 18446744073709551456#64) out N N' →
      ∀ x : Word, top.toNat - 160 ≤ x.toNat → ¬ out x → N'.getMem x = N.getMem x := fun hd x l1 ho =>
    fkeep hd (.inr (by omega)) (.inr (by have := hd.2.1; omega)) (fun e => by rw [e] at l1; omega) ho
  have G3 : FormIn 0#64 (env.next m5) m5 (top + 18446744073709551456#64) f3 := by
    refine formIn_mono (formIn_lo (formIn_keep e3 (fun j hj => ?_) fun x _ l2 => ?_) (by simp)) (by omega)
    · have e : (top + 18446744073709551456#64 + BitVec.ofNat 64 (8 * j)).toNat = top.toNat - 160 + 8 * j := by
        rw [toNat_add_ofNat (by omega), t160]
      rw [kd d5 _ (by omega) fun h => by have := o5 _ h; omega, kd d4 _ (by omega) fun h => by
        have := o4 _ h; omega]
    · rw [k5 x (.inl (by omega)), k4 x (.inl (by omega))]
  have G4 : FormIn 0#64 (env.next m5) m5 (top + 18446744073709551480#64) f4 := by
    refine formIn_mono (formIn_lo (formIn_keep e4 (fun j hj => ?_) fun x _ l2 => ?_) (by simp)) (by omega)
    · have e : (top + 18446744073709551480#64 + BitVec.ofNat 64 (8 * j)).toNat = top.toNat - 136 + 8 * j := by
        rw [toNat_add_ofNat (by omega), t136]
      exact kd d5 _ (by omega) fun h => by have := o5 _ h; omega
    · exact k5 x (.inl (by omega))
  obtain ⟨hV0, hn0, hc0, -, -, -⟩ := hA
  have hp8 : M.getMem (top + 18446744073709551536#64) = vecPtr M (top + 18446744073709551528#64) := by
    rw [vecPtr_eq, StateDerivedT.add_add (d := 18446744073709551536#64) rfl]
  have hl16 : M.getMem (top + 18446744073709551544#64) = vecLen M (top + 18446744073709551528#64) := by
    rw [vecLen_eq, StateDerivedT.add_add (d := 18446744073709551544#64) rfl]
  have hle : n ≤ c := by have := hV0.2.2; omega
  have hbl := buf_live hV0
  rw [hc0] at hbl
  rw [s10]
  refine ⟨StateDerivedF.flushesIn_keep hV1 hV2 hFl F5.1 (fun x hx => k0 x (.inl hx))
    (fun x l1 l2 => k0 x (.inr (by omega))), ?_, ?_, ?_⟩
  · rw [s11]
    refine ⟨rfl, by simp only [List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
    simp only [List.length_cons, List.length_nil] at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa using G3
    · rw [show top + 18446744073709551456#64 + BitVec.ofNat 64 (24 * 1) = top + 18446744073709551480#64 by
        rw [BitVec.add_assoc]; rfl]
      exact G4
  · rw [s12]; exact formIn_lo e5 (by simp)
  · rw [s14, s15, hp8, hl16]
    refine ⟨by rw [hn0, hn], hV.1, fun k hk => ?_⟩
    have hkc : k < c := by omega
    rcases hbl with h0 | ⟨hb1, hb2⟩
    · omega
    refine formIn_mono (formIn_lo (formIn_keep (hV.2 k hk) (fun j hj => kM _ (.inl ?_))
      fun x _ l2 => kM x (.inl l2)) (by simp)) (by have := F5.1; omega)
    rw [add_add, toNat_add_ofNat (by omega)]; omega

/-- **The operands' values kept** by the frame. -/
theorem ops_at {m M : MachineState} {top : Word} {regs : Reg → Word} {ops : List Form}
    (hpre : PreT env regs m) (hW : Windows env top m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M)
    (hv : SliceV env m (m.getMem (regs .x13 + 8#64)) (m.getMem (regs .x13 + 16#64)) ops) :
    SliceV env M (m.getMem (regs .x13 + 8#64)) (m.getMem (regs .x13 + 16#64)) ops := by
  obtain ⟨-, -, -, -, hV, hFs⟩ := hpre
  have hlay := env.layout
  have hE := hW.heapEnd_le
  have htl := hW.top_le
  have hw13 := hV.1
  unfold InWin at hw13
  simp only [Layouts.Vec.byteSize] at hw13
  have hle := hV.2.2
  have hbl := buf_live hV
  have := hF.1
  have := hF.2.1
  have hs : SliceFT env m top (vecPtr m (regs .x13)) (vecLen m (regs .x13)) := by
    by_cases h0 : (vecLen m (regs .x13)).toNat = 0
    · exact .inl h0
    rcases hbl with hc0 | ⟨hb1, hb2⟩
    · omega
    exact .inr ⟨.inl ⟨hb1, by omega⟩, .inl (by omega), hFs⟩
  exact CountedF.sliceV_mono hs hv (keepM (by omega) hF) hF.1

theorem sePre_elim {R : Reg → Word} {M : MachineState} (h : ConcatFormT.SEPre env R M) :
    SpecExtendFormT.PreT env R M := by
  unfold ConcatFormT.SEPre at h; exact h

/-- `spec_extend`'s count from its registers. -/
theorem cnt_eq {R : Reg → Word} {q l : Word} (r11 : R .x11 = q) (r12 : (R .x12).toNat = q.toNat + 24 * l.toNat) :
    SpecExtendFormT.cnt R = l.toNat := by
  unfold SpecExtendFormT.cnt; rw [r12, r11]; omega

section Tail

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needK : Nat} (hnK : 160 + Constant.need ≤ need) (hnC : 160 + needC ≤ need)
    (hnN : 160 + needK ≤ need)
    (hdrop : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx 0)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fl : Flushes} {ops : List Form}
    (hcnt : HoldsT env p L.counted.idx needK
      (KPre2 env fl [Model.constantRust Model.sepBytecodeRust, Model.colRust 0 0] (Model.colRust (regs .x11).toNat 1)
        (sfx (regs .x12) ops))
      (KPost2 env fl [Model.constantRust Model.sepBytecodeRust, Model.colRust 0 0] (Model.colRust (regs .x11).toNat 1)
        (sfx (regs .x12) ops)) OutT AbortStop)
    {needS : Nat} (hnS : 160 + needS ≤ need)
    (hse : HoldsT env p L.specExtend.idx needS (SEPreS env [Model.constantRust (Model.gpowRust (regs .x12))] ops)
      (SEPostS env [Model.constantRust (Model.gpowRust (regs .x12))] ops) SpecExtendFormT.OutT AbortStop)
    (hk : ∀ r' m', HoldsT.post env (PostF env fl ops) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hFl : FlushesIn env m (regs .x10) fl)
include hp hL hnK hnC hnN hdrop hconst hcol hcnt hnS hse hk hstop hneed hW h16 h2 hpre hFl

omit hnS hse in
set_option rv_sym.heap true in
/-- **From the vector's second `spec_extend`** (instruction 136): `BytecodeT.at68` with the values. -/
theorem at68F :
    ∀ R M M0 n c, (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x11 ∧ R .x9 = regs .x10 ∧
        Saved regs R) → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      Acc env M0 M (top + 18446744073709551528#64) n c →
      AccV env M (top + 18446744073709551528#64) c (sfx (regs .x12) ops) → (sfx (regs .x12) ops).length = n →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩ := by
  intro R M M0 n c hR hsl hF hS hcd hA hV hn
  have hP' : True → PreT env regs m := fun _ => hpre
  have hFl' : True → FlushesIn env m (regs .x10) fl := fun _ => hFl
  have hsl' : True → Slots M top ret regs := fun _ => hsl
  have hF' : True → env.Frame top Tactic.F m M := fun _ => hF
  have hA' : True → Acc env M0 M (top + 18446744073709551528#64) n c := fun _ => hA
  have hV' : True → AccV env M (top + 18446744073709551528#64) c (sfx (regs .x12) ops) := fun _ => hV
  have hnx : (env.next m).toNat ≤ (env.next M).toNat := hF.1
  have hnx' : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1
  have hk' := hk
  clear hpre hsl hF hA hk hV hFl
  rv_introT hR
  rv_symT hp with [hL, hnK, hnC, hnN] using [hdrop, hconst (Model.ofLimbsW (4#64, 0#64)), hcol, hcnt]
  all_goals
    have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
    obtain ⟨C5, F5, k5⟩ := cnt_pre (hP' trivial) h2 hW h16 hlim (hF' trivial) (hA' trivial) hret1_14 hret2_14
      hret3_14 hret3_16 ⟨hret3_17, hret3_18⟩ rfl hret4_14 hret4_16 ⟨hret4_17, hret4_18⟩ rfl hret5_14 hret5_16
      ⟨hret5_17, hret5_18⟩ rfl
    have V5 := kvals (hP' trivial) h2 hW hlim (hF' trivial) (hA' trivial) (hV' trivial) hn (hFl' trivial) hret1_14
      hret2_14 hret3_14 hret3_16 rfl hret4_14 hret4_16 rfl hret5_14 hret5_16 rfl
  · unfold KPre2 CountedF.PreF
    refine ⟨⟨C5 _ ?_ ?_ ?_ ?_ ?_ ?_, V5 _ ?_ ?_ ?_ ?_ ?_⟩, C5 _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    all_goals rfl
  all_goals
    obtain ⟨k6, F6, P6⟩ := postF (hP' trivial) h2 hW hlim F5 hret6_14 (kPost2_foot hret6_16) rfl
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ :=
      (hsl' trivial).keep (by omega) fun x l1 l2 => (k6 x l1 l2).trans (k5 x l1 l2)
  · exact t1
  · obtain ⟨F7, P7⟩ := post7 (hP' trivial) h2 hlim F6 (P6 _) hret7_14
    have Fl6 := kPost2_flushes hret6_16 rfl (k := (regs .x11).toNat) rfl
    have Fl7 : FlushesIn env m7 (regs .x10) (Model.FlushesRust.bytecode fl 0 (regs .x11).toNat (regs .x12).toNat ops)
        := by
      obtain ⟨⟨-, -, ⟨ha1, ha2⟩, -⟩, -, -, -, -⟩ := hP' trivial
      rw [h2] at ha1
      have t160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
      have hlay := env.layout
      have k7 := thru hret7_14 (by omega) fun _ h => h.elim
      have hFF := (P6 (fun _ => 0#64)).1.1
      rw [bytecode_eq]
      exact StateDerivedF.flushesIn_keep hFF.1 hFF.2.1 Fl6 hret7_14.1 (fun b hb => k7 b (.inl hb))
        fun b h1 h2 => k7 b (.inr (by omega))
    exact ⟨⟨rfl, t2, t3, t4, t5, t6, t7, t8, rfl, rfl, rfl, rfl, rfl⟩, F7, hret7_15, P7, Fl7⟩

set_option rv_sym.heap true in
/-- **From the join after the buffer's `alloc`** (instruction 52): `BytecodeT.at52` with the values, the block
    holding `[constant(gpow(opcode))]` and the operands `ops`. -/
theorem at52F :
    ∀ R M M3 (B q l : Word), (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x11 ∧ R .x9 = regs .x10 ∧
        R .x18 = B ∧ R .x19 = l ∧ R .x20 = q ∧ Saved regs R) → Slots M top ret regs →
      env.Frame top Tactic.F m M3 → env.Frame top Tactic.F M3 M → env.Static M → M.code = m.code →
      M3.code = m.code → SliceFT env M3 top B 1#64 → SliceFT env M3 top q l →
      SliceV env M3 B 1#64 [Model.constantRust (Model.gpowRust (regs .x12))] → SliceV env M3 q l ops →
      (R .x21).toNat = l.toNat + 1 → (R .x21).toNat * 24 < 2 ^ 63 →
      env.Fresh M3 M (R .x10) ((R .x21).toNat * 24) → (R .x10).toNat % 8 = 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  have h68 := at68F hp hL hnK hnC hnN hdrop hconst hcol hcnt hk hstop hneed hW h16 h2 hpre hFl
  intro R M M3 B q l hR hsl hF3 hFM hS hcd hcd3 hB hq hBv hqv hc hc63 hfr hal
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by simp only [Constant.need] at hnK; omega
  have hW3 : Windows env top M3 := hW.after hcd3 hF3.1
  have hlay := env.layout
  have hE := hW.heapEnd_le
  have htl := hW.top_le
  have hBw : B.toNat + 24 ≤ 0xc0000000 := by
    rcases hB with h | ⟨hw, -, -⟩
    · exact absurd h (by decide)
    · unfold InWin at hw; simp only [show (1#64).toNat = 1 from rfl] at hw; omega
  have hBr : (B + 24#64).toNat = B.toNat + 24 * (1#64).toNat := by
    rw [toNat_add_ofNat (by omega)]; rfl
  have hql := ConcatFormT.slice_lt hq hE
  obtain ⟨hA0, hF0, hS0, hk0⟩ := ConcatFormT.hdr_ok (by omega) h16 hW3 hFM hS hc63 (.inr ⟨hfr, hal⟩)
  have hsl0 := hsl.keep (by omega) hk0
  have hc0 : (ConcatFormT.hdr M top (R .x21) (R .x10)).code = m.code := by
    simp only [ConcatFormT.hdr, MachineState.code_setMem]; exact hcd
  have hk3 := keepM (by omega) hF0
  rw [hc] at hA0
  have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := top_sub (k := 88) rfl (by omega)
  have hV0 : AccV env (ConcatFormT.hdr M top (R .x21) (R .x10)) (top + 18446744073709551528#64) (l.toNat + 1) [] :=
    ⟨by simpa using BitVec.isLt _, fun k hk => absurd hk (by simp)⟩
  have hB' : True → SliceFT env M3 top B 1#64 := fun _ => hB
  have hq' : True → SliceFT env M3 top q l := fun _ => hq
  have hBv' : True → SliceV env M3 B 1#64 [Model.constantRust (Model.gpowRust (regs .x12))] := fun _ => hBv
  have hqv' : True → SliceV env M3 q l ops := fun _ => hqv
  have hV0' : True → AccV env (ConcatFormT.hdr M top (R .x21) (R .x10)) (top + 18446744073709551528#64)
      (l.toNat + 1) [] := fun _ => hV0
  have hF3' : True → env.Frame top Tactic.F m M3 := fun _ => hF3
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := Nat.le_trans hF3.1 hFM.1
  have hMx : (env.next M).toNat ≤ env.heapEnd.toNat := hFM.2.1
  clear hk0 hsl hfr hc hc63 hB hq hF3 hFM hBv hqv hV0
  rv_introT hR
  rv_symT hp stop [136] with [hL] using [hse]
  · unfold SEPreS
    rw [ite_eq_left (by exact hA0.2.1)]
    refine ⟨sePre_elim (BytecodeT.se_pre hW3 hlim hA0 hk3 hF0.1 hF0.2.1 (hB' trivial)
      (by rw [show (1#64).toNat = 1 from rfl]; omega) ?_ ?_ ?_ ?_), srcEx_of hA0 (hB' trivial) (hBv' trivial) hk3
      hF0.1 (by rw [show (1#64).toNat = 1 from rfl]; omega) (by exact cnt_eq rfl hBr) rfl rfl⟩
    all_goals first | rfl | exact hBr
  · have P1 := hret1_16
    unfold SEPostS at P1
    rw [ite_eq_left (by exact hA0.2.1)] at P1
    obtain ⟨hA1, hF1, hsl1⟩ := BytecodeT.call_post (l := 1) hW3 hlim hsl0 hF0 hA0 (by omega) hret1_14
      (by unfold ConcatFormT.SEPost; exact P1.1) rfl rfl hBr
    have l1 := hA1.2.1
    unfold SEPreS
    rw [ite_eq_right (fun h => by have e : (vecLen m1 (top + 18446744073709551528#64)).toNat = 0 := h; omega)]
    refine ⟨sePre_elim (BytecodeT.se_pre hW3 hlim hA1 (keepM (by omega) hF1) hF1.1 hF1.2.1 (hq' trivial) (by omega)
      ?_ ?_ ?_ ?_), srcEx_of hA1 (hq' trivial) (hqv' trivial) (keepM (by omega) hF1) hF1.1 (by omega)
      (by exact cnt_eq rfl (ConcatFormT.sh24 hql)) rfl rfl⟩
    · rfl
    · rfl
    · rfl
    · exact ConcatFormT.sh24 hql
  · have P1 := hret1_16
    unfold SEPostS at P1
    rw [ite_eq_left (by exact hA0.2.1)] at P1
    obtain ⟨hA1, hF1, hsl1⟩ := BytecodeT.call_post (l := 1) hW3 hlim hsl0 hF0 hA0 (by omega) hret1_14
      (by unfold ConcatFormT.SEPost; exact P1.1) rfl rfl hBr
    have hV1 := accV_stepT (fs := [Model.constantRust (Model.gpowRust (regs .x12))]) (hW := hW3) (hlim := by omega)
      (hA := hA0) (hV := hV0' trivial) (hacc := rfl) (hH := e88) (r10 := rfl) (hF := hF0) (hFs := hret1_14)
      (hP := P1) (hcnt := by rw [cnt_eq rfl hBr]; rfl)
      (hroom := by simp only [List.length_cons, List.length_nil]; omega)
    have l1 := hA1.2.1
    have P2 := hret2_16
    unfold SEPostS at P2
    rw [ite_eq_right (fun h => by have e : (vecLen m1 (top + 18446744073709551528#64)).toNat = 0 := h; omega)] at P2
    obtain ⟨hA2, hF2, hsl2⟩ := BytecodeT.call_post (l := l.toNat) hW3 hlim hsl1 hF1 hA1 (by omega) hret2_14
      (by unfold ConcatFormT.SEPost; exact P2.1) rfl rfl (ConcatFormT.sh24 hql)
    have hlo := (hqv' trivial).1
    have hV2 := accV_stepT (fs := ops) (hW := hW3) (hlim := by omega) (hA := hA1) (hV := hV1) (hacc := by simp)
      (hH := e88) (r10 := rfl) (hF := hF1) (hFs := hret2_14) (hP := P2)
      (hcnt := by rw [cnt_eq rfl (ConcatFormT.sh24 hql)]; omega) (hroom := by omega)
    exact h68 _ _ M3 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl2
      ((hF3' trivial).trans hF2 (by omega) fun _ h => h.elim) hret2_15 (hret2_17.trans (hret1_17.trans hc0)) hA2
      hV2 (by simp [sfx]; omega)

end Tail

/-- The functional precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreFS (env : Env) (fl : Flushes) (ops : List Form) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  PreF env fl ops regs m

theorem preFS_eq {fl : Flushes} {ops : List Form} : PreFS env fl ops = PreF env fl ops := by unfold PreFS; rfl

set_option rv_sym.heap true in
/-- **`Flushes::bytecode` returns `Model.FlushesRust.bytecode`**, given its bound's word in the static data. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_d6dfd6bc, d_c8_d6dfd6bc_words)])
    {need needA needG needH needC needS needK : Nat} (hnA : 160 + needA ≤ need) (hnG : 160 + needG ≤ need)
    (hnK : 160 + Constant.need ≤ need) (hnH : 160 + needH ≤ need) (hnC : 160 + needC ≤ need)
    (hnS : 160 + needS ≤ need) (hnN : 160 + needK ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hgpow : GpowT.specT env p L.gpow.idx needG)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hhe : Aborts env p L.handleError.idx needH)
    (hseF : SpecExtendFormF.SpecF env p L.specExtend.idx needS)
    (hdrop : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx 0)
    (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hcnt : CountedFootT.SpecF env p L.counted.idx needK) (hcntF : CountedF.SpecF env p L.counted.idx needK)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) : SpecF env p i need := by
  intro fl ops
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hw1 := hd.words (List.mem_cons_self ..)
  suffices h : HoldsT env p i need (PreFS env fl ops) (PostF env fl ops) OutT AbortStop by rwa [preFS_eq] at h
  rv_autoT hp stop [54] with [hL, hw1] using [hal', hgpow, hpanic]
  have hP0 : PreF env fl ops regs m := by rw [← preFS_eq]; exact hpre_6
  have hP : PreT env regs m := hP0.1
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by simp only [Constant.need] at hnK; omega
  have hw13 := hP.2.2.2.2.1.1
  have ha13 : (regs .x13).toNat % 8 = 0 := hP.2.2.2.2.1.2.1.2.1
  unfold InWin at hw13
  simp only [Layouts.Vec.byteSize] at hw13
  have x8 : (regs .x13 + 8#64).toNat = (regs .x13).toNat + 8 := toNat_add_ofNat (by omega)
  have x16 : (regs .x13 + 16#64).toNat = (regs .x13).toNat + 16 := toNat_add_ofNat (by omega)
  have A14 := hret1_14
  have A16 := hret1_16
  have A17 := hret1_17
  have A18 := hret1_18
  have A19 := hret1_19
  have G14 := hret3_14
  have G18 := hret3_18
  obtain ⟨rA, hrA⟩ : ∃ rA, rA = r1 := ⟨_, rfl⟩
  subst hrA
  rv_symT hp stop [104] with [hL, hw1] using [hconst (Model.gpowRust (regs .x12)), hal', hhe]
  all_goals try exact (Layout.CloneFormsT.data_ok hpre_8 hd (List.mem_cons_self ..) (by decide)).1
  all_goals try exact (Layout.CloneFormsT.data_ok hpre_8 hd (List.mem_cons_self ..) (by decide)).2
  all_goals
    obtain ⟨hsl0, hF0, hS0, hc0, hn0⟩ :=
      ConcatFormT.saved_ok (top := top) (ret := ret) (regs := regs) (by omega) hpre_5 hpre_4
    simp only [ConcatFormT.saved] at hsl0 hF0 hS0 hc0 hn0
    have hblk := blk (B := rA .x10) hP hpre_2 hpre_8 hlim hsl0 hF0 A14 A16 A17 A18 G14 hret1_14 ?rc hret1_16
      ⟨hret1_17, hret1_18⟩
    case rc => rfl
    obtain ⟨sl3, F3, hB, hq, hlen⟩ := hblk
    have k0 := keepM (by omega) F3
    have hso : top.toNat ≤ (regs .x13).toNat := hpre_2 ▸ hP.2.2.2.1.1
    have e8 : MachineState.getMem m1 (regs .x13 + 8#64) = MachineState.getMem m (regs .x13 + 8#64) :=
      k0 _ (.inr (by rw [x8]; omega))
    have e16 : MachineState.getMem m1 (regs .x13 + 16#64) = MachineState.getMem m (regs .x13 + 16#64) :=
      k0 _ (.inr (by rw [x16]; omega))
    rw [e8, e16] at hq
    rw [e16] at hlen
    obtain ⟨h24, h63⟩ := ConcatFormT.sz24 hc_2
    have hS1 : (MachineState.getMem m (regs .x13 + 16#64) + 1#64).toNat =
        (MachineState.getMem m (regs .x13 + 16#64)).toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]; omega
  · exfalso
    have := congrArg BitVec.toNat hc
    rw [h24, hS1, show (0#64).toNat = 0 from rfl] at this
    omega
  · rw [h24]; omega
  · rw [h24] at hret2_18
    have t160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
    have x2 := hret2_14.2.1
    have hlay := env.layout
    have htl := hpre_8.top_le
    have hna := hpre_8.nextAddr_ge
    have hcnt2 := kspec hcntF hcnt fl [Model.constantRust Model.sepBytecodeRust, Model.colRust 0 0]
      (Model.colRust (regs .x11).toNat 1) (sfx (regs .x12) ops)
    have hse2 := se_specS hseF [Model.constantRust (Model.gpowRust (regs .x12))] ops
    have hBv : SliceV env m1 (rA .x10) 1#64 [Model.constantRust (Model.gpowRust (regs .x12))] := by
      refine CountedF.sliceV_one ?_ (formIn_lo hret1_16 (by simp))
      rcases hB with h | ⟨hw, -, -⟩
      · exact absurd h (by decide)
      · unfold InWin at hw; simp only [show (1#64).toNat = 1 from rfl] at hw; omega
    have hqv := ops_at hP hpre_8 (by omega) F3 hP0.2.2
    refine at52F hp hL hnK hnC hnN hdrop hconst hcol hcnt2 hnS hse2 hk hstop hpre_3 hpre_8 hpre_7 hpre_2 hP hP0.2.1
      _ _ m1 _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (sl3.keep (by omega) fun x l1 l2 => fkeep hret2_14 (.inr (by omega)) (.inr (by omega))
        (fun e => by rw [e] at l1; omega) id)
      F3 ((Tactic.frame_refl hret1_14.2.1).trans hret2_14 (by omega) fun _ h => h.elim) hret2_15
      (hret2_19.trans (hret1_19.trans (G18.trans (A19.trans hc0))))
      (hret1_19.trans (G18.trans (A19.trans hc0))) hB hq hBv hqv ?_ ?_ ⟨hret2_16, ?_⟩ hret2_17
    · exact hS1
    · rw [Tactic.rf_get_x21, hS1]; omega
    · simp only [Tactic.rf_get_x21, Tactic.rf_get_x10] at hret2_18 ⊢; simp only [hS1] at hret2_18 ⊢; omega

end Rv64mc.Proof.Layout.BytecodeF

/-- info: 'Rv64mc.Proof.Layout.BytecodeF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BytecodeF.totalF
