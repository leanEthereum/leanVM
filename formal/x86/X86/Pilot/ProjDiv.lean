module

public import X86.Pilot.ProjCuts
public import X86.Pilot.ProjWalks
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: the three divisions

`DIV` by RCX with RDX zero at 25 (`128 / max(n_sequences, 1)`), 34 (`n_blocks / ceil(..)`) and 43
(`n_blocks / per`): from `Dv` to `Dq` (`divStep`), each from the frame's state with RSP at 8 (`SD`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project
open X86.Pilot.ProjWalks (keeps)

@[expose] public section

/-- The divisions' state: the frame, RSP at 8. -/
def SD : SState := init [168] [(.rsp, .ptr 0 8)]
/-- After a division. -/
def SD' : SState := (divState .W64 .rcx SD).getD SD

theorem dD : ((divState .W64 .rcx SD).isSome && SD'.reg .rax == some (.bin .udiv .W64 (.reg .rax) (.reg .rcx)) &&
    SD'.reg .rdx == some (.bin .umod .W64 (.reg .rax) (.reg .rcx)) &&
    keeps SD' [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r13] &&
    SD'.reg .rsp == some (.ptr 0 8) && SD'.mem == [] && SD'.regions == [168]) = true := by
  decide +kernel

theorem dp25 : (divD .W64 .rcx :: b0.drop 26).IsInfixAt b0 25 := ⟨[], by rfl⟩
theorem dp34 : (divD .W64 .rcx :: b1.drop 4).IsInfixAt b1 3 := ⟨[], by rfl⟩
theorem dp43 : (divD .W64 .rcx :: b2.drop 3).IsInfixAt b2 2 := ⟨[], by rfl⟩

variable [XHost] [AllocModel]

/-- **A division** at `i`: from `Dv` to `Dq`. -/
theorem divStep {D k i a b : Nat} {X : PIx} {ws : List (Nat × BitVec 64)} {rest : List Directive}
    {m : MachineData} (hpre : Pre D X m) (hdp : (divD .W64 .rcx :: rest).IsInfixAt Host.prog (k + i))
    {st : MachineState} (h : Dv D k X m ws i a b st) : Eventually stepX (Dq D k X m ws i a b) st := by
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 hpre
  have hk := h.fx.cf.kept
  let E := Env.ofMachine st.data [(B m, 168)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := h.fx.rsp
  have hm : Match E SD st.data := by match_with using [SD] [hrsp] []
  ok_split dD with hd hax hdx hkp hsp hmem hrg
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp hd
  have eS : SD' = S' := by unfold SD'; rw [hS', Option.getD_some]
  rw [eS] at hax hdx hkp hsp hmem hrg
  have hpc : st = ⟨st.data, Host.addrOf (k + i)⟩ := by rw [← h.pc]
  rw [hpc]
  have hb := h.b64
  refine Eventually.bind (div_ok rfl hdp hwf hm hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => .done _ ?_
  · rw [get_low, low_W64, h.rdx]; rfl
  · rw [get_low, low_W64, h.rcx, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show b < 2 ^ Width.W64.bits by simp only [Width.bits]; exact hb)]
    exact Nat.pos_iff_ne_zero.mp h.b0
  have hww : writesWithin S' [] = true := by rw [writesWithin, hmem]; rfl
  have hf : SameOutside st.data.dmem st2.data.dmem (fun _ => False) :=
    (hm2.sameOutside_within hwf hww).mono fun _ ⟨_, hp', _⟩ => absurd hp' List.not_mem_nil
  have hk1 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have hl1 : ∀ q, live st2.data.dmem q = live st.data.dmem q := live_eq hf fun _ _ hx => hx
  have hkr : ∀ q ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r13],
      st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm2 hkp hq
  refine ⟨hpc2, ⟨(reg_of hm2 hsp).trans (eval_ptr rfl 8), h.fx.cf.keep hf (fun _ _ _ _ hx => hx) hm2.df hk1,
    (h.fx.f.trans hf).mono fun q hq => hq.elim id False.elim, fun q hq => (hl1 q).trans (h.fx.lv q hq)⟩,
    ⟨(hkr _ (by simp)).trans h.rg.rbx, (hkr _ (by simp)).trans h.rg.rbp, (hkr _ (by simp)).trans h.rg.r13,
      (hkr _ (by simp)).trans h.rg.r8, (hkr _ (by simp)).trans h.rg.rsi, (hkr _ (by simp)).trans h.rg.rdi⟩,
    ?_, (hkr _ (by simp)).trans h.rcx, ?_, h.b0, hb⟩
  · rw [reg_of hm2 hax]
    show BinOp.apply .udiv .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rcx) = _
    rw [h.rax, h.rcx, udivN h.a64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  · rw [reg_of hm2 hdx]
    show BinOp.apply .umod .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rcx) = _
    rw [h.rax, h.rcx, umodN h.a64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

/-- The division at 25. -/
theorem div25 {D k a b : Nat} {X : PIx} {ws : List (Nat × BitVec 64)} (hp : Placed code k) {m : MachineData}
    (hpre : Pre D X m) {st : MachineState} (h : Dv D k X m ws 25 a b st) : Eventually stepX (Dq D k X m ws 25 a b) st :=
  divStep hpre (List.IsInfixAt.trans (List.IsInfixAt.trans dp25 b0_in_code (List.cons_ne_nil _ _)) hp.1
    (List.cons_ne_nil _ _)) h

/-- The division at 34. -/
theorem div34 {D k a b : Nat} {X : PIx} {ws : List (Nat × BitVec 64)} (hp : Placed code k) {m : MachineData}
    (hpre : Pre D X m) {st : MachineState} (h : Dv D k X m ws 34 a b st) : Eventually stepX (Dq D k X m ws 34 a b) st :=
  divStep hpre (List.IsInfixAt.trans (List.IsInfixAt.trans dp34 b1_in_code (List.cons_ne_nil _ _)) hp.1
    (List.cons_ne_nil _ _)) h

/-- The division at 43. -/
theorem div43 {D k a b : Nat} {X : PIx} {ws : List (Nat × BitVec 64)} (hp : Placed code k) {m : MachineData}
    (hpre : Pre D X m) {st : MachineState} (h : Dv D k X m ws 43 a b st) : Eventually stepX (Dq D k X m ws 43 a b) st :=
  divStep hpre (List.IsInfixAt.trans (List.IsInfixAt.trans dp43 b2_in_code (List.cons_ne_nil _ _)) hp.1
    (List.cons_ne_nil _ _)) h

end

end X86.Pilot.Proj
