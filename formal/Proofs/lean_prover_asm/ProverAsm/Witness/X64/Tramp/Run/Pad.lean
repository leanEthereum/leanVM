module

public import ProverAsm.Witness.X64.Tramp.Run.Prologue
public meta import ProverAsm.Witness.X64.Tramp.Run.Walks

/-!
# `run`'s trampoline: a task past the inputs

`head_749`: from the task loop's head, a task at or past `written` reaches `c749`, the padding
task's start (`PadSpec`'s precondition holds there).
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- At `c749`: the head's facts, the task at or past `written`. -/
def P749 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ph x g d ∧ x.written ≤ (g 25).toNat

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The environment's words at a cut from the head on**: its dirty ranges on the claim's stack,
its heap part in the column. -/
theorem Ok.wordsAtBase (hx : Ok x) {c : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs9)
    (hd : c.dirty = [(0, 0, 48), (4, 0, 1320)]) (h20 : g 20 = x.fr - 8#64)
    (hH : ∀ a, H g a → InRange x.col (8 * (x.slots * x.n)) a) :
    ∀ q ∈ x.ws, WordAt st.data.dmem q.1 8 q.2 := by
  have g17 : g 17 = x.rsp0 - 48#64 := by
    have := hA.fixed.base
    simp only [Ctx.rsp0] at *
    rw [← this]; exact (BitVec.add_sub_cancel _ _).symm
  intro q hq
  refine WordAt.of_sameOutside (hx.words q hq) hA.frame fun i hi _ h ↦ ?_
  rcases h with ⟨r, hr, b, sz, hb, h1, h2⟩ | h | h | h
  · rw [hd] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have : (c.regions g)[0]? = some (b, sz) := hb
      rw [Cut.regions_get, hrs] at this
      simp only [rs9, rs6, List.cons_append, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at this
      rw [← this.1, g17] at h1 h2
      exact (hx.wordByte hq hi).2.1 (hx.pushIn (lo := 0) (hi := 48) (by decide) h1 h2)
    · have : (c.regions g)[4]? = some (b, sz) := hb
      rw [Cut.regions_get, hrs] at this
      simp only [rs9, rs6] at this
      simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      exact (hx.wordByte hq hi).2.1 (hx.frameIn (b := b) (by rw [← this.1, h20]) (lo := 0)
        (hi := 1320) (by decide) h1 h2)
  · exact hx.wordsCol q hq i hi (hH _ h)
  · exact (hx.wordByte hq hi).2.2.2 h
  · exact (by
      have := (hx.wordByte hq hi).1
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this)

/-- The column's blocks of the claim's tasks are in the column. -/
theorem Ok.cols_in (hx : Ok x) {a b : Nat} (hb : b ≤ x.stop) {p : BitVec 64}
    (h : x.Cols a b p) : InRange x.col (8 * (x.slots * x.n)) p := by
  obtain ⟨t, -, ht, hp⟩ := h
  exact hx.colBlock_in (by have := hx.stopLe; omega) hp

/-- The frame's alignment bound. -/
theorem frameAlign_bv (hx : Ok x) {b : BitVec 64} (h20 : b = x.fr - 8#64) :
    ((b + BitVec.ofInt 64 8) &&& BitVec.ofNat 64 31).toNat < 1 := by
  rw [h20, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel, BitVec.toNat_and,
    show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := hx.fr_toNat.1
  omega

/-- **To a task past the inputs.** -/
theorem head_749 (hx : Ok x) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st (rtRel x.σ0.own))
    (hm : Match (head.envAt k g st.data) wHead.S0 st'.data)
    (hc : CondsOk (head.envAt k g st.data) [((SBool.cmp .ult .W64 (.var 25) (.load 6 0 8)).not, true)])
    (hpc : st'.pc = Host.addrOf (k + 749)) :
    ∃ g', At2 k x.m0 48 x.Out (Hh x) c749 (P749 x) g' st' (rtRel x.σ0.own) ∧ g' 25 = g 25 := by
  obtain ⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, hrt, hcol, hdf⟩ := hA.p
  have hws := hx.wordsAtBase hA rfl rfl f20 fun a h ↦ hx.cols_in (Nat.le_of_lt ht.2.1) h
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) chk_749.1
  have hWs : ∀ a, (∃ p ∈ [((4 : Nat), (0 : Nat), (1320 : Nat))], ∃ b sz,
      (head.envAt k g st.data).regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧
        a.toNat < b.toNat + p.2.2) → scratchRet x.m0 x.S a := fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
    simp only [List.mem_singleton] at hq
    subst hq
    have : (some (g 20, 1320) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact hx.frameIn (b := b) (by rw [← this.1, f20]) (lo := 0) (hi := 1320) (by decide) h1 h2
  -- the condition: the task is not below `written`
  have hwr : x.written ≤ (g 25).toNat := by
    have h := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
      Bool.not_eq_true'] at h
    rw [load_word (a := x.w) (by show g 22 + _ = _; rw [f22, BitVec.add_zero]) (hws _ w_mem)] at h
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
    have hlt : x.written < 2 ^ 64 := by
      have := ProverAsm.Runtime.LibcWitness.wordOf_lt st.data.dmem x.w
      rw [(hws _ w_mem).2] at this
      exact this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
    exact h
  refine ⟨_, hA.next hm hpc (B := c749) (σ := []) (p := 9) (lim := [(4, 0, 1320)])
    chk_749.2 (fresh2_none (by decide)) ?_ ?_
    (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (H' := Hh x g) (fun _ h ↦ h))
    ⟨⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, hrt.frame (hm.kept_ro hA.wf) hW
      fun a h ↦ hx.stackOff (hWs a h),
      hcol.frame hx (by have := ht.2.1; have := hx.stopLe; omega) hW
        fun a h hin ↦ (hx.colOff a hin).1 (hWs a h), hm.df.trans hdf⟩, hwr⟩, rfl⟩
  · intro q hq
    simp only [c749, base, baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show g 26 = g 21
      rw [f26, f21]
    all_goals rfl
  · intro q hq
    simp only [c749, base, List.mem_singleton] at hq
    subst hq
    exact frameAlign_bv hx f20

end

end

end ProverAsm.Witness.X64.Tramp.Run
