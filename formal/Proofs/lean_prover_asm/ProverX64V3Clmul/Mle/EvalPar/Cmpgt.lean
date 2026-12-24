module

public import Elf.X64.Sym.Sound
public import Elf.X64.Sym.Walk

/-!
# `VPCMPGTQ` against zero, one step (x86-64)

`mle_eval_par`'s combine of the slots uses `vpcmpgtq` only as `vpcmpgtq x, zero, dst`, the sign
mask of `x`: lane `j` is all ones when `x`'s lane `j` has its top bit set, else zero. `cmpgt0F`
computes those lanes, in the form the combine's facts state (`maskS`), when the first source's lanes
are literal zeros, `cmpgtAt code i S` the state after directive `i` (such a `vpcmpgtq`), and
`cmpgtAt_ok` steps the machine over it: a walk cut at `i` (`combCuts`) goes on at `i + 1` from
`cmpgtAt`'s state.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The lanes of `VPCMPGTQ` with the first source zero: each lane of `b` its sign mask. -/
def cmpgt0F (n : Nat) (a b : List Sym) : Option (List Sym) :=
  if (List.range n).all fun j ↦ vlaneAt a j == .lit 0 then
    some (mkLanes n fun j ↦ .ite (.msb .W64 (vlaneAt b j)) (.lit 18446744073709551615) (.lit 0))
  else none

/-- The state after directive `i` of `code`, a `VPCMPGTQ` with its first source zero. -/
def cmpgtAt (code : List Directive) (i : Nat) (S : SState) : Option SState :=
  match code[i]? with
  | some (.instr (.avx .W64 w (.vpcmpgt .W64 dst src1 src2))) =>
    (VStep.vex2 (cmpgt0F (vlanes w)) dst src1 src2 S).map (·.1)
  | _ => none

end

public section
variable [Kraken.Labels] {env : Env}

theorem cmpgt0F_ok {w : AvxWidth} {la lb r : List Sym} {a b : BitVec w.bits}
    (hF : cmpgt0F (vlanes w) la lb = some r) (ha : VecOk env la a) (hb : VecOk env lb b)
    (h : Width.W64.toLaneWidth.bits < w.bits) :
    VecOk env r (BitVec.packedBinOp Width.W64.toLaneWidth
      (fun x y ↦ if y.slt x then BitVec.allOnes _ else 0) a b h) := by
  unfold cmpgt0F at hF
  split at hF
  · rename_i hz
    cases hF
    refine VecOk.mkLanes (vlanes w) (bits_eq_lanes w) fun j hj ↦ ?_
    have hj' : j < w.bits / Width.W64.toLaneWidth.bits := lt_lanes hj
    rw [show lane64 _ j = _ from lane_packedBinOp .W64 _ a b h j hj']
    have h0 : vlaneAt la j = .lit 0 := by
      have := List.all_eq_true.mp hz j (List.mem_range.mpr hj)
      simpa using this
    have hab : a.lane 64 j = 0#64 := by
      have := ha j (by have := bits_eq_lanes w; omega)
      rw [h0] at this
      exact this
    have hbb : b.lane 64 j = (vlaneAt lb j).eval env := hb j (by have := bits_eq_lanes w; omega)
    show (if (b.lane 64 j).slt (a.lane 64 j) then BitVec.allOnes 64 else 0) = _
    rw [hab, hbb, BitVec.slt_zero_eq_msb]
    simp only [Sym.eval, SBool.eval, low_W64]
    cases ((vlaneAt lb j).eval env).msb <;> rfl
  · cases hF

end

public section
variable [Host] {env : Env} {code : List Directive} {k : Nat}

/-- **A walk stuck at a `VPCMPGTQ` against zero goes on**: the machine at directive `i`, in a
state `S` describes, reaches directive `i + 1` in the state `cmpgtAt code i S` describes. -/
theorem cmpgtAt_ok (hp : Placed code k) {i : Nat} {S S' : SState} (h : cmpgtAt code i S = some S')
    (hwf : env.WFRo) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : ∀ st', Match env S' st'.data → st'.pc = Host.addrOf (k + (i + 1)) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  unfold cmpgtAt at h
  split at h
  · rename_i w dst src1 src2 hd
    obtain ⟨⟨S₁, x⟩, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    have hx : x = .fall := by
      simp only [VStep.vex2, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨_, _, _, _, _, _, _, _, hf⟩ := hv
      simp only [fall, Option.some.injEq, Prod.mk.injEq] at hf
      exact hf.2.symm
    subst hx
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hd
    have hdrop : code.drop i = code[i]'hlt :: code.drop (i + 1) := List.drop_eq_getElem_cons hlt
    have hk : (code.drop i).IsInfixAt Host.prog (k + i) :=
      List.IsInfixAt.trans (show (code.drop i).IsInfixAt code i from ⟨[], List.append_nil _⟩) hp.1 (by
        rw [hdrop]; exact List.cons_ne_nil _ _)
    rw [hdrop, heq] at hk
    obtain ⟨d, pc⟩ := st
    simp only at hpc
    subst hpc
    refine Eventually.bind (Eventually.step1 (Rd := env.Rd) (Wr := env.Wr)
      (Host.eventually_of_interpE (env := env) hk (post := fun st ↦
        Match env S₁ st.data ∧ PcOk env .fall (Host.addrOf (k + i + 1)) st) ?_)) fun st ⟨hm1, hpc1⟩ ↦ ?_
    · have hlt : Width.W64.toLaneWidth.bits < w.bits := by cases w <;> decide
      have hA := vex2_ok (fun a b ↦ BitVec.packedBinOp Width.W64.toLaneWidth
          (fun x y ↦ if y.slt x then BitVec.allOnes _ else 0) a b hlt)
        (fun la lb r a b hF ha hb ↦ cmpgt0F_ok hF ha hb hlt) hwf hm hv
        ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩
      simp only [Directive.interp, Instr.interp, AvxOperation.interp]
      exact hA
    · exact cont st hm1 hpc1
  · cases h

end

end ProverX64V3Clmul.Mle.EvalPar
