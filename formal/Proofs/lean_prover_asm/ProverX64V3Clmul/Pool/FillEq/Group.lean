module

public import ProverX64V3Clmul.Pool.FillEq.GroupExec
public import ProverX64V3Clmul.Pool.FillEq.Vec

/-!
# A block's four products (x86-64)

`group_spec`: `b21` meets `GroupSpec`, on the trampoline placed in a host whose every step keeps
the direction flag (`DfKept`).

The run: the executor's slices `ga` to `ge` (`GroupExec.lean`), and between them the four
`vpshufb` lookups (`step_vpshufb`), each lane an environment's variable: `G_SPILL_256`'s byte at
the top nibble of a high word of an unreduced coefficient (`spillVar`, `shuffle_lane`). Each
lookup's mask and each stored qword is the model's (`dOf`, `limb_mul`) by `group_alg`.
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02

@[expose] public section

/-- `vpshufb %ymm msk, %ymm tbl, %ymm dst`. -/
abbrev vpshufbDir (dst tbl msk : RegMm) : Directive :=
  .instr (.avx .W64 .W256 (.vpshufb (.avx (.ymm dst)) (.avx (.ymm tbl)) (.avx (.ymm msk))))

/-- The entry and the coefficient of lookup lane `n`: the first two lookups are the first two
entries', the last two the last two's; each pair's first lookup the coefficients of `y^0` and
`y^1`, its second that of `y^2`, twice. -/
def varEC : Nat → Nat × Nat
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  | 4 => (0, 2) | 5 => (0, 2) | 6 => (1, 2) | 7 => (1, 2)
  | 8 => (2, 0) | 9 => (2, 1) | 10 => (3, 0) | 11 => (3, 1)
  | 12 => (2, 2) | 13 => (2, 2) | 14 => (3, 2) | _ => (3, 2)

/-- The high word of lookup lane `n`'s unreduced coefficient of `h · l e`. -/
def hiOf (h : ProverAsm.FieldE.F192) (l : Nat → ProverAsm.FieldE.F192) (n : Nat) : BitVec 64 :=
  (dOf h (l (varEC n).1) (varEC n).2).lane 64 1

/-- Lookup lane `n`'s value: `G_SPILL_256` at the top nibble of its high word. -/
def spillVar (h : ProverAsm.FieldE.F192) (l : Nat → ProverAsm.FieldE.F192) (n : Nat) :
    BitVec 64 :=
  ProverAsm.FieldLanes64.gSpill (hiOf h l n >>> 60)

end

public section

/-- Lane `j` of a YMM value written to a ZMM register: its lane below `4`, else `0`. -/
theorem lane64_setWidth_512 (v : BitVec 256) (j : Nat) :
    lane64 (v.setWidth 512) j = if j < 4 then lane64 v j else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  split
  · simp [lane64, hi, show 64 * j + i < 512 by omega]
  · simp only [lane64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_of_ge v (64 * j + i) (by omega), Bool.and_false]

/-- **The lookup's lane**: on a mask whose lanes are top nibbles `s j >>> 60`, `G_SPILL_256`'s
byte at the nibble. -/
theorem shuffle_lane {M : BitVec 256} {s : Nat → BitVec 64}
    (hM : ∀ j < 4, lane64 M j = s j >>> 60) {j : Nat} (hj : j < 4) :
    lane64 (BitVec.shuffleBytes (w := .W256) (ProverAsm.FieldLanes64.gSpillTable .W256) M) j =
      ProverAsm.FieldLanes64.gSpill (s j >>> 60) := by
  let H : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun q ↦ s q.val) (by decide)
  have hH : ∀ q < 4, H.lane 64 q = s q := fun q hq ↦
    ProverAsm.Lanes.lane_ofLanes .W256 .W64 _ _ q (by show q < 4; exact hq)
  have hM' : M = H.mapLanes .W64 (· >>> 60) (by decide) :=
    ProverAsm.Lanes.eq_of_lane_eq 64 4 fun q hq ↦ by
      rw [ProverAsm.Lanes.lane_mapLanes .W64 _ _ _ q (by show q < 4; exact hq)]
      show lane64 M q = H.lane 64 q >>> 60
      rw [hM q hq, hH q hq]
  rw [hM', lane64_eq_lane, ProverAsm.FieldLanes64.lane_gSpill H j (by show j < 4; exact hj),
    hH j hj]

variable [Host] {env : Env} {S : SState} {m : MachineData}

/-- **`vpshufb` by a mask that is not a literal**: one step reaches the next directive, where the
state is described by the one before with the destination's four lanes the variables from `i`,
given as the lanes of Kraken's `BitVec.shuffleBytes`. -/
theorem step_vpshufb {dst tbl msk : RegMm} {k : Nat}
    (hk : [vpshufbDir dst tbl msk].IsInfixAt Host.prog k) (hm : Match env S m) {i : Nat}
    (hv : ∀ j < 4, env.vars (i + j) = lane64 (BitVec.shuffleBytes (w := .W256)
      (m.zmms.get (.ymm tbl)) (m.zmms.get (.ymm msk))) j) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧
      Match env (S.setVReg dst (vars4 i)) st.data) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, MachineData.setAvxReg, RegZmms.set, Kraken.Effects.All]
  refine ⟨trivial, hm.setVReg dst fun j hj ↦ ?_⟩
  rw [lane64_setWidth_512]
  split
  · rename_i hj4
    have hl : (vlaneAt (vars4 i) j).eval env = env.vars (i + j) := by
      interval_cases j <;> rfl
    rw [hl, hv j hj4]
  · rename_i hj4
    have : vlaneAt (vars4 i) j = .lit 0 := by
      unfold vlaneAt vars4
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]
      rfl
    rw [this]
    rfl

end

end ProverX64V3Clmul.Pool.FillEq
