module

public import ProverX64V3Clmul.Pool.MleEvalPar.EvalExec
public meta import ProverX64V3Clmul.Pool.MleEvalPar.EvalExec
public import ProverAsm.FieldE.Batch

/-!
# The loop's body as `dot_base`'s step (x86-64)

`dotHalf` twice is one turn of `x86_64::dot_base_ymm`'s loop. `bodyL` is its symbolic form on the
loop's environment (`loopS`): the chunk's weights' words in region 0 (`lo`, `hi`, `c2` from offsets
`0`, `64`, `128`), its words of the row in region 1, the sums' lanes the atoms of XMM3, XMM2, XMM1;
`vecOk_bodyL`: its lanes are those of the sums after the turn. The executor's lanes after `b6`
(`acc0L` …) are xors of the same products in another order (`body_perm`): a tree of xors is the
xor of its leaves (`eval_xorLeaves`), in any order (`eval_eq_of_perm`).
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar.Eval

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE

@[expose] public section

/-- The leaves of a tree of 64-bit xors. -/
def xorLeaves : Sym → List Sym
  | .bin .xor .W64 a b => xorLeaves a ++ xorLeaves b
  | s => [s]

/-- Four words of region `r` from offset `o`. -/
def ldL (r o : Nat) : List Sym := mkLanes 4 fun q ↦ .load r (o + 8 * q) 8

/-- The carry-less products by qwords (`imm`) of the weights' four words at `a` (region 0) and the
row's four words at `b` (region 1). -/
def pL (a b : Nat) (imm : BitVec 8) : List Sym := mkLanes 4 (clmulLane (ldL 0 a) (ldL 1 b) imm)

/-- Four lanes xored. -/
def xL (a b : List Sym) : List Sym := zipL 4 (mkBin .xor .W64) a b

/-- `dotHalf`, symbolically: the half `h`'s six products added to the sums `acc`. -/
def halfL (acc : Fin 3 → List Sym) (h : Nat) : Fin 3 → List Sym :=
  ![xL (acc 0) (xL (pL (32 * h) (32 * h) 0x00#8) (pL (64 + 32 * h) (32 * h) 0x10#8)),
    xL (acc 1) (xL (pL (32 * h) (32 * h) 0x01#8) (pL (64 + 32 * h) (32 * h) 0x11#8)),
    xL (acc 2) (xL (pL (128 + 32 * h) (32 * h) 0x00#8) (pL (128 + 32 * h) (32 * h) 0x11#8))]

/-- The sums at the loop's head: XMM3, XMM2, XMM1's low four lanes. -/
def accAtoms : Fin 3 → List Sym :=
  ![mkLanes 4 (.vreg .mm3), mkLanes 4 (.vreg .mm2), mkLanes 4 (.vreg .mm1)]

/-- One turn of the loop, symbolically. -/
def bodyL : Fin 3 → List Sym := halfL (halfL accAtoms 0) 1

/-- XMM3, XMM2 and XMM1's low four lanes are the sums `acc`. -/
def AccIn (z : RegZmms) (acc : Fin 3 → BitVec 256) : Prop :=
  ∀ j < 4, lane64 (z.get512 .mm3) j = lane64 (acc 0) j ∧ lane64 (z.get512 .mm2) j = lane64 (acc 1) j ∧
    lane64 (z.get512 .mm1) j = lane64 (acc 2) j

/-- The sums after `c` chunks of the weights `ws` and the row's chunks `ks`. -/
def accN (ws : List Weights8) (ks : List (Fin 8 → BitVec 64)) (c : Nat) : Fin 3 → BitVec 256 :=
  ((ws.zip ks).take c).foldl (fun acc wk ↦ dotHalf (dotHalf acc wk.1 wk.2 0) wk.1 wk.2 1)
    fun _ ↦ 0#256

end

public section

variable [Kraken.Labels] {env : Env}

/-- The xor of the values of a list. -/
def xorSum (env : Env) (l : List Sym) : BitVec 64 := l.foldr (fun t acc ↦ t.eval env ^^^ acc) 0#64

theorem xorSum_append (l₁ l₂ : List Sym) :
    xorSum env (l₁ ++ l₂) = xorSum env l₁ ^^^ xorSum env l₂ := by
  induction l₁ with
  | nil => simp [xorSum]
  | cons t l ih =>
    simp only [List.cons_append, xorSum, List.foldr_cons] at ih ⊢
    rw [ih, BitVec.xor_assoc]

/-- **A tree of xors is the xor of its leaves.** -/
theorem eval_xorLeaves (s : Sym) : s.eval env = xorSum env (xorLeaves s) := by
  fun_induction xorLeaves s with
  | case1 a b iha ihb =>
    rw [xorSum_append, ← iha, ← ihb]
    simp [Sym.eval, BinOp.apply]
  | case2 s _ => simp [xorSum]

/-- **Two trees of xors with the same leaves have the same value.** -/
theorem eval_eq_of_perm {s t : Sym} (h : (xorLeaves s).isPerm (xorLeaves t) = true) :
    s.eval env = t.eval env := by
  rw [eval_xorLeaves s, eval_xorLeaves t, xorSum, xorSum]
  exact List.Perm.foldr_eq' (List.isPerm_iff.mp h) (fun x _ y _ z ↦ by
    rw [← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm (y.eval env)]) _

omit [Kraken.Labels] in
/-- **The executor's lanes after the body are `bodyL`'s**, up to the order of the xors. -/
theorem body_perm : ∀ j < 4,
    (xorLeaves (vlaneAt acc0L j)).isPerm (xorLeaves (vlaneAt (bodyL 0) j)) = true ∧
    (xorLeaves (vlaneAt acc1L j)).isPerm (xorLeaves (vlaneAt (bodyL 1) j)) = true ∧
    (xorLeaves (vlaneAt acc2L j)).isPerm (xorLeaves (vlaneAt (bodyL 2) j)) = true := by
  decide +kernel

/-- Four words of region `r` from `o` are an array's half `h`. -/
theorem vecOk_ldL {r o : Nat} {c : Fin 8 → BitVec 64} (h : Fin 2)
    (hc : ∀ q : Fin 8, env.load r (o + 8 * q) 8 = c q) :
    VecOk env (ldL r (o + 32 * h)) (load4 c h) :=
  VecOk.mkLanes 4 rfl fun j hj ↦ by
    have hq : 4 * h.val + j < 8 := by omega
    rw [lane64_eq_lane, load4, ProverAsm.Lanes.lane_ofLanes .W256 .W64 _ _ j hj]
    have := hc ⟨4 * h.val + j, hq⟩
    simp only [Nat.mod_eq_of_lt hq]
    rw [← this]
    congr 1
    show o + 8 * (4 * h.val + j) = _
    omega

/-- **`dotHalf`, symbolically**: with region 0 the weights `ws` and region 1 the row's words `k`,
`halfL` of the sums' lanes is `dotHalf`'s. -/
theorem vecOk_halfL {ws : Weights8} {k : Fin 8 → BitVec 64}
    (hlo : ∀ q : Fin 8, env.load 0 (0 + 8 * q) 8 = ws.lo q)
    (hhi : ∀ q : Fin 8, env.load 0 (64 + 8 * q) 8 = ws.hi q)
    (hc2 : ∀ q : Fin 8, env.load 0 (128 + 8 * q) 8 = ws.c2 q)
    (hk : ∀ q : Fin 8, env.load 1 (0 + 8 * q) 8 = k q) {L : Fin 3 → List Sym}
    {acc : Fin 3 → BitVec 256} (hL : ∀ i, VecOk env (L i) (acc i)) (h : Fin 2) :
    ∀ i, VecOk env (halfL L h i) (dotHalf acc ws k h i) := by
  have hl := vecOk_ldL h hlo
  have hh := vecOk_ldL h hhi
  have hc := vecOk_ldL h hc2
  have hkk := vecOk_ldL h hk
  simp only [Nat.zero_add] at hl hkk
  have hp : ∀ {a b : Nat} {x y : BitVec 256} (imm : BitVec 8), VecOk env (ldL 0 a) x →
      VecOk env (ldL 1 b) y → VecOk env (pL a b imm) (BitVec.clmulQwords (w := .W256) x y imm) :=
    fun imm ha hb ↦ vecOk_clmulQwords imm ha hb
  have hx : ∀ {a b : List Sym} {x y : BitVec 256}, VecOk env a x → VecOk env b y →
      VecOk env (xL a b) (x ^^^ y) := fun ha hb ↦ vecOk_xor 4 rfl ha hb
  intro i
  fin_cases i <;> simp only [halfL, dotHalf, mulByPairsYmm] <;> dsimp
  · exact hx (hL 0) (hx (hp _ hl hkk) (hp _ hh hkk))
  · exact hx (hL 1) (hx (hp _ hl hkk) (hp _ hh hkk))
  · exact hx (hL 2) (hx (hp _ hc hkk) (hp _ hc hkk))

/-- **One turn of the loop, symbolically.** -/
theorem vecOk_bodyL {ws : Weights8} {k : Fin 8 → BitVec 64}
    (hlo : ∀ q : Fin 8, env.load 0 (0 + 8 * q) 8 = ws.lo q)
    (hhi : ∀ q : Fin 8, env.load 0 (64 + 8 * q) 8 = ws.hi q)
    (hc2 : ∀ q : Fin 8, env.load 0 (128 + 8 * q) 8 = ws.c2 q)
    (hk : ∀ q : Fin 8, env.load 1 (0 + 8 * q) 8 = k q) {acc : Fin 3 → BitVec 256}
    (hacc : ∀ j < 4, lane64 (env.zmms .mm3) j = lane64 (acc 0) j ∧
      lane64 (env.zmms .mm2) j = lane64 (acc 1) j ∧ lane64 (env.zmms .mm1) j = lane64 (acc 2) j) :
    ∀ i, VecOk env (bodyL i) (dotHalf (dotHalf acc ws k 0) ws k 1 i) := by
  have h0 : ∀ i, VecOk env (accAtoms i) (acc i) := by
    intro i
    fin_cases i <;> refine VecOk.mkLanes 4 rfl fun j hj ↦ ?_ <;> simp only [Sym.eval]
    · exact (hacc j hj).1.symm
    · exact (hacc j hj).2.1.symm
    · exact (hacc j hj).2.2.symm
  exact vecOk_halfL hlo hhi hc2 hk (vecOk_halfL hlo hhi hc2 hk h0 0) 1

end

end ProverX64V3Clmul.Pool.MleEvalPar.Eval
