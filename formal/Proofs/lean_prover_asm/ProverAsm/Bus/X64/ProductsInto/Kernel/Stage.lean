module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Walk
public import ProverAsm.Bus.X64.ProductsInto.Facts

/-!
# `vertical::products_into`'s closure: a product's lanes

`stage_val`: a stage's reduced lanes are the limbs of its products, from the two checks of its walks
(`prodOk`: each unreduced lane is its coefficient's network, `redOk`: each reduced lane is `redS` of
its words) and the operands' limbs (`hx`, `hy`).
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters

public section

section
variable [Kraken.Labels] {env : Env}

/-- Lane `n` of eight, zero past them. -/
@[expose] def at8 (X : Fin 8 → E) (n : Nat) : E := if hn : n < 8 then X ⟨n, hn⟩ else 0

omit [Kraken.Labels] in
theorem lwk_eq {m : Nat} (hm : m < 3) (e : E) : lwk m e = limbW e ⟨m, hm⟩ := by
  match m, hm with
  | 0, _ => simp [lwk, limbW, E.limb]
  | 1, _ => simp [lwk, limbW, E.limb]
  | 2, _ => simp [lwk, limbW, E.limb]

omit [Kraken.Labels] in
/-- A word the environment loads, its bytes `v`'s. -/
theorem load_of_byteOf {r off : Nat} {v : BitVec 64}
    (h : ∀ t < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 (off + t)) = some (byteOf v t)) :
    env.load r off 8 = v := by
  have hb : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) ((List.range 8).map fun t => byteOf v (0 + t)) :=
    fun i hi => by
      simp only [List.length_map, List.length_range] at hi
      rw [addr_add, h i hi]
      simp
  rw [Env.load_of_bytesAt (by simp) hb, ofBytes_byteOf]
  apply BitVec.eq_of_toNat_eq
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofInt]
  have := v.isLt
  omega

omit [Kraken.Labels] in
theorem prodOk_mem {t : Nat → Option Sym} {vs : List (Nat × Nat × Nat × Bool)}
    {xa ya : Nat → Nat → Nat → Sym} (h : prodOk t vs xa ya = true) {v : Nat × Nat × Nat × Bool}
    (hv : v ∈ vs) {j : Nat} (hj : j < 4) :
    ∃ T, t (v.1 + j) = some T ∧ sameNet T (prodLane v.2.1 v.2.2.1 v.2.2.2 j xa ya) = true := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h v hv) j (List.mem_range.mpr hj)
  split at this
  · exact ⟨_, ‹_›, this⟩
  · cases this

omit [Kraken.Labels] in
theorem redOk_mem {t : Nat → Option Sym} {l : List (Nat × Nat × List Sym × Nat)}
    (h : redOk t l = true) {e : Nat × Nat × List Sym × Nat} (he : e ∈ l) :
    ∃ s, t e.1 = some (redS s (.var e.2.1) e.2.2.1 e.2.2.2) := by
  have := List.all_eq_true.mp h e he
  split at this
  · obtain ⟨s, -, hs⟩ := List.any_eq_true.mp this
    rename_i v hv
    exact ⟨s, by rw [hv, beq_iff_eq.mp hs]⟩
  · cases this

/-- The products' lane `p`: `at8 X p · at8 Y p`. -/
abbrev pr (X Y : Fin 8 → E) (p : Nat) : E := at8 X p * at8 Y p

/-- A stage's unreduced words: each pair of a vector reduces to its product's limb. -/
@[expose] def QF (st : Stage) (X Y : Fin 8 → E) (g : Nat → BitVec 64) : Prop :=
  ∀ v ∈ vecsOf st, ∀ q < 2, red (g (v.1 + 2 * q)) (g (v.1 + 2 * q + 1)) =
    lwk v.2.1 (pr X Y (4 * v.2.2.1 + ((if v.2.2.2 then 1 else 0) + 2 * q)))

/-- A stage's reduced lanes, at the ghosts `G h m` on: limb `m` of the products of half `h`. -/
@[expose] def PF (G : Nat → Nat → Nat) (X Y : Fin 8 → E) (g : Nat → BitVec 64) : Prop :=
  ∀ h < 2, ∀ m < 3, ∀ i < 4, g (G h m + i) = lwk m (pr X Y (4 * h + i))

/-- **The product walk's lanes**: each pair of an unreduced vector, reduced, is its product's
limb. -/
theorem q_val {st : Stage} (hst : ∀ e ∈ st, e.2.1 < 3 ∧ e.2.2.1 < 2)
    {xa ya : Nat → Nat → Nat → Sym} {envA : Env} {X Y : Fin 8 → E}
    (hx : ∀ h < 2, ∀ i < 4, ∀ m < 3, (xa h i m).eval envA = lwk m (at8 X (4 * h + i)))
    (hy : ∀ h < 2, ∀ i < 4, ∀ m < 3, (ya h i m).eval envA = lwk m (at8 Y (4 * h + i)))
    {tq : Nat → Option Sym} (hprod : prodOk tq (vecsOf st) xa ya = true)
    {gq : Nat → BitVec 64} (hgq : ∀ j T, tq j = some T → gq j = T.eval envA) : QF st X Y gq := by
  intro v hv q hq
  obtain ⟨g, m, h, isY⟩ := v
  have hmh : m < 3 ∧ h < 2 := by
    simp only [vecsOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨e, he, h1 | h1⟩ := hv <;> cases h1 <;> exact hst e he
  obtain ⟨hm, hh⟩ := hmh
  have hl : ∀ j < 4, gq (g + j) = (prodLane m h isY j xa ya).eval envA := fun j hj => by
    obtain ⟨T, hT, hs⟩ := prodOk_mem hprod hv hj
    rw [hgq _ _ hT, sameNet_eval hs]
  simp only
  rw [hl (2 * q) (by omega), Nat.add_assoc, hl (2 * q + 1) (by omega)]
  have e1 : (2 * q) / 2 = q := by omega
  have e2 : (2 * q + 1) / 2 = q := by omega
  simp only [prodLane, e1, e2, show (2 * q) % 2 = 0 by omega, show (2 * q + 1) % 2 ≠ 0 by omega,
    ite_true, ite_false]
  exact net_red hm (fun m' hm' => by rw [hx h hh _ (by cases isY <;> simp <;> omega) m' hm'])
    (fun m' hm' => by rw [hy h hh _ (by cases isY <;> simp <;> omega) m' hm'])

/-- **The reduction walk's lanes**: lane `i` of coefficient `m` of half `h` is limb `m` of the
product of lane `4 h + i`. -/
theorem p_val {st : Stage} {X Y : Fin 8 → E} {gq : Nat → BitVec 64} (hq : QF st X Y gq)
    {envQ : Env} (hvars : envQ.vars = gq) {out : Nat → Option Sym} (hred : redOk out (redsSt st) = true)
    {e : Nat × Nat × Nat × Nat × Nat} (he : e ∈ st) {i : Nat} (hi : i < 4) :
    ∃ T, out (e.1 + i) = some T ∧ T.eval envQ = lwk e.2.1 (pr X Y (4 * e.2.2.1 + i)) := by
  obtain ⟨g, m, h, x, y⟩ := e
  have hmem : (g + i, [x, y, x + 2, y + 2].getD i 0,
      ([.var (x + 1), .var (y + 1), .var (x + 3), .var (y + 3)] : List Sym), i) ∈ redsSt st := by
    simp only [redsSt, List.mem_flatMap]
    exact ⟨_, he, by simp only [redsOf, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩⟩
  obtain ⟨s, hs⟩ := redOk_mem hred hmem
  refine ⟨_, hs, ?_⟩
  rw [redS_eval s _ (by rfl) hi]
  have hX : (x, m, h, false) ∈ vecsOf st := by
    simp only [vecsOf, List.mem_flatMap]; exact ⟨_, he, by simp⟩
  have hY : (y, m, h, true) ∈ vecsOf st := by
    simp only [vecsOf, List.mem_flatMap]; exact ⟨_, he, by simp⟩
  match i, hi with
  | 0, _ => simpa [vlaneAt, Sym.eval, hvars] using hq _ hX 0 (by decide)
  | 1, _ => simpa [vlaneAt, Sym.eval, hvars] using hq _ hY 0 (by decide)
  | 2, _ => simpa [vlaneAt, Sym.eval, hvars] using hq _ hX 1 (by decide)
  | 3, _ => simpa [vlaneAt, Sym.eval, hvars] using hq _ hY 1 (by decide)

/-- Each coefficient of each half has its stage entry at `G h m`. -/
@[expose] def stOk (G : Nat → Nat → Nat) (st : Stage) : Bool :=
  (List.range 2).all fun h => (List.range 3).all fun m =>
    st.any fun e => e.1 == G h m && e.2.1 == m && e.2.2.1 == h

omit [Kraken.Labels] in
theorem stOk_mem {G : Nat → Nat → Nat} {st : Stage} (h : stOk G st = true) {hh m : Nat} (h1 : hh < 2)
    (h2 : m < 3) : ∃ e ∈ st, e.1 = G hh m ∧ e.2.1 = m ∧ e.2.2.1 = hh := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h hh (List.mem_range.mpr h1)) m (List.mem_range.mpr h2)
  obtain ⟨e, he, hb⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨e, he, hb.1.1, hb.1.2, hb.2⟩

end

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
