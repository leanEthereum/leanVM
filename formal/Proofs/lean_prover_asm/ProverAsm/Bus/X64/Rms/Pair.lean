module

public import ProverAsm.Bus.X64.Rms.Block
public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.Rms.Body.W1
public import ProverAsm.Bus.X64.Rms.Body.W2
public import ProverAsm.Bus.X64.Rms.Body.W3
public import ProverAsm.Bus.X64.Rms.Body.W4
public import ProverAsm.Bus.X64.Rms.Body.W5
public import ProverAsm.Bus.X64.Rms.Body.W6
public import ProverAsm.Bus.X64.Rms.Body.W7
public import ProverAsm.Bus.X64.Rms.Body.W8
public meta import ProverAsm.Bus.X64.Rms.Block

/-!
# `round_message_scalar`'s window: a pair's body

The pair's body's cuts (`b0`, `c271` … `c474`) share the loops' and the pair's regions, the dirty
range and the aliases; the ghosts below `200` are the same at each. `pstep`: a walk with one leaf
at the next cut, its edge and facts checked, keeps `QB` with the target's facts (the checks read
the pair's loads, `pair_loads`). `body_step`: from `b0` to `c474`.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

public section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

omit [Host] in
/-- The checks read no value of the pair's arithmetic. -/
theorem factsOk_pair (p : Nat) (σ : List (Nat × Sym)) (F F' : List (Nat × Fact RD))
    (spec : Nat → Nat → Nat → List (TermD (Lf RD))) :
    factsOk (pairR eq values p) σ F F' spec = factsOk R0 σ F F' spec := rfl

omit [Host] in
theorem accSpec_pair (p : Nat) : accSpec (pairR eq values p) = accSpec R0 := rfl

omit [Host] in
theorem body_ghosts : ∀ j ∈ allG ++ [60, 61, 63] ++ accG ++ [20, 21, 42], j < 200 := by heavy_decide

/-- **The pair's loads**: its scalars' and its low factor's limbs. -/
theorem pair_loads (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) {c : Cut2}
    (hr : c.rs = loopRs ++ pairRs) {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtR k S m0 c Q g st) {p : Nat} (hsz : 8 * p + 8 ≤ values.size)
    (hlo : p % 2 ^ eq.loBits < eq.lo.size) (h20 : g 20 = qA m0 + BitVec.ofNat 64 (192 * p))
    (h21 : g 21 = loA m0 + BitVec.ofNat 64 (24 * (p % 2 ^ eq.loBits))) :
    ∀ r off q, (pairR eq values p).load r off = some q →
      (c.envAt k g st.data).load r off 8 = lwk q.2.1 ((pairR eq values p).val q.1 q.2.2) := by
  intro r o q h
  simp only [pairR, arith] at h
  split at h
  · rename_i hc
    obtain ⟨rfl, ho, h8⟩ := hc
    cases h
    have e : 192 * p + o = 24 * (8 * p + o / 24) + 8 * (o % 24 / 8) := by omega
    rw [ld hI hS hA (o := (qA m0, 24 * values.size)) (by simp [objs]) (t := 192 * p + o) (by simp only; omega)
      (by rw [base_of (j := 20) (n := 192) (by rw [hr]; rfl), h20, off, BitVec.add_assoc, ← BitVec.ofNat_add]),
      e, es_word hI.rowsV.2 (by simp; omega) (by omega)]
    show _ = lwk (o % 24 / 8) (values.getD (8 * p + o / 24) 0)
    simp [Array.getD, show 8 * p + o / 24 < values.size by omega]
  · split at h
    · rename_i hc
      obtain ⟨rfl, ho, h8⟩ := hc
      cases h
      have e : 24 * (p % 2 ^ eq.loBits) + o = 24 * (p % 2 ^ eq.loBits) + 8 * (o / 8) := by omega
      rw [ld hI hS hA (o := (loA m0, 24 * eq.lo.size)) (by simp [objs]) (t := 24 * (p % 2 ^ eq.loBits) + o)
        (by simp only; omega)
        (by rw [base_of (j := 21) (n := 24) (by rw [hr]; rfl), h21, off, BitVec.add_assoc, ← BitVec.ofNat_add]),
        e, es_word hI.loV.2 (by simpa using hlo) (by omega)]
      show _ = lwk (o / 8) (eq.lo.getD (p % 2 ^ eq.loBits) 0)
      simp [Array.getD, hlo]
    · cases h

/-- **A step of the pair's body**: a walk from `A` with one leaf at `B`, its edge and facts checked. -/
theorem pstep (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {A B : Cut2} (hAr : A.rs = loopRs ++ pairRs) (hBr : B.rs = loopRs ++ pairRs) (hAd : A.dirty = dirtyB)
    (hBd : B.dirty = dirtyB) (hAl : A.labels = labs) (hBl : B.labels = labs) (hBa : B.aliases = pairAl)
    (hBb : B.bounds = alignB) {F F' : List (Nat × Fact RD)} {lf : Leaf} {fresh : Nat} (hfresh : 200 ≤ fresh)
    (hw : run code jt [B.i] A.i A.S = some [lf]) (hstop : lf.stop = .at B.i)
    (hok : edgeOk2 (σAt lf.S B fresh) A B 7 lf.S dirtyB = true)
    (hf : factsOk R0 (σAt lf.S B fresh) F F' (fun _ _ _ => []) = true)
    {p0 p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 A (QB R fullPairs index identity eq values m0 p0 p F) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtR k S m0 B (QB R fullPairs index identity eq values m0 p0 p F') g' st' ∧
      g' 42 = g 42) st := by
  obtain ⟨hK, hsz, hlo, h20, h21, hF, hacc⟩ := hA.p.2
  refine At2.walk hp hA hw ⟨by show Stop.RetOk _ _ lf.stop; rw [hstop]; trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  rw [hstop] at hpc
  have low : ∀ j ∈ allG ++ [60, 61, 63] ++ accG ++ [20, 21, 42],
      gOf (σAt lf.S B fresh) (A.envAt k g st.data) j = g j := fun j hj =>
    gOf_none (lookup_none_of_keys (fun q hq => le_trans hfresh (σAt_keys q hq)) (by
      have := body_ghosts j hj; omega))
  have hK' := hK.congr (d' := st'.data) fun j hj => low j (List.mem_append_left _ (List.mem_append_left _ hj))
  have g20 := (low 20 (List.mem_append_right _ (by decide))).trans h20
  have g21 := (low 21 (List.mem_append_right _ (by decide))).trans h21
  have hf' : factsOk (pairR eq values p) (σAt lf.S B fresh) F F' (fun _ _ _ => []) = true := hf
  refine .done _ ⟨_, rstep (B := B) hI hS hA (by rw [hAr]; rfl) (by rw [hBr]; rfl)
    (fun q hq => by rw [hAd] at hq; simpa [dirtyB] using hq) (by rw [hBd]; simp [dirtyB]) hAl hBl hBb hm hpc hok
    (fresh2_none (by rw [hBr]; decide)) (pair_alias hI hBr hBa hK' g20 g21 _)
    ⟨hK', hsz, hlo, g20, g21,
      factsOk_inv (arith_ok 5 6 _ _) hf' hF (pair_loads hI hS hAr hA hsz hlo h20 h21),
      accInv_congr (fun j hj => low j (List.mem_append_left _ (List.mem_append_right _ hj))) hacc⟩, low 42 (List.mem_append_right _ (by decide))⟩

/-- **The pair's body** from `b0` to `c474`. -/
theorem body_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {p0 p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 b0 (QB R fullPairs index identity eq values m0 p0 p Fb0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtR k S m0 c474 (QB R fullPairs index identity eq values m0 p0 p Fc474) g' st' ∧
      g' 42 = g 42) st := by
  refine (pstep hp hI hS rfl rfl rfl rfl rfl rfl rfl rfl (by decide) w1 rfl edge1 facts1 hA).bind fun _ ⟨_, h1, e1⟩ => ?_
  refine (pstep hp hI hS rfl rfl rfl rfl rfl rfl rfl rfl (by decide) w2 rfl edge2 facts2 h1).bind fun _ ⟨_, h2, e2⟩ => ?_
  refine (pstep hp hI hS rfl rfl rfl rfl rfl rfl rfl rfl (by decide) w3 rfl edge3 facts3 h2).bind fun _ ⟨_, h3, e3⟩ => ?_
  refine (pstep hp hI hS rfl rfl rfl rfl rfl rfl rfl rfl (by decide) w4 rfl edge4 facts4 h3).bind fun _ ⟨_, h4, e4⟩ => ?_
  refine (pstep hp hI hS rfl rfl rfl rfl rfl rfl rfl rfl (by decide) w5 rfl edge5 facts5 h4).bind fun _ ⟨_, h5, e5⟩ => ?_
  refine (pstep hp hI hS rfl rfl rfl rfl rfl rfl rfl rfl (by decide) w6 rfl edge6 facts6 h5).bind fun _ ⟨_, h6, e6⟩ => ?_
  refine (pstep hp hI hS rfl rfl rfl rfl rfl rfl rfl rfl (by decide) w7 rfl edge7 facts7 h6).bind fun _ ⟨_, h7, e7⟩ => ?_
  refine (pstep hp hI hS rfl rfl rfl rfl rfl rfl rfl rfl (by decide) w8 rfl edge8 facts8 h7).mono
    fun _ ⟨_, h8, e8⟩ => ⟨_, h8, ?_⟩
  rw [e8, e7, e6, e5, e4, e3, e2, e1]

end

end ProverAsm.Bus.X64.Rms
