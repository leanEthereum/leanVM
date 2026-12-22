module

public import ProverAsm.Commit.X64.RunLayers.Quad.Lanes
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Lanes
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: eight lanes' second and third stages (`c405`, `c432`)

`w405`: the second stage, twiddle `30`, on rows `(0, 1)`, to `c432`. `w432`'s four leaves: the third
stage, twiddle `31`, on rows `(2, 3)`, multiplied or skipped; the rows `1` and `3`, the pairs'
bottoms, are the xor of the two; the stores of the four chunks; then the next eight lanes (`c306`)
or the tail (`c229`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt LeanVM.Parameters
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

sym_walk w405s := run code (jumpTable code) cuts (c405 true).i (c405 true).S
sym_walk w405n := run code (jumpTable code) cuts (c405 false).i (c405 false).S
sym_walk w432s := run code (jumpTable code) cuts (c432 true).i (c432 true).S
sym_walk w432n := run code (jumpTable code) cuts (c432 false).i (c432 false).S

/-- **The second stage**: row `0`'s lanes, multiplied. -/
def σS2 : List (Nat × Sym) :=
  (List.range 2).flatMap fun h => (List.range 4).map fun t => (80 + 4 * h + t, mulQ 30 (gl h) (gl (2 + h)) t)

/-- The next eight lanes. -/
def σ306 : List (Nat × Sym) :=
  [(58, .bin .add .W64 (.var 58) (.lit 8)), (59, .bin .add .W64 (.lit 64) (.var 59)),
    (60, .bin .add .W64 (.lit 64) (.var 60))]

/-- The chunks the stores write. -/
def chunks : List (Nat × Nat × Nat) := [(13, 0, 64), (14, 0, 64), (15, 0, 64), (16, 0, 64)]

theorem e405_432s : edgeOkF 18 σS2 (c405 true) (c432 true) 13 w405s.S0 [] = true := by heavy_decide
theorem c405_432s : ((c405 true).dirty ++ []).all (covered σS2 [] (c405 true) (c432 true)) = true := by
  decide
theorem e432_306ks : edgeOkF 18 σ306 (c432 true) (c306 true) 13 w432s.S0 chunks = true := by
  heavy_decide
theorem e432_306ms : edgeOkF 18 σ306 (c432 true) (c306 true) 13 w432s.S1 chunks = true := by
  heavy_decide
theorem c432_306s : [(0, 0, 48), (4, 0, 680)].all (covered σ306 [] (c432 true) (c306 true)) = true := by
  decide
theorem e432_229ks : edgeOkF 18 σ306 (c432 true) (c229 true) 13 w432s.S0 chunks = true := by
  heavy_decide
theorem e432_229ms : edgeOkF 18 σ306 (c432 true) (c229 true) 13 w432s.S1 chunks = true := by
  heavy_decide
theorem c432_229s : [(0, 0, 48), (4, 0, 680)].all (covered σ306 [] (c432 true) (c229 true)) = true := by
  decide
theorem e405_432n : edgeOkF 18 σS2 (c405 false) (c432 false) 13 w405n.S0 [] = true := by heavy_decide
theorem c405_432n : ((c405 false).dirty ++ []).all (covered σS2 [] (c405 false) (c432 false)) = true := by
  decide
theorem e432_306kn : edgeOkF 18 σ306 (c432 false) (c306 false) 13 w432n.S0 chunks = true := by
  heavy_decide
theorem e432_306mn : edgeOkF 18 σ306 (c432 false) (c306 false) 13 w432n.S1 chunks = true := by
  heavy_decide
theorem c432_306n : [(0, 0, 48), (4, 0, 680)].all (covered σ306 [] (c432 false) (c306 false)) = true := by
  decide
theorem e432_229kn : edgeOkF 18 σ306 (c432 false) (c229 false) 13 w432n.S0 chunks = true := by
  heavy_decide
theorem e432_229mn : edgeOkF 18 σ306 (c432 false) (c229 false) 13 w432n.S1 chunks = true := by
  heavy_decide
theorem c432_229n : [(0, 0, 48), (4, 0, 680)].all (covered σ306 [] (c432 false) (c229 false)) = true := by
  decide


/-! ## The second stage -/

/-- The second stage's lanes: row `0`'s, the top of the pair `(0, 1)`. -/
theorem sv_σS2 {w t : Nat} (hw : w < 2) (ht : t < 4) :
    sv σS2 (80 + 4 * w + t) = mulQ 30 (gl w) (gl (2 + w)) t := by
  interval_cases w <;> interval_cases t <;> rfl

theorem σS2_lo : ∀ q ∈ σS2, 80 ≤ q.1 := by decide
theorem σS2_hi : ∀ q ∈ σS2, q.1 < 88 := by decide

/-- **The lanes after the second stage**, from the first's. -/
theorem S2L_of [Kraken.Labels] {a : QuadArgs} {d0 : DataMem} {E : Env} {i c : Nat}
    (hT : K.ofLane (UInt64.ofBitVec (E.vars 30)) = a.tws.getD 1 0) (hS1 : S1L a d0 E.vars i c) :
    S2L a d0 (gOf σS2 E) i c := by
  intro r hr w hw t ht
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have e0 := hS1 0 (by decide) w hw t ht
    have e1 := hS1 1 (by decide) w hw t ht
    rw [show 80 + 4 * (2 * 0 + w) + t = 80 + 4 * w + t by ring] at e0 ⊢
    rw [show 80 + 4 * (2 * 1 + w) + t = 80 + 4 * (2 + w) + t by ring] at e1
    simp only [↓reduceIte]
    show kOf (sv σS2 (80 + 4 * w + t)) E = _
    rw [sv_σS2 hw ht, (bfly_mul ht hT).1]
    exact congrArg (·.1) (congrArg₂ (bfly (a.tws.getD 1 0)) e0 e1)
  · simp only [show r ≠ 0 by omega, ↓reduceIte]
    have hj : 88 ≤ 80 + 4 * (2 * r + w) + t := by omega
    show K.ofLane (UInt64.ofBitVec (gOf σS2 E _)) = _
    rw [gOf_above hj σS2_hi]
    exact hS1 r hr w hw t ht

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

set_option maxHeartbeats 1000000 in
/-- **The second stage**: on to the third. -/
theorem c405_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c405 s) (P405 S a m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c432 s)
      (P432 S a m0 s) g' st' ∧ μLane 4 a g' < μLane 3 a g) st := by
  obtain ⟨hq, i, hi, c, hc, hL, hch, hrows, hS1⟩ := hA.p
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have h58 := hL.2.2.2.2.2.1
  let E := (c405 s).envAt k g st.data
  have hlo : ∀ j < 80, gOf σS2 E j = g j := fun j hj => gOf_below hj σS2_lo
  have hT : K.ofLane (UInt64.ofBitVec (E.vars 30)) = a.tws.getD 1 0 := by
    rw [show E.vars 30 = g 30 from rfl, hq.2.1.2.1]
    rfl
  have hL' := hL.of_eq fun j hj => hlo j (by omega)
  have hch' : ChunkG a (gOf σS2 E) i c := fun r hr => (hlo _ (by omega)).trans (hch r hr)
  have leaf : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + (c432 s).i) → edgeOkF 18 σS2 (c405 s) (c432 s) 13 Sy [] = true →
      ((c405 s).dirty ++ []).all (covered σS2 [] (c405 s) (c432 s)) = true →
      ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c432 s) (P432 S a m0 s) g' st' ∧
        μLane 4 a g' < μLane 3 a g := fun hm hpc hok hcov =>
    Lone.At2.split (to_rsD h hS hA hq.1.1 hq.1.2 hm hpc hok (fun x hx => (not_inLim_nil hx).elim)
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx)) rfl rfl rfl rfl rfl
      (fun j hj => hlo j (by omega)) hi hc hL' hch' fun hb' _ =>
        ⟨⟨hq.of_low hb' (fun j hj => hlo j (by omega)) (hlo 55 (by omega)) (hlo 56 (by omega)), i, hi,
          c, hc, hL', hch', QRows.of_scr h hA.wf hm (writes_of_edgeOkF hok)
            (fun x hx => (not_inLim_nil hx).elim) hrows, S2L_of hT hS1⟩,
          μLane_lt (hlo 41 (by omega)) h58 ((hlo 58 (by omega)).trans h58) hnw (by omega) (by omega)
            (by decide) (by omega)⟩)
  cases s with
  | false =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w405n ⟨trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (leaf hm hpc e405_432n c405_432n), trivial⟩
  | true =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w405s ⟨trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (leaf hm hpc e405_432s c405_432s), trivial⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
