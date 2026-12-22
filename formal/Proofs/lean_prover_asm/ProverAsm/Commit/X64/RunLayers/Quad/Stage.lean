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
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF word_apart)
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

/-- **The word the stores write** to row `r`'s chunk, lane `t` of half `w`: row `0` the second
stage's top, row `1` its bottom (the top plus row `1`'s), row `2` the third stage's top, multiplied
(`mul`) or kept, row `3` its bottom. -/
def outS (mul : Bool) (r w t : Nat) : Sym :=
  match r with
  | 0 => gl w t
  | 1 => mkBin .xor .W64 (gl w t) (gl (2 + w) t)
  | 2 => if mul then mulQ 31 (gl (4 + w)) (gl (6 + w)) t else gl (4 + w) t
  | _ => mkBin .xor .W64 (if mul then mulQ 31 (gl (4 + w)) (gl (6 + w)) t else gl (4 + w) t)
      (gl (6 + w) t)

/-- The stores of a leaf: word `m` of row `r`'s chunk is `outS`. -/
def storesOk (Sy : SState) (mul : Bool) : Bool :=
  (List.range 4).all fun r => (List.range 8).all fun m => (List.range 8).all fun u =>
    decide (findWrite (13 + r) (8 * m + u) Sy.mem = some (outS mul r (m / 4) (m % 4), u))

theorem stores_of {Sy : SState} {mul : Bool} (h : storesOk Sy mul = true) :
    ∀ j < 4, ∀ w < 2, ∀ t < 4, ∀ u < 8,
      findWrite (13 + j) (8 * (4 * w + t) + u) Sy.mem = some (outS mul j w t, u) := by
  intro j hj w hw t ht u hu
  simp only [storesOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have := h j hj (4 * w + t) (by omega) u hu
  rwa [show (4 * w + t) / 4 = w by omega, show (4 * w + t) % 4 = t by omega] at this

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
theorem w432s_k : storesOk w432s.S0 false = true := by heavy_decide
theorem w432s_m : storesOk w432s.S1 true = true := by heavy_decide
theorem w432n_k : storesOk w432n.S0 false = true := by heavy_decide
theorem w432n_m : storesOk w432n.S1 true = true := by heavy_decide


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
          c, hc, hL', hch', rows_of_scr h hA.wf hm (writes_of_edgeOkF hok)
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


/-! ## The stores -/

/-- **`m` lanes of group `j` done**: the block's words of lanes `c … c + m - 1` of group `j` the
schedule's, the others as they were. -/
theorem Shape.Rows.step {s : Shape} {d0 d d' : DataMem} {j c m : Nat} (h : s.Rows d0 d j c)
    (hnew : ∀ i < s.k, ∀ l, c ≤ l → l < c + m →
      s.blkAt d' (i * s.q + j) l = (s.out d0 j l).getD i 0)
    (hrest : ∀ r < s.q, ∀ l < s.n, ∀ i < s.k, ¬(r = j ∧ c ≤ l ∧ l < c + m) →
      s.blkAt d' (i * s.q + r) l = s.blkAt d (i * s.q + r) l) :
    s.Rows d0 d' j (c + m) := by
  intro r hr l hl i hi
  by_cases hin : r = j ∧ c ≤ l ∧ l < c + m
  · obtain ⟨rfl, h1, h2⟩ := hin
    exact ⟨fun _ => hnew i hi l h1 h2, fun hd => absurd (.inr ⟨rfl, h2⟩) hd⟩
  · have hd : Done j (c + m) r l ↔ Done j c r l := by
      unfold Done
      constructor
      · rintro (h1 | ⟨rfl, h2⟩)
        · exact .inl h1
        · exact .inr ⟨rfl, by omega⟩
      · rintro (h1 | ⟨rfl, h2⟩)
        · exact .inl h1
        · exact .inr ⟨rfl, by omega⟩
    rw [hrest r hr l hl i hi hin, hd]
    exact h r hr l hl i hi

/-- Two rows of slabs of `q` rows are the same row of a group only for the same group. -/
theorem slab_eq {q i i' r j : Nat} (hr : r < q) (hj : j < q) (h : i * q + r = i' * q + j) : r = j := by
  have h1 : (i * q + r) % q = r := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have h2 : (i' * q + j) % q = j := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [h] at h1
  exact h1.symm.trans h2

/-- **A stored word**, row `j`, lane `t` of half `w`: the schedule's. -/
theorem outS_val [Kraken.Labels] {a : QuadArgs} {d0 : DataMem} {E : Env} {i c : Nat} {mul : Bool}
    (hT : K.ofLane (UInt64.ofBitVec (E.vars 31)) = a.tws.getD 2 0)
    (hmul : mul = false → a.tws.getD 2 0 = 0) (hS2 : S2L a d0 E.vars i c) {j w t : Nat} (hj : j < 4)
    (hw : w < 2) (ht : t < 4) :
    kOf (outS mul j w t) E = (a.shape.out d0 i (c + 4 * w + t)).getD j 0 := by
  have e : ∀ r < 4, kOf (gl (2 * r + w) t) E = if r = 0 then
      (bfly (a.tws.getD 1 0) (y1 a d0 i (c + 4 * w + t) 0) (y1 a d0 i (c + 4 * w + t) 1)).1
      else y1 a d0 i (c + 4 * w + t) r := fun r hr => hS2 r hr w hw t ht
  have e0 := e 0 (by decide)
  have e1 := e 1 (by decide)
  have e2 := e 2 (by decide)
  have e3 := e 3 (by decide)
  simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.mul_one, show (2 : Nat) * 2 = 4 from rfl,
    show (2 : Nat) * 3 = 6 from rfl, one_ne_zero, OfNat.ofNat_ne_zero] at e0 e1 e2 e3
  rw [grpOut_eq]
  interval_cases j
  · exact e0
  · show kOf (mkBin .xor .W64 (gl w t) (gl (2 + w) t)) E = _
    rw [kOf_xor, e0, e1, bfly_snd, bfly_fst]
    rfl
  · cases mul with
    | true =>
      show kOf (mulQ 31 (gl (4 + w)) (gl (6 + w)) t) E = _
      rw [(bfly_mul (us := gl (4 + w)) (vs := gl (6 + w)) ht hT).1, e2, e3]
      rfl
    | false =>
      rw [hmul rfl]
      show kOf (gl (4 + w) t) E =
        (bfly 0 (y1 a d0 i (c + 4 * w + t) 2) (y1 a d0 i (c + 4 * w + t) 3)).1
      rw [e2, bfly_fst, zero_mul, add_zero]
  · cases mul with
    | true =>
      show kOf (mkBin .xor .W64 (mulQ 31 (gl (4 + w)) (gl (6 + w)) t) (gl (6 + w) t)) E = _
      rw [(bfly_mul (us := gl (4 + w)) (vs := gl (6 + w)) ht hT).2, e2, e3]
      rfl
    | false =>
      rw [hmul rfl]
      show kOf (mkBin .xor .W64 (gl (4 + w) t) (gl (6 + w) t)) E =
        (bfly 0 (y1 a d0 i (c + 4 * w + t) 2) (y1 a d0 i (c + 4 * w + t) 3)).2
      rw [kOf_xor, e2, e3, bfly_snd, zero_mul, add_zero]

/-- **Group `i`'s rows, eight lanes on.** -/
theorem LaneG.next8 {a : QuadArgs} {g g' : Nat → BitVec 64} {s : Bool} {i c : Nat}
    (hL : LaneG a g s i c) (he : ∀ j, j < 58 ∨ (60 < j ∧ j < 75) → g' j = g j)
    (h58 : g' 58 = g 58 + BitVec.ofNat 64 8) (h59 : g' 59 = BitVec.ofNat 64 64 + g 59)
    (h60 : g' 60 = BitVec.ofNat 64 64 + g 60) : LaneG a g' s i (c + 8) := by
  have hc : ∀ x : BitVec 64, BitVec.ofNat 64 64 + (x + BitVec.ofNat 64 (8 * c)) =
      x + BitVec.ofNat 64 (8 * (c + 8)) := fun x => by
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * c + 64 = 8 * (c + 8) by omega]
  obtain ⟨h41, h42, h43, h44, h45, e58, hs⟩ := hL
  refine ⟨(he 41 (by omega)).trans h41, (he 42 (by omega)).trans h42, (he 43 (by omega)).trans h43,
    (he 44 (by omega)).trans h44, (he 45 (by omega)).trans h45,
    h58.trans (by rw [e58, ← BitVec.ofNat_add]), ?_⟩
  revert hs
  cases a.src with
  | none =>
    rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (he 46 (by omega)).trans h2, (he 47 (by omega)).trans h3⟩
  | some q =>
    rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1, (he 46 (by omega)).trans h2, (he 47 (by omega)).trans h3, (he 61 (by omega)).trans h4,
      (he 62 (by omega)).trans h5, (he 63 (by omega)).trans h6, (he 72 (by omega)).trans h7,
      (he 73 (by omega)).trans h8, (he 74 (by omega)).trans h9, h59.trans (by rw [h10, hc]),
      h60.trans (by rw [h11, hc])⟩

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- The cuts `c432`'s walk reaches, below the measure `M`. -/
def After432 (k S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (M : Nat)
    (st : MachineState) : Prop :=
  (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (c306 s) (P306 S a m0 s) g st ∧ μLane 1 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (c229 s) (P229 S a m0 s) g st ∧ μLane 5 a g < M)

set_option maxHeartbeats 1000000 in
/-- **The third stage and the stores**: eight more lanes of the group done, on to the next eight
or to the tail. -/
theorem c432_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c432 s) (P432 S a m0 s) g st) :
    Eventually (step1 Host.exe) (After432 k S a m0 s (μLane 4 a g)) st := by
  obtain ⟨hq, gi, hi, c, hc, hL, hch, hrows, hS2⟩ := hA.p
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hnwb := blk_nw h
  have hbe : a.n ≤ a.be := by
    unfold QuadArgs.be
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h58 := hL.2.2.2.2.2.1
  have h56 := hq.2.2.2.1
  let E := (c432 s).envAt k g st.data
  have hreg : ∀ j < 4, E.regions[13 + j]? = some (a.shape.row j gi + BitVec.ofNat 64 (8 * c), 64) :=
    fun j hj => by
    show ((c432 s).regions g)[13 + j]? = _
    rw [regions_hi (B := (c432 s).toCut) (rs := rs13) (X := [(64, 64), (65, 64), (66, 64), (67, 64)]) rfl
      (m := 13) rfl]
    have := hch j hj
    interval_cases j <;> exact congrArg (fun x => some (x, 64)) this
  have hT : K.ofLane (UInt64.ofBitVec (E.vars 31)) = a.tws.getD 2 0 := by
    rw [show E.vars 31 = g 31 from rfl, hq.2.1.2.2]
    rfl
  have hblk : ∀ l : List (Nat × Nat × Nat), (∀ q ∈ l, ∃ j < 4, q.1 = 13 + j ∧ q.2.2 ≤ 64) →
      ∀ x, InLim E l x → InRange a.blk (8 * a.be) x := by
    rintro l hl x ⟨q, hq', b, sz, hb, hlo, hhi⟩
    obtain ⟨j, hj, e1, e2⟩ := hl q hq'
    rw [e1, hreg j hj] at hb
    cases hb
    have hin := a.shape.chunk_in (w := 8) hi hj hc (by decide)
    simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_be] at hin
    rw [Shape.row_chunk, QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_blk,
      toNat_add_ofNat _ _ (by omega)] at hlo hhi
    rw [inRange_iff hnwb]
    omega
  -- the stores: eight lanes of the group done
  have hstore : ∀ {mul : Bool} {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy chunks = true → (mul = false → a.tws.getD 2 0 = 0) →
      (∀ j < 4, ∀ w < 2, ∀ t < 4, ∀ u < 8,
        findWrite (13 + j) (8 * (4 * w + t) + u) Sy.mem = some (outS mul j w t, u)) →
      a.shape.Rows m0.dmem st'.data.dmem gi (c + 8) := fun {mul Sy st'} hm hwr hmul hw => by
    refine Shape.Rows.step hrows (fun j hj l h1 h2 => ?_) fun r hr l hl j hj hn => ?_
    · obtain ⟨w, t, hw2, ht, rfl⟩ : ∃ w t, w < 2 ∧ t < 4 ∧ l = c + 4 * w + t :=
        ⟨(l - c) / 4, (l - c) % 4, by omega, by omega, by omega⟩
      have hj' : j < 4 := hj
      have hwd := word_write hm (hreg j hj') (o := 8 * (4 * w + t)) (by omega) (hw j hj' w hw2 t ht)
      have ha : a.shape.blk + BitVec.ofNat 64 (8 * ((j * a.shape.q + gi) * a.shape.n + (c + 4 * w + t))) =
          a.shape.row j gi + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 (8 * (4 * w + t)) := by
        rw [Shape.row_chunk, addr_add]
        congr 2
        ring
      unfold Shape.blkAt kAt
      rw [ha, hwd, ← outS_val hT hmul hS2 hj' hw2 ht]
      exact K.ext (by simp [kOf, K.toBitVec_ofLane])
    · have hw' := a.shape.word_in (r := j * a.q + r) (l := l) (Shape.slab_row_lt hj hr) hl
      simp only [QuadArgs.shape_n, QuadArgs.shape_be] at hw' hl hr
      unfold Shape.blkAt kAt
      simp only [QuadArgs.shape_blk, QuadArgs.shape_n]
      congr 2
      refine wordOf_congr fun x hx => hm.sameOutside_within hA.wf hwr _ ?_
      rintro ⟨q, hq', b, sz, hb, hlo, hhi⟩
      have key : ∀ j2 < 4, q = (13 + j2, 0, 64) → False := fun j2 hj2 hq2 => by
        subst hq2
        rw [hreg j2 hj2] at hb
        cases hb
        have hin := a.shape.chunk_in (w := 8) hi hj2 hc (by decide)
        simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_be] at hin
        have hap := word_apart (r := j * a.q + r) (q := j2 * a.q + gi) (c := c) (m := 8) hl hc
          fun ⟨e, h1, h2⟩ => hn ⟨slab_eq hr hi e, h1, h2⟩
        simp only [QuadArgs.shape_q] at hlo hhi
        have e1 : (a.blk + BitVec.ofNat 64 (8 * ((j * a.q + r) * a.n + l))).toNat =
            a.blk.toNat + 8 * ((j * a.q + r) * a.n + l) := toNat_add_ofNat _ _ (by omega)
        have e2 : (a.blk + BitVec.ofNat 64 (8 * ((j * a.q + r) * a.n + l)) + BitVec.ofNat 64 x).toNat =
            a.blk.toNat + 8 * ((j * a.q + r) * a.n + l) + x := by
          rw [toNat_add_ofNat _ x (by rw [e1]; omega), e1]
        have e3 : (a.blk + BitVec.ofNat 64 (8 * ((j2 * a.q + gi) * a.n + c))).toNat =
            a.blk.toNat + 8 * ((j2 * a.q + gi) * a.n + c) := toNat_add_ofNat _ _ (by omega)
        rw [Shape.row_chunk, QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_blk, e2, e3] at hlo hhi
        omega
      simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl
      exacts [key 0 (by decide) rfl, key 1 (by decide) rfl, key 2 (by decide) rfl, key 3 (by decide) rfl]
  -- the leaves on, into `c306` or `c229`
  have hlo : ∀ j, j < 58 ∨ (60 < j ∧ j < 75) → gOf σ306 E j = g j := fun j hj =>
    hj.elim (fun hj => gOf_below hj (by decide)) fun hj => gOf_above (m := 61) (by omega) (by decide)
  have g58 : gOf σ306 E 58 = BitVec.ofNat 64 (c + 8) := by
    show BinOp.apply .add .W64 (g 58) (BitVec.ofNat 64 8) = _
    rw [add64, h58, ← BitVec.ofNat_add]
  have hL' : LaneG a (gOf σ306 E) s gi (c + 8) := hL.next8 hlo
    (by show BinOp.apply .add .W64 (g 58) (BitVec.ofNat 64 8) = _; rw [add64])
    (by show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 59) = _; rw [add64])
    (by show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 60) = _; rw [add64])
  have hcnd : ∀ b : Bool, ((!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 58))
      (g 56)) && !CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 58)) (g 56)) = b →
      (a.n < c + 16 ↔ b = true) := fun b hb => by
    rw [ult64, eq64, add64, h58, h56, ← BitVec.ofNat_add, Sym.ofNat_beq (by omega) hnw, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hnw] at hb
    subst hb
    by_cases h1 : a.n < c + 16 <;> simp [h1] <;> omega
  have leaf : ∀ {B : Cut2} {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + B.i) → edgeOkF 18 σ306 (c432 s) B 13 Sy chunks = true →
      [(0, 0, 48), (4, 0, 680)].all (covered σ306 [] (c432 s) B) = true → B.rs = rs13 →
      B.bounds = bnds → B.aliases = cellAl → a.shape.Rows m0.dmem st'.data.dmem gi (c + 8) →
      ∀ {Q : (Nat → BitVec 64) → MachineData → Prop}, (∀ g' : Nat → BitVec 64,
        QL S a m0 g' st'.data → LaneG a g' s gi (c + 8) →
        a.shape.Rows m0.dmem st'.data.dmem gi (c + 8) → g' 41 = g 41 →
        g' 58 = BitVec.ofNat 64 (c + 8) → Q g' st'.data) →
      ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' :=
    fun {B Sy st'} hm hpc hok hcov hBrs hBbd hBal hR {Q} hQ =>
    to_lp0 h hS hA hq.1.1 hq.1.2 hm hpc hok (fun x hx => .inl (hblk chunks (by decide) x hx))
      (fun x hx => by
        rw [show (c432 s).dirty = [(0, 0, 48), (4, 0, 680)] ++ chunks from rfl, List.append_assoc,
          inLim_append] at hx
        rcases hx with hx | hx
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx)
        · rw [inLim_append] at hx
          exact .inr (hx.elim (hblk chunks (by decide) x) (hblk chunks (by decide) x)))
      hBrs hBbd hBal (fun j hj => hlo j (.inl (by omega))) fun hb' _ =>
        hQ _ (hq.of_low hb' (fun j hj => hlo j (.inl (by omega))) (hlo 55 (.inl (by omega)))
          (hlo 56 (.inl (by omega)))) hL' hR (hlo 41 (.inl (by omega))) g58
  have hlt : ∀ (k' : Nat) (g' : Nat → BitVec 64), g' 41 = g 41 → g' 58 = BitVec.ofNat 64 (c + 8) →
      c + 8 ≤ a.n → μLane k' a g' < μLane 4 a g := fun k' g' e41 e58 hc8 =>
    μLane_lt e41 h58 e58 hnw (by omega) hc8 (by decide) (by omega)
  have to306 : ∀ {Sy : SState} {st' : MachineState} {mul : Bool}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + (c306 s).i) → c + 16 ≤ a.n →
      edgeOkF 18 σ306 (c432 s) (c306 s) 13 Sy chunks = true →
      [(0, 0, 48), (4, 0, 680)].all (covered σ306 [] (c432 s) (c306 s)) = true →
      (mul = false → a.tws.getD 2 0 = 0) →
      (∀ j < 4, ∀ w < 2, ∀ t < 4, ∀ u < 8,
        findWrite (13 + j) (8 * (4 * w + t) + u) Sy.mem = some (outS mul j w t, u)) →
      After432 k S a m0 s (μLane 4 a g) st' := fun {Sy st' mul} hm hpc hc16 hok hcov hmul hw =>
    .inl (Lone.At2.split (leaf hm hpc hok hcov rfl rfl rfl
      (hstore hm (writes_of_edgeOkF hok) hmul hw) fun g' hq' hL'' hR e41 e58 =>
        ⟨⟨hq', gi, hi, c + 8, by omega, hL'', hR⟩, hlt 1 g' e41 e58 (by omega)⟩))
  have to229 : ∀ {Sy : SState} {st' : MachineState} {mul : Bool}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + (c229 s).i) → a.n < c + 16 →
      edgeOkF 18 σ306 (c432 s) (c229 s) 13 Sy chunks = true →
      [(0, 0, 48), (4, 0, 680)].all (covered σ306 [] (c432 s) (c229 s)) = true →
      (mul = false → a.tws.getD 2 0 = 0) →
      (∀ j < 4, ∀ w < 2, ∀ t < 4, ∀ u < 8,
        findWrite (13 + j) (8 * (4 * w + t) + u) Sy.mem = some (outS mul j w t, u)) →
      After432 k S a m0 s (μLane 4 a g) st' := fun {Sy st' mul} hm hpc hc16 hok hcov hmul hw =>
    .inr (Lone.At2.split (leaf hm hpc hok hcov rfl rfl rfl
      (hstore hm (writes_of_edgeOkF hok) hmul hw) fun g' hq' hL'' hR e41 e58 =>
        ⟨⟨hq', gi, hi, c + 8, hc, by omega, hL'', hR⟩, hlt 5 g' e41 e58 hc⟩))
  have t2 := fun hc => tws_zero (a := a) (g := g) (j := 2) hq.2.1.2.2 hc
  have hge : ∀ {b : Bool}, ((!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 58))
      (g 56)) && !CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 58)) (g 56)) = b →
      b = false → c + 16 ≤ a.n := fun hb hf => by
    have := (hcnd _ hb).not.mpr (by rw [hf]; simp)
    omega
  cases s with
  | false =>
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w432n
      ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st' ⟨hm, hc', hpc⟩ => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_,
      fun st' ⟨hm, hc', hpc⟩ => ?_, trivial⟩
    · obtain ⟨c0, c1, -⟩ := hc'
      exact .done _ (to229 hm hpc ((hcnd _ c0).mpr rfl) e432_229kn c432_229n (fun _ => t2 c1)
        (stores_of w432n_k))
    · obtain ⟨c0, c1, -⟩ := hc'
      exact .done _ (to306 hm hpc (hge c0 rfl) e432_306kn c432_306n (fun _ => t2 c1)
        (stores_of w432n_k))
    · obtain ⟨c0, -⟩ := hc'
      exact .done _ (to229 hm hpc ((hcnd _ c0).mpr rfl) e432_229mn c432_229n
        (fun h => absurd h (by decide)) (stores_of w432n_m))
    · obtain ⟨c0, -⟩ := hc'
      exact .done _ (to306 hm hpc (hge c0 rfl) e432_306mn c432_306n (fun h => absurd h (by decide))
        (stores_of w432n_m))
  | true =>
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w432s
      ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st' ⟨hm, hc', hpc⟩ => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_,
      fun st' ⟨hm, hc', hpc⟩ => ?_, trivial⟩
    · obtain ⟨c0, c1, -⟩ := hc'
      exact .done _ (to229 hm hpc ((hcnd _ c0).mpr rfl) e432_229ks c432_229s (fun _ => t2 c1)
        (stores_of w432s_k))
    · obtain ⟨c0, c1, -⟩ := hc'
      exact .done _ (to306 hm hpc (hge c0 rfl) e432_306ks c432_306s (fun _ => t2 c1)
        (stores_of w432s_k))
    · obtain ⟨c0, -⟩ := hc'
      exact .done _ (to229 hm hpc ((hcnd _ c0).mpr rfl) e432_229ms c432_229s
        (fun h => absurd h (by decide)) (stores_of w432s_m))
    · obtain ⟨c0, -⟩ := hc'
      exact .done _ (to306 hm hpc (hge c0 rfl) e432_306ms c432_306s (fun h => absurd h (by decide))
        (stores_of w432s_m))

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
