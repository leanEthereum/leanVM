module

public import ProverAsm.Commit.X64.RunLayers.Bfly
public import ProverAsm.Commit.X64.RunLayers.Quad.Group
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Bfly
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: eight lanes' loads and first stage (`c306`, `c320`, `c330`)

`w306`'s leaves: five panics (lane `c + 8` overflows or passes `n`), the loads from the source
(`c320`) or from the block (`c330`). From either, the first stage, twiddle `29`, on the rows' pairs
`(0, 2)` and `(1, 3)` (`σS1`), then the second stage `c405`, or `c432` when its twiddle is zero.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt LeanVM.Parameters
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

sym_walk w306s := run code (jumpTable code) cuts (c306 true).i (c306 true).S
sym_walk w306n := run code (jumpTable code) cuts (c306 false).i (c306 false).S
sym_walk w320 := run code (jumpTable code) cuts c320.i c320.S
sym_walk w330 := run code (jumpTable code) cuts c330.i c330.S

/-- The edges to the loads: the rows' chunks at lane `c`. -/
def σ330 : List (Nat × Sym) := [(64, a8 42), (65, a8 43), (66, a8 44), (67, a8 45)]
def σ320 : List (Nat × Sym) := σ330 ++ [(68, a8 46), (69, a8 61), (70, a8 62), (71, a8 63)]

/-- Word `t` of half `h` of row `s`'s chunk, the rows' chunks regions `b` to `b + 3`. -/
def ld (b s h t : Nat) : Sym := .load (b + s) (32 * h + 8 * t) 8

/-- **The first stage**, rows' chunks from region `b`: the pairs of rows `(p, p + 2)`, multiplied
(`mul`) or skipped. -/
def σS1 (b : Nat) (mul : Bool) : List (Nat × Sym) :=
  (List.range 2).flatMap fun p => (List.range 2).flatMap fun h => (List.range 4).flatMap fun t =>
    let us := ld b p h
    let vs := ld b (p + 2) h
    [(80 + 4 * (2 * p + h) + t, if mul then mulQ (.var 29) us vs t else us t),
      (80 + 4 * (2 * p + h + 4) + t,
        if mul then mkBin .xor .W64 (mulQ (.var 29) us vs t) (vs t) else mkBin .xor .W64 (vs t) (us t))]

theorem e306_330 : edgeOkF 18 σ330 (c306 false) c330 13 w306n.S1 [] = true := by decide +kernel
theorem e306_320 : edgeOkF 18 σ320 (c306 true) c320 13 w306s.S2 [] = true := by decide +kernel
theorem c306_330 : ((c306 false).dirty ++ []).all (covered σ330 [] (c306 false) c330) = true := by
  decide
theorem c306_320 : ((c306 true).dirty ++ []).all (covered σ320 [] (c306 true) c320) = true := by
  decide

theorem e320_405k : edgeOkF 18 (σS1 17 false) c320 (c405 true) 13 w320.S0 [] = true := by decide +kernel
theorem e320_432k : edgeOkF 18 (σS1 17 false) c320 (c432 true) 13 w320.S0 [] = true := by decide +kernel
theorem e320_432m : edgeOkF 18 (σS1 17 true) c320 (c432 true) 13 w320.S1 [] = true := by decide +kernel
theorem e320_405m : edgeOkF 18 (σS1 17 true) c320 (c405 true) 13 w320.S1 [] = true := by decide +kernel
theorem e330_405k : edgeOkF 18 (σS1 13 false) c330 (c405 false) 13 w330.S0 [] = true := by decide +kernel
theorem e330_432k : edgeOkF 18 (σS1 13 false) c330 (c432 false) 13 w330.S0 [] = true := by decide +kernel
theorem e330_432m : edgeOkF 18 (σS1 13 true) c330 (c432 false) 13 w330.S1 [] = true := by decide +kernel
theorem e330_405m : edgeOkF 18 (σS1 13 true) c330 (c405 false) 13 w330.S1 [] = true := by decide +kernel
theorem c320_405k : (c320.dirty ++ []).all (covered (σS1 17 false) [] c320 (c405 true)) = true := by decide
theorem c320_405m : (c320.dirty ++ []).all (covered (σS1 17 true) [] c320 (c405 true)) = true := by decide
theorem c330_405k : (c330.dirty ++ []).all (covered (σS1 13 false) [] c330 (c405 false)) = true := by decide
theorem c330_405m : (c330.dirty ++ []).all (covered (σS1 13 true) [] c330 (c405 false)) = true := by decide
theorem c320_432k : (c320.dirty ++ []).all (covered (σS1 17 false) [] c320 (c432 true)) = true := by decide
theorem c320_432m : (c320.dirty ++ []).all (covered (σS1 17 true) [] c320 (c432 true)) = true := by decide
theorem c330_432k : (c330.dirty ++ []).all (covered (σS1 13 false) [] c330 (c432 false)) = true := by
  decide
theorem c330_432m : (c330.dirty ++ []).all (covered (σS1 13 true) [] c330 (c432 false)) = true := by
  decide

/-- The block's chunks at lane `c` under the edge `σ330` (or `σ320`, which extends it). -/
theorem chunk_σ [Kraken.Labels] {a : QuadArgs} {σ : List (Nat × Sym)} (hσ : ∀ r < 4, sv σ (64 + r) = a8 (42 + r)) {E : Env}
    {i c : Nat} (h58 : E.vars 58 = BitVec.ofNat 64 c) (h42 : E.vars 42 = a.shape.row 0 i)
    (h43 : E.vars 43 = a.shape.row 1 i) (h44 : E.vars 44 = a.shape.row 2 i) (h45 : E.vars 45 = a.shape.row 3 i) :
    ChunkG a (gOf σ E) i c := fun r hr => by
  show (sv σ (64 + r)).eval E = _
  rw [hσ r hr]
  interval_cases r
  exacts [a8_eval h42 h58, a8_eval h43 h58, a8_eval h44 h58, a8_eval h45 h58]

theorem sv330 : ∀ r < 4, sv σ330 (64 + r) = a8 (42 + r) := by decide
theorem sv320 : ∀ r < 4, sv σ320 (64 + r) = a8 (42 + r) := by decide

/-! ## The first stage -/

/-- The first stage's lanes: rows `p` and `p + 2`, each the top or the bottom of a butterfly. -/
theorem sv_σS1 (b : Nat) (mul : Bool) {p w t : Nat} (hp : p < 2) (hw : w < 2) (ht : t < 4) :
    sv (σS1 b mul) (80 + 4 * (2 * p + w) + t) =
        (if mul then mulQ (.var 29) (ld b p w) (ld b (p + 2) w) t else ld b p w t) ∧
      sv (σS1 b mul) (80 + 4 * (2 * (p + 2) + w) + t) =
        (if mul then mkBin .xor .W64 (mulQ (.var 29) (ld b p w) (ld b (p + 2) w) t) (ld b (p + 2) w t)
          else mkBin .xor .W64 (ld b (p + 2) w t) (ld b p w t)) := by
  interval_cases p <;> interval_cases w <;> interval_cases t <;> exact ⟨rfl, rfl⟩

/-- The first stage sets only the lanes' ghosts, from `80` on. -/
theorem σS1_keys (b : Nat) (mul : Bool) : ∀ q ∈ σS1 b mul, 80 ≤ q.1 := by
  intro q hq
  simp only [σS1, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨p, -, w, -, t, -, rfl | rfl⟩ := hq <;> dsimp only <;> omega

/-- Row `r`'s word after the first stage, `r < 2` the top of the pair `(r, r + 2)`. -/
theorem y1_top {a : QuadArgs} {d0 : DataMem} {i l r : Nat} (hr : r < 2) :
    y1 a d0 i l r = (bfly (a.tws.getD 0 0) (xin a d0 i l r) (xin a d0 i l (r + 2))).1 := by
  unfold y1
  rw [Nat.mod_eq_of_lt hr]
  simp only [hr, ↓reduceIte]

/-- Row `p + 2`'s word after the first stage, the bottom of the pair `(p, p + 2)`. -/
theorem y1_bot {a : QuadArgs} {d0 : DataMem} {i l p : Nat} (hp : p < 2) :
    y1 a d0 i l (p + 2) = (bfly (a.tws.getD 0 0) (xin a d0 i l p) (xin a d0 i l (p + 2))).2 := by
  unfold y1
  rw [show (p + 2) % 2 = p by omega]
  simp only [show ¬p + 2 < 2 by omega, ↓reduceIte]

/-- **The lanes after the first stage**, from the chunks' words, the input's. -/
theorem S1L_of [Kraken.Labels] {a : QuadArgs} {d0 : DataMem} {E : Env} {b i c : Nat} {mul : Bool}
    (hT : K.ofLane (UInt64.ofBitVec (E.vars 29)) = a.tws.getD 0 0)
    (hmul : mul = false → a.tws.getD 0 0 = 0)
    (hld : ∀ r < 4, ∀ w < 2, ∀ t < 4, kOf (ld b r w t) E = xin a d0 i (c + 4 * w + t) r) :
    S1L a d0 (gOf (σS1 b mul) E) i c := by
  have key : ∀ p < 2, ∀ w < 2, ∀ t < 4,
      kOf (sv (σS1 b mul) (80 + 4 * (2 * p + w) + t)) E = y1 a d0 i (c + 4 * w + t) p ∧
        kOf (sv (σS1 b mul) (80 + 4 * (2 * (p + 2) + w) + t)) E = y1 a d0 i (c + 4 * w + t) (p + 2) :=
    fun p hp w hw t ht => by
    obtain ⟨e1, e2⟩ := sv_σS1 b mul hp hw ht
    rw [e1, e2, y1_top hp, y1_bot hp, ← hld p (by omega) w hw t ht, ← hld (p + 2) (by omega) w hw t ht]
    cases mul with
    | true =>
      simp only [↓reduceIte]
      exact bfly_mul (T := .var 29) ht hT
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hmul rfl]
      exact bfly_skip
  intro r hr w hw t ht
  show kOf (sv (σS1 b mul) (80 + 4 * (2 * r + w) + t)) E = _
  rcases Nat.lt_or_ge r 2 with h2 | h2
  · exact (key r h2 w hw t ht).1
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [Nat.add_comm 2 p]
    exact (key p (by omega) w hw t ht).2

/-! ## The inner loop's head -/

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- The cuts `c306`'s walk reaches, below the measure `M`. -/
def After306 (k S : Nat) (a : QuadArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c330 (P330 S a m0 false) g st ∧ μLane 2 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c320 (P330 S a m0 true) g st ∧ μLane 2 a g < M)

set_option maxHeartbeats 1000000 in
/-- **The inner loop's head**: the rows' chunks at lane `c`, before the loads. -/
theorem c306_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c306 s) (P306 S a m0 s) g st) :
    Eventually (step1 Host.exe) (After306 k S a m0 (μLane 1 a g)) st := by
  obtain ⟨hq, i, hi, c, hc, hL, hrows⟩ := hA.p
  obtain ⟨⟨hb0, hG⟩, -, -, -, hn0⟩ := id hq
  obtain ⟨h41, h42, h43, h44, h45, h58, -⟩ := id hL
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hR := rs13_R (B := (c306 s).toCut) rfl hA.fixed.base_eq
    ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hG
  let E := (c306 s).envAt k g st.data
  have hR4 : E.regions[4]? = some (fBase 680 m0, 680) := by
    show ((c306 s).regions g)[4]? = _
    rw [hR]
    rfl
  have hk : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → Kept m0.dmem st'.data.dmem :=
    fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (After306 k S a m0 (μLane 1 a g)) st' :=
    fun hw hl _ _ hm hpc hrsp => (su_stop hp hA hR4 hm hw hl hpc hrsp).mono fun _ h => .inl (.inr h)
  have hlt : ∀ g' : Nat → BitVec 64, g' 41 = g 41 → g' 58 = g 58 → μLane 2 a g' < μLane 1 a g :=
    fun g' e41 e58 => μLane_lt e41 h58 (e58.trans h58) hnw (by omega) (by omega) (by decide)
      (by omega)
  cases s with
  | false =>
    obtain ⟨hs, h46, -⟩ := hL.src_false
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w306n
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP1447 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => ?_,
      fun st' ⟨hm, _, hpc⟩ => hstop wP1441 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP1441 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP1441 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP1441 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
    · have hL' : LaneG a (gOf σ330 E) false i c := hL.of_eq fun j hj =>
        hj.elim (fun hj => gOf_below (σ := σ330) hj (by decide))
          fun hj => gOf_above (σ := σ330) hj.1 (by decide)
      refine .done _ (.inr (.inl (Lone.At2.split (to_rsD h hS hA hb0 hG hm hpc e306_330
        (fun x hx => (not_inLim_nil hx).elim)
        (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c306_330 hx)) rfl rfl rfl rfl rfl
        (fun j hj => gOf_below hj (by decide)) hi hc hL' (chunk_σ (E := E) sv330 h58 h42 h43 h44 h45)
        fun hb' _ => ⟨⟨hq.of_low hb' (fun j hj => gOf_below hj (by decide)) rfl rfl, i, hi, c, hc, hL',
          chunk_σ (E := E) sv330 h58 h42 h43 h44 h45, fun h => absurd h (by decide),
          rows_of_scr h hA.wf hm (writes_of_edgeOkF e306_330) (fun x hx => (not_inLim_nil hx).elim)
            hrows⟩, hlt _ rfl rfl⟩))))
    · obtain ⟨-, -, -, -, c4, -⟩ := hc
      have c4' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 46) (g 46)) (BitVec.ofNat 64 0) =
          false := c4
      exact absurd ((and_zero _ c4').mp h46) (by simp)
  | true =>
    obtain ⟨p, len, hs, h46, -, h61, h62, h63, -, -, -, h59, h60⟩ := hL.src_true
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w306s
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP1447 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, _, hpc⟩ => hstop wP1441 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP1441 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP1441 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP1441 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
    · obtain ⟨c0, -⟩ := hc
      exact (srow_ne h hs hi (by simp) hn0 (h46.symm.trans ((and_zero _ c0).mpr rfl))).elim
    · let g' := gOf σ320 E
      have hsrc : SrcG a g' i c := ⟨p, len, hs, fun r hr => by
        interval_cases r
        exacts [a8_eval h46 h58, a8_eval h61 h58, a8_eval h62 h58, a8_eval h63 h58]⟩
      refine .done _ (.inr (.inr (Lone.At2.split (to_lp h hS hA hb0 hG hm hpc e306_320
        (fun x hx => (not_inLim_nil hx).elim)
        (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c306_320 hx))
        (X := [(64, 64), (65, 64), (66, 64), (67, 64), (68, 64), (69, 64), (70, 64), (71, 64)])
        (Y := [(a8 42, 13, 0), (a8 43, 14, 0), (a8 44, 15, 0), (a8 45, 16, 0), (a8 46, 17, 0),
          (a8 61, 18, 0), (a8 62, 19, 0), (.var 59, 19, 0), (a8 63, 20, 0), (.var 60, 20, 0)])
        rfl rfl rfl
        (fun j hj => gOf_below hj (by decide)) fun hb' _ hR' => ⟨?_, ?_, ⟨hq.of_low hb'
          (fun j hj => gOf_below hj (by decide)) rfl rfl, i, hi, c, hc,
          hL.of_eq fun j hj => hj.elim (fun hj => gOf_below hj (by decide))
            fun hj => gOf_above hj.1 (by decide),
          chunk_σ (E := E) sv320 h58 h42 h43 h44 h45, fun _ => hsrc,
          rows_of_scr h hA.wf hm (writes_of_edgeOkF e306_320) (fun x hx => (not_inLim_nil hx).elim)
            hrows⟩, hlt g' rfl rfl⟩))))
      · refine fresh_chunks h hS R13_ok (hk hm) hR' (nR := 13) rfl (by decide) hi hc (by decide) fun r b n hr hb => ?_
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
        have hch := chunk_σ (E := E) sv320 h58 h42 h43 h44 h45
        obtain ⟨p', len', hs', hsr⟩ := hsrc
        rw [hs] at hs'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
        rw [regions_hi (B := c320.toCut) (rs := rs13)
          (X := [(64, 64), (65, 64), (66, 64), (67, 64), (68, 64), (69, 64), (70, 64), (71, 64)])
          rfl (m := 13) rfl] at hb
        rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp at hb <;> obtain ⟨rfl, rfl⟩ := hb
        exacts [⟨rfl, .inl ⟨0, by simp, rfl, by decide, by decide, hch 0 (by decide)⟩⟩,
          ⟨rfl, .inl ⟨1, by simp, rfl, by decide, by decide, hch 1 (by decide)⟩⟩,
          ⟨rfl, .inl ⟨2, by simp, rfl, by decide, by decide, hch 2 (by decide)⟩⟩,
          ⟨rfl, .inl ⟨3, by simp, rfl, by decide, by decide, hch 3 (by decide)⟩⟩,
          ⟨rfl, .inr ⟨0, by simp, rfl, by decide, by decide, p, len, hs, hsr 0 (by decide)⟩⟩,
          ⟨rfl, .inr ⟨1, by simp, rfl, by decide, by decide, p, len, hs, hsr 1 (by decide)⟩⟩,
          ⟨rfl, .inr ⟨2, by simp, rfl, by decide, by decide, p, len, hs, hsr 2 (by decide)⟩⟩,
          ⟨rfl, .inr ⟨3, by simp, rfl, by decide, by decide, p, len, hs, hsr 3 (by decide)⟩⟩]
      · obtain ⟨p', len', hs', hsr⟩ := hsrc
        rw [hs] at hs'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
          rw [show BitVec.ofInt 64 0 = 0#64 from by decide, BitVec.add_zero]
        iterate 7 rfl
        · exact h59.trans (hsr 2 (by decide)).symm
        · rfl
        · exact h60.trans (hsr 3 (by decide)).symm

end

/-! ## The loads and the first stage -/

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- The cuts the first stage's walks reach, below the measure `M`. -/
def After330 (k S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (M : Nat)
    (st : MachineState) : Prop :=
  (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (c405 s) (P405 S a m0 s) g st ∧ μLane 3 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (c432 s) (P432 S a m0 s) g st ∧ μLane 4 a g < M)

/-- **A leaf of the first stage** into `c405` or `c432` (`B`): the lanes after the first stage, the
rest as at `A`. -/
theorem s1_leaf (h : QuadPre S a m0) (hS : 800 ≤ S) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hq : QL S a m0 g st.data) {s : Bool}
    {i c : Nat} (hi : i < a.q) (hc : c + 8 ≤ a.n) (hL : LaneG a g s i c) (hch : ChunkG a g i c)
    (hrows : a.shape.Rows m0.dmem st.data.dmem i c) {b : Nat} {mul : Bool}
    (hld : ∀ r < 4, ∀ w < 2, ∀ t < 4,
      kOf (ld b r w t) (A.envAt k g st.data) = xin a m0.dmem i (c + 4 * w + t) r)
    (hmul : mul = false → a.tws.getD 0 0 = 0) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 18 (σS1 b mul) A B 13 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered (σS1 b mul) [] A B) = true)
    (hBrs : B.rs = rsD) (hBbd : B.bounds = bnds) (hBal : B.aliases = alD)
    (hBborn : B.born = [13, 14, 15, 16]) (hBro : B.ro = [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12])
    {Q : (Nat → BitVec 64) → MachineData → Prop}
    (hQ : ∀ g' : Nat → BitVec 64, QL S a m0 g' st'.data → LaneG a g' s i c → ChunkG a g' i c →
      a.shape.Rows m0.dmem st'.data.dmem i c → S1L a m0.dmem g' i c → g' 41 = g 41 → g' 58 = g 58 →
      Q g' st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' := by
  let E := A.envAt k g st.data
  have hlo : ∀ j < 80, gOf (σS1 b mul) E j = g j := fun j hj => gOf_below hj (σS1_keys b mul)
  have hL' := hL.of_eq fun j hj => hlo j (by omega)
  have hch' : ChunkG a (gOf (σS1 b mul) E) i c := fun r hr => (hlo _ (by omega)).trans (hch r hr)
  have hT : K.ofLane (UInt64.ofBitVec (E.vars 29)) = a.tws.getD 0 0 := by
    rw [show E.vars 29 = g 29 from rfl, hq.2.1.1]
    rfl
  exact to_rsD h hS hA hq.1.1 hq.1.2 hm hpc hok (fun x hx => (not_inLim_nil hx).elim)
    (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx)) hBrs hBbd hBal hBborn hBro
    (fun j hj => hlo j (by omega)) hi hc hL' hch' fun hb' _ =>
      hQ _ (hq.of_low hb' (fun j hj => hlo j (by omega)) (hlo 55 (by omega)) (hlo 56 (by omega))) hL'
        hch' (rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) (fun x hx => (not_inLim_nil hx).elim)
          hrows) (S1L_of hT hmul hld) (hlo 41 (by omega)) (hlo 58 (by omega))

/-- The first stage's leaf into `c405`: `P405`. -/
theorem to405 {s : Bool} {i c : Nat} {g : Nat → BitVec 64} {st' : MachineState} (hi : i < a.q)
    (hc : c + 8 ≤ a.n) (h58 : g 58 = BitVec.ofNat 64 c) (hnw : a.n < 2 ^ 64) (g' : Nat → BitVec 64)
    (hq : QL S a m0 g' st'.data) (hL : LaneG a g' s i c) (hch : ChunkG a g' i c)
    (hrows : a.shape.Rows m0.dmem st'.data.dmem i c) (hS1 : S1L a m0.dmem g' i c) (e41 : g' 41 = g 41)
    (e58 : g' 58 = g 58) : P405 S a m0 s g' st'.data ∧ μLane 3 a g' < μLane 2 a g :=
  ⟨⟨hq, i, hi, c, hc, hL, hch, hrows, hS1⟩,
    μLane_lt e41 h58 (e58.trans h58) hnw (by omega) (by omega) (by decide) (by omega)⟩

/-- The first stage's leaf into `c432`, the second stage's twiddle zero: `P432`. -/
theorem to432 {s : Bool} {i c : Nat} {g : Nat → BitVec 64} {st' : MachineState} (hi : i < a.q)
    (hc : c + 8 ≤ a.n) (h58 : g 58 = BitVec.ofNat 64 c) (hnw : a.n < 2 ^ 64)
    (h1 : a.tws.getD 1 0 = 0) (g' : Nat → BitVec 64)
    (hq : QL S a m0 g' st'.data) (hL : LaneG a g' s i c) (hch : ChunkG a g' i c)
    (hrows : a.shape.Rows m0.dmem st'.data.dmem i c) (hS1 : S1L a m0.dmem g' i c) (e41 : g' 41 = g 41)
    (e58 : g' 58 = g 58) : P432 S a m0 s g' st'.data ∧ μLane 4 a g' < μLane 2 a g :=
  ⟨⟨hq, i, hi, c, hc, hL, hch, hrows, S2L_of_S1L h1 hS1⟩,
    μLane_lt e41 h58 (e58.trans h58) hnw (by omega) (by omega) (by decide) (by omega)⟩

set_option maxHeartbeats 1000000 in
/-- **The loads from the block and the first stage**, without a source. -/
theorem c330_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) c330 (P330 S a m0 false) g st) :
    Eventually (step1 Host.exe) (After330 k S a m0 false (μLane 2 a g)) st := by
  obtain ⟨hq, i, hi, c, hc, hL, hch, -, hrows⟩ := hA.p
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have h58 := hL.2.2.2.2.2.1
  have hs := hL.src_false.1
  let E := c330.envAt k g st.data
  have hreg : ∀ r < 4, E.regions[13 + r]? = some (a.shape.row r i + BitVec.ofNat 64 (8 * c), 64) :=
    fun r hr => by
    show (c330.regions g)[13 + r]? = _
    rw [regions_hi (B := c330.toCut) (rs := rs13) (X := [(64, 64), (65, 64), (66, 64), (67, 64)]) rfl
      (m := 13) rfl]
    have := hch r hr
    interval_cases r <;> exact congrArg (fun x => some (x, 64)) this
  have hld : ∀ r < 4, ∀ w < 2, ∀ t < 4, kOf (ld 13 r w t) E = xin a m0.dmem i (c + 4 * w + t) r :=
    fun r hr w hw t ht => ld_blk hreg hrows hi hc hs hr hw ht
  have t0 := fun hc => tws_zero (a := a) (g := g) (j := 0) hq.2.1.1 hc
  have t1 := fun hc => tws_zero (a := a) (g := g) (j := 1) hq.2.1.2.1 hc
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w330
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc', hpc⟩ => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_,
    fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · obtain ⟨-, c1, -⟩ := hc'
    exact .done _ (.inl (Lone.At2.split (s1_leaf h hS hA hq hi hc hL hch hrows hld
      (fun _ => t0 c1) (B := c405 false) hm hpc e330_405k c330_405k rfl rfl rfl rfl rfl (to405 hi hc h58 hnw))))
  · obtain ⟨c0, c1, -⟩ := hc'
    have c0' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 30) (g 30)) (BitVec.ofNat 64 0) =
        true := by
      have : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 30) (g 30)) (BitVec.ofNat 64 0)) =
        false := c0
      simpa using this
    exact .done _ (.inr (Lone.At2.split (s1_leaf h hS hA hq hi hc hL hch hrows hld
      (fun _ => t0 c1) (B := c432 false) hm hpc e330_432k c330_432k rfl rfl rfl rfl rfl
      (to432 hi hc h58 hnw (t1 c0')))))
  · obtain ⟨c0, -⟩ := hc'
    exact .done _ (.inr (Lone.At2.split (s1_leaf h hS hA hq hi hc hL hch hrows hld
      (fun h => absurd h (by decide)) (B := c432 false) hm hpc e330_432m c330_432m rfl rfl rfl rfl rfl
      (to432 hi hc h58 hnw (t1 c0)))))
  · exact .done _ (.inl (Lone.At2.split (s1_leaf h hS hA hq hi hc hL hch hrows hld
      (fun h => absurd h (by decide)) (B := c405 false) hm hpc e330_405m c330_405m rfl rfl rfl rfl rfl
      (to405 hi hc h58 hnw))))

set_option maxHeartbeats 1000000 in
/-- **The loads from the source and the first stage.** -/
theorem c320_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) c320 (P330 S a m0 true) g st) :
    Eventually (step1 Host.exe) (After330 k S a m0 true (μLane 2 a g)) st := by
  obtain ⟨hq, i, hi, c, hc, hL, hch, hsg, hrows⟩ := hA.p
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have h58 := hL.2.2.2.2.2.1
  obtain ⟨p, len, hs, hsr⟩ := hsg rfl
  have hreg : ∀ r < 4, (c320.regions g)[17 + r]? =
      some (a.shape.srow p r i + BitVec.ofNat 64 (8 * c), 64) := fun r hr => by
    rw [show 17 + r = 13 + (4 + r) by omega, regions_hi (B := c320.toCut) (rs := rs13)
      (X := [(64, 64), (65, 64), (66, 64), (67, 64), (68, 64), (69, 64), (70, 64), (71, 64)]) rfl
      (m := 13) rfl]
    have := hsr r hr
    interval_cases r <;> exact congrArg (fun x => some (x, 64)) this
  have hR := rsX_R (B := c320.toCut)
    (X := [(64, 64), (65, 64), (66, 64), (67, 64), (68, 64), (69, 64), (70, 64), (71, 64)]) rfl
    hA.fixed.base_eq ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hq.1.2
  have hnwb := blk_nw h
  have hd : ∀ x, InLim (c320.envAt k g st.data) c320.dirty x →
      InRange a.blk (8 * a.be) x ∨ scratch m0 S x := by
    rintro x ⟨q, hq', b, sz, hb, hlo, hhi⟩
    have hfr := frames_scr (R := R13 a m0) (E := c320.envAt k g st.data) h hS rfl rfl hR
      (lim := [(0, 0, 48), (4, 0, 680)]) (by decide)
    have hch' : ∀ r < 4, (c320.regions g)[13 + r]? = some (b, sz) → q.2.2 ≤ 64 →
        InRange a.blk (8 * a.be) x := fun r hr hb' hq2 => by
      rw [regions_hi (B := c320.toCut) (rs := rs13)
        (X := [(64, 64), (65, 64), (66, 64), (67, 64), (68, 64), (69, 64), (70, 64), (71, 64)])
        rfl (m := 13) rfl] at hb'
      have hcr := hch r hr
      have he : b = a.shape.row r i + BitVec.ofNat 64 (8 * c) ∧ sz = 64 := by
        interval_cases r <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb' <;>
          exact ⟨hb'.1.symm.trans hcr, hb'.2.symm⟩
      obtain ⟨rfl, rfl⟩ := he
      have hin := a.shape.chunk_in hi hr hc (by decide)
      simp only [QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_be] at hin
      rw [Shape.row_chunk, QuadArgs.shape_q, QuadArgs.shape_n, QuadArgs.shape_blk,
        toNat_add_ofNat _ _ (by omega)] at hlo hhi
      rw [inRange_iff hnwb]
      omega
    simp only [c320, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (hfr x ⟨_, by decide, b, sz, hb, hlo, hhi⟩)
    · exact .inr (hfr x ⟨_, by decide, b, sz, hb, hlo, hhi⟩)
    · exact .inl (hch' 0 (by decide) hb (by decide))
    · exact .inl (hch' 1 (by decide) hb (by decide))
    · exact .inl (hch' 2 (by decide) hb (by decide))
    · exact .inl (hch' 3 (by decide) hb (by decide))
  have hld : ∀ r < 4, ∀ w < 2, ∀ t < 4,
      kOf (ld 17 r w t) (c320.envAt k g st.data) = xin a m0.dmem i (c + 4 * w + t) r :=
    fun r hr w hw t ht => ld_src h hS hA hd hs hreg hi hc hr hw ht
  have t0 := fun hc => tws_zero (a := a) (g := g) (j := 0) hq.2.1.1 hc
  have t1 := fun hc => tws_zero (a := a) (g := g) (j := 1) hq.2.1.2.1 hc
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w320
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc', hpc⟩ => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_,
    fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · obtain ⟨-, c1, -⟩ := hc'
    exact .done _ (.inl (Lone.At2.split (s1_leaf h hS hA hq hi hc hL hch hrows hld
      (fun _ => t0 c1) (B := c405 true) hm hpc e320_405k c320_405k rfl rfl rfl rfl rfl (to405 hi hc h58 hnw))))
  · obtain ⟨c0, c1, -⟩ := hc'
    have c0' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 30) (g 30)) (BitVec.ofNat 64 0) =
        true := by
      have : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 30) (g 30)) (BitVec.ofNat 64 0)) =
        false := c0
      simpa using this
    exact .done _ (.inr (Lone.At2.split (s1_leaf h hS hA hq hi hc hL hch hrows hld
      (fun _ => t0 c1) (B := c432 true) hm hpc e320_432k c320_432k rfl rfl rfl rfl rfl
      (to432 hi hc h58 hnw (t1 c0')))))
  · obtain ⟨c0, -⟩ := hc'
    exact .done _ (.inr (Lone.At2.split (s1_leaf h hS hA hq hi hc hL hch hrows hld
      (fun h => absurd h (by decide)) (B := c432 true) hm hpc e320_432m c320_432m rfl rfl rfl rfl rfl
      (to432 hi hc h58 hnw (t1 c0)))))
  · exact .done _ (.inl (Lone.At2.split (s1_leaf h hS hA hq hi hc hL hch hrows hld
      (fun h => absurd h (by decide)) (B := c405 true) hm hpc e320_405m c320_405m rfl rfl rfl rfl rfl
      (to405 hi hc h58 hnw))))

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
