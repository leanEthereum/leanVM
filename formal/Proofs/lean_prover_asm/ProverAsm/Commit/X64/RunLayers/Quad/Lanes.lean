module

public import ProverAsm.Commit.X64.RunLayers.Quad.Bfly
public import ProverAsm.Commit.X64.RunLayers.Quad.Group
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Bfly
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: eight lanes' loads and first stage (`c306`, `c320`, `c330`)

`w306`'s leaves: five panics (lane `c + 8` overflows or passes `n`), the loads from the source
(`c320`) or from the block (`c330`). From either, the first stage, twiddle `29`, on the rows' pairs
`(0, 2)` and `(1, 3)` (`σS1`), then the second stage `c405`, or `c432` when its twiddle is zero.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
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
    [(80 + 4 * (2 * p + h) + t, if mul then mulQ 29 us vs t else us t),
      (80 + 4 * (2 * p + h + 4) + t,
        if mul then mkBin .xor .W64 (mulQ 29 us vs t) (vs t) else mkBin .xor .W64 (vs t) (us t))]

theorem e306_330 : edgeOkF 18 σ330 (c306 false) c330 13 w306n.S1 [] = true := by heavy_decide
theorem e306_320 : edgeOkF 18 σ320 (c306 true) c320 13 w306s.S2 [] = true := by heavy_decide
theorem c306_330 : ((c306 false).dirty ++ []).all (covered σ330 [] (c306 false) c330) = true := by
  decide
theorem c306_320 : ((c306 true).dirty ++ []).all (covered σ320 [] (c306 true) c320) = true := by
  decide

theorem e320_405k : edgeOkF 18 (σS1 17 false) c320 (c405 true) 13 w320.S0 [] = true := by heavy_decide
theorem e320_432k : edgeOkF 18 (σS1 17 false) c320 (c432 true) 13 w320.S0 [] = true := by heavy_decide
theorem e320_432m : edgeOkF 18 (σS1 17 true) c320 (c432 true) 13 w320.S1 [] = true := by heavy_decide
theorem e320_405m : edgeOkF 18 (σS1 17 true) c320 (c405 true) 13 w320.S1 [] = true := by heavy_decide
theorem e330_405k : edgeOkF 18 (σS1 13 false) c330 (c405 false) 13 w330.S0 [] = true := by heavy_decide
theorem e330_432k : edgeOkF 18 (σS1 13 false) c330 (c432 false) 13 w330.S0 [] = true := by heavy_decide
theorem e330_432m : edgeOkF 18 (σS1 13 true) c330 (c432 false) 13 w330.S1 [] = true := by heavy_decide
theorem e330_405m : edgeOkF 18 (σS1 13 true) c330 (c405 false) 13 w330.S1 [] = true := by heavy_decide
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
    · let g' := gOf σ330 E
      refine .done _ (.inr (.inl (Lone.At2.split (to_lp h hS hA hb0 hG hm hpc e306_330
        (fun x hx => (not_inLim_nil hx).elim)
        (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c306_330 hx))
        (X := [(64, 64), (65, 64), (66, 64), (67, 64)])
        (Y := [(a8 42, 13, 0), (a8 43, 14, 0), (a8 44, 15, 0), (a8 45, 16, 0)]) rfl rfl rfl
        (fun j hj => gOf_below hj (by decide)) fun hb' _ hR' => ⟨?_, ?_, ⟨hq.of_low hb'
          (fun j hj => gOf_below hj (by decide)) rfl rfl, i, hi, c, hc,
          hL.of_eq fun j hj => hj.elim (fun hj => gOf_below hj (by decide))
            fun hj => gOf_above hj.1 (by decide),
          chunk_σ (E := E) sv330 h58 h42 h43 h44 h45, fun h => absurd h (by decide),
          rows_of_scr h hA.wf hm (writes_of_edgeOkF e306_330) (fun x hx => (not_inLim_nil hx).elim)
            hrows⟩, hlt g' rfl rfl⟩))))
      · refine fresh_chunks h hS R13_ok (hk hm) hR' (nR := 13) rfl (by decide) hi hc (by decide) fun r b n hr hb => ?_
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
        have hch := chunk_σ (E := E) sv330 h58 h42 h43 h44 h45
        rw [regions_hi (B := c330.toCut) (rs := rs13) (X := [(64, 64), (65, 64), (66, 64), (67, 64)]) rfl
          (m := 13) rfl] at hb
        rcases j with _ | _ | _ | _ | j <;> simp at hb <;> obtain ⟨rfl, rfl⟩ := hb
        exacts [⟨rfl, .inl ⟨0, by simp, rfl, by decide, by decide, hch 0 (by decide)⟩⟩,
          ⟨rfl, .inl ⟨1, by simp, rfl, by decide, by decide, hch 1 (by decide)⟩⟩,
          ⟨rfl, .inl ⟨2, by simp, rfl, by decide, by decide, hch 2 (by decide)⟩⟩,
          ⟨rfl, .inl ⟨3, by simp, rfl, by decide, by decide, hch 3 (by decide)⟩⟩]
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;>
          rw [show BitVec.ofInt 64 0 = 0#64 from by decide, BitVec.add_zero] <;> rfl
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

end

end ProverAsm.Commit.X64.RunLayers.Quad
