module

public import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: eight lanes' stores (`c458`)

`w458`'s two leaves: the stores of the eight rows' chunks, the schedule's outputs, then the next
eight lanes (`c492`), or the group's tail (`c367`) when fewer than eight are left.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk w458n := run code (jumpTable code) cuts (c458 false).i (c458 false).S
sym_walk w458s := run code (jumpTable code) cuts (c458 true).i (c458 true).S

/-- The next eight lanes: lane `c + 8`; with a source, its rows `6` and `7` there. -/
def σ458 : List (Nat × Sym) :=
  [(76, .bin .add .W64 (.var 76) (.lit 8)), (77, .bin .add .W64 (.lit 64) (.var 77)),
    (78, .bin .add .W64 (.lit 64) (.var 78))]

theorem e458n_367 : edgeOkF 18 σ458 (c458 false) (c367 false) 14 w458n.S0 chunkD = true := by
  decide +kernel
theorem e458n_492 : edgeOkF 18 σ458 (c458 false) (c492 false) 14 w458n.S0 chunkD = true := by
  decide +kernel
theorem e458s_367 : edgeOkF 18 σ458 (c458 true) (c367 true) 14 w458s.S0 chunkD = true := by
  decide +kernel
theorem e458s_492 : edgeOkF 18 σ458 (c458 true) (c492 true) 14 w458s.S0 chunkD = true := by
  decide +kernel
theorem c458n_367 : [(0, 0, 48), (4, 0, 1384)].all (covered σ458 [] (c458 false) (c367 false)) = true := by
  decide
theorem c458n_492 : [(0, 0, 48), (4, 0, 1384)].all (covered σ458 [] (c458 false) (c492 false)) = true := by
  decide
theorem c458s_367 : [(0, 0, 48), (4, 0, 1384)].all (covered σ458 [] (c458 true) (c367 true)) = true := by
  decide
theorem c458s_492 : [(0, 0, 48), (4, 0, 1384)].all (covered σ458 [] (c458 true) (c492 true)) = true := by
  decide
theorem s458n : storesOk radix8Schedule 8 14 (laneL y458 f458) (ghS 200) twS (fun _ => true) w458n.S0 =
    true := by decide +kernel
theorem s458s : storesOk radix8Schedule 8 14 (laneL y458 f458) (ghS 200) twS (fun _ => true) w458s.S0 =
    true := by decide +kernel

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- The cuts `c458`'s walk reaches, below the measure `M`. -/
def After458 (k S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (M : Nat) (st : MachineState) :
    Prop :=
  (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (c492 s) (P492 S a m0 s) g st ∧ μLane 1 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (c367 s) (P367 S a m0 s) g st ∧ μLane 15 a g < M)

set_option maxHeartbeats 1000000 in
/-- **The stores**: eight more lanes of the group done, on to the next eight or to the tail. -/
theorem c458_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c458 s) (PSt y458 f458 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (After458 k S a m0 s (μLane 11 a g)) st := by
  obtain ⟨hP, -, i, hi, c, hc, hL, hsl, hch, hrows, hln⟩ := hA.p
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hn61 : 8 * a.n < 2 ^ 64 := by
    obtain ⟨hbe, hb, hl, -⟩ := nums h
    have : a.n ≤ a.e * a.n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hb : OctBase S a m0 st.data := hP.1.1.1.1.1.1
  have hG : G11 a m0 g := hP.1.1.1.1.1.2
  have h47 : g 47 = BitVec.ofNat 64 a.n := hP.2.2.1
  have h76 := hL.2.2.1
  let E := (c458 s).envAt k g st.data
  have hd := ch_dirty h hS hA (sc := false) rfl rfl hG hi hc hch
  have hblk := ch_blk (k := k) (d := st.data) h (A := c458 s) (sc := false) rfl hi hc hch
  -- the stores: eight lanes of the group done
  have hstore : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy chunkD = true →
      storesOk radix8Schedule 8 14 (laneL y458 f458) (ghS 200) twS (fun _ => true) Sy = true →
      a.shape.Rows m0.dmem st'.data.dmem i (c + 8) := fun hm hwr hst =>
    rows_store (sc := false) rfl h hi hc hch hrows hA.wf hm hwr fun j hj hh hh2 t ht => by
      obtain ⟨w, hw, hk⟩ := stores_sound (E := E) hln.at (fun k _ => twS_all h hP rfl k)
        (fun k hk => absurd hk (by simp)) rfl rfl hst j hj hh hh2 t ht
      exact ⟨w, hw, hk (by omega)⟩
  -- the leaves on, into `c492` or `c367`
  have hlo : ∀ j, j ≠ 76 → j ≠ 77 → j ≠ 78 → gOf σ458 E j = g j := fun j h1 h2 h3 =>
    gOf_not_mem fun q hq => by
      simp only [σ458, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> dsimp only <;> omega
  have g76 : gOf σ458 E 76 = g 76 + BitVec.ofNat 64 8 := by
    show BinOp.apply .add .W64 (g 76) (BitVec.ofNat 64 8) = _
    rw [add64]
  have hL' : LaneG a (gOf σ458 E) s i (c + 8) := hL.next8 hlo g76
  have hsl' : SrcLane a (gOf σ458 E) i (c + 8) := hsl.next8
    (by show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 77) = _; rw [add64])
    (by show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 78) = _; rw [add64])
  have h76' : gOf σ458 E 76 = BitVec.ofNat 64 (c + 8) := by rw [g76, h76, ← BitVec.ofNat_add]
  have hcnd : ∀ b : Bool, ((!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 76))
      (g 47)) && !CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 76)) (g 47)) = b →
      (a.n < c + 16 ↔ b = true) := fun b hb => by
    rw [ult64, eq64, add64, h76, h47, ← BitVec.ofNat_add, Sym.ofNat_beq (by omega) hnw,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hnw] at hb
    subst hb
    by_cases h1 : a.n < c + 16 <;> simp [h1] <;> omega
  have leaf : ∀ {B : Cut2} {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + B.i) → edgeOkF 18 σ458 (c458 s) B 14 Sy chunkD = true →
      [(0, 0, 48), (4, 0, 1384)].all (covered σ458 [] (c458 s) B) = true → B.rs = rs14 →
      B.bounds = bnds → B.aliases = cellAl →
      storesOk radix8Schedule 8 14 (laneL y458 f458) (ghS 200) twS (fun _ => true) Sy = true →
      ∀ {Q : (Nat → BitVec 64) → MachineData → Prop}, (∀ g' : Nat → BitVec 64,
        PS S a m0 g' st'.data → LaneG a g' s i (c + 8) → SrcLane a g' i (c + 8) →
        a.shape.Rows m0.dmem st'.data.dmem i (c + 8) → g' 57 = g 57 →
        g' 76 = BitVec.ofNat 64 (c + 8) → Q g' st'.data) →
      ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' :=
    fun {B Sy st'} hm hpc hok hcov hBrs hBbd hBal hst {Q} hQ =>
    to_lp h hS hA hb hG hm hpc hok (X := []) (Y := [])
      (fun x hx => hd x (by
        rw [show (c458 s).dirty = [(0, 0, 48), (4, 0, 1384)] ++ chunkD from rfl, inLim_append]
        exact .inr hx))
      (fun x hx => by
        rw [show (c458 s).dirty = [(0, 0, 48), (4, 0, 1384)] ++ chunkD from rfl, List.append_assoc,
          inLim_append] at hx
        rcases hx with hx | hx
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx)
        · rw [inLim_append] at hx
          exact .inr (hx.elim (hblk x) (hblk x)))
      (by rw [hBrs, List.append_nil]) hBbd (by rw [hBal, List.append_nil])
      (fun j hj => hlo j (by omega) (by omega) (by omega)) fun hb' _ =>
        ⟨fresh2_none (by rw [hBrs]; decide), fun q (hq : q ∈ ([] : List (Sym × Nat × Int))) =>
          absurd hq List.not_mem_nil, hQ _ (hP.of_low (fun x hx => hlo x (by omega) (by omega) (by omega)) hb') hL' hsl'
            (hstore hm (writes_of_edgeOkF hok) hst) (hlo 57 (by omega) (by omega) (by omega)) h76'⟩
  have hlt : ∀ (k' : Nat) (g' : Nat → BitVec 64), g' 57 = g 57 → g' 76 = BitVec.ofNat 64 (c + 8) →
      c + 8 ≤ a.n → μLane k' a g' < μLane 11 a g := fun k' g' e57 e76 hc8 =>
    μLane_lt e57 h76 e76 hnw (by omega) hc8 (by decide) (by omega)
  have to492 : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + (c492 s).i) → c + 16 ≤ a.n →
      edgeOkF 18 σ458 (c458 s) (c492 s) 14 Sy chunkD = true →
      [(0, 0, 48), (4, 0, 1384)].all (covered σ458 [] (c458 s) (c492 s)) = true →
      storesOk radix8Schedule 8 14 (laneL y458 f458) (ghS 200) twS (fun _ => true) Sy = true →
      After458 k S a m0 s (μLane 11 a g) st' := fun hm hpc hc16 hok hcov hst =>
    .inl (Lone.At2.split (leaf hm hpc hok hcov rfl rfl rfl hst fun g' hP' hL'' hsl'' hR e57 e76 =>
      ⟨⟨hP', i, hi, c + 8, by omega, hL'', hsl'', hR⟩, hlt 1 g' e57 e76 (by omega)⟩))
  have to367 : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + (c367 s).i) → a.n < c + 16 →
      edgeOkF 18 σ458 (c458 s) (c367 s) 14 Sy chunkD = true →
      [(0, 0, 48), (4, 0, 1384)].all (covered σ458 [] (c458 s) (c367 s)) = true →
      storesOk radix8Schedule 8 14 (laneL y458 f458) (ghS 200) twS (fun _ => true) Sy = true →
      After458 k S a m0 s (μLane 11 a g) st' := fun hm hpc hc16 hok hcov hst =>
    .inr (Lone.At2.split (leaf hm hpc hok hcov rfl rfl rfl hst fun g' hP' hL'' _ hR e57 e76 =>
      ⟨⟨hP', i, hi, c + 8, hc, by omega, hL'', hR⟩, hlt 15 g' e57 e76 hc⟩))
  have hge : ∀ {b : Bool}, ((!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 76))
      (g 47)) && !CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 76)) (g 47)) = b →
      b = false → c + 16 ≤ a.n := fun hb hf => by
    have := (hcnd _ hb).not.mpr (by rw [hf]; simp)
    omega
  cases s with
  | false =>
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w458n ⟨trivial, trivial, trivial⟩ ?_
    exact ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (to367 hm hpc ((hcnd _ c0).mpr rfl) e458n_367 c458n_367
        s458n),
      fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (to492 hm hpc (hge c0 rfl) e458n_492 c458n_492 s458n), trivial⟩
  | true =>
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w458s ⟨trivial, trivial, trivial⟩ ?_
    exact ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (to367 hm hpc ((hcnd _ c0).mpr rfl) e458s_367 c458s_367
        s458s),
      fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (to492 hm hpc (hge c0 rfl) e458s_492 c458s_492 s458s), trivial⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
