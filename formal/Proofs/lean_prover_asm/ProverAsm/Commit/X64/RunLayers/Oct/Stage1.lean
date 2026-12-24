module

public import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the first stage and the second's first pairs (`c569` … `c770`)

From `c569` the first stage, twiddle `0` (`t0`), on the pairs `(j, j + 4)`: skipped, on to `c695`, or
to `c770` when `a` is zero; or multiplied, halfway to `c630`, then on to `c695` or `c770`. From
`c695` the code multiplies the pairs `(0, 2)` and `(1, 3)` by twiddle `1` (`a`); from `c770`, `a`
zero, it keeps their tops. Both go on to `c776`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk w569n := run code (jumpTable code) cuts (c569 false).i (c569 false).S
sym_walk w569s := run code (jumpTable code) cuts (c569 true).i (c569 true).S
sym_walk w630n := run code (jumpTable code) cuts (c630 false).i (c630 false).S
sym_walk w630s := run code (jumpTable code) cuts (c630 true).i (c630 true).S
sym_walk w695n := run code (jumpTable code) cuts (c695 false).i (c695 false).S
sym_walk w695s := run code (jumpTable code) cuts (c695 true).i (c695 true).S
sym_walk w770n := run code (jumpTable code) cuts (c770 false).i (c770 false).S
sym_walk w770s := run code (jumpTable code) cuts (c770 true).i (c770 true).S

theorem e569n0 : edgeOkF 18 (laneσ y695 f695 w569n.S0) (c569 false) (c695 false) 14 w569n.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c569n0 : ((c569 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y695 f695 w569n.S0) [] (c569 false) (c695 false)) = true := by decide +kernel
theorem l569n0 : (laneL y695 f695).all (entryOk 200 radix8Schedule 8 (laneL y569 f569) (ghS 200)
    (laneσ y695 f695 w569n.S0) twS (fz 0 false)) = true := by decide +kernel
theorem e569n1 : edgeOkF 18 (laneσ y770 f770 w569n.S0) (c569 false) (c770 false) 14 w569n.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c569n1 : ((c569 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y770 f770 w569n.S0) [] (c569 false) (c770 false)) = true := by decide +kernel
theorem l569n1 : (laneL y770 f770).all (entryOk 200 radix8Schedule 8 (laneL y569 f569) (ghS 200)
    (laneσ y770 f770 w569n.S0) twS (fz 0 false)) = true := by decide +kernel
theorem e569n2 : edgeOkF 18 (laneσ y630 f630 w569n.S1) (c569 false) (c630 false) 14 w569n.S1
    [(4, 0, 1384)] = true := by decide +kernel
theorem c569n2 : ((c569 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y630 f630 w569n.S1) [] (c569 false) (c630 false)) = true := by decide +kernel
theorem l569n2 : (laneL y630 f630).all (entryOk 200 radix8Schedule 8 (laneL y569 f569) (ghS 200)
    (laneσ y630 f630 w569n.S1) twS (fz 0 true)) = true := by decide +kernel
theorem e630n0 : edgeOkF 18 (laneσ y770 f770 w630n.S0) (c630 false) (c770 false) 14 w630n.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c630n0 : ((c630 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y770 f770 w630n.S0) [] (c630 false) (c770 false)) = true := by decide +kernel
theorem l630n0 : (laneL y770 f770).all (entryOk 200 radix8Schedule 8 (laneL y630 f630) (ghS 200)
    (laneσ y770 f770 w630n.S0) twS (fun _ => true)) = true := by decide +kernel
theorem e630n1 : edgeOkF 18 (laneσ y695 f695 w630n.S0) (c630 false) (c695 false) 14 w630n.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c630n1 : ((c630 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y695 f695 w630n.S0) [] (c630 false) (c695 false)) = true := by decide +kernel
theorem l630n1 : (laneL y695 f695).all (entryOk 200 radix8Schedule 8 (laneL y630 f630) (ghS 200)
    (laneσ y695 f695 w630n.S0) twS (fun _ => true)) = true := by decide +kernel
theorem e695n0 : edgeOkF 18 (laneσ y776 f776 w695n.S0) (c695 false) (c776 false) 14 w695n.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c695n0 : ((c695 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y776 f776 w695n.S0) [] (c695 false) (c776 false)) = true := by decide +kernel
theorem l695n0 : (laneL y776 f776).all (entryOk 200 radix8Schedule 8 (laneL y695 f695) (ghS 200)
    (laneσ y776 f776 w695n.S0) twS (fun _ => true)) = true := by decide +kernel
theorem e770n0 : edgeOkF 18 (laneσ y776 f776 w770n.S0) (c770 false) (c776 false) 14 w770n.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c770n0 : ((c770 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y776 f776 w770n.S0) [] (c770 false) (c776 false)) = true := by decide +kernel
theorem l770n0 : (laneL y776 f776).all (entryOk 200 radix8Schedule 8 (laneL y770 f770) (ghS 200)
    (laneσ y776 f776 w770n.S0) twS (fz 1 false)) = true := by decide +kernel
theorem e569s0 : edgeOkF 18 (laneσ y695 f695 w569s.S0) (c569 true) (c695 true) 14 w569s.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c569s0 : ((c569 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y695 f695 w569s.S0) [] (c569 true) (c695 true)) = true := by decide +kernel
theorem l569s0 : (laneL y695 f695).all (entryOk 200 radix8Schedule 8 (laneL y569 f569) (ghS 200)
    (laneσ y695 f695 w569s.S0) twS (fz 0 false)) = true := by decide +kernel
theorem e569s1 : edgeOkF 18 (laneσ y770 f770 w569s.S0) (c569 true) (c770 true) 14 w569s.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c569s1 : ((c569 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y770 f770 w569s.S0) [] (c569 true) (c770 true)) = true := by decide +kernel
theorem l569s1 : (laneL y770 f770).all (entryOk 200 radix8Schedule 8 (laneL y569 f569) (ghS 200)
    (laneσ y770 f770 w569s.S0) twS (fz 0 false)) = true := by decide +kernel
theorem e569s2 : edgeOkF 18 (laneσ y630 f630 w569s.S1) (c569 true) (c630 true) 14 w569s.S1
    [(4, 0, 1384)] = true := by decide +kernel
theorem c569s2 : ((c569 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y630 f630 w569s.S1) [] (c569 true) (c630 true)) = true := by decide +kernel
theorem l569s2 : (laneL y630 f630).all (entryOk 200 radix8Schedule 8 (laneL y569 f569) (ghS 200)
    (laneσ y630 f630 w569s.S1) twS (fz 0 true)) = true := by decide +kernel
theorem e630s0 : edgeOkF 18 (laneσ y770 f770 w630s.S0) (c630 true) (c770 true) 14 w630s.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c630s0 : ((c630 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y770 f770 w630s.S0) [] (c630 true) (c770 true)) = true := by decide +kernel
theorem l630s0 : (laneL y770 f770).all (entryOk 200 radix8Schedule 8 (laneL y630 f630) (ghS 200)
    (laneσ y770 f770 w630s.S0) twS (fun _ => true)) = true := by decide +kernel
theorem e630s1 : edgeOkF 18 (laneσ y695 f695 w630s.S0) (c630 true) (c695 true) 14 w630s.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c630s1 : ((c630 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y695 f695 w630s.S0) [] (c630 true) (c695 true)) = true := by decide +kernel
theorem l630s1 : (laneL y695 f695).all (entryOk 200 radix8Schedule 8 (laneL y630 f630) (ghS 200)
    (laneσ y695 f695 w630s.S0) twS (fun _ => true)) = true := by decide +kernel
theorem e695s0 : edgeOkF 18 (laneσ y776 f776 w695s.S0) (c695 true) (c776 true) 14 w695s.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c695s0 : ((c695 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y776 f776 w695s.S0) [] (c695 true) (c776 true)) = true := by decide +kernel
theorem l695s0 : (laneL y776 f776).all (entryOk 200 radix8Schedule 8 (laneL y695 f695) (ghS 200)
    (laneσ y776 f776 w695s.S0) twS (fun _ => true)) = true := by decide +kernel
theorem e770s0 : edgeOkF 18 (laneσ y776 f776 w770s.S0) (c770 true) (c776 true) 14 w770s.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c770s0 : ((c770 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y776 f776 w770s.S0) [] (c770 true) (c776 true)) = true := by decide +kernel
theorem l770s0 : (laneL y776 f776).all (entryOk 200 radix8Schedule 8 (laneL y770 f770) (ghS 200)
    (laneσ y776 f776 w770s.S0) twS (fz 1 false)) = true := by decide +kernel

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- The cuts a lane's first stage reaches, below the measure `M`. -/
def After569 (k S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (M : Nat) (st : MachineState) :
    Prop :=
  (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (c695 s) (PSt y695 f695 [] S a m0 s) g st ∧
      μLane 5 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (c770 s) (PSt y770 f770 [1] S a m0 s) g st ∧
      μLane 5 a g < M)

/-- A twiddle `a` the code finds zero. -/
theorem a_zero (h : OctPre S a m0) {g : Nat → BitVec 64} {d : MachineData} (hP : PS S a m0 g d)
    {E : Env} (hE : E.vars = g) {x : Bool} (hx : x = true)
    (c : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 31) (g 31)) (BitVec.ofNat 64 0) = x) :
    ∀ k ∈ [1], a.tws.getD k 0 = 0 := fun k hk => by
  rw [List.mem_singleton] at hk
  subst hk hx
  exact tw_zero (twS_val h hP hE 1 (by decide))
    (show E.vars 31 = 0 by rw [hE]; exact (and_zero _ c).mpr rfl)

set_option maxHeartbeats 1000000 in
/-- **The first stage**, by `t0`: skipped, on to the second stage's first pairs or past them when `a`
is zero; or multiplied, halfway. -/
theorem c569_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c569 s) (PSt y569 f569 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => After569 k S a m0 s (μLane 3 a g) st' ∨
      ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c630 s) (PSt y630 f630 [] S a m0 s) g' st' ∧
        μLane 4 a g' < μLane 3 a g) st := by
  obtain ⟨hP, -, i, hi, c, hc, hL, hsl, hch, hrows, hln⟩ := hA.p
  cases s with
  | false =>
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w569n ⟨trivial, trivial, trivial, trivial⟩ ?_
    exact ⟨fun st' ⟨hm, ⟨c0, c1, _⟩, hpc⟩ => .done _ (.inl (.inl (lane_leaf (YB := y695) (FB := f695) (zB := []) (kA := 3) (kB := 5)
        (Sy := w569n.S0) (A := c569 false) (B := c695 false) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (fun _ h => nomatch h) hm hpc e569n0 c569n0
        (hz_of h hP (E := (c569 false).envAt k g st.data) (k0 := 0) rfl (by decide)
          ((and_zero _ c1).mpr rfl))
        l569n0 rfl rfl rfl rfl rfl (by decide) (by decide)))),
      fun st' ⟨hm, ⟨c0, c1, _⟩, hpc⟩ => .done _ (.inl (.inr (lane_leaf (YB := y770) (FB := f770) (zB := [1]) (kA := 3) (kB := 5)
        (Sy := w569n.S0) (A := c569 false) (B := c770 false) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (a_zero h hP (E := (c569 false).envAt k g st.data) rfl rfl (not_false c0)) hm hpc e569n1 c569n1
        (hz_of h hP (E := (c569 false).envAt k g st.data) (k0 := 0) rfl (by decide)
          ((and_zero _ c1).mpr rfl))
        l569n1 rfl rfl rfl rfl rfl (by decide) (by decide)))),
      fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (.inr (lane_leaf (YB := y630) (FB := f630) (zB := []) (kA := 3) (kB := 4)
        (Sy := w569n.S1) (A := c569 false) (B := c630 false) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (fun _ h => nomatch h) hm hpc e569n2 c569n2
        hz_mul
        l569n2 rfl rfl rfl rfl rfl (by decide) (by decide))), trivial⟩
  | true =>
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w569s ⟨trivial, trivial, trivial, trivial⟩ ?_
    exact ⟨fun st' ⟨hm, ⟨c0, c1, _⟩, hpc⟩ => .done _ (.inl (.inl (lane_leaf (YB := y695) (FB := f695) (zB := []) (kA := 3) (kB := 5)
        (Sy := w569s.S0) (A := c569 true) (B := c695 true) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (fun _ h => nomatch h) hm hpc e569s0 c569s0
        (hz_of h hP (E := (c569 true).envAt k g st.data) (k0 := 0) rfl (by decide)
          ((and_zero _ c1).mpr rfl))
        l569s0 rfl rfl rfl rfl rfl (by decide) (by decide)))),
      fun st' ⟨hm, ⟨c0, c1, _⟩, hpc⟩ => .done _ (.inl (.inr (lane_leaf (YB := y770) (FB := f770) (zB := [1]) (kA := 3) (kB := 5)
        (Sy := w569s.S0) (A := c569 true) (B := c770 true) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (a_zero h hP (E := (c569 true).envAt k g st.data) rfl rfl (not_false c0)) hm hpc e569s1 c569s1
        (hz_of h hP (E := (c569 true).envAt k g st.data) (k0 := 0) rfl (by decide)
          ((and_zero _ c1).mpr rfl))
        l569s1 rfl rfl rfl rfl rfl (by decide) (by decide)))),
      fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (.inr (lane_leaf (YB := y630) (FB := f630) (zB := []) (kA := 3) (kB := 4)
        (Sy := w569s.S1) (A := c569 true) (B := c630 true) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (fun _ h => nomatch h) hm hpc e569s2 c569s2
        hz_mul
        l569s2 rfl rfl rfl rfl rfl (by decide) (by decide))), trivial⟩

set_option maxHeartbeats 1000000 in
/-- **The first stage's second half**, multiplied: on to the second stage's first pairs, or past
them when `a` is zero. -/
theorem c630_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c630 s) (PSt y630 f630 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (After569 k S a m0 s (μLane 4 a g)) st := by
  obtain ⟨hP, -, i, hi, c, hc, hL, hsl, hch, hrows, hln⟩ := hA.p
  have hzm : ∀ k, (fun _ => true) k = false → a.tws.getD k 0 = 0 := fun _ h => absurd h (by simp)
  cases s with
  | false =>
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w630n ⟨trivial, trivial, trivial⟩ ?_
    exact ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (.inr (lane_leaf (YB := y770) (FB := f770) (zB := [1]) (kA := 4) (kB := 5)
        (Sy := w630n.S0) (A := c630 false) (B := c770 false) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (a_zero h hP (E := (c630 false).envAt k g st.data) rfl rfl c0) hm hpc e630n0 c630n0
        hzm
        l630n0 rfl rfl rfl rfl rfl (by decide) (by decide))),
      fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (.inl (lane_leaf (YB := y695) (FB := f695) (zB := []) (kA := 4) (kB := 5)
        (Sy := w630n.S0) (A := c630 false) (B := c695 false) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (fun _ h => nomatch h) hm hpc e630n1 c630n1
        hzm
        l630n1 rfl rfl rfl rfl rfl (by decide) (by decide))), trivial⟩
  | true =>
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w630s ⟨trivial, trivial, trivial⟩ ?_
    exact ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (.inr (lane_leaf (YB := y770) (FB := f770) (zB := [1]) (kA := 4) (kB := 5)
        (Sy := w630s.S0) (A := c630 true) (B := c770 true) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (a_zero h hP (E := (c630 true).envAt k g st.data) rfl rfl c0) hm hpc e630s0 c630s0
        hzm
        l630s0 rfl rfl rfl rfl rfl (by decide) (by decide))),
      fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (.inl (lane_leaf (YB := y695) (FB := f695) (zB := []) (kA := 4) (kB := 5)
        (Sy := w630s.S0) (A := c630 true) (B := c695 true) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (fun _ h => nomatch h) hm hpc e630s1 c630s1
        hzm
        l630s1 rfl rfl rfl rfl rfl (by decide) (by decide))), trivial⟩

set_option maxHeartbeats 1000000 in
/-- **The second stage's first pairs, multiplied.** -/
theorem c695_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c695 s) (PSt y695 f695 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c776 s)
      (PSt y776 f776 [] S a m0 s) g' st' ∧ μLane 6 a g' < μLane 5 a g) st := by
  obtain ⟨hP, hzA, i, hi, c, hc, hL, hsl, hch, hrows, hln⟩ := hA.p
  have hzm : ∀ k, (fun _ => true) k = false → a.tws.getD k 0 = 0 := fun _ h => absurd h (by simp)
  cases s with
  | false =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w695n ⟨trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (lane_leaf (YB := y776) (FB := f776) (zB := []) (kA := 5) (kB := 6)
        (Sy := w695n.S0) (A := c695 false) (B := c776 false) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (fun _ h => nomatch h) hm hpc e695n0 c695n0
        hzm
        l695n0 rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩
  | true =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w695s ⟨trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (lane_leaf (YB := y776) (FB := f776) (zB := []) (kA := 5) (kB := 6)
        (Sy := w695s.S0) (A := c695 true) (B := c776 true) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (fun _ h => nomatch h) hm hpc e695s0 c695s0
        hzm
        l695s0 rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩

set_option maxHeartbeats 1000000 in
/-- **The second stage's first pairs, `a` zero.** -/
theorem c770_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c770 s) (PSt y770 f770 [1] S a m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c776 s)
      (PSt y776 f776 [] S a m0 s) g' st' ∧ μLane 6 a g' < μLane 5 a g) st := by
  obtain ⟨hP, hzA, i, hi, c, hc, hL, hsl, hch, hrows, hln⟩ := hA.p
  have hz : ∀ k, fz 1 false k = false → a.tws.getD k 0 = 0 := fun k hk => by
    simp only [fz, Bool.false_or, bne_eq_false_iff_eq] at hk
    rw [hk]
    exact hzA 1 (by simp)
  cases s with
  | false =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w770n ⟨trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (lane_leaf (YB := y776) (FB := f776) (zB := []) (kA := 5) (kB := 6)
        (Sy := w770n.S0) (A := c770 false) (B := c776 false) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (fun _ h => nomatch h) hm hpc e770n0 c770n0
        hz
        l770n0 rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩
  | true =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w770s ⟨trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (lane_leaf (YB := y776) (FB := f776) (zB := []) (kA := 5) (kB := 6)
        (Sy := w770s.S0) (A := c770 true) (B := c776 true) h hS hA rfl hP hi hc hL hsl hch hrows
        hln.at (fun _ h => nomatch h) hm hpc e770s0 c770s0
        hz
        l770s0 rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
