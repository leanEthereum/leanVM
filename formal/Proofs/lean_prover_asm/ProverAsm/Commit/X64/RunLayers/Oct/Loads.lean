module

public import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: eight lanes' loads and first stage (`c492`, `c540`, `c515`)

`w492`'s leaves: ten panics (`chunks_exact`'s bounds), the loads from the block (`c540`) or from the
source (`c515`). Either loads the eight rows' chunks and goes on to the first stage's test `c569`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk w492n := run code (jumpTable code) cuts (c492 false).i (c492 false).S
sym_walk w492s := run code (jumpTable code) cuts (c492 true).i (c492 true).S
sym_walk w540 := run code (jumpTable code) cuts c540.i c540.S
sym_walk w515 := run code (jumpTable code) cuts c515.i c515.S

/-- The edge to the loads: the block's rows' chunks at lane `c`. -/
def σ540 : List (Nat × Sym) := (List.range 8).map fun j => (94 + j, a8 (60 + j))

/-- With a source, also the source's rows' chunks. -/
def σ515 : List (Nat × Sym) :=
  σ540 ++ (102, a8 59) :: (List.range 7).map fun j => (103 + j, a8 (79 + j))

theorem sv515 : ∀ j < 7, sv σ515 (102 + (j + 1)) = a8 (79 + j) := by decide

theorem e492n : edgeOkF 18 σ540 (c492 false) c540 14 w492n.S1 [] = true := by decide +kernel
theorem e492s : edgeOkF 18 σ515 (c492 true) c515 14 w492s.S2 [] = true := by decide +kernel
theorem c492n : ((c492 false).dirty ++ []).all (covered σ540 [] (c492 false) c540) = true := by
  decide
theorem c492s : ((c492 true).dirty ++ []).all (covered σ515 [] (c492 true) c515) = true := by
  decide

theorem e540 : edgeOkF 18 (laneσ y569 f569 w540.S0) c540 (c569 false) 14 w540.S0 [(4, 0, 1384)] =
    true := by decide +kernel
theorem c540c : (c540.dirty ++ [(4, 0, 1384)]).all (covered (laneσ y569 f569 w540.S0) [] c540
    (c569 false)) = true := by decide +kernel
theorem l540 : (laneL y569 f569).all (entryOk 200 radix8Schedule 8 inL (ldS 14)
    (laneσ y569 f569 w540.S0) twS fun _ => true) = true := by decide +kernel
theorem e515 : edgeOkF 18 (laneσ y569 f569 w515.S0) c515 (c569 true) 14 w515.S0 [(4, 0, 1384)] =
    true := by decide +kernel
theorem c515c : (c515.dirty ++ [(4, 0, 1384)]).all (covered (laneσ y569 f569 w515.S0) [] c515
    (c569 true)) = true := by decide +kernel
theorem l515 : (laneL y569 f569).all (entryOk 200 radix8Schedule 8 inL (ldS 22)
    (laneσ y569 f569 w515.S0) twS fun _ => true) = true := by decide +kernel

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- The cuts `c492`'s walk reaches, below the measure `M`. -/
def After492 (k S : Nat) (a : OctArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c540 (P540 S a m0 false) g st ∧ μLane 2 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c515 (P540 S a m0 true) g st ∧ μLane 2 a g < M)

set_option maxHeartbeats 1000000 in
/-- **The inner loop's head**: the rows' chunks at lane `c`, before the loads. -/
theorem c492_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c492 s) (P492 S a m0 s) g st) :
    Eventually (step1 Host.exe) (After492 k S a m0 (μLane 1 a g)) st := by
  obtain ⟨hPS, i, hi, c, hc, hL, hsl, hrows⟩ := hA.p
  have hb0 : OctBase S a m0 st.data := hPS.1.1.1.1.1.1
  have hG : G11 a m0 g := hPS.1.1.1.1.1.2
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hR := su_R h (B := (c492 s).toCut) rfl hA.fixed hG (g' := g) fun _ _ => rfl
  let E := (c492 s).envAt k g st.data
  have hR4 : E.regions[4]? = some (fBase 1384 m0, 1384) := by
    show ((c492 s).regions g)[4]? = _
    rw [hR]
    rfl
  have h76 : E.vars 76 = BitVec.ofNat 64 c := hL.2.2.1
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (After492 k S a m0 (μLane 1 a g)) st' :=
    fun hw hl _ _ hm hpc hrsp => (su_stop hp hA hR4 hm hw hl hpc hrsp).mono fun _ h => .inl (.inr h)
  -- the leaf into the loads, `σ` the chunks' ghosts from `94` on
  have leaf : ∀ {σ : List (Nat × Sym)} {B : Cut2} {Sy : SState} {st' : MachineState}
      {Q : (Nat → BitVec 64) → MachineData → Prop}, (∀ q ∈ σ, 94 ≤ q.1) →
      (∀ j < 8, sv σ (94 + j) = a8 (60 + j)) → Match E Sy st'.data →
      st'.pc = Host.addrOf (k + B.i) → edgeOkF 18 σ (c492 s) B 14 Sy [] = true →
      ((c492 s).dirty ++ []).all (covered σ [] (c492 s) B) = true → B.rs = rs14 ++ chX s →
      B.bounds = bnds → B.aliases = cellAl ++ chAl s → B.born = (List.range 8).map (14 + ·) →
      B.ro = chRo s → (s = true → SrcG a (gOf σ E) i c) →
      (∀ g', PS S a m0 g' st'.data → LaneG a g' s i c → SrcLane a g' i c → ChunkG a g' i c →
        (s = true → SrcG a g' i c) → a.shape.Rows m0.dmem st'.data.dmem i c → g' 57 = g 57 →
        g' 76 = g 76 → Q g' st'.data) →
      ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' :=
    fun {σ B Sy st' Q} hσ hsv hm hpc hok hcov hBrs hBbd hBal hBborn hBro hsg hQ => by
    have hlo : ∀ j < 94, gOf σ E j = g j := fun j hj => gOf_below hj hσ
    have hL' : LaneG a (gOf σ E) s i c := hL.of_low hlo
    have hch : ChunkG a (gOf σ E) i c := fun j hj => by
      show (sv σ (94 + j)).eval E = _
      rw [hsv j hj]
      exact a8_eval (hL.2.1 j hj) h76
    exact to_ch h hS hA hb0 hG hm hpc hok (fun x hx => (not_inLim_nil hx).elim)
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx)) s hBrs hBbd hBal hBborn hBro
      (fun j hj => hlo j (by omega)) hi hc hL' (hsl.of_low hlo) hch hsg fun hb' =>
        hQ _ (hPS.of_low (fun x hx => hlo x (by omega)) hb') hL' (hsl.of_low hlo) hch hsg
          (rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) (fun x hx => (not_inLim_nil hx).elim) hrows)
          (hlo 57 (by omega)) (hlo 76 (by omega))
  have hlt : ∀ g' : Nat → BitVec 64, g' 57 = g 57 → g' 76 = g 76 → μLane 2 a g' < μLane 1 a g :=
    fun g' e57 e76 => μLane_lt e57 h76 (e76.trans h76) hnw (by omega) (by omega) (by decide) (by omega)
  have hP540 : ∀ g' (d : MachineData), PS S a m0 g' d → LaneG a g' s i c → SrcLane a g' i c →
      ChunkG a g' i c → (s = true → SrcG a g' i c) → a.shape.Rows m0.dmem d.dmem i c →
      P540 S a m0 s g' d :=
    fun g' d hP hL hsl hch hsg hr => ⟨hP, i, hi, c, hc, hL, hsl, hch, hsg, hr⟩
  cases s with
  | false =>
    have hs := hL.src_none
    have h59 : g 59 = 0 := by
      have := hL.2.2.2
      rw [hs] at this
      exact this.2.1
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w492n
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial⟩ ?_
    refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP2955 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => .done _ (.inr (.inl (Lone.At2.split (leaf (by decide) (by decide) hm hpc
        e492n c492n rfl rfl rfl rfl rfl (fun h => nomatch h) fun g' hP hL' hsl' hch hsg hr e57 e76 =>
          ⟨hP540 g' _ hP hL' hsl' hch hsg hr, hlt g' e57 e76⟩)))),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, hc', hpc⟩ => ?_, trivial⟩
    obtain ⟨-, -, -, -, -, -, -, -, c59, -⟩ := hc'
    exact absurd ((and_zero _ c59).mp h59) (by simp)
  | true =>
    obtain ⟨p, len, hs, h59⟩ := hL.src_some
    have hn0 : 0 < a.n := by omega
    have hsrj : ∀ j < 7, g (79 + j) = a.shape.srow p (j + 1) i := by
      have := hL.2.2.2
      rw [hs] at this
      exact fun j hj => (this.2.2.2 j hj).1
    have hsrc : ∀ j < 8, gOf σ515 E (102 + j) = a.shape.srow p j i + BitVec.ofNat 64 (8 * c) :=
      fun j hj => by
      show (sv σ515 (102 + j)).eval E = _
      rcases j with _ | j
      · rw [show sv σ515 (102 + 0) = a8 59 from rfl]
        exact a8_eval h59 h76
      · rw [sv515 j (by omega)]
        exact a8_eval (hsrj j (by omega)) h76
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w492s
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial⟩ ?_
    refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP2955 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, hc', hpc⟩ => ?_,
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => hstop wP2950 (by simp [stopEntries]) hm hpc (by decide),
      fun st' ⟨hm, _, hpc⟩ => .done _ (.inr (.inr (Lone.At2.split (leaf (by decide) (by decide) hm hpc
        e492s c492s rfl rfl rfl rfl rfl (fun _ => ⟨p, len, hs, hsrc⟩)
        fun g' hP hL' hsl' hch hsg hr e57 e76 =>
          ⟨hP540 g' _ hP hL' hsl' hch hsg hr, hlt g' e57 e76⟩)))),
      trivial⟩
    · obtain ⟨c59, -⟩ := hc'
      exact absurd (h59.symm.trans ((and_zero _ c59).mpr rfl))
        (srow_ne h hs (by simpa using hi) (by simp) (by simpa using hn0))

set_option maxHeartbeats 1000000 in
/-- **The loads from the block**: the rows' chunks at lane `c`, on to the first stage's test. -/
theorem c540_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) c540 (P540 S a m0 false) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c569 false)
      (PSt y569 f569 [] S a m0 false) g' st' ∧ μLane 3 a g' < μLane 2 a g) st := by
  obtain ⟨hP, i, hi, c, hc, hL, hsl, hch, hsg, hrows⟩ := hA.p
  have hLA := ld_lanes_blk (k := k) (A := c540) rfl hL.src_none hi hc hch hrows
  exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w540 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (lane_leaf (YB := y569) (FB := f569) (zB := []) (kA := 2)
      (kB := 3) (Sy := w540.S0) (A := c540) (B := c569 false) h hS hA rfl hP hi hc hL hsl hch hrows hLA
      (fun _ h => nomatch h) hm hpc e540 c540c (fun _ h => absurd h (by simp)) l540 rfl rfl rfl rfl rfl
      (by decide) (by decide)), trivial⟩

set_option maxHeartbeats 1000000 in
/-- **The loads from the source**: the rows' chunks at lane `c`, on to the first stage's test. -/
theorem c515_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) c515 (P540 S a m0 true) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c569 true)
      (PSt y569 f569 [] S a m0 true) g' st' ∧ μLane 3 a g' < μLane 2 a g) st := by
  obtain ⟨hP, i, hi, c, hc, hL, hsl, hch, hsg, hrows⟩ := hA.p
  have hLA := ld_lanes_src h hS hA rfl rfl hP.1.1.1.1.1.2 hi hc hch (hsg rfl)
  exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w515 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (lane_leaf (YB := y569) (FB := f569) (zB := []) (kA := 2)
      (kB := 3) (Sy := w515.S0) (A := c515) (B := c569 true) h hS hA rfl hP hi hc hL hsl hch hrows hLA
      (fun _ h => nomatch h) hm hpc e515 c515c (fun _ h => absurd h (by simp)) l515 rfl rfl rfl rfl rfl
      (by decide) (by decide)), trivial⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
