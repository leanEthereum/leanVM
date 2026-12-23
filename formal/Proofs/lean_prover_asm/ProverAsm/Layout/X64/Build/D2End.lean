module

public import ProverAsm.Layout.X64.Build.D2Pre
public import ProverAsm.Layout.X64.Build.D2Walks
public import ProverAsm.Layout.X64.Build.S2Step

/-!
# The pad tail's dispatch (D2): its end, renamed to S3's start

D2 ends at `c1552` (directive 1552) with S2's ghosts; S3 starts at `c3` (the same directive) with its own: `q`'s
buffer is ghost 95 in S2 and 67 in S3, its length 94 and 68, `taus[KECCAK] & 63` 93 and 62, `2^{taus[KECCAK]}` 96
and 63, the memory's log-size 100 and 69 (`σR`); `c1552`'s placements' count, the literal `210`, is S3's ghost 41 (`c1552V`). `c1552_c3` is the edge
from `c1552` to `c3` at the same state, its ghosts `σR`: what D2 leaves (`XD2`, `q`'s rest zeroed, `zeroTail`) is `split_stack`'s result on `bufs0`
(`WinsS3`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Win committedLen carve placedOrder zeroTail splitStack)

@[expose] public section

/-! ## The facts -/

section
variable [Kraken.Labels]

/-- **What D2 leaves at `c1552`**: `X1038`'s but `q`'s rest, zeroed (`zeroTail`). -/
def XD2 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  ∃ wins placed, committedLen a.stackLayout.mu a.stackLayout.nLanes = some (g 94).toNat ∧
    carve (g 94).toNat (placedOrder a.stackLayout.placements)
      (Array.replicate a.stackLayout.placements.length Win.empty) 0 = some (wins, placed) ∧ g 41 = 210#64 ∧
    S2Bufs σs T sc m0 a (Function.update g 67 (g 95)) (zeroTail (bufs0 (g 94).toNat (stepsOf a)) placed) wins σ d ∧
    Blocks3 σs T sc m0 g σ d ∧ GBuf g d

/-- `S2Bufs` reads ghosts 67, 98, 99 and 173 alone. -/
theorem S2Bufs.congr {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {a : BuildArgs}
    {g g' : Nat → BitVec 64} {b : ProverAsm.Model.Witness.Columns.Bufs} {wins : Array Win} {σ : RtState}
    {d : MachineData} (h : S2Bufs σs T sc m0 a g b wins σ d) (h67 : g' 67 = g 67) (h98 : g' 98 = g 98)
    (h99 : g' 99 = g 99) (h173 : g' 173 = g 173) : S2Bufs σs T sc m0 a g' b wins σ d := by
  unfold S2Bufs at h ⊢
  rw [h67, h98, h99, h173]
  exact h

/-- `Blocks3` reads ghosts 98, 99 and 173 alone. -/
theorem Blocks3.congr {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {g g' : Nat → BitVec 64}
    {σ : RtState} {d : MachineData} (h : Blocks3 σs T sc m0 g σ d) (h98 : g' 98 = g 98) (h99 : g' 99 = g 99)
    (h173 : g' 173 = g 173) : Blocks3 σs T sc m0 g' σ d := by
  unfold Blocks3 at h ⊢
  rw [h98, h99, h173]
  exact h

end

section
variable [Host]

/-- **S3's facts at its start with `split_stack`'s result** (`WinsS3`) and `g_powers`' buffer (`GBuf`). -/
abbrev P3W (R : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P3X R (fun σ d => WinsS3 σs T sc m0 a g σ d ∧ GBuf g d) σs T sc pool wp k tb it m0 g d

variable {R R' : RtState → MachineData → Prop} {σs : RtState} {T : Nat} {pool wp : BitVec 64} {k : Nat}
  {tb it : BitVec 64} {m0 : MachineData} {g g' : Nat → BitVec 64} {d : MachineData}

/-- **`PR` in other ghosts** that keep those below `62` and from `83` to `87`: `PR` reads no other. -/
theorem PR.congrLow (hP : PR R σs T pool wp k tb it m0 g d) (he : ∀ j < 62, g' j = g j)
    (he' : ∀ j, 83 ≤ j → j < 88 → g' j = g j) (hr : ∀ σ, R σ d → R' σ d) : PR R' σs T pool wp k tb it m0 g' d := by
  obtain ⟨⟨⟨⟨hdf0, h18, h19, h56, hσ, h26⟩, σ, hrσ, hbuf⟩, h23⟩, h83, h86, hT, h87⟩ := hP
  refine ⟨⟨⟨⟨hdf0, by rw [he 18 (by omega)]; exact h18, by rw [he 19 (by omega)]; exact h19,
    by rw [he 56 (by omega)]; exact h56, fun j h1 h2 => by rw [he j (by omega)]; exact hσ j h1 h2,
    by rw [he 26 (by omega)]; exact h26⟩, σ, hr σ hrσ, ?_⟩, by rw [he 23 (by omega)]; exact h23⟩,
    by rw [he' 83 (by omega) (by omega)]; exact h83, by rw [he' 86 (by omega) (by omega)]; exact h86,
    by rw [he' 84 (by omega) (by omega), he' 85 (by omega) (by omega)]; exact hT,
    by rw [he' 87 (by omega) (by omega)]; exact h87⟩
  rw [he 22 (by omega), he 26 (by omega)]
  exact hbuf

end

/-! ## The edge -/

/-- S3's ghosts at `c1552`, as S2 names them: `taus[KECCAK] & 63`, `2^{taus[KECCAK]}`, `q`'s buffer and length, the
memory's log-size. -/
def σR : List (Nat × Sym) := [(62, .var 93), (63, .var 96), (67, .var 95), (68, .var 94), (69, .var 100)]

/-- The placements' count's word `576(%rsp)`, the literal `210` at `c1552`, as ghost 41 (S3's). -/
def unsub41 (w : Write) : Write := if w.r == 0 && w.off == 576 then { w with v := .var 41 } else w

/-- `c1552` with the placements' count ghost 41. -/
def c1552V : Cut2 := { c1552 with words := c1552.words.map unsub41 }

/-- **The edge from `c1552V` to `c3` at the same state** (no walk: `c1552V`'s own state), its ranges covered. -/
theorem c1552_c3_ok : edgeOk2 σR c1552V c3 rs3.length c1552V.S [] = true ∧
    c1552V.dirty.all (covered σR [] c1552V c3) = true := by
  decide +kernel

/-- `c1552`'s word `576(%rsp)` is the literal `210`. -/
theorem c1552_576 : ∀ w ∈ c1552.words, w.r == 0 && w.off == 576 → w.v = .lit 210 := by
  decide +kernel

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **At `c1552` with ghost 41 `210`** is at `c1552V`. -/
theorem at2_c1552V (hA : At2 k m0 fsz Out H c1552 P g st) (h41 : g 41 = 210#64) :
    At2 k m0 fsz Out H c1552V P g st :=
  { hA with
    m := { hA.m with
      known := fun w hw i hi => by
        obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
        by_cases hc : (w0.r == 0 && w0.off == 576) = true
        · have e : unsub41 w0 = { w0 with v := .var 41 } := by simp only [unsub41, hc, ↓reduceIte]
          rw [e] at hi ⊢
          have := hA.m.known w0 hw0 i hi
          rw [c1552_576 w0 hw0 hc] at this
          refine this.trans ?_
          show some (Sym.byteOf (BitVec.ofNat 64 210) i) = some (Sym.byteOf (g 41) i)
          rw [h41]
        · have e : unsub41 w0 = w0 := by simp only [unsub41, hc, Bool.false_eq_true, ↓reduceIte]
          rw [e] at hi ⊢
          exact hA.m.known w0 hw0 i hi } }

end

/-- `split_stack`'s result on `bufs0`, from `carve`'s windows and the zeroed rest. -/
theorem splitStack_bufs0 {qLen steps placed : Nat} {pl : List (Option LeanVM.Protocol.Verifier.Placement)}
    {wins : Array Win} (hc : carve qLen (placedOrder pl) (Array.replicate pl.length Win.empty) 0 = some (wins, placed)) :
    splitStack (bufs0 qLen steps) pl = some (zeroTail (bufs0 qLen steps) placed, wins) := by
  have hq : (bufs0 qLen steps).q.size = qLen := by simp [bufs0]
  unfold splitStack
  rw [hq, hc]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- **From D2's end to S3's start** (`c1552` to `c3`, the same directive and state): S3's ghosts are S2's
(`σR`), `split_stack`'s result on `bufs0` (`WinsS3`) what D2 leaves (`XD2`). -/
theorem c1552_c3 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c1552
      (PA R (XD2 σs T sc m0 a) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c3
      (P3W R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0 a) g st := by
  have h41 : g 41 = 210#64 := by
    obtain ⟨⟨⟨-, σ, ⟨-, -, -, -, -, h41, -⟩, -⟩, -⟩, -⟩ := hA.p
    exact h41
  replace hA := at2_c1552V hA h41
  obtain ⟨hok, hcov⟩ := c1552_c3_ok
  set g' := gOf σR (c1552V.envAt k g st.data) with hg'
  have he : ∀ j, j ≠ 62 → j ≠ 63 → j ≠ 67 → j ≠ 68 → j ≠ 69 → g' j = g j := fun j h1 h2 h3 h4 h5 => by
    have e : σR.lookup j = none := by
      simp only [σR, List.lookup, show (j == 62) = false from beq_false_of_ne h1,
        show (j == 63) = false from beq_false_of_ne h2, show (j == 67) = false from beq_false_of_ne h3,
        show (j == 68) = false from beq_false_of_ne h4, show (j == 69) = false from beq_false_of_ne h5]
    simp only [hg', gOf, sv, e, Option.getD_none]
    rfl
  have h87 : g 87 = addrOf ".LCPI325_0" := hA.p.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := by
    have e := hA.m.aliases (.label ".LCPI325_1") (rD + 2) 0 rfl
    rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at e
    exact e.symm
  have h87' : g' 87 = addrOf ".LCPI325_0" := (he 87 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h87
  refine ⟨g', At2.next (B := c3) (σ := σR) (p := rs3.length) (lim := []) (H' := fun _ _ => False)
    (P' := P3W R σs T sc pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0 a) hA hA.m hA.pc hok
    (fresh2_none (Nat.le_refl _)) ?_
    (boundsD_at h hA (B := c3) rfl rfl rfl (he 17 (by omega) (by omega) (by omega) (by omega) (by omega)) h87' _)
    (fun q hq => .inl (hq.elim (fun hq => covered_all (fun _ _ => rfl) hcov (by rw [List.append_nil] at hq; exact hq)) False.elim)) ?_⟩
  · intro q hq
    simp only [c3, aliasD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl) | rfl | rfl
    · exact hA.m.aliases (.var 83) rPool 0 rfl
    · exact hA.m.aliases (.label ".LCPI325_0") rLcpi0 0 rfl
    · exact hA.m.aliases inTaskS 4 0 rfl
    · exact hA.m.aliases (.label ".LCPI325_1") (rD + 2) 0 rfl
    · dsimp only
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      rfl
  · have h98 := he 98 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h99 := he 99 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h173 := he 173 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h67 : g' 67 = Function.update g 67 (g 95) 67 := by
      rw [Function.update_self]
      rfl
    have h68 : (g' 68).toNat = (g 94).toNat := rfl
    have hX : ∀ σ, R σ st.data ∧ XD2 σs T sc m0 a g σ st.data →
        R σ st.data ∧ Blocks3 σs T sc m0 g' σ st.data ∧ (WinsS3 σs T sc m0 a g' σ st.data ∧ GBuf g' st.data) := by
      rintro σ ⟨hr, wins, placed, hcl, hcv, -, hbufs, hb3, hG⟩
      refine ⟨hr, hb3.congr h98 h99 h173, ⟨(g 94).toNat, _, wins, hcl, h68, splitStack_bufs0 hcv,
        hbufs.congr h67 (h98.trans (Function.update_of_ne (by omega) _ _).symm)
          (h99.trans (Function.update_of_ne (by omega) _ _).symm)
          (h173.trans (Function.update_of_ne (by omega) _ _).symm)⟩, ?_⟩
      unfold GBuf
      rw [he 22 (by omega) (by omega) (by omega) (by omega) (by omega),
        he 26 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hG
    exact ⟨PR.congrLow hA.p (fun j hj => he j (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun j h1 h2 => he j (by omega) (by omega) (by omega) (by omega) (by omega)) hX,
      (he 165 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h165⟩

end

end

end ProverAsm.Layout.X64.Build
