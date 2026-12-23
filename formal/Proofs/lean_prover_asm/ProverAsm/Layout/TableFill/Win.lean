module

public import ProverAsm.Layout.TableFill.Facts
public import ProverAsm.Layout.FillJob.Block.Buf

/-!
# The windows' checks: one edge between two windows' tests

From the head on, the fill tests each window (`FillCtx::runs`, `crates/prover/lean_vm_core/src/tables.rs`): its
length zero or not, and a nonempty one against the height (`assert_eq!`, tables.rs:165). The cuts between the tests
have the head's regions and aliases (`rsH`, `aliasH`); the ghosts name window `j`'s tag (`30 + j`, `1` for a nonempty
window), its address (`50 + j`) and its length (`70 + j`), the height (`60`). `WinsP` states their meaning: the windows
before `j` tested, window `j`'s length read and its test taken (`WinNext`).

`win_edge`: a walk's leaf from window `j`'s test to window `j + 1`'s (or to the checks' end) gives the next cut with
window `j` done, from the edge's check, the ghosts' values (`σ`) and the leaf's conditions. The bytes the fill reads
are as at the entry up to the dispatch (`reads_eq`), so the walks' loads of the context and the windows' slices are
`TableFillPre`'s words.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Bus.X64.LayoutTables (bytes_of_usizeAt load_of_bytes)

@[expose] public section

/-- Window `j` of the call: its address and its length (past the last, empty). -/
def Call.win (c : Call) (j : Nat) : BitVec 64 × Nat := c.a.windows.getD j (0, 0)

/-- **The windows' ghosts**: window `j`'s tag `t + j`, its address `a + j`, its length `l + j`; the height `h`. -/
structure Gh where
  t : Nat
  a : Nat
  l : Nat
  h : Nat

/-- The ghosts of windows `0` to `n` apart, none of the head's (below `26`). -/
def Gh.Ok (G : Gh) (n : Nat) : Prop :=
  26 ≤ G.t ∧ 26 ≤ G.a ∧ 26 ≤ G.l ∧ 26 ≤ G.h ∧ ∀ i ≤ n, ∀ i' ≤ n, G.t + i ≠ G.a + i' ∧ G.t + i ≠ G.l + i' ∧
    G.a + i ≠ G.l + i' ∧ G.h ≠ G.t + i ∧ G.h ≠ G.a + i ∧ G.h ≠ G.l + i

instance (G : Gh) (n : Nat) : Decidable (G.Ok n) := by unfold Gh.Ok; infer_instance

/-- **Window `j` tested**: its tag `1` for a nonempty window, which is then of the height, its address in its ghost. -/
def WinDone (G : Gh) (c : Call) (g : Nat → BitVec 64) (j : Nat) : Prop :=
  g (G.t + j) = (if (c.win j).2 = 0 then 0#64 else 1#64) ∧
    ((c.win j).2 ≠ 0 → g (G.a + j) = (c.win j).1 ∧ (c.win j).2 = c.a.height)

/-- **Window `j`'s length read**, its test taken: nonempty (`ne`) or empty. -/
def WinNext (G : Gh) (c : Call) (g : Nat → BitVec 64) (j : Nat) (ne : Bool) : Prop :=
  g (G.l + j) = BitVec.ofNat 64 (c.win j).2 ∧ (ne = true ↔ (c.win j).2 ≠ 0)

/-- **The windows' checks' invariant**: the height in its ghost, the windows before `j` tested, window `j`'s test
taken (`nx`) or, at the checks' end, none. -/
def WinsP (G : Gh) (c : Call) (j : Nat) (nx : Option Bool) (g : Nat → BitVec 64) : Prop :=
  g G.h = BitVec.ofNat 64 c.a.height ∧ (∀ i < j, WinDone G c g i) ∧ ∀ ne, nx = some ne → WinNext G c g j ne

/-- Whether a window's length is zero: `len & len == 0` on the windows' slices' word `16 j + 8`. -/
def cmpZ (j : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 2 (16 * j + 8) 8) (.load 2 (16 * j + 8) 8)) (.lit 0)

/-- Whether window `j`'s length is the height. -/
def cmpH (G : Gh) (j : Nat) : SBool := .cmp .eq .W64 (.var (G.l + j)) (.var G.h)

/-! ## The ghosts' meaning across an edge -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem ofNat_inj64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

omit [Kraken.Labels] in
/-- `WinDone` depends on window `j`'s two ghosts only. -/
theorem WinDone.congr {G : Gh} {c : Call} {g g' : Nat → BitVec 64} {j : Nat} (h : WinDone G c g j)
    (ht : g' (G.t + j) = g (G.t + j)) (ha : g' (G.a + j) = g (G.a + j)) : WinDone G c g' j := by
  rw [WinDone, ht, ha]
  exact h

/-- **Window `j`'s test done** across an edge: its tag and address from the edge's ghosts `σ`, its length the height
from the leaf's condition when nonempty; window `j + 1`'s length read and its test taken (`nx`), from the leaf's
condition on its length. -/
theorem wins_step {G : Gh} {n : Nat} (hG : G.Ok n) {c : Call} {env : Env} {g : Nat → BitVec 64}
    {σ : List (Nat × Sym)} {j : Nat} {ne : Bool} {nx : Option Bool} (hj : j < n) (hP : WinsP G c j (some ne) g)
    (hvars : ∀ i, env.vars i = g i) (hσ : ∀ q ∈ σ, q.1 = G.t + j ∨ q.1 = G.a + j ∨ q.1 = G.l + (j + 1))
    (ht : σ.lookup (G.t + j) = some (.lit (if ne then 1 else 0)))
    (ha : ne = true → σ.lookup (G.a + j) = some (.load 2 (16 * j) 8))
    (hadr : env.load 2 (16 * j) 8 = (c.win j).1) (hlen : (c.win j).2 < 2 ^ 64) (hh : c.a.height < 2 ^ 64)
    (hc : ne = true → (cmpH G j).eval env = true)
    (hnx : ∀ ne', nx = some ne' → σ.lookup (G.l + (j + 1)) = some (.load 2 (16 * (j + 1) + 8) 8) ∧
      env.load 2 (16 * (j + 1) + 8) 8 = BitVec.ofNat 64 (c.win (j + 1)).2 ∧ (c.win (j + 1)).2 < 2 ^ 64 ∧
      (cmpZ (j + 1)).eval env = !ne') :
    WinsP G c (j + 1) nx (gOf σ env) := by
  obtain ⟨h60, hdone, hnext⟩ := hP
  obtain ⟨h70, hne⟩ := hnext ne rfl
  obtain ⟨-, -, -, -, hd⟩ := hG
  have keep : ∀ i, (∀ q ∈ σ, q.1 ≠ i) → gOf σ env i = g i := fun i hi => by
    show (sv σ i).eval env = g i
    rw [sv, lookup_none hi]
    exact hvars i
  have off3 : ∀ i, i ≠ G.t + j → i ≠ G.a + j → i ≠ G.l + (j + 1) → gOf σ env i = g i := fun i a b d =>
    keep i fun q hq e => by rcases hσ q hq with h | h | h <;> omega
  have dj := hd j (by omega) (j + 1)
  refine ⟨by
      have := hd j (by omega) j (by omega); have := hd (j + 1) (by omega) (j + 1) (by omega)
      rw [off3 G.h (by omega) (by omega) (by omega)]; exact h60, fun i hi => ?_, fun ne' hn => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have d1 := hd i (by omega) j (by omega)
      have d2 := hd j (by omega) i (by omega)
      have d3 := hd i (by omega) (j + 1) (by omega)
      exact (hdone i hi).congr (off3 _ (by omega) (by omega) (by omega)) (off3 _ (by omega) (by omega) (by omega))
    · have gt : gOf σ env (G.t + i) = BitVec.ofNat 64 (if ne then 1 else 0) := by
        show (sv σ (G.t + i)).eval env = _
        rw [sv, ht]
        rfl
      refine ⟨by rw [gt]; cases ne <;> simp_all, fun hl => ?_⟩
      have hne' : ne = true := hne.mpr hl
      refine ⟨by show (sv σ (G.a + i)).eval env = _; rw [sv, ha hne']; exact hadr, ofNat_inj64 hlen hh ?_⟩
      have := hc hne'
      simp only [cmpH, SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq, hvars] at this
      rw [← h70, ← h60, this]
  · obtain ⟨hl, hw, hlt, hcz⟩ := hnx ne' hn
    refine ⟨?_, ?_⟩
    · show (sv σ (G.l + (j + 1))).eval env = _
      rw [sv, hl]
      exact hw
    · simp only [cmpZ, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hw, BitVec.and_self] at hcz
      constructor
      · intro h1 h0
        rw [h1, h0] at hcz
        simp at hcz
      · intro h0
        cases ne'
        · exfalso; apply h0
          have : BitVec.ofNat 64 (c.win (j + 1)).2 = BitVec.ofNat 64 0 := by simpa using hcz
          exact ofNat_inj64 hlt (by decide) this
        · rfl

/-- **Window `0`'s test done** at the head's edge: the height, window `0`'s tag and address, window `1`'s length, from
the edge's ghosts `σ` and the leaf's conditions. -/
theorem wins_first {G : Gh} {c : Call} {env : Env} {σ : List (Nat × Sym)}
    {ne ne' : Bool} (hh : σ.lookup G.h = some (.load 1 88 8)) (hht : env.load 1 88 8 = BitVec.ofNat 64 c.a.height)
    (ht : σ.lookup G.t = some (.lit (if ne then 1 else 0)))
    (ha : ne = true → σ.lookup G.a = some (.load 2 0 8)) (hadr : env.load 2 0 8 = (c.win 0).1)
    (hw0 : env.load 2 8 8 = BitVec.ofNat 64 (c.win 0).2) (hlt0 : (c.win 0).2 < 2 ^ 64) (hh64 : c.a.height < 2 ^ 64)
    (hz0 : (cmpZ 0).eval env = !ne) (hc : ne = true → (SBool.cmp .eq .W64 (.load 2 8 8) (.load 1 88 8)).eval env = true)
    (hl : σ.lookup (G.l + 1) = some (.load 2 24 8)) (hw1 : env.load 2 24 8 = BitVec.ofNat 64 (c.win 1).2)
    (hlt1 : (c.win 1).2 < 2 ^ 64) (hz1 : (cmpZ 1).eval env = !ne') :
    WinsP G c 1 (some ne') (gOf σ env) := by
  have gv : ∀ {j : Nat} {e : Sym}, σ.lookup j = some e → gOf σ env j = e.eval env := fun h => by
    show (sv σ _).eval env = _
    rw [sv, h]
    rfl
  have zero : ∀ {x : Nat}, x < 2 ^ 64 → ∀ {b : Bool}, (cmpZ 0).eval env = !b →
      env.load 2 8 8 = BitVec.ofNat 64 x → (b = true ↔ x ≠ 0) := fun {x} hx {b} hz hw => by
    simp only [cmpZ, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Nat.mul_zero, Nat.zero_add, hw,
      BitVec.and_self] at hz
    constructor
    · intro h1 h0; rw [h1, h0] at hz; simp at hz
    · intro h0
      cases b
      · exfalso; apply h0
        have : BitVec.ofNat 64 x = BitVec.ofNat 64 0 := by simpa using hz
        exact ofNat_inj64 hx (by decide) this
      · rfl
  have hne : ne = true ↔ (c.win 0).2 ≠ 0 := zero hlt0 hz0 hw0
  refine ⟨by rw [gv hh, Sym.eval, hht], fun i hi => ?_, fun b hb => ?_⟩
  · obtain rfl : i = 0 := by omega
    refine ⟨by rw [Nat.add_zero, gv ht]; cases ne <;> simp_all <;> rfl, fun hl0 => ?_⟩
    have hne' := hne.mpr hl0
    refine ⟨by rw [Nat.add_zero, gv (ha hne')]; exact hadr, ofNat_inj64 hlt0 hh64 ?_⟩
    have := hc hne'
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at this
    rw [← hw0, ← hht, this]
  · cases hb
    refine ⟨by rw [gv hl]; exact hw1, ?_⟩
    simp only [cmpZ, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hw1, BitVec.and_self] at hz1
    constructor
    · intro h1 h0; rw [h1, h0] at hz1; simp at hz1
    · intro h0
      cases ne'
      · exfalso; apply h0
        have : BitVec.ofNat 64 (c.win 1).2 = BitVec.ofNat 64 0 := by simpa using hz1
        exact ofNat_inj64 hlt1 (by decide) this
      · rfl

end

/-! ## Memory up to the dispatch -/

section
variable [Host] {k : Nat}

/-- A cut with the head's regions: region `r`'s base is its ghost's. -/
theorem rsH_base {O : Offs} {B : Cut2} (hB : B.rs = rsH O) (g : Nat → BitVec 64) (d : MachineData) {r j n : Nat}
    (h : (rsH O)[r]? = some (j, n)) : (B.envAt k g d).base r = g j := by
  unfold Env.base
  show (((B.regions g)[r]?).map (·.1)).getD 0 = _
  rw [Cut.regions_get, hB, h]
  rfl

omit [Host] in
/-- A word of `d` at `a`, `env`'s region `r` at `o`, where `env`'s memory agrees with `d`. -/
theorem load_usize [Kraken.Labels] {env : Env} {r o : Nat} {a : BitVec 64} {d : DataMem} {v : Nat}
    (hb : env.base r + BitVec.ofNat 64 o = a) (hmem : ∀ i < 8, env.mem0.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (h : UsizeAt d a v) : env.load r o 8 = BitVec.ofNat 64 v :=
  load_of_bytes fun i hi => by rw [hb, hmem i hi]; exact bytes_of_usizeAt h i hi

omit [Host] in
/-- Two environments' loads agree where their bases and their memories do. -/
theorem load_congr [Kraken.Labels] {env env' : Env} {r o n : Nat} (hb : env'.base r = env.base r)
    (hmem : ∀ i < n, env'.mem0.get? (env.base r + BitVec.ofNat 64 (o + i)) =
      env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))) :
    env'.load r o n = env.load r o n := by
  unfold Env.load
  rw [hb]
  congr 2
  exact List.map_congr_left fun i hi => by rw [hmem i (List.mem_range.mp hi)]

omit [Host] in
/-- **The head's aliases carry over** to an environment with the same bases and the context's words. -/
theorem alias_carry [Kraken.Labels] {O : Offs} {env env' : Env}
    (h1 : env'.base 1 = env.base 1) (h8 : env'.base 8 = env.base 8) (h9 : env'.base 9 = env.base 9)
    (h10 : env'.base 10 = env.base 10) (hld : ∀ o, o + 8 ≤ 96 → env'.load 1 o 8 = env.load 1 o 8)
    (hA : ∀ q ∈ aliasH O, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2) :
    ∀ q ∈ aliasH O, q.1.eval env' = env'.base q.2.1 + BitVec.ofInt 64 q.2.2 :=
  aliasH_ok (by rw [hld 24 (by decide), h8]; exact hA (.load 1 24 8, 8, _) (by simp [aliasH]))
    (by rw [hld 8 (by decide), h9]; exact hA (.load 1 8 8, 9, 0) (by simp [aliasH]))
    (by rw [h1, h10]; exact hA (.ptr 1 96, 10, 0) (by simp [aliasH]))

omit [Host] in
/-- A state's aliases, those `Match` checks. -/
theorem aliasH_of_match [Kraken.Labels] {O : Offs} {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (hS : S.aliases = aliasH O) : ∀ q ∈ aliasH O, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  refine hm.aliases _ _ _ ?_
  rw [hS]
  simp only [aliasH, List.mem_cons, List.not_mem_nil, or_false] at hq
  have e1 : (Sym.load 1 8 8 == Sym.load 1 24 8) = false := by decide
  have e2 : (Sym.ptr 1 96 == Sym.load 1 24 8) = false := by decide
  have e3 : (Sym.ptr 1 96 == Sym.load 1 8 8) = false := by decide
  rcases hq with rfl | rfl | rfl <;> simp [aliasH, List.lookup, e1, e2, e3]

variable {O : Offs} {c : Call} (he : Entry c) (hS : O.fsz ≤ c.S)
include he hS

omit he hS in
/-- A byte in the first region's range `[0, fsz)` of a cut whose first region is the frame is a byte of the frame. -/
theorem frame_of_inLim {A : Cut2} {g : Nat → BitVec 64} (hfx : Fixed c.m0 O.fsz g)
    (hA0 : A.rs[0]? = some (17, O.fsz + 8)) {d : MachineData} {q : BitVec 64}
    (h : InLim (A.envAt k g d) [(0, 0, O.fsz)] q) : (fb O c).toNat ≤ q.toNat ∧ q.toNat < (fb O c).toNat + O.fsz := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hp
  subst hp
  change (A.regions g)[0]? = some (b, sz) at hb
  rw [Cut.regions_get, hA0] at hb
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hg : g 17 = fb O c := eq_sub_of_add_eq hfx.base
  change (g 17).toNat + 0 ≤ q.toNat at h1
  change q.toNat < (g 17).toNat + O.fsz at h2
  rw [hg] at h1 h2
  exact ⟨by omega, h2⟩

/-- A byte in the first region's range `[0, fsz)` of a cut whose first region is the frame is no byte off the stack. -/
theorem not_off_of_frame {A : Cut2} {g : Nat → BitVec 64} (hfx : Fixed c.m0 O.fsz g)
    (hA0 : A.rs[0]? = some (17, O.fsz + 8)) {d : MachineData} {q : BitVec 64}
    (h : InLim (A.envAt k g d) [(0, 0, O.fsz)] q) : ¬ Off c q := fun hq => by
  obtain ⟨h1, h2⟩ := frame_of_inLim hfx hA0 h
  exact hq.not_frame he hS ((inRange_iff (frame_nw he hS)).mpr ⟨h1, by omega⟩)

omit he hS in
/-- `filled`'s region (`10`) at a cut with the head's aliases: the context plus `96`. -/
theorem base10 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hAr : A.rs = rsH O)
    (hAa : A.aliases = aliasH O) (d : MachineData) : (A.envAt k g d).base 10 = off c.ctx 96 := by
  have hal := hA.m.aliases (.ptr 1 96) 10 0 (by rw [show A.S.aliases = A.aliases from rfl, hAa]; rfl)
  change (A.envAt k g st.data).base 1 + BitVec.ofInt 64 96 = _ at hal
  rw [rsH_base hAr g st.data (r := 1) (j := 4) (n := 96) rfl, rsH_base hAr g st.data (r := 10) (j := 25) (n := 8) rfl,
    show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
  have hg4 : g 4 = c.ctx := hA.fixed.regs .rsi
  rw [rsH_base hAr g d (r := 10) (j := 25) (n := 8) rfl, ← hal, hg4]
  rfl

/-- **A byte of the frame's or `filled`'s range** at a cut with the head's regions and aliases: on the call's stack
or one of the bytes the fill writes. -/
theorem lim_ws {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hAr : A.rs = rsH O)
    (hAa : A.aliases = aliasH O) {l : List (Nat × Nat × Nat)} (hl : ∀ q ∈ l, q = (0, 0, O.fsz) ∨ q = (10, 0, 8))
    {d : MachineData} {p : BitVec 64} (h : InLim (A.envAt k g d) l p) : scratchRet c.m0 c.S p ∨ InRegions c.ws p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rcases hl q hq with rfl | rfl
  · obtain ⟨f1, f2⟩ := frame_of_inLim hA.fixed (by rw [hAr]; rfl) ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
    exact .inl (frame_ret he hS ((inRange_iff (frame_nw he hS)).mpr ⟨f1, by omega⟩))
  · have hb10 : (A.envAt k g d).base 10 = b := Env.base_eq hb
    rw [base10 hA hAr hAa] at hb10
    subst hb10
    have hnw := (he.reg (r := (off c.ctx 96, 8)) (by simp [Call.ws]) (Nat.succ_pos _)).1.1
    exact .inr ⟨(off c.ctx 96, 8), by simp [Call.ws], (inRange_iff hnw).mpr ⟨by simpa using h1, by simpa using h2⟩⟩

/-- **The bytes the fill reads are as at the entry**, at a cut with the head's regions and aliases whose dirty ranges
are the frame's and `filled`'s: a byte the fill reads that is data memory at the entry. -/
theorem reads_eq {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hAr : A.rs = rsH O)
    (hAa : A.aliases = aliasH O) (hAd : ∀ q ∈ A.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8)) {p : BitVec 64}
    (hp : c.a.reads p) (hmap : (c.m0.dmem.get? p).isSome) : st.data.dmem.get? p = c.m0.dmem.get? p := by
  refine hA.frame p fun h => ?_
  have hoff := off_reads he hp
  rcases h with h | h | h | h
  · rcases lim_ws he hS hA hAr hAa hAd h with h | h
    · exact hoff.2 h
    · exact (he.readsOff p hp).2.2.1 h
  · exact h
  · exact hoff.not_out he hS h
  · simp only [Unm, Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    cases hmap

/-- **A word of the windows' slices** at a cut with the head's regions: `TableFillPre`'s. -/
theorem wsl_word {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hAr : A.rs = rsH O)
    (hAa : A.aliases = aliasH O) (hAd : ∀ q ∈ A.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8)) {o v : Nat}
    (ho : o + 8 ≤ 16 * c.n) (hv : UsizeAt c.m0.dmem (off c.wsl o) v) :
    (A.envAt k g st.data).load 2 o 8 = BitVec.ofNat 64 v := by
  have hb : (A.envAt k g st.data).base 2 = c.wsl := by
    rw [rsH_base hAr g st.data (r := 2) (j := 3) (n := 16 * O.nCols) rfl]
    exact hA.fixed.regs .rdx
  refine load_usize (by rw [hb]) (fun i hi => ?_) hv
  simp only [off, addr_add]
  exact reads_eq he hS hA hAr hAa hAd (he.wslReads _ (by omega)) (by rw [← addr_add]; exact usize_mapped hv i hi)

/-- **A word of the context** at a cut with the head's regions: `TableFillPre`'s. -/
theorem ctx_word {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hAr : A.rs = rsH O)
    (hAa : A.aliases = aliasH O) (hAd : ∀ q ∈ A.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8)) {o v : Nat}
    (ho : o + 8 ≤ 96) (hv : UsizeAt c.m0.dmem (off c.ctx o) v) :
    (A.envAt k g st.data).load 1 o 8 = BitVec.ofNat 64 v := by
  have hb : (A.envAt k g st.data).base 1 = c.ctx := by
    rw [rsH_base hAr g st.data (r := 1) (j := 4) (n := 96) rfl]
    exact hA.fixed.regs .rsi
  refine load_usize (by rw [hb]) (fun i hi => ?_) hv
  simp only [off, addr_add]
  exact reads_eq he hS hA hAr hAa hAd (he.ctxReads _ (by omega)) (by rw [← addr_add]; exact usize_mapped hv i hi)

omit [Host] he hS in
/-- The trace's word at a table's rows' length: the table's rows' count (`TraceAt`'s `RowsAt`). -/
theorem traceAt_rows {d : DataMem} {ta : BitVec 64} {tr : ProverAsm.Model.Witness.Tables.Trace} {bc : Array Nat}
    {n : Nat} (h : TraceAt d ta tr bc n) (kind : ProverAsm.Model.Witness.Tables.TableKind) :
    UsizeAt d (off ta (traceRowsOff kind + 24)) (fillRows kind tr) := by
  have e : ∀ x, off (off ta x) 24 = off ta (x + 24) := fun x => by simp only [off, addr_add]
  rcases kind with x | _ | _ | _ | _
  · cases x
    · simpa [traceRowsOff, fillRows, e] using h.2.1.2.1
    · simpa [traceRowsOff, fillRows] using h.1.2.1
  · simpa [traceRowsOff, fillRows, e] using h.2.2.1.2.1
  · simpa [traceRowsOff, fillRows, e] using h.2.2.2.1.2.1
  · simpa [traceRowsOff, fillRows, e] using h.2.2.2.2.1.2.1
  · simpa [traceRowsOff, fillRows, e] using h.2.2.2.2.2.1.2.1

/-- **The table's rows' count** (region `8`'s word) at a cut with the head's regions and aliases. -/
theorem rowsCount_word {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hAr : A.rs = rsH O)
    (hAa : A.aliases = aliasH O) (hAd : ∀ q ∈ A.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8))
    (hrows : O.rowsLen = traceRowsOff c.kind + 24) :
    (A.envAt k g st.data).load 8 0 8 = BitVec.ofNat 64 (fillRows c.kind c.a.trace) := by
  obtain ⟨ta, hta, htr⟩ := he.ctxAt.2.1
  have hr := traceAt_rows htr c.kind
  rw [← hrows] at hr
  have hl1 : (A.envAt k g st.data).load 1 24 8 = ta := by
    rw [ctx_word he hS hA hAr hAa hAd (by decide) hta, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hal := hA.m.aliases (.load 1 24 8) 8 (-(O.rowsLen : Int)) (by
    rw [show A.S.aliases = A.aliases from rfl, hAa]; rfl)
  have hb8 : (A.envAt k g st.data).base 8 = off ta O.rowsLen := by
    have e : (Sym.load 1 24 8).eval (A.envAt k g st.data) = (A.envAt k g st.data).load 1 24 8 := rfl
    rw [e, hl1] at hal
    rw [hal, off, BitVec.add_assoc, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_left_neg, BitVec.add_zero]
  refine load_usize (by rw [hb8, BitVec.add_zero]) (fun i hi => ?_) hr
  have hrd := he.rowsReads ta hta i hi
  have ea : off ta O.rowsLen + BitVec.ofNat 64 i = off ta (traceRowsOff c.kind + 24 + i) := by
    rw [← hrows]; simp only [off, addr_add]
  rw [ea]
  exact reads_eq he hS hA hAr hAa hAd hrd (by rw [← ea]; exact usize_mapped hr i hi)

/-- **The padding row's word `j`** (region `9`'s) at a cut with the head's regions, aliases and dirty ranges. -/
theorem padWord_load {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hAr : A.rs = rsH O)
    (hAa : A.aliases = aliasH O) (hAd : ∀ q ∈ A.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8)) {j : Nat}
    (hj : j < c.kind.padding.size) :
    (A.envAt k g st.data).load 9 (8 * j) 8 = kWord (c.kind.padding.getD j 0) := by
  obtain ⟨⟨pp, ⟨-, -, hpp, -⟩, hks⟩, -⟩ := he.ctxAt
  let env := A.envAt k g st.data
  have hl8 : env.load 1 8 8 = pp := by
    rw [ctx_word he hS hA hAr hAa hAd (by decide) hpp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hal := hA.m.aliases (.load 1 8 8) 9 0 (by rw [show A.S.aliases = A.aliases from rfl, hAa]; rfl)
  have hb9 : env.base 9 = pp := by
    have e : (Sym.load 1 8 8).eval env = env.load 1 8 8 := rfl
    rw [e, hl8, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
    exact hal.symm
  have hjl : j < c.kind.padding.toList.length := by rw [Array.length_toList]; exact hj
  have hget : c.kind.padding.getD j 0 = c.kind.padding.toList[j] := by
    rw [Array.getElem_toList]; simp [Array.getD, hj]
  rw [hget]
  refine ProverAsm.Layout.FillJob.Block.load8_of_bytes fun u hu => ?_
  have hb := (ProverAsm.Layout.FillJob.Block.ksAt_iff hks.1).mp hks j hjl u hu
  rw [hb9]
  have ea : pp + BitVec.ofNat 64 (8 * j + u) = off pp (8 * j + u) := rfl
  rw [ea] at hb ⊢
  refine (reads_eq he hS hA hAr hAa hAd (he.padReads pp hpp _ (by omega)) ?_).trans hb
  rw [hb]; rfl

/-- **An edge between two cuts with the head's regions and aliases**, writing the frame only: `At2.next` with the
aliases carried over (the regions' ghosts below `26` kept, the context's bytes unwritten). -/
theorem head_edge {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hAr : A.rs = rsH O)
    (hAa : A.aliases = aliasH O) (hBr : B.rs = rsH O) (hBa : B.aliases = aliasH O) (hBb : B.bounds = [])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 26 ≤ q.1) (hok : edgeOk2 σ A B 11 S [(0, 0, O.fsz)] = true)
    (hcov : (A.dirty ++ [(0, 0, O.fsz)]).all (covered σ [] A B) = true)
    (hP : FrameStep O c st.data st'.data → P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B P' (gOf σ (A.envAt k g st.data)) st' := by
  let env := A.envAt k g st.data
  let g' := gOf σ env
  let envB := B.envAt k g' st'.data
  have hg : ∀ j < 26, g' j = g j := fun j hj => by
    show (sv σ j).eval env = g j
    rw [sv, lookup_none fun q hq e => by have := hσ q hq; omega]
    rfl
  have hww : writesWithin S [(0, 0, O.fsz)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hso := hm.sameOutside_within hA.wf hww
  have hb : ∀ r j n, (rsH O)[r]? = some (j, n) → j < 26 → envB.base r = env.base r := fun r j n h hj => by
    rw [rsH_base hBr g' st'.data h, rsH_base hAr g st.data h, hg j hj]
  have hb1 : env.base 1 = c.ctx := by
    rw [rsH_base hAr g st.data (r := 1) (j := 4) (n := 96) rfl]
    exact hA.fixed.regs .rsi
  have hal : ∀ q ∈ B.aliases, q.1.eval envB = envB.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    rw [hBa]
    refine alias_carry (hb 1 4 96 rfl (by decide)) (hb 8 23 8 rfl (by decide)) (hb 9 24 _ rfl (by decide))
      (hb 10 25 8 rfl (by decide)) (fun o ho => load_congr (hb 1 4 96 rfl (by decide)) fun i hi => ?_)
      (aliasH_of_match hA.m (by rw [show A.S.aliases = A.aliases from rfl, hAa]))
    refine hso _ fun h => not_off_of_frame he hS hA.fixed (by rw [hAr]; rfl) h ?_
    rw [hb1]
    exact off_reads he (he.ctxReads _ (by omega))
  exact At2.next (B := B) (σ := σ) (p := 11) (lim := [(0, 0, O.fsz)]) (H' := fun _ _ => False) hA hm hpc hok
    (fresh2_none (by rw [hBr]; rfl)) hal (fun q hq => by rw [hBb] at hq; cases hq)
    (fun a h => covered_cov (ex := []) (H := fun _ => False) (H' := fun _ => False) (fun _ _ => rfl) hcov
      (fun _ h => h) a h) (hP ⟨hm.df, hm.kept_ro hA.wf, hso.mono fun q h => frame_of_inLim hA.fixed (by rw [hAr]; rfl) h⟩)

omit hS in
/-- Window `j`'s words in the windows' slices at the entry. -/
theorem win_at {j : Nat} (hj : j < c.n) :
    UsizeAt c.m0.dmem (off c.wsl (16 * j)) (c.win j).1.toNat ∧ UsizeAt c.m0.dmem (off c.wsl (16 * j + 8)) (c.win j).2 := by
  have hj' : j < c.a.windows.length := by rw [he.winLen]; exact hj
  have e : c.win j = c.a.windows[j] := by simp [Call.win, List.getD_eq_getElem?_getD, hj']
  rw [e]
  exact he.winAt j hj'

/-- **An edge from window `j`'s test to window `j + 1`'s** (or to the checks' end, `nx` none): `head_edge`, the
ghosts' meaning by `wins_step`, the windows' words `TableFillPre`'s; the facts `X` kept, of the ghosts `σ` keeps. -/
theorem win_edge {G : Gh} (hG : G.Ok c.n) {A B : Cut2} {j : Nat} {ne : Bool} {nx : Option Bool}
    {X : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} (hjn : j < c.n)
    (hnn : ∀ ne', nx = some ne' → j + 1 < c.n)
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A (fun g d => WinsP G c j (some ne) g ∧ X g d) g st)
    (hAr : A.rs = rsH O) (hAa : A.aliases = aliasH O) (hAd : A.dirty = [(0, 0, O.fsz)])
    (hBr : B.rs = rsH O) (hBa : B.aliases = aliasH O) (hBb : B.bounds = [])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, q.1 = G.t + j ∨ q.1 = G.a + j ∨ q.1 = G.l + (j + 1))
    (hok : edgeOk2 σ A B 11 S [(0, 0, O.fsz)] = true)
    (hcov : (A.dirty ++ [(0, 0, O.fsz)]).all (covered σ [] A B) = true)
    (ht : σ.lookup (G.t + j) = some (.lit (if ne then 1 else 0)))
    (ha : ne = true → σ.lookup (G.a + j) = some (.load 2 (16 * j) 8))
    (hl : ∀ ne', nx = some ne' → σ.lookup (G.l + (j + 1)) = some (.load 2 (16 * (j + 1) + 8) 8))
    (hc : ne = true → (cmpH G j).eval (A.envAt k g st.data) = true)
    (hcz : ∀ ne', nx = some ne' → (cmpZ (j + 1)).eval (A.envAt k g st.data) = !ne')
    (hX : ∀ g' : Nat → BitVec 64, (∀ i, (∀ q ∈ σ, q.1 ≠ i) → g' i = g i) → FrameStep O c st.data st'.data →
      X g' st'.data) :
    At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B (fun g d => WinsP G c (j + 1) nx g ∧ X g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  have hAd' : ∀ q ∈ A.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8) := fun q hq => by
    rw [hAd, List.mem_singleton] at hq; exact .inl hq
  obtain ⟨hw0, hl0⟩ := win_at he hjn
  obtain ⟨hh, -⟩ := (he.ctxAt.2.2.2.2.2.2 : UsizeAt c.m0.dmem (off c.ctx 88) c.a.height)
  have h26 : ∀ q ∈ σ, 26 ≤ q.1 := fun q hq => by
    obtain ⟨g1, g2, g3, -⟩ := hG
    rcases hσ q hq with h | h | h <;> omega
  refine head_edge he hS hA hAr hAa hBr hBa hBb hm hpc h26 hok hcov fun hfs =>
    ⟨wins_step hG hjn hA.p.1 (fun _ => rfl) hσ ht ha ?_ hl0.1 hh hc fun ne' hn => ?_, hX _ (fun i hi => ?_) hfs⟩
  · rw [wsl_word he hS hA hAr hAa hAd' (by omega) hw0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · obtain ⟨-, hl1⟩ := win_at he (hnn ne' hn)
    exact ⟨hl ne' hn, wsl_word he hS hA hAr hAa hAd' (by have := hnn ne' hn; omega) hl1, hl1.1, hcz ne' hn⟩
  · show (sv σ i).eval _ = g i
    rw [sv, lookup_none hi]
    rfl

end

end

end ProverAsm.Layout.TableFill
