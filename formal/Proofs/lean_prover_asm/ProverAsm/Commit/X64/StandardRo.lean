module

public import ProverAsm.Commit.X64.StandardFill

/-!
# Blocks that read `standard`'s tables

A block that reads some of the read-only tables (`standardTables`) runs in `roEnv`: first the regions it may
write (`wr`: the frame, windows of heap blocks), then the tables, read-only. `roEnv_wf`: such an environment
is well formed along the run when each writable region is mapped and its bytes are the frame's or fresh
(`WrOk`), and the writable regions are apart. `match_kw` adds a table's known words to a symbolic state;
`align_bound` gives a region's alignment as the executor's bound.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

section
variable [Kraken.Labels]

/-- The environment of a block that may write the regions `wr` and reads the tables `ts`: `wr` then the
tables' regions, the tables read-only. -/
def roEnv (d : MachineData) (wr : List (BitVec 64 × Nat)) (ts : List (Label × List UInt8)) : Env :=
  { Env.ofMachine d (wr ++ tableRegions ts) with roRegions := List.range' wr.length ts.length }

/-- A region a block may write: mapped, not wrapping around, nonempty, each byte fresh (the runtime's or
unmapped at the entry) or the frame's. -/
def WrOk (σ0 : RtState) (m0 : MachineData) (d : DataMem) (e : BitVec 64 × Nat) : Prop :=
  Mapped d e.1 e.2 ∧ NoWrap e.1 e.2 ∧ 0 < e.2 ∧
    ∀ i < e.2, (σ0.own (e.1 + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (e.1 + BitVec.ofNat 64 i)).isNone) ∨
      InRange (frameLo m0) 6648 (e.1 + BitVec.ofNat 64 i)

/-- The tables `b13` reads: `.LCPI615_12` (the lane indices), `.LCPI615_13` (`1`), `.LCPI615_14` (`4`). -/
def setup4Tables : List (Label × List UInt8) := (standardTables.drop 12).take 3

end

end

public section

theorem allOf_of_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self, allOf_of_forall fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem tables_pos : ∀ t ∈ standardTables, 0 < t.2.length := by decide

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}

/-- **A block's environment with tables is well formed.** -/
theorem roEnv_wf (c : Env0 rt S σ0 dim m0) {d : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem)
    {wr : List (BitVec 64 × Nat)} {ts : List (Label × List UInt8)} (hts : ∀ t ∈ ts, t ∈ standardTables)
    (hwr : ∀ e ∈ wr, WrOk σ0 m0 d.dmem e) (hpw : wr.Pairwise fun e e' => Apart e.1 e.2 e'.1 e'.2) :
    (roEnv d wr ts).WFRo := by
  have htab : ∀ e ∈ tableRegions ts, ∃ t ∈ standardTables, e = ((Kraken.label! t.1).toBitVec, t.2.length) := by
    intro e he
    obtain ⟨t, ht', rfl⟩ := List.mem_map.mp he
    exact ⟨t, hts t ht', rfl⟩
  have hfr := (c.frame_ok ht).2
  have hwt : ∀ e ∈ wr, ∀ e' ∈ tableRegions ts, Apart e.1 e.2 e'.1 e'.2 := by
    intro e he e' he'
    obtain ⟨t, htm, rfl⟩ := htab e' he'
    obtain ⟨-, -, hW, hA, -, hfb⟩ := c.table ht htm
    obtain ⟨-, hnw, hpos, hfe⟩ := hwr e he
    refine Or.symm (apart_of_not_inRange hW hnw (tables_pos t htm) hpos fun i hi hin => ?_)
    obtain ⟨j, hj, he⟩ := addr_of_inRange hin
    rcases hfe i hi with h | h
    · obtain ⟨hm, ho⟩ := hfb j hj
      rw [he] at h
      rcases h with h | h
      · exact ho h
      · simp_all
    · rw [he] at h
      exact Apart.not_inRange (Or.symm hA) hW hfr hj h
  refine Env.wf_of_ro (allOf_of_forall fun e he => ?_) fun r r' b b' n n' hro hne h1 h2 => ?_
  · rcases List.mem_append.mp he with he | he
    · exact ⟨(hwr e he).1, (hwr e he).2.1⟩
    · obtain ⟨t, htm, rfl⟩ := htab e he
      obtain ⟨-, hM, hW, -⟩ := c.table ht htm
      exact ⟨hM, hW⟩
  change (wr ++ tableRegions ts)[r]? = _ at h1
  change (wr ++ tableRegions ts)[r']? = _ at h2
  have hlen : (tableRegions ts).length = ts.length := List.length_map _
  have hr : r < wr.length := by
    have := (List.getElem?_eq_some_iff.mp h1).1
    rw [List.length_append, hlen] at this
    by_contra hc
    exact hro (List.mem_range'_1.mpr ⟨by omega, this⟩)
  rw [List.getElem?_append_left hr] at h1
  have hm1 : (b, n) ∈ wr := List.mem_of_getElem? h1
  by_cases hr' : r' < wr.length
  · rw [List.getElem?_append_left hr'] at h2
    obtain ⟨hr1, he1⟩ := List.getElem?_eq_some_iff.mp h1
    obtain ⟨hr2, he2⟩ := List.getElem?_eq_some_iff.mp h2
    rw [List.pairwise_iff_getElem] at hpw
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hpw r r' hr1 hr2 hlt
      rw [he1, he2] at this
      exact this
    · have := hpw r' r hr2 hr1 hlt
      rw [he1, he2] at this
      exact Or.symm this
  · rw [List.getElem?_append_right (by omega)] at h2
    exact hwt _ hm1 _ (List.mem_of_getElem? h2)

/-- **A region's base aligned to 32**, as the executor's bound `alignFact r 32`. -/
theorem align_bound {env : Env} {r : Nat} (h : (env.base r).toNat % 32 = 0) :
    ((alignFact r 32).1.eval env).toNat < (alignFact r 32).2 := by
  show (BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
  simp only [BinOp.apply, low_W64, ext_W64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (31 : Nat) % 2 ^ 64 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

/-- **A table's known words**: the words `ws` of region `r` of a symbolic state, where the region holds the bytes
`bs` whose `8 j`-th word is `ws[j]`. -/
theorem match_kw [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r : Nat}
    {a : BitVec 64} (hb : env.base r = a) {bs : List UInt8} (hB : BytesAt env.mem0 a bs) {ws : List Nat}
    (h : ∀ p ∈ ws.zipIdx, ∀ i < 8, bs[8 * p.2 + i]? = some (byteOf (BitVec.ofNat 64 p.1) i)) :
    Match env (kw r ws S) m := by
  unfold kw
  suffices ∀ (l : List (Nat × Nat)) (S : SState), Match env S m →
      (∀ p ∈ l, ∀ i < 8, bs[8 * p.2 + i]? = some (byteOf (BitVec.ofNat 64 p.1) i)) →
      Match env (l.foldl (fun S (w, j) => S.withKnownBytes r (8 * j) 8 (.lit w)) S) m from this _ S hm h
  intro l
  induction l with
  | nil => intro S hm _; exact hm
  | cons p l ih =>
    intro S hm h
    obtain ⟨w, j⟩ := p
    refine ih _ (hm.withKnownBytes fun i hi => ?_) fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp (h (w, j) List.mem_cons_self i hi)
    rw [hb, hB _ hlt, he]
    rfl

end

public section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}

omit [Kraken.Labels] in
theorem regionsOk_of_map : ∀ {ss : List Nat} {es : List (BitVec 64 × Nat)}, ss = es.map (·.2) → RegionsOk ss es
  | [], _, _ => trivial
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨h.1, regionsOk_of_map h.2⟩

/-- The regions of a block's environment with tables have the sizes `ws` then the tables'. -/
theorem regionsOk_tables {ss ws : List Nat} {wr : List (BitVec 64 × Nat)} {ts : List (Label × List UInt8)}
    (hw : wr.map (·.2) = ws) (h : ss = ws ++ ts.map (·.2.length)) : RegionsOk ss (wr ++ tableRegions ts) := by
  refine regionsOk_of_map ?_
  rw [List.map_append, hw, h, tableRegions, List.map_map]
  rfl

omit [Kraken.Labels] in
theorem inRange_add {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- The frame is a region a block may write. -/
theorem Env0.frame_wrOk (c : Env0 rt S σ0 dim m0) {d : DataMem} (ht : Traj rt S σ0 m0 σ d) :
    WrOk σ0 m0 d (frameLo m0, 6648) :=
  ⟨(c.frame_ok ht).1, (c.frame_ok ht).2, Nat.succ_pos _, fun _ hi => .inr (inRange_add hi (by decide))⟩

/-- A table the code reads with a 32-byte aligned move is at an address that is a multiple of 32. -/
theorem Env0.align32 (c : Env0 rt S σ0 dim m0) {d : DataMem} (ht : Traj rt S σ0 m0 σ d) {t : Label × List UInt8}
    (h : t ∈ standardTables) (ha : tableAlign t.1 = 32) : (Kraken.label! t.1).toBitVec.toNat % 32 = 0 :=
  ha ▸ (c.table ht h).2.2.2.2.1

end

end ProverAsm.Commit.X64.Standard
