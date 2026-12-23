module

public import ProverAsm.Commit.X64.RunLayers.Oct.Calls
public import ProverAsm.Commit.X64.RunLayers.Lone.Head
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Calls
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: `radix8`'s words of the table

After the three calls the code checks the two rows' lengths (`panic_bounds_check` otherwise) and
the block against the buffer (`slice_index_fail`), then reads row `i`'s entry `1` and row `i'`'s
entries `1` and `2`. At `c98` those words are regions (`14` and `15`): pieces of the table's
evaluations, off the stack and apart from the block (`ev_sub`), since the rows fit in the
evaluations (`row_fit`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit.X64 (twiddleLabel TwiddlePre TwiddlePost TwiddleSpec OffStack nttRegions twiddleStack twiddleTables
  layersShuffleBytes reduceShuffleBytes)
open ProverAsm.Statement (TableAt TablesAt tableAlign)
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk w78 := run code (jumpTable code) cuts c78.i c78.S

/-- The table's evaluations, `n - i` words for each row `i < n`. -/
theorem length_nttEvals (n : Nat) : (nttEvals n).length = ((List.range n).map fun i ↦ n - i).sum := by
  simp [nttEvals, evalRow, List.length_flatMap]

/-- **The rows fit in the evaluations**: row `n - l - 2`'s first two words and row `n - l - 3`'s
first three. -/
theorem row_fit : ∀ n < 64, ∀ l < 64, l + 3 ≤ n →
    rowOff n (n - l - 2) + 2 ≤ ((List.range n).map fun i ↦ n - i).sum ∧
      rowOff n (n - l - 3) + 3 ≤ ((List.range n).map fun i ↦ n - i).sum := by
  decide +kernel

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- The evaluations' pointer, `self`'s word at `8`. -/
abbrev evP (a : OctArgs) (m0 : MachineData) : BitVec 64 := BitVec.ofNat 64 (wordOf m0.dmem (a.self + 8#64) 8)

/-- **A piece of the table's evaluations is a region off the stack.** -/
theorem ev_sub (h : OctPre S a m0) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ 8 * (nttEvals a.N).length) :
    OffOk S a.blk (8 * a.be) m0 (evP a m0 + BitVec.ofNat 64 o, n) := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨ev, tb, hntt, hreg⟩ := h.2.2.2.2.2.2.2.1
  have hev : evP a m0 = ev := by
    obtain ⟨⟨⟨c, -, h8, -⟩, -⟩, -⟩ := hntt
    show BitVec.ofNat 64 (wordOf m0.dmem (a.self + BitVec.ofNat 64 8) 8) = ev
    rw [wordOf_usize h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨⟨-, hnw, hby⟩, -⟩ := hntt
  obtain ⟨hoff, hap⟩ := hreg (ev, 8 * (nttEvals a.N).length) (by simp [nttRegions])
  rw [offStack_iff hS0] at hoff
  unfold NoWrap at hnw
  unfold Apart at hap
  dsimp only at hoff hap
  rw [hev]
  have ht : (ev + BitVec.ofNat 64 o).toNat = ev.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨by dsimp only; omega, fun i hi => ?_, by dsimp only; omega, ?_⟩
  · rw [addr_add, hby (o + i) (by rw [length_flatMap_toBytes]; omega)]; rfl
  · unfold Apart; dsimp only; omega

omit [Host] in
/-- The regions of a cut with `rs14`'s and the two pieces. -/
theorem rs16_R [Kraken.Labels] {B : Cut} (hB : B.rs = rs14 ++ [(41, 8), (42, 16)])
    {g : Nat → BitVec 64} (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48) (h5 : g 5 = a.env)
    (hG : G11 a m0 g) {x y : BitVec 64} (h41 : g 41 = x) (h42 : g 42 = y) :
    B.regions g = R14 a m0 ++ [(x, 8), (y, 16)] := by
  have h14 := rs14_R (B := { B with rs := rs14 }) rfl h17 h5 hG
  show B.rs.map (fun p => (g p.1, p.2)) = _
  rw [hB, List.map_append]
  exact congrArg₂ (· ++ ·) h14 (by simp [h41, h42])

/-- `radix8`'s pieces' bases and the block's words, from `c98` on. -/
def RadixG (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 41 = evP a m0 + BitVec.ofNat 64 (8 * (rowOff a.N (a.N - a.layer - 2) + 1)) ∧
    g 42 = evP a m0 + BitVec.ofNat 64 (8 * (rowOff a.N (a.N - a.layer - 3) + 1)) ∧
    g 43 = BitVec.ofNat 64 a.start ∧ g 44 = BitVec.ofNat 64 (a.start + a.be) ∧
    g 45 = BitVec.ofNat 64 a.be

/-- At `c98`. -/
def P98 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P78 S a m0 g d ∧ RadixG a m0 g

omit [Host] in
theorem e78 : edgeOkF 18 σ98 c78 c98 14 w78.S4 [] = true := by decide +kernel

omit [Host] in
theorem c78c : (c78.dirty ++ []).all (covered σ98 [] c78 c98) = true := by decide

omit [Host] in
/-- `x + r · 8 + 8`, the code's address of a row's entry `1`. -/
theorem piece_eq (x : BitVec 64) (r : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BitVec.ofNat 64 r)
      (BitVec.ofNat 64 8))) (BitVec.ofNat 64 8) = x + BitVec.ofNat 64 (8 * (r + 1)) := by
  rw [add64, add64, mul64, ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add,
    show r * 8 + 8 = 8 * (r + 1) by omega]

omit [Host] in
/-- A piece's base, less `8`: the alias. -/
theorem piece_alias (x : BitVec 64) : x = x + BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) = 0 by decide]
  simp

set_option maxHeartbeats 1000000 in
/-- **From `c78` to `c98`**: the rows' and the block's bounds checks. -/
theorem c78_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c78 (P78 S a m0) g st) :
    Eventually (step1 Host.exe)
      (fun st => (∃ g, At2 k m0 48 (Out 1384 S m0) NoH c98 (P98 S a m0) g st) ∨ AtStop st) st := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  obtain ⟨hN, hlN, -, -, -, -, -, hbe, hbuf⟩ := pre_nums h
  obtain ⟨⟨⟨⟨hb0, hG⟩, h40, h33, h34, hrow, h30⟩, h31⟩, h32⟩ := hA.p
  obtain ⟨h35, h36, h37, h38, h39⟩ := hrow
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = a.env := (hA.fixed.regs .rdi).trans hrdi
  have hR := rs14_R (B := c78.toCut) rfl h17 h5 hG
  have h4 := g4_eq h hA.fixed
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match (c78.envAt k g st.data) Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 48 (Out 1384 S m0) NoH c98 (P98 S a m0) g st) ∨
        AtStop st) st' := fun hw hl _ _ hm hpc hrsp =>
    (At2.stop hA hm hp hw hl hpc hrsp (b := fBase 1384 m0) (n := 1384) (by rw [hR]; rfl) (by decide)
      (by decide)).mono fun _ h => .inr h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w78
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP3021 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP3025 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP3030 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP3010 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP3010 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb := base_step (lim := []) hb0 rfl rfl hA.wf hm (by decide +kernel)
    fun x hx => (not_inLim_nil hx).elim
  let E := c78.envAt k g st.data
  let g' := gOf σ98 E
  have hlow : ∀ i < 41, g' i = g i := fun i hi => gOf_below hi fun q hq => by
    simp only [σ98, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
  have hG' : G11 a m0 g' := by
    obtain ⟨⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩, g23, g24, g29⟩ := hG
    exact ⟨⟨(hlow 18 (by omega)).trans g18, (hlow 19 (by omega)).trans g19,
      (hlow 20 (by omega)).trans g20, (hlow 21 (by omega)).trans g21, (hlow 22 (by omega)).trans g22,
      (hlow 25 (by omega)).trans g25, (hlow 26 (by omega)).trans g26, (hlow 27 (by omega)).trans g27,
      (hlow 28 (by omega)).trans g28⟩, (hlow 23 (by omega)).trans g23, (hlow 24 (by omega)).trans g24,
      (hlow 29 (by omega)).trans g29⟩
  have vbe : (Sym.load 7 0 8).eval E = BitVec.ofNat 64 a.be :=
    load_cell h hR hb0 (x := (a.pBe, 8)) (by simp [offs]) rfl (by omega)
      (by rw [show a.pBe + BitVec.ofNat 64 0 = a.pBe by simp]; simp [OctArgs.cells])
  have hst : a.start + a.be < 2 ^ 64 := by
    have e : (a.b + 1) * a.be = a.b * a.be + a.be := Nat.succ_mul _ _
    unfold OctArgs.start; omega
  have g41 : g' 41 = evP a m0 + BitVec.ofNat 64 (8 * (rowOff a.N (a.N - a.layer - 2) + 1)) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 39) (BinOp.apply .mul .W64 (g 35)
      (BitVec.ofNat 64 8))) (BitVec.ofNat 64 8) = _
    rw [h39, h35, piece_eq]
  have g42 : g' 42 = evP a m0 + BitVec.ofNat 64 (8 * (rowOff a.N (a.N - a.layer - 3) + 1)) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 39) (BinOp.apply .mul .W64 (g 36)
      (BitVec.ofNat 64 8))) (BitVec.ofNat 64 8) = _
    rw [h39, h36, piece_eq]
  have g43 : g' 43 = BitVec.ofNat 64 a.start := by
    show BinOp.apply .mul .W64 (g 4) ((Sym.load 7 0 8).eval E) = _
    rw [vbe, h4, mul64, ← BitVec.ofNat_mul]; rfl
  have g44 : g' 44 = BitVec.ofNat 64 (a.start + a.be) := by
    show BinOp.apply .add .W64 ((Sym.load 7 0 8).eval E)
      (BinOp.apply .mul .W64 (g 4) ((Sym.load 7 0 8).eval E)) = _
    rw [vbe, h4, add64, mul64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.add_comm]; rfl
  have g45 : g' 45 = BitVec.ofNat 64 a.be := vbe
  have hR' : c98.regions g' = R14 a m0 ++
      [(evP a m0 + BitVec.ofNat 64 (8 * (rowOff a.N (a.N - a.layer - 2) + 1)), 8),
        (evP a m0 + BitVec.ofNat 64 (8 * (rowOff a.N (a.N - a.layer - 3) + 1)), 16)] :=
    rs16_R rfl ((hlow 17 (by omega)).trans h17) ((hlow 5 (by omega)).trans h5) hG' g41 g42
  obtain ⟨fit1, fit2⟩ := row_fit a.N (by omega) a.layer (by omega) (by omega)
  rw [← length_nttEvals] at fit1 fit2
  have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have ho := offs_ok h
  refine .done _ (.inl ⟨_, hA.nextF (B := c98) hm hpc (k0 := 18) (σ := σ98) (p := 14) (lim := [])
    e78 ?_ ?_ (bnds_ok h hS (base_of hR' 4) (base_of hR' 3))
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c78c hx))
      fun hx => hx.elim)
    ⟨⟨⟨⟨⟨hb, hG'⟩, (hlow 40 (by omega)).trans h40, (hlow 33 (by omega)).trans h33,
      (hlow 34 (by omega)).trans h34, ⟨(hlow 35 (by omega)).trans h35, (hlow 36 (by omega)).trans h36,
        (hlow 37 (by omega)).trans h37, (hlow 38 (by omega)).trans h38, (hlow 39 (by omega)).trans h39⟩,
      (hlow 30 (by omega)).trans h30⟩, (hlow 31 (by omega)).trans h31⟩, (hlow 32 (by omega)).trans h32⟩,
      g41, g42, g43, g44, g45⟩⟩)
  · have hlen : ∀ {r b n}, (c98.regions g')[r]? = some (b, n) → r < 16 := fun hb =>
      regions_lt (B := c98.toCut) hb
    have hro : ∀ r < 14, r ∈ c98.ro ↔ r ≠ 0 ∧ r ≠ 4 := by decide
    have hro2 : ∀ r, 14 ≤ r → r < 16 → r ∈ c98.ro := by decide
    refine fresh_gen h hS hk0 (fun r b n hb => ?_)
      (fun r r2 b n b2 n2 hr hne hb hb2 hro1 hro2' => absurd (hro2 r hr (hlen hb)) hro1)
      (fun r b n hr hb hro1 i hi => absurd (hro2 r hr (hlen hb)) hro1) rfl
    by_cases hr : r < 14
    · exact cls h hS R14_ok (fun r hr => by rw [hR', List.getElem?_append_left (by simp [R14, R10]; omega)])
        hro hr hb
    · have h16 := hlen hb
      rw [hR'] at hb
      obtain rfl | rfl : r = 14 ∨ r = 15 := by omega
      · cases hb; exact .inl ⟨by decide, ev_sub h (by omega) (by omega)⟩
      · cases hb; exact .inl ⟨by decide, ev_sub h (by omega) (by omega)⟩
  · intro q hq
    simp only [c98, twAl, cellAl, cellAl11, List.mem_cons, List.not_mem_nil, or_false,
      List.cons_append, List.nil_append] at hq
    have hwe : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
        wordOf st'.data.dmem (a.env + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
      cell_word h hb (x := (a.env, 72)) (by simp [offs]) ho hv
    have hwg : ∀ (o : Nat) (v : BitVec 64), (a.pGlobal + BitVec.ofNat 64 o, v) ∈ a.cells →
        o + 8 ≤ 16 → wordOf st'.data.dmem (a.pGlobal + BitVec.ofNat 64 o) 8 = v.toNat :=
      fun o v hv ho => cell_word h hb (x := (a.pGlobal, 16)) (by simp [offs]) ho hv
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 6 exact alias_load hR' rfl rfl (hwe _ _ (by simp [OctArgs.cells]) (by omega))
    iterate 2 exact alias_load hR' rfl rfl (hwg _ _ (by simp [OctArgs.cells]) (by omega))
    · exact alias_load hR' rfl rfl (hwe 0 _ (by rw [BitVec.add_zero]; simp [OctArgs.cells]) (by omega))
    · show g' 40 = (c98.envAt k g' st'.data).base 13 + BitVec.ofInt 64 0
      rw [show (c98.envAt k g' st'.data).base 13 = _ from base_of hR' 13, hlow 40 (by omega), h40]
      simp [R14, R10]
    · show BinOp.apply .add .W64 (g' 39) (BinOp.apply .mul .W64 (g' 35) (BitVec.ofNat 64 8)) =
        (c98.envAt k g' st'.data).base 14 + BitVec.ofInt 64 (-8)
      rw [show (c98.envAt k g' st'.data).base 14 = g' 41 from (base_of hR' 14).trans g41.symm]
      show _ = BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 39) (BinOp.apply .mul .W64 (g 35)
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 8) + _
      rw [hlow 39 (by omega), hlow 35 (by omega), add64 _ (BitVec.ofNat 64 8)]
      exact piece_alias _
    · show BinOp.apply .add .W64 (g' 39) (BinOp.apply .mul .W64 (g' 36) (BitVec.ofNat 64 8)) =
        (c98.envAt k g' st'.data).base 15 + BitVec.ofInt 64 (-8)
      rw [show (c98.envAt k g' st'.data).base 15 = g' 42 from (base_of hR' 15).trans g42.symm]
      show _ = BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 39) (BinOp.apply .mul .W64 (g 36)
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 8) + _
      rw [hlow 39 (by omega), hlow 36 (by omega), add64 _ (BitVec.ofNat 64 8)]
      exact piece_alias _

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
