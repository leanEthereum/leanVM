module

public import ProverAsm.Commit.X64.RunLayers.Lone.AddKit
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4

/-!
# The lone-layer closure: an add loop's row head (`c239`)

Twiddle zero: row pair `j`'s bottom row becomes the xor of the rows. `w239`'s six leaves: three
panics (the rows' bounds) and the row's first part: sixteen lanes at a time (`c265`) when
`n ≥ 16`, else four (`c294`) when `n ≥ 4`, else one (`c311`). No lane is done yet.
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure4 LeanVM.Parameters

set_option Elab.async false

sym_walk w239 := run code (jumpTable code) cuts c239.i c239.S

@[expose] public section

/-- The bottom row from the top row (ghost `38`) and the bottom half's bytes (`39`). -/
def bot38S : Sym := .bin .add .W64 (.var 38) (.var 39)

def σ239_265 : List (Nat × Sym) := [(70, .var 37), (71, .var 40), (72, .var 38), (73, bot38S)]
def σ239_294 : List (Nat × Sym) :=
  [(72, .var 38), (73, bot38S), (74, .lit 0), (75, .var 41), (76, .var 38), (77, bot38S)]
def σ239_311 : List (Nat × Sym) :=
  [(72, .var 38), (73, bot38S), (78, .var 38), (79, bot38S), (80, .var 31), (81, .lit 0)]

theorem e239_265 : edgeOkF 18 σ239_265 c239 c265 13 w239.S3 [] = true := by decide +kernel
theorem e239_294 : edgeOkF 18 σ239_294 c239 c294 13 w239.S4 [] = true := by decide +kernel
theorem e239_311 : edgeOkF 18 σ239_311 c239 c311 13 w239.S5 [] = true := by decide +kernel
theorem c239_265 : (c239.dirty ++ []).all (covered σ239_265 [] c239 c265) = true := by decide
theorem c239_294 : (c239.dirty ++ []).all (covered σ239_294 [] c239 c294) = true := by decide
theorem c239_311 : (c239.dirty ++ []).all (covered σ239_311 [] c239 c311) = true := by decide

/-- A row pair before the last: its rows lie within the top half. -/
theorem row_le {j h n : Nat} (hj : j < h) : j * n + n ≤ n * h := by
  have := Nat.mul_le_mul_right n (show j + 1 ≤ h by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm h] at this
  exact this

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

omit [Host] in
/-- `AddG` under ghosts that agree below `70`. -/
theorem AddG.of_low {g g' : Nat → BitVec 64} (h : AddG a g) (hl : ∀ i < 70, g' i = g i) :
    AddG a g' := by
  obtain ⟨h31, h32, h39, h40, h41, h42, h43, h46⟩ := h
  exact ⟨(hl 31 (by omega)).trans h31, (hl 32 (by omega)).trans h32, (hl 39 (by omega)).trans h39,
    (hl 40 (by omega)).trans h40, (hl 41 (by omega)).trans h41, (hl 42 (by omega)).trans h42,
    (hl 43 (by omega)).trans h43, (hl 46 (by omega)).trans h46⟩

omit [Host] in
/-- `AddRow` under ghosts that agree below `70`. -/
theorem AddRow.of_low {g g' : Nat → BitVec 64} {j : Nat} (h : AddRow a g j)
    (hl : ∀ i < 70, g' i = g i) : AddRow a g' j := by
  obtain ⟨h30, h38, h37⟩ := h
  exact ⟨(hl 30 (by omega)).trans h30, (hl 38 (by omega)).trans h38,
    by rw [hl 37 (by omega), hl 38 (by omega)]; exact h37⟩

/-- The rows of row pair `j < half` in numbers: the top row from the block, the bottom row
`n · half` words on, both within the block. -/
theorem rows_toNat (h : LonePre S a m0) {g : Nat → BitVec 64} {j : Nat} (hj : j < a.half)
    (hn : 0 < a.n) (hadd : AddG a g) (hrow : AddRow a g j) :
    (g 38).toNat = a.blk.toNat + 8 * (j * a.n) ∧
      (g 38 + g 39).toNat = a.blk.toNat + 8 * (j * a.n) + 8 * (a.n * a.half) ∧
      j * a.n + a.n ≤ a.n * a.half ∧ 8 * a.be = 16 * (a.n * a.half) := by
  obtain ⟨hbe, hbl, h8l, -⟩ := nums a h
  have hnw := blk_nw h
  have hjn := row_le (n := a.n) hj
  have hnh : a.n ≤ a.n * a.half := Nat.le_mul_of_pos_right _ (by omega)
  have h1 : (g 38).toNat = a.blk.toNat + 8 * (j * a.n) := by
    rw [hrow.2.1, toNat_add_ofNat _ _ (by omega)]
  refine ⟨h1, ?_, hjn, by omega⟩
  rw [hadd.2.2.1, toNat_add_ofNat _ _ (by omega), h1]

/-- The cuts `c239`'s walk reaches. -/
def After239 (k S : Nat) (a : LoneArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c265 (P265 S a m0) g st ∧ μ265 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c294 (P294 S a m0) g st ∧ μ294 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c311 (P311 S a m0) g st ∧ μ311 a g < M)

set_option maxHeartbeats 1000000 in
/-- **From an add loop's row head.** -/
theorem c239_step (hp : Placed code k) (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) c239 (P239 S a m0) g st) :
    Eventually (step1 Host.exe) (After239 k S a m0 (μHead a g)) st := by
  obtain ⟨⟨hb0, hG⟩, hadd, htw, hn, j, hj, hrow, hrows⟩ := hA.p
  have hR := R_of rfl h hA hG
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  obtain ⟨ht, hbt, hjn, h8be⟩ := rows_toNat h hj hn hadd hrow
  let E := c239.envAt k g st.data
  have hk : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data → Kept m0.dmem st'.data.dmem :=
    fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  have hsame : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      writesWithin Sy [] = true → Rows a m0.dmem st'.data.dmem j 0 := fun hm hw =>
    hrows.frame fun i _ => hm.sameOutside_within hA.wf hw _ not_inLim_nil
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (After239 k S a m0 (μHead a g)) st' := fun hw hl _ _ hm hpc hrsp =>
    (stop_fin hp hA hR hm hw hl hpc hrsp).mono fun _ h => .inl h
  have hult : ∀ m < 2 ^ 64, (!CmpOp.apply .ult .W64 (g 31) (BitVec.ofNat 64 m)) = true ↔ m ≤ a.n :=
    fun m hm => by
      rw [ult64, hadd.1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnw,
        Nat.mod_eq_of_lt hm]
      simp
  have h17 : ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, 70 ≤ q.1) → ∀ i < 70, gOf σ E i = g i :=
    fun hσ i hi => gOf_below hi hσ
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w239
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP335 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP335 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP340 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- sixteen lanes at a time
    have h16 : 16 ≤ a.n := (hult 16 (by decide)).mp hc.1
    have hl := h17 (σ := σ239_265) (by decide)
    refine .done _ (.inr (.inl (At2.split (to_cut h hS hA hb0 hG hm hpc e239_265
      (fun x hx => (not_inLim_nil hx).elim)
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c239_265 hx)) rfl rfl
      (fun i hi => hl i (by omega)) fun hb' hG' hR' => ?_))))
    have hRB := R_two (B := c265.toCut) rfl ((hl 17 (by omega)).trans hA.fixed.base_eq)
      ((hl 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG'
    have e73 : gOf σ239_265 E 73 = g 38 + g 39 := add64 _ _
    have hnh : 16 ≤ a.n * a.half := Nat.le_trans h16 (Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨fresh_pair h hS (hk hm) hRB rfl (by show a.blk.toNat ≤ (g 38).toNat; omega)
      (by rw [e73]; show (g 38).toNat + 128 ≤ _; omega) (by rw [e73]; omega), fun q hq => ?_,
      ⟨⟨hb', hG'⟩, hadd.of_low hl, htw, j, hj, 0, hrow.of_low hl, rfl, by omega,
      by show g 38 = g 38 + _; simp, by show g 37 = g 38 + _; exact hrow.2.2, by
        show g 40 = _; rw [hadd.2.2.2.1]; simp, e73, hsame hm (by decide +kernel)⟩,
      by
        unfold μ265 μHead
        refine rowM_same (hl 30 (by omega)) ?_ (by omega)
        show 0 < 1 + 16 * (a.n / 16) - (g 40).toNat
        rw [hadd.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact cellAl_ok h hR' hb' q hq
    · have hb13 : (c265.envAt k (gOf σ239_265 E) st'.data).base 13 = g 38 := by
        show ((c265.regions _)[13]?.map (·.1)).getD 0 = _; rw [hRB]; rfl
      have hb14 : (c265.envAt k (gOf σ239_265 E) st'.data).base 14 = g 38 + g 39 := by
        show ((c265.regions _)[14]?.map (·.1)).getD 0 = _; rw [hRB]; exact e73
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show g 37 = _
        rw [hb13, hrow.2.2]
        rfl
      · show BinOp.apply .add .W64 (g 37) (g 39) = _
        rw [add64, hb14, hrow.2.2]
        show g 38 + 96#64 + g 39 = g 38 + g 39 + 96#64
        ac_rfl
  · -- four lanes at a time
    have h16 : ¬16 ≤ a.n := fun h' => by
      have hcf : (!CmpOp.apply .ult .W64 (g 31) (BitVec.ofNat 64 16)) = false := hc.1
      rw [(hult 16 (by decide)).mpr h'] at hcf
      exact absurd hcf (by decide)
    have h4 : 4 ≤ a.n := (hult 4 (by decide)).mp hc.2.1
    have hl := h17 (σ := σ239_294) (by decide)
    refine .done _ (.inr (.inr (.inl (At2.split (to_cut h hS hA hb0 hG hm hpc e239_294
      (fun x hx => (not_inLim_nil hx).elim)
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c239_294 hx)) rfl rfl
      (fun i hi => hl i (by omega)) fun hb' hG' hR' => ?_)))))
    have hRB := R_two (B := c294.toCut) rfl ((hl 17 (by omega)).trans hA.fixed.base_eq)
      ((hl 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG'
    have e73 : gOf σ239_294 E 73 = g 38 + g 39 := add64 _ _
    have e77 : gOf σ239_294 E 77 = g 38 + g 39 := add64 _ _
    have hnh : 4 ≤ a.n * a.half := Nat.le_trans h4 (Nat.le_mul_of_pos_right _ (by omega))
    have hn16 : a.n / 16 = 0 := by omega
    refine ⟨fresh_pair h hS (hk hm) hRB rfl (by show a.blk.toNat ≤ (g 38).toNat; omega)
      (by rw [e73]; show (g 38).toNat + 32 ≤ _; omega) (by rw [e73]; omega), fun q hq => ?_,
      ⟨⟨hb', hG'⟩, hadd.of_low hl, htw, j, hj, 0, hrow.of_low hl, rfl, by omega, by omega,
      by show (0#64 : BitVec 64) = _; rw [hn16],
      by show g 41 = _; rw [hadd.2.2.2.2.1, hn16]; rfl,
      by show g 38 = g 38 + _; rw [hn16]; simp, e77,
      by show g 38 = g 38 + _; simp, e73, hsame hm (by decide +kernel)⟩,
      by unfold μ294 μHead; exact rowM_same (hl 30 (by omega)) (by omega) (by omega)⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact cellAl_ok h hR' hb' q hq
    · have hb13 : (c294.envAt k (gOf σ239_294 E) st'.data).base 13 = g 38 := by
        show ((c294.regions _)[13]?.map (·.1)).getD 0 = _; rw [hRB]; rfl
      have hb14 : (c294.envAt k (gOf σ239_294 E) st'.data).base 14 = g 38 + g 39 := by
        show ((c294.regions _)[14]?.map (·.1)).getD 0 = _; rw [hRB]; exact e73
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (g 38) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
          (BitVec.ofNat 64 8)) = _
        rw [add64, mul64, hb13]
        simp
      · show BinOp.apply .add .W64 (gOf σ239_294 E 77) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
          (BitVec.ofNat 64 8)) = _
        rw [add64, mul64, hb14, e77]
        simp
  · -- one lane at a time
    have h4 : ¬4 ≤ a.n := fun h' => by
      have hcf : (!CmpOp.apply .ult .W64 (g 31) (BitVec.ofNat 64 4)) = false := hc.1
      rw [(hult 4 (by decide)).mpr h'] at hcf
      exact absurd hcf (by decide)
    have hl := h17 (σ := σ239_311) (by decide)
    refine .done _ (.inr (.inr (.inr (At2.split (to_cut h hS hA hb0 hG hm hpc e239_311
      (fun x hx => (not_inLim_nil hx).elim)
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c239_311 hx)) rfl rfl
      (fun i hi => hl i (by omega)) fun hb' hG' hR' => ?_)))))
    have hRB := R_two (B := c311.toCut) rfl ((hl 17 (by omega)).trans hA.fixed.base_eq)
      ((hl 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG'
    have e73 : gOf σ239_311 E 73 = g 38 + g 39 := add64 _ _
    have e79 : gOf σ239_311 E 79 = g 38 + g 39 := add64 _ _
    have hnh : 1 ≤ a.n * a.half := Nat.le_trans hn (Nat.le_mul_of_pos_right _ (by omega))
    have hn4 : a.n / 4 = 0 := by omega
    refine ⟨fresh_pair h hS (hk hm) hRB rfl (by show a.blk.toNat ≤ (g 38).toNat; omega)
      (by rw [e73]; show (g 38).toNat + 8 ≤ _; omega) (by rw [e73]; omega), fun q hq => ?_,
      ⟨⟨hb', hG'⟩, hadd.of_low hl, htw, j, hj, 0, hrow.of_low hl, by omega, hn,
      by show (0#64 : BitVec 64) = _; rw [hn4],
      by show g 31 = _; rw [hadd.1, hn4]; rfl,
      by show g 38 = g 38 + _; rw [hn4]; simp, e79,
      by show g 38 = g 38 + _; simp, e73, hsame hm (by decide +kernel)⟩,
      by unfold μ311 μHead; exact rowM_same (hl 30 (by omega)) (by omega) (by omega)⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact cellAl_ok h hR' hb' q hq
    · have hb13 : (c311.envAt k (gOf σ239_311 E) st'.data).base 13 = g 38 := by
        show ((c311.regions _)[13]?.map (·.1)).getD 0 = _; rw [hRB]; rfl
      have hb14 : (c311.envAt k (gOf σ239_311 E) st'.data).base 14 = g 38 + g 39 := by
        show ((c311.regions _)[14]?.map (·.1)).getD 0 = _; rw [hRB]; exact e73
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (g 38) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
          (BitVec.ofNat 64 8)) = _
        rw [add64, mul64, hb13]
        simp
      · show BinOp.apply .add .W64 (gOf σ239_311 E 79) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
          (BitVec.ofNat 64 8)) = _
        rw [add64, mul64, hb14, e79]
        simp

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
