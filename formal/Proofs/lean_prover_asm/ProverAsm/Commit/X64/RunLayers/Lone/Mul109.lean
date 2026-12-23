module

public import ProverAsm.Commit.X64.RunLayers.Lone.Mul125
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Lone.MulCut
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4

/-!
# The lone-layer closure: a mul loop's row head (`c109`)

Twiddle nonzero. `w109`'s seven leaves: three panics (the rows' bounds); with `n < 4`, the return
(`n = 0`, the last row pair), the next row's head (`n = 0`) or the row's tail through the first
`memcpy` (`c168`); else four lanes at a time (`c125`). No leaf writes the block.
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure4 LeanVM.Parameters

set_option Elab.async false

sym_walk w109 := run code (jumpTable code) cuts c109.i c109.S

@[expose] public section

/-- `j · n`, as `c109`'s leaves compute it. -/
def jnS : Sym := .bin .mul .W64 (.var 30) (.var 31)

def σ109_125 : List (Nat × Sym) := [(48, .lit 0), (49, .lit 0), (50, .var 37), (51, .var 38),
  (52, jnS)]

/-- The top row's tail, from `j · n`. -/
def tailJnS : Sym :=
  .bin .add .W64 (.bin .add .W64 (.var 33) (.bin .mul .W64 jnS (.lit 8)))
    (.bin .mul .W64 (.var 43) (.lit 8))

def σ109_168 : List (Nat × Sym) :=
  [(53, .bin .add .W64 (.var 47) (.bin .mul .W64 jnS (.lit 8))), (54, tailJnS)]

theorem x109_3 : exitOk 48 c109.toCut w109.S3 (.var 16) [] = true := by decide +kernel
theorem e109_109 : edgeOkF 18 σNext c109 c109 13 w109.S4 [] = true := by decide +kernel
theorem e109_168 : callOk2 σ109_168 [] [] c109 c168 13 w109.S5 [(4, 0, 296)] [(4, 72, 104)] [] =
    true := by decide +kernel
theorem e109_125 : edgeOkF 18 σ109_125 c109 c125 13 w109.S6 [] = true := by decide +kernel
theorem c109_109 : (c109.dirty ++ []).all (covered σNext [] c109 c109) = true := by decide
theorem c109_125 : (c109.dirty ++ []).all (covered σ109_125 [] c109 c125) = true := by decide
theorem c109_168 : (c109.dirty ++ [(4, 0, 296)] ++ [(4, 72, 104)]).all
    (covered σ109_168 (exOf [] []) c109 c168) = true := by decide
theorem r109_168 : w109.S5.reg .rsp = some (.ptr 4 0) ∧ w109.S5.reg .rdi = some (.ptr 4 72) ∧
    w109.S5.reg .rsi = some tailJnS ∧ w109.S5.reg .rdx = some (.var 45) := by decide +kernel
theorem z109_168 : ∀ t < 4, ∀ u < 8, findWrite 4 (72 + 8 * t + u) w109.S5.mem = some (.lit 0, u) := by
  decide +kernel

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-- The cuts `c109`'s walk reaches. -/
def After109 (k S : Nat) (a : LoneArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c109 (P109 S a m0) g st ∧ μHead a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c125 (P125 S a m0) g st ∧ μ125 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c168 (P168 S a m0) g st ∧ μTail a 0 g < M)

set_option maxHeartbeats 1000000 in
/-- **From a mul loop's row head.** -/
theorem c109_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpec Sm) (hSm : Sm + 400 ≤ S)
    (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) c109 (P109 S a m0) g st) :
    Eventually (step1 Host.exe) (After109 k S a m0 (μHead a g)) st := by
  obtain ⟨⟨hb0, hG⟩, hmul, htw, j, hj, hrow, hrows⟩ := hA.p
  obtain ⟨h29, h31, h32, h33, h39, h40, h41, h42, h43, h44, h45, h46, h47⟩ := hmul
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hhw : a.half < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  have hbnw := blk_nw h
  have hR := R_of rfl h hA hG
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  rw [offStack_iff hS0] at hbo
  let E := c109.envAt k g st.data
  have hlf := lim_frames (E := E) h hS (by show (c109.regions g)[0]? = _; rw [hR]; rfl)
    (by show (c109.regions g)[4]? = _; rw [hR]; rfl)
  have hsame : ∀ {Sy : SState} {st' : MachineState} {lim : List (Nat × Nat × Nat)},
      Match E Sy st'.data → writesWithin Sy lim = true →
      (∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 48) ∨ (q.1 = 4 ∧ q.2.2 ≤ 296)) →
      Rows a m0.dmem st'.data.dmem j 0 := fun hm hw hl =>
    hrows.frame fun i hi => hm.sameOutside_within hA.wf hw _ fun hx => by
      have hs := scr_of_inLim h hS (env := E) (by show (c109.regions g)[0]? = _; rw [hR]; rfl)
        (.inl (by show (c109.regions g)[4]? = _; rw [hR]; rfl)) hl hx
      rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at hs
      omega
  have hq4 : ∀ b : Bool, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 41) (g 41))
      (BitVec.ofNat 64 0) = b → (a.n / 4 = 0 ↔ b = true) := fun b hb => by
    rw [and64, BitVec.and_self, eq64, h41, ofNat_beq (by omega) (by decide)] at hb
    subst hb
    simp
  have hmod : ∀ b : Bool, CmpOp.apply .eq .W64 (g 44) (BitVec.ofNat 64 0) = b →
      (a.n % 4 = 0 ↔ b = true) := fun b hb => by
    rw [eq64, h44, ofNat_beq (by omega) (by decide)] at hb
    subst hb
    simp
  have hlast : ∀ b : Bool, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1))
      (g 32) = b → (j + 1 = a.half ↔ b = true) := fun b hb => by
    rw [eq64, add64, hrow.1, h32, ← BitVec.ofNat_add, ofNat_beq (by omega) hhw] at hb
    subst hb
    simp
  have hmul : MulG a g := ⟨h29, h31, h32, h33, h39, h40, h41, h42, h43, h44, h45, h46, h47⟩
  have hjn : BinOp.apply .mul .W64 (g 30) (g 31) = BitVec.ofNat 64 (j * a.n) := by
    rw [mul64, hrow.1, h31, ← BitVec.ofNat_mul]
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (After109 k S a m0 (μHead a g)) st' := fun hw hl _ _ hm hpc hrsp =>
    (stop_fin hp hA hR hm hw hl hpc hrsp).mono fun _ h => .inl h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w109
    ⟨trivial, trivial, trivial, trivial, trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP335 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP335 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP340 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `n = 0`, the last row pair: the return
    have hm4 := (hmod _ hc.2.1).mpr rfl
    have hq := (hq4 _ hc.2.2.1).mpr rfl
    exact .done _ (.inl (ret_fin hA hb0 hm hpc x109_3 (fun x hx => (not_inLim_nil hx).elim)
      (Rows.of_empty (.inr (by omega)))))
  · -- `n = 0`: the next row's head
    have hj1 : j + 1 < a.half := by
      have := (hlast _ hc.1).not.mpr (by simp)
      omega
    have hm4 := (hmod _ hc.2.1).mpr rfl
    have hq := (hq4 _ hc.2.2.1).mpr rfl
    have hr := hsame hm (writes_of_edgeOkF e109_109) (by decide)
    rw [show (0 : Nat) = a.n by omega] at hr
    have hl : ∀ i < 30, gOf σNext E i = g i := fun i hi => gOf_below hi (by decide)
    exact .done _ (.inr (.inl (At2.split (to_row h hS hA hb0 hG hm hpc e109_109
      (fun x hx => (not_inLim_nil hx).elim)
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c109_109 hx)) rfl rfl rfl
      (fun i hi => hl i (by omega)) fun hb' hG' => ⟨mul_next hb' hG' hmul htw hrow hj1 hr,
        rowM_next hrow.1 (next30 hrow.1) hj hhw _ _⟩))))
  · -- `n < 4`: the row's tail
    have hm4 : 0 < a.n % 4 := by
      have := (hmod _ hc.1).not.mpr (by simp)
      omega
    have hq := (hq4 _ hc.2.1).mpr rfl
    have hr := hsame hm (writes_of_callOk2 e109_168) (by decide)
    rw [show (0 : Nat) = 4 * (a.n / 4) by omega] at hr
    have hl : ∀ i < 53, gOf σ109_168 E i = g i := fun i hi => gOf_below hi (by decide)
    obtain ⟨hrs, hrd, hrsi, hrdx⟩ := r109_168
    have hsrc : tailJnS.eval E = a.blk + BitVec.ofNat 64 (8 * (j * a.n + 4 * (a.n / 4))) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 33) (BinOp.apply .mul .W64
        (BinOp.apply .mul .W64 (g 30) (g 31)) (BitVec.ofNat 64 8)))
        (BinOp.apply .mul .W64 (g 43) (BitVec.ofNat 64 8)) = _
      rw [hjn, add64, add64, mul64, mul64, h33, h43, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul,
        addr_add]
      congr 2
      ring
    refine (tail_call hmc hSm h hS hA hb0 hG (fun r _ => by rw [hR])
      (fun r b n hr i hi hx => R13_outB h hS (by rw [← hR]; exact hr) hi (.inl hx)) hm hpc
      e109_168 (hlf _ (by decide))
      (fun d2 x hx => .inl (covered_all (gC_gok _ _ _ _ _) c109_168 hx))
      (fun d2 i hi => (gC_nil _ _ _ _).trans (hl i hi))
      hrs hrd hrsi hrdx z109_168 hj hmul hrow htw hm4 hr hsrc (by show g 45 = _; rw [h45])
      (fun d2 => ?_) (fun d2 => rfl)).mono fun _ ⟨g', hA', h30⟩ => .inr (.inr (.inr ⟨g', hA', by
        unfold μTail μHead
        exact rowM_same h30 (by omega) (by omega)⟩))
    show BinOp.apply .add .W64 (g 47) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g 30) (g 31))
      (BitVec.ofNat 64 8)) = _
    rw [hjn, add64, mul64, h47, ← BitVec.ofNat_mul, addr_add]
    congr 2
    ring
  · -- four lanes at a time
    have hq : 0 < a.n / 4 := by
      have := (hq4 _ hc.1).not.mpr (by simp)
      omega
    have hl : ∀ i < 48, gOf σ109_125 E i = g i := fun i hi => gOf_below hi (by decide)
    have f50 : gOf σ109_125 E 50 = a.blk + BitVec.ofNat 64 (8 * (j * a.n + 0)) := by
      rw [Nat.add_zero]
      exact hrow.2.1
    have f51 : gOf σ109_125 E 51 = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + 0)) := by
      rw [Nat.add_zero]
      exact hrow.2.2
    obtain ⟨-, -, p1, p2, p3⟩ := place h hj (show 0 + 4 ≤ a.n by omega) (by decide) f50 f51
    refine .done _ (.inr (.inr (.inl (At2.split (to_loop h hS hA hb0 hG hm hpc e109_125
      (fun x hx => (not_inLim_nil hx).elim)
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c109_125 hx))
      rfl rfl rfl rfl (fun i hi => hl i (by omega)) p1 p2 p3 ?_ ?_ fun hb' hG' => ?_)))))
    · show BinOp.apply .add .W64 (g 37) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 8)) = g 37 + _
      rw [add64, mul64]
      simp
    · show BinOp.apply .add .W64 (g 38) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 8)) = g 38 + _
      rw [add64, mul64]
      simp
    · refine ⟨?_, by
        unfold μ125 μHead
        exact rowM_same (hl 30 (by omega)) (by omega) (by omega)⟩
      refine ⟨⟨hb', hG'⟩, hmul.of_low hl, htw, j, hj, 0, hrow.of_low hl, rfl, by omega, rfl, rfl,
        ?_, ?_, hjn, hsame hm (writes_of_edgeOkF e109_125) (by decide)⟩
      · show g 37 = g 37 + _
        simp
      · show g 38 = g 38 + _
        simp

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
