module

public import ProverAsm.Commit.X64.RunLayers.Lone.MulCut
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Lone.MulKit
public meta import ProverAsm.Commit.X64.RunLayers.Lone.MulCut
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4

/-!
# The lone-layer closure: the mul loop four lanes at a time (`c125`)

Each of `w125`'s leaves but the first (a panic) writes the butterfly of four lanes (`mulTopS`,
`mulBotS`), then: the next four lanes (`c125`); at `n` rounded down to 4, with `n mod 4 = 0`, the
return after the last row pair or the next row's head (`c109`); else the row's tail through the
first `memcpy` (`c168`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure4 LeanVM.Parameters

set_option Elab.async false

sym_walk w125 := run code (jumpTable code) cuts c125.i c125.S

@[expose] public section

def σ125_125 : List (Nat × Sym) := [(48, .bin .add .W64 (.lit 4) (.var 48)),
  (49, .bin .add .W64 (.var 49) (.lit 1)), (50, .bin .add .W64 (.var 50) (.lit 32)),
  (51, .bin .add .W64 (.var 51) (.lit 32))]

/-- The top row's tail, from `j · n` (ghost `52`). -/
def tail52S : Sym :=
  .bin .add .W64 (.bin .add .W64 (.var 33) (.bin .mul .W64 (.var 52) (.lit 8)))
    (.bin .mul .W64 (.var 43) (.lit 8))

def σ125_168 : List (Nat × Sym) :=
  [(53, .bin .add .W64 (.var 47) (.bin .mul .W64 (.var 52) (.lit 8))), (54, tail52S)]

theorem e125_125 : edgeOkF 18 σ125_125 c125 c125 13 w125.S1 [(13, 0, 32), (14, 0, 32)] = true := by
  decide +kernel
theorem x125_2 : exitOk 48 c125.toCut w125.S2 (.var 16) [(13, 0, 32), (14, 0, 32)] = true := by
  decide +kernel
theorem e125_109 : edgeOkF 18 σNext c125 c109 13 w125.S3 [(13, 0, 32), (14, 0, 32)] = true := by
  decide +kernel
theorem e125_168 : callOk2 σ125_168 [] [] c125 c168 13 w125.S4
    [(4, 0, 296), (13, 0, 32), (14, 0, 32)] [(4, 72, 104)] [] = true := by decide +kernel
theorem c125_125 : [(0, 0, 48), (4, 0, 296)].all (covered σ125_125 [] c125 c125) = true := by decide
theorem c125_109 : [(0, 0, 48), (4, 0, 296)].all (covered σNext [] c125 c109) = true := by decide
theorem c125_168 : [(0, 0, 48), (4, 0, 296), (4, 72, 104)].all
    (covered σ125_168 (exOf [] []) c125 c168) = true := by decide
theorem s125_168 : (c125.dirty ++ [(4, 0, 296), (13, 0, 32), (14, 0, 32)] ++ [(4, 72, 104)]).all
    (fun q => [(0, 0, 48), (4, 0, 296), (4, 72, 104)].contains q ||
      [(13, 0, 32), (14, 0, 32)].contains q) = true := by decide
theorem r125_168 : w125.S4.reg .rsp = some (.ptr 4 0) ∧ w125.S4.reg .rdi = some (.ptr 4 72) ∧
    w125.S4.reg .rsi = some tail52S ∧ w125.S4.reg .rdx = some (.var 45) := by decide +kernel
theorem z125_168 : ∀ t < 4, ∀ u < 8, findWrite 4 (72 + 8 * t + u) w125.S4.mem = some (.lit 0, u) := by
  decide +kernel
theorem t125_1 : ∀ t < 4, ∀ u < 8, findWrite 13 (8 * t + u) w125.S1.mem = some (mulTopS t, u) := by
  decide +kernel
theorem b125_1 : ∀ t < 4, ∀ u < 8, findWrite 14 (8 * t + u) w125.S1.mem = some (mulBotS t, u) := by
  decide +kernel
theorem t125_2 : ∀ t < 4, ∀ u < 8, findWrite 13 (8 * t + u) w125.S2.mem = some (mulTopS t, u) := by
  decide +kernel
theorem b125_2 : ∀ t < 4, ∀ u < 8, findWrite 14 (8 * t + u) w125.S2.mem = some (mulBotS t, u) := by
  decide +kernel
theorem t125_3 : ∀ t < 4, ∀ u < 8, findWrite 13 (8 * t + u) w125.S3.mem = some (mulTopS t, u) := by
  decide +kernel
theorem b125_3 : ∀ t < 4, ∀ u < 8, findWrite 14 (8 * t + u) w125.S3.mem = some (mulBotS t, u) := by
  decide +kernel
theorem t125_4 : ∀ t < 4, ∀ u < 8, findWrite 13 (8 * t + u) w125.S4.mem = some (mulTopS t, u) := by
  decide +kernel
theorem b125_4 : ∀ t < 4, ∀ u < 8, findWrite 14 (8 * t + u) w125.S4.mem = some (mulBotS t, u) := by
  decide +kernel

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-- The cuts `c125`'s walk reaches. -/
def After125 (k S : Nat) (a : LoneArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c125 (P125 S a m0) g st ∧ μ125 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c109 (P109 S a m0) g st ∧ μHead a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c168 (P168 S a m0) g st ∧ μTail a 0 g < M)

set_option maxHeartbeats 1000000 in
/-- **Four lanes on the mul path.** -/
theorem c125_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpec Sm) (hSm : Sm + 400 ≤ S)
    (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) c125 (P125 S a m0) g st) :
    Eventually (step1 Host.exe) (After125 k S a m0 (μ125 a g)) st := by
  obtain ⟨⟨hb0, hG⟩, hmul, htw, j, hj, c, hrow, hc4, hcn, h48, h49, h50, h51, h52, hrows⟩ := hA.p
  obtain ⟨h29, h31, h32, h33, h39, h40, h41, h42, h43, h44, h45, h46, h47⟩ := hmul
  have hn4 : 4 * (a.n / 4) ≤ a.n := Nat.mul_div_le _ _
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hhw : a.half < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  have hbnw := blk_nw h
  have hbe := (nums a h).1
  have t48 : (g 48).toNat = c := by
    rw [h48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = a.env := (hA.fixed.regs .rdi).trans (pre_parts h).2.2.1
  have hRA := R_two (B := c125.toCut) rfl h17 h5 hG
  have e50 : g 50 = a.blk + BitVec.ofNat 64 (8 * (j * a.n + c)) := by
    rw [h50, hrow.2.1, addr_add, Nat.mul_add]
  have e51 : g 51 = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + c)) := by
    rw [h51, hrow.2.2, addr_add, Nat.mul_add]
  obtain ⟨-, -, b50, b50', b51⟩ := place h hj (show c + 4 ≤ a.n by omega) (by decide) e50 e51
  let E := c125.envAt k g st.data
  have hR13 : ∀ r < 13, (c125.regions g)[r]? = (R13 a m0)[r]? := fun r hr => by
    rw [hRA, List.getElem?_append_left (by simp [R13, R10]; omega)]
  have h13 : E.regions[13]? = some (a.blk + BitVec.ofNat 64 (8 * (j * a.n + c)), 32) := by
    show (c125.regions g)[13]? = _
    rw [hRA, ← e50]
    rfl
  have h14 : E.regions[14]? = some (a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + c)), 32) := by
    show (c125.regions g)[14]? = _
    rw [hRA, ← e51]
    rfl
  have hblk : ∀ {l : List (Nat × Nat × Nat)},
      l.all (fun q => (q.1 == 13 || q.1 == 14) && decide (q.2.2 ≤ 32)) = true →
      ∀ x, InLim E l x → InRange a.blk (8 * a.be) x := fun hl =>
    inBlk2 h13 h14 (by rw [← e50]; omega) (by rw [← e50]; omega) (by rw [← e51]; omega)
      (by rw [← e51]; omega) hbnw hl
  have hlim : ∀ x, InLim E [(13, 0, 32), (14, 0, 32)] x →
      InRange a.blk (8 * a.be) x ∨ scratch m0 S x := fun x hx => .inl (hblk (by decide) x hx)
  have htwK : K.ofLane (UInt64.ofBitVec (E.vars 29)) = a.tw := by
    rw [show E.vars 29 = g 29 from rfl, h29]
  have hchunk : ∀ {Sy : SState} {st' : MachineState} {lim : List (Nat × Nat × Nat)},
      Match E Sy st'.data →
      (∀ t < 4, ∀ u < 8, findWrite 13 (8 * t + u) Sy.mem = some (mulTopS t, u)) →
      (∀ t < 4, ∀ u < 8, findWrite 14 (8 * t + u) Sy.mem = some (mulBotS t, u)) →
      writesWithin Sy lim = true →
      (∀ x, InLim E lim x → InLim E [(13, 0, 32), (14, 0, 32)] x ∨
        ¬InRange a.blk (8 * a.be) x) → Rows a m0.dmem st'.data.dmem j (c + 4) :=
    fun hm ht hb hw hl => Rows.mchunk hm hA.wf hrows htwK hj (by omega) hbnw hbe h13 h14
      (by decide) (by decide) ht hb hw hl
  have hcount : ∀ b : Bool, (!CmpOp.apply .eq .W64 (g 41)
      (BinOp.apply .add .W64 (g 49) (BitVec.ofNat 64 1))) = b →
      (c + 4 = 4 * (a.n / 4) ↔ b = false) := fun b hb => by
    rw [eq64, add64, h41, h49, ← BitVec.ofNat_add, ofNat_beq (by omega) (by omega)] at hb
    subst hb
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    omega
  have hlast : ∀ b : Bool, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1))
      (g 32) = b → (j + 1 = a.half ↔ b = true) := fun b hb => by
    rw [eq64, add64, hrow.1, h32, ← BitVec.ofNat_add, ofNat_beq (by omega) hhw] at hb
    subst hb
    simp
  have hmod : ∀ b : Bool, CmpOp.apply .eq .W64 (g 44) (BitVec.ofNat 64 0) = b →
      (a.n % 4 = 0 ↔ b = true) := fun b hb => by
    rw [eq64, h44, ofNat_beq (by omega) (by decide)] at hb
    subst hb
    simp
  have hmul : MulG a g := ⟨h29, h31, h32, h33, h39, h40, h41, h42, h43, h44, h45, h46, h47⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w125
    ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ =>
      (stop_fin4 hp hA (by rw [hRA]; rfl) hm wP328 (by simp [stopEntries]) hpc (by decide)).mono
        fun _ h => .inl h,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next four lanes
    have hc8 : c + 8 ≤ 4 * (a.n / 4) := by
      have := (hcount _ hc.1).not.mpr (by simp)
      omega
    have hl : ∀ i < 48, gOf σ125_125 E i = g i := fun i hi => gOf_below hi (by decide)
    have g48' : gOf σ125_125 E 48 = BitVec.ofNat 64 (c + 4) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 48) = _
      rw [add64, h48, ← BitVec.ofNat_add, Nat.add_comm]
    have g50' : gOf σ125_125 E 50 = g 37 + BitVec.ofNat 64 (8 * (c + 4)) := by
      show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 32) = _
      rw [add64, h50, addr_add]
      congr 2
    have g51' : gOf σ125_125 E 51 = g 38 + BitVec.ofNat 64 (8 * (c + 4)) := by
      show BinOp.apply .add .W64 (g 51) (BitVec.ofNat 64 32) = _
      rw [add64, h51, addr_add]
      congr 2
    have f50 : gOf σ125_125 E 50 = a.blk + BitVec.ofNat 64 (8 * (j * a.n + (c + 4))) := by
      rw [g50', hrow.2.1, addr_add]
      congr 2
      ring
    have f51 : gOf σ125_125 E 51 = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + (c + 4))) := by
      rw [g51', hrow.2.2, addr_add]
      congr 2
      ring
    obtain ⟨-, -, p1, p2, p3⟩ := place h hj (show c + 4 + 4 ≤ a.n by omega) (by decide) f50 f51
    have hs : ∀ q : Nat, BinOp.apply .add .W64 (g q) (BinOp.apply .mul .W64
        (gOf σ125_125 E 48) (BitVec.ofNat 64 8)) = g q + BitVec.ofNat 64 (8 * (c + 4)) := fun q => by
      rw [add64, mul64, g48', ← BitVec.ofNat_mul, Nat.mul_comm]
    refine .done _ (.inr (.inl (At2.split (to_loop h hS hA hb0 hG hm hpc e125_125 hlim
      (cov_loop (fr := [(0, 0, 48), (4, 0, 296)]) (l := [(13, 0, 32), (14, 0, 32)]) rfl c125_125
        (fun x hx => hblk (by decide) x hx))
      rfl rfl rfl rfl (fun i hi => hl i (by omega)) p1 p2 p3 ?_ ?_ fun hb' hG' => ?_))))
    · show BinOp.apply .add .W64 (g 37) (BinOp.apply .mul .W64 (gOf σ125_125 E 48)
        (BitVec.ofNat 64 8)) = _
      rw [hs, g50', show BitVec.ofInt 64 0 = 0#64 from by decide, BitVec.add_zero]
    · show BinOp.apply .add .W64 (g 38) (BinOp.apply .mul .W64 (gOf σ125_125 E 48)
        (BitVec.ofNat 64 8)) = _
      rw [hs, g51', show BitVec.ofInt 64 0 = 0#64 from by decide, BitVec.add_zero]
    · refine ⟨?_, by
        unfold μ125
        refine rowM_same (hl 30 (by omega)) ?_ (by rw [t48]; omega)
        rw [g48', t48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega⟩
      refine ⟨⟨hb', hG'⟩, hmul.of_low hl, htw, j, hj, c + 4, hrow.of_low hl, by omega, by omega,
        g48', ?_, g50', g51', h52, hchunk hm t125_1 b125_1 (writes_of_edgeOkF e125_125)
          fun x hx => .inl hx⟩
      show BinOp.apply .add .W64 (g 49) (BitVec.ofNat 64 1) = _
      rw [add64, h49, ← BitVec.ofNat_add]
      congr 1
      omega
  · -- the row's end, the last row pair: the return
    have hj1 := (hlast _ hc.1).mpr rfl
    have hm4 := (hmod _ hc.2.1).mpr rfl
    have hcl := (hcount _ hc.2.2.1).mpr rfl
    have hr := hchunk hm t125_2 b125_2 (writes_of_exitOk x125_2) fun x hx => .inl hx
    rw [show c + 4 = a.n by omega] at hr
    have hr' := hr.next
    rw [hj1] at hr'
    exact .done _ (.inl (ret_fin hA hb0 hm hpc x125_2 hlim hr'))
  · -- the row's end: the next row's head
    have hj1 : j + 1 < a.half := by
      have := (hlast _ hc.1).not.mpr (by simp)
      omega
    have hm4 := (hmod _ hc.2.1).mpr rfl
    have hcl := (hcount _ hc.2.2.1).mpr rfl
    have hr := hchunk hm t125_3 b125_3 (writes_of_edgeOkF e125_109) fun x hx => .inl hx
    rw [show c + 4 = a.n by omega] at hr
    have hl : ∀ i < 30, gOf σNext E i = g i := fun i hi => gOf_below hi (by decide)
    exact .done _ (.inr (.inr (.inl (At2.split (to_row h hS hA hb0 hG hm hpc e125_109 hlim
      (cov_loop (fr := [(0, 0, 48), (4, 0, 296)]) (l := [(13, 0, 32), (14, 0, 32)]) rfl c125_109
        (fun x hx => hblk (by decide) x hx))
      rfl rfl rfl (fun i hi => hl i (by omega)) fun hb' hG' =>
        ⟨mul_next hb' hG' hmul htw hrow hj1 hr, rowM_next hrow.1 (next30 hrow.1) hj hhw _ _⟩)))))
  · -- the row's tail
    have hm4 : 0 < a.n % 4 := by
      have := (hmod _ hc.1).not.mpr (by simp)
      omega
    have hcl := (hcount _ hc.2.1).mpr rfl
    have hr := hchunk hm t125_4 b125_4 (writes_of_callOk2 e125_168) fun x hx => by
      rcases inLim_split (fr := [(4, 0, 296)]) (l := [(13, 0, 32), (14, 0, 32)])
        (by decide) hx with hx | hx
      · refine .inr fun hb => ?_
        have hs := scr_of_inLim (a := a) h hS (env := E)
          (by show (c125.regions g)[0]? = _; rw [hRA]; rfl)
          (.inl (by show (c125.regions g)[4]? = _; rw [hRA]; rfl)) (lim := [(4, 0, 296)])
          (by decide) hx
        have := blk_not_out h hS hb
        obtain ⟨hS0, -⟩ := stack_facts h
        obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
        rw [offStack_iff hS0] at hbo
        rw [inRange_iff hbnw] at hb
        rw [scratch_iff hS0] at hs
        omega
      · exact .inl hx
    rw [hcl] at hr
    have hl : ∀ i < 53, gOf σ125_168 E i = g i := fun i hi => gOf_below hi (by decide)
    obtain ⟨hrs, hrd, hrsi, hrdx⟩ := r125_168
    have hsrc : tail52S.eval E = a.blk + BitVec.ofNat 64 (8 * (j * a.n + 4 * (a.n / 4))) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 33) (BinOp.apply .mul .W64 (g 52)
        (BitVec.ofNat 64 8))) (BinOp.apply .mul .W64 (g 43) (BitVec.ofNat 64 8)) = _
      rw [add64, add64, mul64, mul64, h33, h52, h43, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul,
        addr_add]
      congr 2
      ring
    refine (tail_call hmc hSm h hS hA hb0 hG hR13 (fun r b n hr i hi hx => ?_) hm hpc e125_168
      (fun x hx => ?_) (fun d2 x hx => ?_) (fun d2 i hi => (gC_nil _ _ _ _).trans (hl i hi))
      hrs hrd hrsi hrdx z125_168 hj ⟨h29, h31, h32, h33, h39, h40, h41, h42, h43, h44, h45, h46, h47⟩
      hrow htw hm4 hr hsrc (by show g 45 = _; rw [h45]) (fun d2 => ?_) (fun d2 => rfl)).mono
      fun _ ⟨g', hA', h30⟩ => .inr (.inr (.inr ⟨g', hA', by
        unfold μTail μ125
        exact rowM_same h30 (by rw [t48]; omega) (by rw [t48]; omega)⟩))
    · by_cases hr13 : r < 13
      · rw [hR13 r hr13] at hr
        exact R13_outB h hS hr hi (.inl hx)
      · rw [hRA] at hr
        have : r = 13 ∨ r = 14 := by
          by_contra hne
          rw [List.getElem?_eq_none (by simp [R13, R10]; omega)] at hr
          cases hr
        rcases this with rfl | rfl
        · simp [R13, R10] at hr
          obtain ⟨rfl, rfl⟩ := hr
          refine blk_not_out h hS ?_ hx
          rw [inRange_iff hbnw, toNat_add_ofNat _ _ (by omega)]
          omega
        · simp [R13, R10] at hr
          obtain ⟨rfl, rfl⟩ := hr
          refine blk_not_out h hS ?_ hx
          rw [inRange_iff hbnw, toNat_add_ofNat _ _ (by omega)]
          omega
    · rcases inLim_split (fr := [(4, 0, 296)]) (l := [(13, 0, 32), (14, 0, 32)]) (by decide) hx with
        hx | hx
      · exact .inr (scr_of_inLim h hS (by show (c125.regions g)[0]? = _; rw [hRA]; rfl)
          (.inl (by show (c125.regions g)[4]? = _; rw [hRA]; rfl)) (by decide) hx)
      · exact .inl (hblk (by decide) x hx)
    · rcases inLim_split s125_168 hx with hx | hx
      · exact .inl (covered_all (gC_gok _ _ _ _ _) c125_168 hx)
      · exact .inr (hblk (by decide) x hx)
    · show BinOp.apply .add .W64 (g 47) (BinOp.apply .mul .W64 (g 52) (BitVec.ofNat 64 8)) = _
      rw [add64, mul64, h47, h52, ← BitVec.ofNat_mul, addr_add]
      congr 2
      ring

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
