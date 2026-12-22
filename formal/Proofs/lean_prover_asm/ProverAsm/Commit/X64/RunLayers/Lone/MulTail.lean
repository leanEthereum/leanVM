module

public import ProverAsm.Commit.X64.RunLayers.Lone.Mul211
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Lone.MulKit
public meta import ProverAsm.Commit.X64.RunLayers.Lone.MulCut
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4

/-!
# The lone-layer closure: a mul row's tail (`c168`, `c180`, `c203`)

The row's last `n mod 4` lanes go through the frame's buffer at offset `72`: `c168` copies the
bottom row's tail there (its top row's tail, copied there before, saved in ghosts `56 …`), `c180`
computes the top row's words and copies them to the top row, `c203` the bottom row's and copies them
to the bottom row; then the row's end `c211`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure4 LeanVM.Parameters

set_option Elab.async false

sym_walk w168 := run code (jumpTable code) cuts c168.i c168.S

@[expose] public section

/-- The bottom row's tail, from the bottom row (ghost `53`). -/
def botTailS : Sym := .bin .add .W64 (.var 53) (.bin .mul .W64 (.var 43) (.lit 8))

def σ168_180 : List (Nat × Sym) :=
  [(55, botTailS), (56, v72 0), (57, v72 1), (58, v72 2), (59, v72 3)]

theorem e168_180 : callOk2 σ168_180 [] [] c168 c180 13 w168.S0 [(4, 0, 296)] [(4, 72, 104)] [] =
    true := by heavy_decide
theorem c168_180 : (c168.dirty ++ [(4, 0, 296)] ++ [(4, 72, 104)]).all
    (covered σ168_180 (exOf [] []) c168 c180) = true := by decide
theorem r168_180 : w168.S0.reg .rsp = some (.ptr 4 0) ∧ w168.S0.reg .rdi = some (.ptr 4 72) ∧
    w168.S0.reg .rsi = some botTailS ∧ w168.S0.reg .rdx = some (.var 45) := by heavy_decide
theorem z168_180 : ∀ t < 4, ∀ u < 8, findWrite 4 (72 + 8 * t + u) w168.S0.mem = some (.lit 0, u) := by
  heavy_decide

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-- **The row's tail after its second `memcpy`** (`c180`): row pair `j`, its lanes before `n`
rounded down to 4 done; the bottom row (ghost `53`), the top row's tail (`54`) and the bottom row's
(`55`); the top row's tail's words in ghosts `56 …`, the bottom row's tail's bytes in the frame's
buffer at offset `72`. -/
def P180 (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ MulG a g ∧ a.tw ≠ 0 ∧ 0 < a.n % 4 ∧ ∃ j < a.half, MulRow a g j ∧
    g 53 = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n)) ∧
    g 54 = a.blk + BitVec.ofNat 64 (8 * (j * a.n + 4 * (a.n / 4))) ∧
    g 55 = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + 4 * (a.n / 4))) ∧
    Rows a m0.dmem d.dmem j (4 * (a.n / 4)) ∧
    (∀ t < a.n % 4, g (56 + t) = BitVec.ofNat 64 (wordOf d.dmem (g 54 + BitVec.ofNat 64 (8 * t)) 8)) ∧
    ∀ i < 8 * (a.n % 4), d.dmem.get? (fBase m0 + BitVec.ofNat 64 (72 + i)) =
      d.dmem.get? (g 55 + BitVec.ofNat 64 i)

omit [Host] in
/-- The ghosts `56 …` at `c180`: the words `c168`'s leaf loads from the frame's buffer. -/
theorem g56 [Kraken.Labels] {E : Env} {d2 : MachineData} {t : Nat} (ht : t < 4) :
    gC σ168_180 [] [] E d2 (56 + t) = (v72 t).eval E := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 1000000 in
/-- **From the row's tail after its first `memcpy`.** -/
theorem c168_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 400 ≤ S)
    (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) c168 (P168 S a m0) g st) :
    Eventually (step1 Host.exe)
      (fun s => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) c180 (P180 S a m0) g' s) st := by
  obtain ⟨⟨hb0, hG⟩, hmul, htw, hr4, j, hj, hrow, h53, h54, hrows, hbuf⟩ := hA.p
  have hR := R_of rfl h hA hG
  have hbnw := blk_nw h
  have hbe := (nums a h).1
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  rw [offStack_iff hS0] at hbo
  have hjn := Nat.mul_le_mul_right a.n (show a.half + j + 1 ≤ 2 * a.half by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm a.half a.n] at hjn
  have hn4 : 4 * (a.n / 4) + a.n % 4 = a.n := by omega
  have hjt := Nat.mul_le_mul_right a.n (show j + 1 ≤ a.half by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a.half a.n] at hjt
  let E := c168.envAt k g st.data
  have hlf := lim_frames (E := E) h hS (by show (c168.regions g)[0]? = _; rw [hR]; rfl)
    (by show (c168.regions g)[4]? = _; rw [hR]; rfl)
  have hl : ∀ i < 55, gOf σ168_180 E i = g i := fun i hi => gOf_below hi (by decide)
  have eU : botTailS.eval E = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + 4 * (a.n / 4))) := by
    show BinOp.apply .add .W64 (g 53) (BinOp.apply .mul .W64 (g 43) (BitVec.ofNat 64 8)) = _
    rw [add64, mul64, h53, hmul.2.2.2.2.2.2.2.2.1, ← BitVec.ofNat_mul, addr_add]
    congr 2
    ring
  obtain ⟨hrs, hrd, hrsi, hrdx⟩ := r168_180
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w168 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hblk1 : ∀ i < 8 * a.be, st1.data.dmem.get? (a.blk + BitVec.ofNat 64 i) =
      st.data.dmem.get? (a.blk + BitVec.ofNat 64 i) := fun i hi =>
    hm.sameOutside_within hA.wf (writes_of_callOk2 e168_180) _ fun hx => by
      have hs := scr_of_inLim h hS (env := E) (by show (c168.regions g)[0]? = _; rw [hR]; rfl)
        (.inl (by show (c168.regions g)[4]? = _; rw [hR]; rfl)) (lim := [(4, 0, 296)])
        (by decide) hx
      rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at hs
      omega
  refine buf_call hmc hSm h hS hA hb0 hG (fun r _ => by rw [hR])
    (fun r b n hr i hi hx => R13_outB h hS (by rw [← hR]; exact hr) hi (.inl hx)) hm hpc rfl rfl
    rfl rfl e168_180 (hlf _ (by decide))
    (fun d2 x hx => .inl (covered_all (gC_gok _ _ _ _ _) c168_180 hx))
    (fun d2 i hi => (gC_nil _ _ _ _).trans (hl i (by omega))) hrs hrd hrsi hrdx z168_180
    (o := 8 * ((a.half + j) * a.n + 4 * (a.n / 4))) (L := 8 * (a.n % 4)) (by omega) (by omega)
    (by omega) eU (by show g 45 = _; exact hmul.2.2.2.2.2.2.2.2.2.2.1)
    fun d2 hb2 hG2 hblk2 hbuf2 => ?_
  have hl2 : ∀ i < 55, gC σ168_180 [] [] E d2 i = g i := fun i hi => (gC_nil _ _ _ _).trans (hl i hi)
  have hT : (a.blk + BitVec.ofNat 64 (8 * (j * a.n + 4 * (a.n / 4)))).toNat =
      a.blk.toNat + 8 * (j * a.n + 4 * (a.n / 4)) := toNat_add_ofNat _ _ (by omega)
  refine ⟨⟨hb2, hG2⟩, hmul.of_low fun i hi => hl2 i (by omega), htw, hr4, j, hj,
    hrow.of_low fun i hi => hl2 i (by omega), (hl2 53 (by omega)).trans h53,
    (hl2 54 (by omega)).trans h54, eU, hrows.frame fun i hi => (hblk2 i hi).trans (hblk1 i hi),
    fun t ht => ?_, fun i hi => ?_⟩
  · rw [g56 (by omega), show (v72 t).eval E = E.load 4 (72 + 8 * t) 8 from rfl, load_eq,
      (hl2 54 (by omega)).trans h54]
    congr 1
    refine wordOf_shift fun u hu => ?_
    rw [show E.base 4 = fBase m0 from (base_of hR 4).trans rfl, addr_add,
      show 72 + 8 * t + u = 72 + (8 * t + u) by omega, show E.mem0 = st.data.dmem from rfl,
      hbuf (8 * t + u) (by omega), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), h54, addr_add,
      addr_add, addr_add, hblk2 (8 * (j * a.n + 4 * (a.n / 4)) + (8 * t + u)) (by omega),
      hblk1 (8 * (j * a.n + 4 * (a.n / 4)) + (8 * t + u)) (by omega)]
  · rw [hbuf2 i (by omega), ite_eq_left_of_eq_true _ _ (eq_true hi)]
    show _ = d2.dmem.get? (botTailS.eval E + _)
    rw [eU]

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
