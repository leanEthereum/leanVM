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
sym_walk w180 := run code (jumpTable code) cuts c180.i c180.S
sym_walk w203 := run code (jumpTable code) cuts c203.i c203.S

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

def σ180_203 : List (Nat × Sym) := [(60, tailTopS 0), (61, tailTopS 1), (62, tailTopS 2),
  (63, tailTopS 3), (64, v72 0), (65, v72 1), (66, v72 2), (67, v72 3)]

theorem e180_203 : callOk2 σ180_203 [] [] c180 c203 13 w180.S0 [(4, 0, 296)] [] [] = true := by
  heavy_decide
theorem c180_203 : (c180.dirty ++ [(4, 0, 296)] ++ []).all
    (covered σ180_203 (exOf [] []) c180 c203) = true := by decide
theorem r180_203 : w180.S0.reg .rsp = some (.ptr 4 0) ∧ w180.S0.reg .rdi = some (.var 54) ∧
    w180.S0.reg .rsi = some (.ptr 4 72) ∧ w180.S0.reg .rdx = some (.var 45) := by heavy_decide
theorem t180_203 : ∀ t < 4, ∀ u < 8, findWrite 4 (72 + 8 * t + u) w180.S0.mem =
    some (tailTopS t, u) := by heavy_decide

theorem e203_211 : callOk2 [] [] [] c203 c211 13 w203.S0 [(4, 0, 296)] [] [] = true := by
  heavy_decide
theorem c203_211 : (c203.dirty ++ [(4, 0, 296)] ++ []).all (covered [] (exOf [] []) c203 c211) =
    true := by decide
theorem r203_211 : w203.S0.reg .rsp = some (.ptr 4 0) ∧ w203.S0.reg .rdi = some (.var 55) ∧
    w203.S0.reg .rsi = some (.ptr 4 72) ∧ w203.S0.reg .rdx = some (.var 45) := by heavy_decide
theorem t203_211 : ∀ t < 4, ∀ u < 8, findWrite 4 (72 + 8 * t + u) w203.S0.mem =
    some (.bin .xor .W64 (.var (60 + t)) (.var (64 + t)), u) := by heavy_decide

/-- A word of the block from its row's address. -/
theorem blkAt_eq {a : LoneArgs} {d : DataMem} {p : BitVec 64} {r c t : Nat}
    (hp : p = a.blk + BitVec.ofNat 64 (8 * (r * a.n + c))) :
    kAt d (p + BitVec.ofNat 64 (8 * t)) = blkAt a d r (c + t) := by
  unfold blkAt
  rw [hp, addr_add]
  congr 3
  ring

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
    ∀ i < 8 * (a.n % 4), d.dmem.get? (fBase 296 m0 + BitVec.ofNat 64 (72 + i)) =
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
      (fun s => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) c180 (P180 S a m0) g' s ∧
        μTail a 1 g' < μTail a 0 g) st := by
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
  refine (buf_call hmc hSm h hS hA hb0 hG (fun r _ => by rw [hR])
    (Q := fun g' d => P180 S a m0 g' d ∧ μTail a 1 g' < μTail a 0 g)
    (fun r b n hr i hi hx => R13_outB h hS (by rw [← hR]; exact hr) hi (.inl hx)) hm hpc rfl rfl
    rfl rfl e168_180 (hlf _ (by decide))
    (fun d2 x hx => .inl (covered_all (gC_gok _ _ _ _ _) c168_180 hx))
    (fun d2 i hi => (gC_nil _ _ _ _).trans (hl i (by omega))) hrs hrd hrsi hrdx z168_180
    (o := 8 * ((a.half + j) * a.n + 4 * (a.n / 4))) (L := 8 * (a.n % 4)) (by omega) (by omega)
    (by omega) eU (by show g 45 = _; exact hmul.2.2.2.2.2.2.2.2.2.2.1)
    fun d2 hb2 hG2 hblk2 hbuf2 => ?_).mono fun _ h => At2.split h
  have hl2 : ∀ i < 55, gC σ168_180 [] [] E d2 i = g i := fun i hi => (gC_nil _ _ _ _).trans (hl i hi)
  refine ⟨?_, by unfold μTail; exact rowM_same (hl2 30 (by omega)) (by omega) (by omega)⟩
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
    rw [show E.base 4 = fBase 296 m0 from (base_of hR 4).trans rfl, addr_add,
      show 72 + 8 * t + u = 72 + (8 * t + u) by omega, show E.mem0 = st.data.dmem from rfl,
      hbuf (8 * t + u) (by omega), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), h54, addr_add,
      addr_add, addr_add, hblk2 (8 * (j * a.n + 4 * (a.n / 4)) + (8 * t + u)) (by omega),
      hblk1 (8 * (j * a.n + 4 * (a.n / 4)) + (8 * t + u)) (by omega)]
  · rw [hbuf2 i (by omega), ite_eq_left_of_eq_true _ _ (eq_true hi)]
    show _ = d2.dmem.get? (botTailS.eval E + _)
    rw [eU]

/-- **The row's tail after its third `memcpy`** (`c203`): row pair `j`, the bottom row's tail (ghost
`55`); the block as in `d0`, where the lanes before `n` rounded down to 4 are done, but for the top
row's tail, now its butterfly's (ghosts `60 …`); the bottom row's tail's words as in `d0` (ghosts
`64 …`). -/
def P203 (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ MulG a g ∧ a.tw ≠ 0 ∧ 0 < a.n % 4 ∧ ∃ j < a.half, MulRow a g j ∧
    g 55 = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + 4 * (a.n / 4))) ∧
    ∃ d0 : DataMem, Rows a m0.dmem d0 j (4 * (a.n / 4)) ∧
      (∀ i < 8 * a.be, ¬(8 * (j * a.n + 4 * (a.n / 4)) ≤ i ∧
          i < 8 * (j * a.n + 4 * (a.n / 4)) + 8 * (a.n % 4)) →
        d.dmem.get? (a.blk + BitVec.ofNat 64 i) = d0.get? (a.blk + BitVec.ofNat 64 i)) ∧
      ∀ t < a.n % 4, blkAt a d.dmem j (4 * (a.n / 4) + t) = K.ofLane (UInt64.ofBitVec (g (60 + t))) ∧
        K.ofLane (UInt64.ofBitVec (g (60 + t))) = blkAt a d0 j (4 * (a.n / 4) + t) +
          a.tw * blkAt a d0 (a.half + j) (4 * (a.n / 4) + t) ∧
        K.ofLane (UInt64.ofBitVec (g (64 + t))) = blkAt a d0 (a.half + j) (4 * (a.n / 4) + t)

omit [Host] in
/-- The ghosts `60 …` and `64 …` at `c203`. -/
theorem g60 [Kraken.Labels] {E : Env} {d2 : MachineData} {t : Nat} (ht : t < 4) :
    gC σ180_203 [] [] E d2 (60 + t) = (tailTopS t).eval E ∧
      gC σ180_203 [] [] E d2 (64 + t) = (v72 t).eval E := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl⟩

omit [Host] in
/-- A word as `K`, from its value. -/
theorem kAt_of_word {d : DataMem} {p v : BitVec 64} (h : wordOf d p 8 = v.toNat) :
    kAt d p = K.ofLane (UInt64.ofBitVec v) := by
  unfold kAt
  rw [h]
  apply K.ext
  simp

set_option maxHeartbeats 1000000 in
/-- **From the row's tail after its second `memcpy`**: the top row's tail's butterfly. -/
theorem c180_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 400 ≤ S)
    (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) c180 (P180 S a m0) g st) :
    Eventually (step1 Host.exe)
      (fun s => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) c203 (P203 S a m0) g' s ∧
        μTail a 2 g' < μTail a 1 g) st := by
  obtain ⟨⟨hb0, hG⟩, hmul, htw, hr4, j, hj, hrow, h53, h54, h55, hrows, hu56, hbuf⟩ := hA.p
  have hR := R_of rfl h hA hG
  have hbnw := blk_nw h
  have hbe := (nums a h).1
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  rw [offStack_iff hS0] at hbo
  have hg := frame_geom 296 (m0 := m0) (by omega)
  have hjt := Nat.mul_le_mul_right a.n (show j + 1 ≤ a.half by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a.half a.n] at hjt
  have hn4 : 4 * (a.n / 4) + a.n % 4 = a.n := by omega
  let E := c180.envAt k g st.data
  have h4 : E.regions[4]? = some (fBase 296 m0, 296) := by
    show (c180.regions g)[4]? = _; rw [hR]; rfl
  have hE4 : E.base 4 = fBase 296 m0 := Env.base_eq h4
  have hl : ∀ i < 60, gOf σ180_203 E i = g i := fun i hi => gOf_below hi (by decide)
  have htwK : K.ofLane (UInt64.ofBitVec (E.vars 29)) = a.tw := by
    rw [show E.vars 29 = g 29 from rfl, hmul.1]
  obtain ⟨hrs, hrd, hrsi, hrdx⟩ := r180_203
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w180 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hblk1 : ∀ i < 8 * a.be, st1.data.dmem.get? (a.blk + BitVec.ofNat 64 i) =
      st.data.dmem.get? (a.blk + BitVec.ofNat 64 i) := fun i hi =>
    hm.sameOutside_within hA.wf (writes_of_callOk2 e180_203) _ fun hx => by
      have hs := scr_of_inLim h hS (env := E) (by show (c180.regions g)[0]? = _; rw [hR]; rfl)
        (.inl h4) (lim := [(4, 0, 296)]) (by decide) hx
      rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at hs
      omega
  -- the bottom row's tail's word `t`, as the leaf loads it from the buffer
  have hv : ∀ t < a.n % 4, K.ofLane (UInt64.ofBitVec ((c180.envAt k g st.data).load 4 (72 + 8 * t) 8)) =
      blkAt a st.data.dmem (a.half + j) (4 * (a.n / 4) + t) := fun t ht => by
    rw [load_eq, hE4, ← blkAt_eq (d := st.data.dmem) (p := g 55) h55]
    unfold kAt
    congr 2
    congr 1
    refine wordOf_shift fun u hu => ?_
    rw [addr_add, show 72 + 8 * t + u = 72 + (8 * t + u) by omega,
      show E.mem0 = st.data.dmem from rfl, hbuf (8 * t + u) (by omega), addr_add]
  -- the top row's tail's word `t`, in ghost `56 + t`
  have hu : ∀ t < a.n % 4, K.ofLane (UInt64.ofBitVec ((c180.envAt k g st.data).vars (56 + t))) =
      blkAt a st.data.dmem j (4 * (a.n / 4) + t) := fun t ht => by
    rw [show (c180.envAt k g st.data).vars (56 + t) = g (56 + t) from rfl, hu56 t ht,
      ← blkAt_eq (d := st.data.dmem) (p := g 54) h54]
    rfl
  refine (row_call hmc hSm h hS hA hb0 hG hR hm hpc rfl rfl rfl rfl e180_203 (by decide) c180_203
    (Q := fun g' d => P203 S a m0 g' d ∧ μTail a 2 g' < μTail a 1 g)
    (fun d2 i hi => (gC_nil _ _ _ _).trans (hl i (by omega))) hrs hrd hrsi hrdx
    (o := 8 * (j * a.n + 4 * (a.n / 4))) (L := 8 * (a.n % 4)) (by omega) (by omega) (by omega)
    (by show g 54 = _; exact h54) (by show g 45 = _; exact hmul.2.2.2.2.2.2.2.2.2.2.1)
    fun d2 hb2 hG2 hblk2 => ?_).mono fun _ h => At2.split h
  have hl2 : ∀ i < 60, gC σ180_203 [] [] E d2 i = g i := fun i hi => (gC_nil _ _ _ _).trans (hl i hi)
  refine ⟨?_, by unfold μTail; exact rowM_same (hl2 30 (by omega)) (by omega) (by omega)⟩
  refine ⟨⟨hb2, hG2⟩, hmul.of_low fun i hi => hl2 i (by omega), htw, hr4, j, hj,
    hrow.of_low fun i hi => hl2 i (by omega), (hl2 55 (by omega)).trans h55, st.data.dmem, hrows,
    fun i hi hn => by rw [hblk2 i hi, ite_eq_right hn, hblk1 i hi], fun t ht => ⟨?_, ?_, ?_⟩⟩
  · rw [(g60 (by omega)).1, ← blkAt_eq (d := d2.dmem) (p := a.blk + BitVec.ofNat 64
      (8 * (j * a.n + 4 * (a.n / 4)))) rfl]
    refine kAt_of_word ?_
    have hw := word_write hm h4 (o := 72 + 8 * t) (by omega) fun u hu => by
      rw [show 72 + 8 * t + u = 72 + 8 * t + u from rfl]
      exact t180_203 t (by omega) u hu
    rw [← hw]
    refine wordOf_shift fun u hu => ?_
    rw [addr_add a.blk, addr_add a.blk,
      hblk2 (8 * (j * a.n + 4 * (a.n / 4)) + 8 * t + u) (by omega),
      ite_eq_left ⟨by omega, by omega⟩, addr_add (fBase 296 m0)]
    congr 3
    omega
  · rw [(g60 (by omega)).1, eval_tailTopS (by omega),
      show ∀ (x : K) (y : BitVec 64), K.ofLane (UInt64.ofBitVec (x.lane.toBitVec ^^^ y)) =
        x + K.ofLane (UInt64.ofBitVec y) from fun x y => K.ext rfl, hv t ht, htwK, hu t ht]
    ring
  · rw [(g60 (by omega)).2]
    exact hv t ht

omit [Host] in
/-- A word of the block where its bytes agree. -/
theorem blkAt_same {a : LoneArgs} {d d' : DataMem} {r l : Nat}
    (h : ∀ i < 8, d'.get? (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l) + i)) =
      d.get? (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l) + i))) : blkAt a d' r l = blkAt a d r l := by
  unfold blkAt kAt
  congr 2
  exact wordOf_congr fun i hi => by rw [addr_add]; exact h i hi

set_option maxHeartbeats 1000000 in
/-- **From the row's tail after its third `memcpy`**: the bottom row's tail's butterfly; row pair
`j` done. -/
theorem c203_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 400 ≤ S)
    (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) c203 (P203 S a m0) g st) :
    Eventually (step1 Host.exe)
      (fun s => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) c211 (P211 S a m0) g' s ∧
        μTail a 3 g' < μTail a 2 g) st := by
  obtain ⟨⟨hb0, hG⟩, hmul, htw, hr4, j, hj, hrow, h55, d0, hrows, hsame, htail⟩ := hA.p
  have hR := R_of rfl h hA hG
  have hbnw := blk_nw h
  have hbe := (nums a h).1
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  rw [offStack_iff hS0] at hbo
  have hg := frame_geom 296 (m0 := m0) (by omega)
  have hjt := Nat.mul_le_mul_right a.n (show a.half + j + 1 ≤ 2 * a.half by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm a.half a.n] at hjt
  have hn4 : 4 * (a.n / 4) + a.n % 4 = a.n := by omega
  let E := c203.envAt k g st.data
  have h4 : E.regions[4]? = some (fBase 296 m0, 296) := by
    show (c203.regions g)[4]? = _; rw [hR]; rfl
  obtain ⟨hrs, hrd, hrsi, hrdx⟩ := r203_211
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w203 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hblk1 : ∀ i < 8 * a.be, st1.data.dmem.get? (a.blk + BitVec.ofNat 64 i) =
      st.data.dmem.get? (a.blk + BitVec.ofNat 64 i) := fun i hi =>
    hm.sameOutside_within hA.wf (writes_of_callOk2 e203_211) _ fun hx => by
      have hs := scr_of_inLim h hS (env := E) (by show (c203.regions g)[0]? = _; rw [hR]; rfl)
        (.inl h4) (lim := [(4, 0, 296)]) (by decide) hx
      rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at hs
      omega
  refine (row_call hmc hSm h hS hA hb0 hG hR hm hpc rfl rfl rfl rfl e203_211 (by decide) c203_211
    (Q := fun g' d => P211 S a m0 g' d ∧ μTail a 3 g' < μTail a 2 g)
    (fun d2 i hi => (gC_nil _ _ _ _).trans (gOf_below hi (σ := []) (by decide))) hrs hrd hrsi hrdx
    (o := 8 * ((a.half + j) * a.n + 4 * (a.n / 4))) (L := 8 * (a.n % 4)) (by omega) (by omega)
    (by omega) (by show g 55 = _; exact h55) (by show g 45 = _; exact hmul.2.2.2.2.2.2.2.2.2.2.1)
    fun d2 hb2 hG2 hblk2 => ?_).mono fun _ h => At2.split h
  have hl2 : ∀ i, gC [] [] [] E d2 i = g i := fun i => rfl
  refine ⟨?_, by unfold μTail; exact rowM_same (hl2 30) (by omega) (by omega)⟩
  -- a word of the block outside the bottom row's tail: as before the leaf
  have hout : ∀ r < 2 * a.half, ∀ l < a.n, ¬(r = a.half + j ∧ 4 * (a.n / 4) ≤ l) →
      blkAt a d2.dmem r l = blkAt a st.data.dmem r l := fun r hr l hl hn => by
    have hx := word_apart (q := a.half + j) (c := 4 * (a.n / 4)) (m := a.n % 4) hl (by omega)
      fun ⟨h1, h2, _⟩ => hn ⟨h1, h2⟩
    have hrl := Nat.mul_le_mul_right a.n (show r + 1 ≤ 2 * a.half by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm a.half a.n] at hrl
    refine blkAt_same fun i hi => ?_
    rw [hblk2 _ (by omega), ite_eq_right (by omega), hblk1 _ (by omega)]
  have htop : ∀ t < a.n % 4, blkAt a d2.dmem j (4 * (a.n / 4) + t) =
      K.ofLane (UInt64.ofBitVec (g (60 + t))) := fun t ht => by
    rw [hout j (by omega) _ (by omega) (by omega)]
    exact (htail t ht).1
  refine ⟨⟨hb2, hG2⟩, hmul, htw, j, hj, hrow, ?_⟩
  have hfin := Rows.bfly_step (m := a.n % 4) (d' := d2.dmem) hrows hj (fun l h1 h2 => ?_)
    (fun l h1 h2 => ?_) (fun r hr l hl hn => ?_)
  · rwa [hn4] at hfin
  · obtain ⟨-, e2, -⟩ := htail (l - 4 * (a.n / 4)) (by omega)
    rw [show l = 4 * (a.n / 4) + (l - 4 * (a.n / 4)) by omega, htop _ (by omega), e2]
  · obtain ⟨-, -, e3⟩ := htail (l - 4 * (a.n / 4)) (by omega)
    rw [show l = 4 * (a.n / 4) + (l - 4 * (a.n / 4)) by omega, htop _ (by omega), ← e3,
      ← blkAt_eq (d := d2.dmem) (p := a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n +
        4 * (a.n / 4)))) rfl]
    have hw := word_write hm h4 (o := 72 + 8 * (l - 4 * (a.n / 4))) (by omega) fun u hu =>
      t203_211 _ (by omega) u hu
    rw [kAt_of_word (v := (Sym.bin .xor .W64 (.var (60 + (l - 4 * (a.n / 4))))
      (.var (64 + (l - 4 * (a.n / 4))))).eval E) (by
        rw [← hw]
        refine wordOf_shift fun u hu => ?_
        rw [addr_add a.blk, addr_add a.blk,
          hblk2 (8 * ((a.half + j) * a.n + 4 * (a.n / 4)) + 8 * (l - 4 * (a.n / 4)) + u) (by omega),
          ite_eq_left ⟨by omega, by omega⟩, addr_add (fBase 296 m0)]
        congr 3
        omega)]
    show K.ofLane (UInt64.ofBitVec (BinOp.apply .xor .W64 (g _) (g _))) = _
    rw [xor64]
    exact K.ext rfl
  · have hn' : ¬(r = a.half + j ∧ 4 * (a.n / 4) ≤ l) := fun ⟨h1, h2⟩ => hn ⟨.inr h1, h2, by omega⟩
    rw [hout r hr l hl hn']
    refine blkAt_same fun i hi => hsame _ (by
      have hrl := Nat.mul_le_mul_right a.n (show r + 1 ≤ 2 * a.half by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm a.half a.n] at hrl
      omega) ?_
    have hx := word_apart (q := j) (c := 4 * (a.n / 4)) (m := a.n % 4) hl (by omega)
      fun ⟨h1, h2, h3⟩ => hn ⟨.inl h1, h2, h3⟩
    omega

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
