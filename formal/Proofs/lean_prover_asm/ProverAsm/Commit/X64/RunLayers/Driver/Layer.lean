module

public import ProverAsm.Commit.X64.RunLayers.Driver.Ret
public import ProverAsm.Commit.X64.RunLayers.Driver.Radix

/-!
# `run_layers`' driver: from the layers' head

From `c44` (`Inv44`, layer `L` in ghost `20`) the code picks the sweep's radix `r` and its geometry: `2^(L - outer)`
blocks (ghost `22`) of `2^(N - L)` rows, `block_elems` words (`24`), the slabs' rows `2^(N - L - r)` (`23`), the
shift `N - L` (`25`). With every block to run it goes to the sweep's loop (`c250`, `c261`, `c275`, block `0` in
ghost `26`), with live rows to the live loop (`c117`, `c173`, `c229`, the first row's address and the rows left in
ghosts `27`, `28`), and with no live row on to the next head or the return.

`SwP r done`: a sweep from layer `L` of radix `r`, the blocks `done` says swept (`Swept`), the others as the
sweep's input `Inp` reads them; the model's call the model's loop after the sweep. `AllP`, `LvP`: in the loop
over every block (`doneA`, the blocks below ghost `26`), over the live rows' runs (`doneL`, the runs before row
`len - g 28`). `c44_step`: from the head.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt ProverAsm.Contract.Commit.Equiv
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- Where the sweep reads: the source while ghost `21` is not zero, else the buffer. -/
def inP (a : RunLayersArgs) (g : Nat → BitVec 64) : BitVec 64 := if g 21 = 0 then a.bufPtr else g 21

/-- The live rows, none without `live`. -/
def liveRows (a : RunLayersArgs) : List Nat := (a.live.map (·.2)).getD []

/-- Every block's loop: the blocks below ghost `26` swept. -/
def doneA (g : Nat → BitVec 64) (x : Nat) : Bool := decide (x < (g 26).toNat)

/-- The live loop: the blocks of the live rows before row `len - g 28` swept. -/
def doneL (a : RunLayersArgs) (g : Nat → BitVec 64) (x : Nat) : Bool :=
  liveDone (liveRows a) (a.N - (g 20).toNat) ((liveRows a).length - (g 28).toNat) x

/-- **A sweep** from layer `g 20` of radix `r`, the blocks `done` swept. -/
def SwP [Kraken.Labels] (r : Nat) (done : (Nat → BitVec 64) → Nat → Bool) (S : Nat) (a : RunLayersArgs)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base S a m0 d ∧ G8 m0 g ∧ a.first ≤ (g 20).toNat ∧ (g 20).toNat < a.N ∧ radixLayers (a.N - (g 20).toNat) = r ∧
    (g 21 = 0 ∨ ((g 20).toNat = a.first ∧ ∃ xs, a.src = some (g 21, xs))) ∧
    g 22 = BitVec.ofNat 64 (2 ^ ((g 20).toNat - a.outer)) ∧ g 23 = BitVec.ofNat 64 (2 ^ (a.N - (g 20).toNat - r)) ∧
    g 24 = BitVec.ofNat 64 (a.numNtts * 2 ^ (a.N - (g 20).toNat)) ∧ g 25 = BitVec.ofNat 64 (a.N - (g 20).toNat) ∧
    ∃ Inp Old : Buf, ∃ f, a.N - ((g 20).toNat + r) ≤ f ∧
      (∀ q < 2 ^ (a.N - a.outer), ∀ l < a.numNtts, target a q l =
        runLayersLoop (AdditiveNtt.standard a.dim) a.N a.outer a.sub (liveM a) f ((g 20).toNat + r)
          (liveMask (liveM a) (a.N - (g 20).toNat)
            (sweep (AdditiveNtt.standard a.dim) a.N a.outer a.sub (g 20).toNat Inp) Old)
          (liveMask (liveM a) (a.N - (g 20).toNat)
            (sweep (AdditiveNtt.standard a.dim) a.N a.outer a.sub (g 20).toNat Inp) Old) q l) ∧
      (∀ q < 2 ^ (a.N - a.outer), ∀ l < a.numNtts, done g (q / 2 ^ (a.N - (g 20).toNat)) = false →
        bufAt d.dmem (inP a g) a.numNtts q l = Inp q l) ∧
      Swept d.dmem a.bufPtr a.numNtts (2 ^ (a.N - a.outer)) (2 ^ (a.N - (g 20).toNat)) (done g)
        (sweep (AdditiveNtt.standard a.dim) a.N a.outer a.sub (g 20).toNat Inp) Old

/-- **Every block's loop**, at block `g 26`. -/
def AllP [Kraken.Labels] (r S : Nat) (a : RunLayersArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  SwP r doneA S a m0 g d ∧ (g 26).toNat < 2 ^ ((g 20).toNat - a.outer) ∧ a.live = none

/-- **The live loop**, at a run's first row `len - g 28`, its address in ghosts `27` and `32`. -/
def LvP [Kraken.Labels] (r S : Nat) (a : RunLayersArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  SwP r (doneL a) S a m0 g d ∧ ∃ p rs, a.live = some (p, rs) ∧ (g 28).toNat ≤ rs.length ∧ 0 < (g 28).toNat ∧
    g 27 = p + BitVec.ofNat 64 (8 * (rs.length - (g 28).toNat)) ∧ g 32 = g 27 ∧
    RunStart rs (a.N - (g 20).toNat) (rs.length - (g 28).toNat)

/-! ## The measure

Layers left first (`lay`, `W` a layer), then within a sweep the blocks left (`μAll`, `μRet`) or the live rows left
(`μLv`, `μRun`, `μEnd`), each below `W - 1`, the head's (`μHead`). -/

/-- A layer's weight in the measure, above any sweep's. -/
def W : Nat := 2 ^ 70

/-- The layers left, weighted. -/
def lay (a : RunLayersArgs) (g : Nat → BitVec 64) : Nat := W * (a.N - (g 20).toNat)

/-- At the layers' head. -/
def μHead (a : RunLayersArgs) (g : Nat → BitVec 64) : Nat := lay a g + (W - 1)

/-- At every block's loop's head: the blocks left. -/
def μAll (a : RunLayersArgs) (g : Nat → BitVec 64) : Nat := lay a g + (2 * ((g 22).toNat - (g 26).toNat) + 1)

/-- After every block's loop's call. -/
def μRet (a : RunLayersArgs) (g : Nat → BitVec 64) : Nat := lay a g + (2 * ((g 22).toNat - (g 26).toNat) + 2)

/-- At a live run's first row: the rows left. -/
def μLv (a : RunLayersArgs) (g : Nat → BitVec 64) : Nat := lay a g + (4 * (g 28).toNat + 1)

/-- Within a live run: the rows left after the run's so far. -/
def μRun (a : RunLayersArgs) (g : Nat → BitVec 64) : Nat := lay a g + (4 * ((g 28).toNat - (g 29).toNat) + 3)

/-- After a live run's call. -/
def μEnd (a : RunLayersArgs) (g : Nat → BitVec 64) : Nat := lay a g + (4 * ((g 28).toNat - (g 29).toNat) + 2)

/-- A sweep's part of the measure is below a layer's. -/
theorem inner_lt (x : BitVec 64) {c : Nat} (hc : c ≤ 3) : 4 * x.toNat + c < W - 1 := by
  unfold W; have := x.isLt; omega

/-- A layer on: the measure drops by a layer. -/
theorem lay_next {a : RunLayersArgs} {g g' : Nat → BitVec 64} (h : (g 20).toNat < (g' 20).toNat)
    (hN : (g' 20).toNat ≤ a.N) : lay a g' + W ≤ lay a g := by
  unfold lay
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega)

/-- **From a sweep's cut on to the next layer's head.** -/
theorem μHead_next {a : RunLayersArgs} {g g' : Nat → BitVec 64} (h : (g 20).toNat < (g' 20).toNat)
    (hN : (g' 20).toNat ≤ a.N) : μHead a g' < lay a g := by
  have := lay_next h hN
  unfold μHead
  have : 0 < W := by unfold W; decide
  omega

/-- **From the head into a sweep**, the layer kept. -/
theorem lt_μHead {a : RunLayersArgs} {g g' : Nat → BitVec 64} (h : g' 20 = g 20) {c : Nat} (hc : c < W - 1) :
    lay a g' + c < μHead a g := by
  unfold μHead lay; rw [h]; omega

/-! ## The sweep's numbers -/

theorem shl_ofNat {n s : Nat} (hs : s < 64) (h : n * 2 ^ s < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (n * 2 ^ s) := by
  rw [shl64 _ _ hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) h),
    Nat.mod_eq_of_lt h]

/-- **The sweep's numbers**, from layer `L` of `N` and `outer_log`. -/
theorem sw_vals [Kraken.Labels] {E : Env} {L N o n r : Nat} (h20 : E.vars 20 = BitVec.ofNat 64 L)
    (h9 : E.vars 9 = BitVec.ofNat 64 N) (h16 : (Sym.load 2 16 8).eval E = BitVec.ofNat 64 o)
    (h0 : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 n) (hL : L < N) (hN : N ≤ 63) (ho : o ≤ L)
    (hn : n * 2 ^ (N - L) < 2 ^ 64) (hr : r ≤ N - L) :
    nbS.eval E = BitVec.ofNat 64 (2 ^ (L - o)) ∧ shS.eval E = BitVec.ofNat 64 (N - L) ∧
      beS.eval E = BitVec.ofNat 64 (n * 2 ^ (N - L)) ∧ (chS r).eval E = BitVec.ofNat 64 (2 ^ (N - L - r)) := by
  have hsh : shS.eval E = BitVec.ofNat 64 (N - L) := by
    show shOf (BinOp.apply .sub .W64 (E.vars 9) (E.vars 20)) = _
    rw [sub64, h9, h20, ofNat_sub (by omega) (by omega)]
    exact shOf_small ⟨N - L, by omega⟩
  refine ⟨?_, hsh, ?_, ?_⟩
  · show nbOf (E.vars 20) ((Sym.load 2 16 8).eval E) = _
    rw [h20, h16]
    exact nbOf_small ⟨L, by omega⟩ ⟨o, by omega⟩ ho
  · show BinOp.apply .shl .W64 ((Sym.load 2 0 8).eval E) (shS.eval E) = _
    rw [h0, hsh, shl_ofNat (by omega) hn]
  · show BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (shS.eval E)) (BitVec.ofNat 64 r) = _
    have hp : 2 ^ (N - L) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [hsh, shl_ofNat (by omega) (by rw [Nat.one_mul]; exact hp), Nat.one_mul, shr64 _ _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
      Nat.shiftRight_eq_div_pow, Nat.pow_div hr (by decide),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hp)]

/-- `r` layers on from `L`, as the code adds them. -/
theorem next20 [Kraken.Labels] {E : Env} {L r : Nat} (h20 : E.vars 20 = BitVec.ofNat 64 L) (hr : L + r < 2 ^ 64) :
    (sv (σNext r) 20).eval E = BitVec.ofNat 64 (L + r) := by
  unfold σNext sv
  by_cases h1 : r = 1
  · subst h1
    show BinOp.apply .add .W64 (E.vars 20) (BitVec.ofNat 64 1) = _
    rw [add64, h20, ← BitVec.ofNat_add]
  · simp only [h1, ite_false, List.lookup, show (20 == 20) = true from rfl, Option.getD_some]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 r) (E.vars 20) = _
    rw [add64, h20, ← BitVec.ofNat_add, Nat.add_comm]

section
variable [Host] {k S : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- A byte off the scratch stack is not in the frame's first `224` bytes. -/
theorem not_lim0 (h : RunLayersPre S a m0) (hS : 224 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232)) {x : BitVec 64}
    (hx : ¬scratch m0 S x) : ¬InLim env [(0, 0, 224)] x := fun hl => hx (lim0_scr h hS h0 hl)

/-- The rows of a slice off the stack, kept by a leaf that writes only the frame's first `224` bytes. -/
theorem bufAt_keep_off (h : RunLayersPre S a m0) (hS : 224 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232)) {d d' : DataMem}
    (hs : SameOutside d d' (InLim env [(0, 0, 224)])) {p : BitVec 64} (hp : OffStack m0 S p (bufLen a))
    {r l : Nat} (hr : r < 2 ^ (a.N - a.outer)) (hl : l < a.numNtts) :
    bufAt d' p a.numNtts r l = bufAt d p a.numNtts r l := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, hlen, -⟩ := pre_main h
  rw [offStack_iff hS0] at hp
  have hrn : (r + 1) * a.numNtts ≤ 2 ^ (a.N - a.outer) * a.numNtts := Nat.mul_le_mul_right _ hr
  refine bufAt_frame hs fun i hi => not_lim0 h hS h0 fun hx => ?_
  rw [scratch_iff hS0, addr_add, toNat_add_ofNat _ _ (by unfold bufLen at hp; rw [Nat.add_mul] at hrn; omega)] at hx
  unfold bufLen at hp
  rw [Nat.add_mul] at hrn
  omega

/-- The sweep's input slice is off the stack. -/
theorem inP_off (h : RunLayersPre S a m0) {g : Nat → BitVec 64}
    (h21 : g 21 = 0 ∨ ((g 20).toNat = a.first ∧ ∃ xs, a.src = some (g 21, xs))) :
    OffStack m0 S (inP a g) (bufLen a) := by
  unfold inP
  split_ifs with h0
  · exact (pre_mem h).2.2.2.1
  · obtain ⟨-, xs, hsq⟩ := h21.resolve_left h0
    have hs := pre_src h
    rw [hsq] at hs
    obtain ⟨-, -, -, hxl, -, hxo, -⟩ := hs
    unfold bufLen; rw [← hxl]; exact hxo

/-- **A sweep's start**: the model's loop one sweep on, no block swept, the input as the head's. -/
theorem swP_start (h : RunLayersPre S a m0) (hS : 224 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232)) {g g' : Nat → BitVec 64}
    {d d' : MachineData} (hI : Inv44 S a m0 g d) (hs : SameOutside d.dmem d'.dmem (InLim env [(0, 0, 224)]))
    (hb' : Base S a m0 d') (hG' : G8 m0 g') (h20 : g' 20 = g 20) (h21 : g' 21 = g 21) {r : Nat}
    (hr : radixLayers (a.N - (g 20).toNat) = r)
    (h22 : g' 22 = BitVec.ofNat 64 (2 ^ ((g 20).toNat - a.outer)))
    (h23 : g' 23 = BitVec.ofNat 64 (2 ^ (a.N - (g 20).toNat - r)))
    (h24 : g' 24 = BitVec.ofNat 64 (a.numNtts * 2 ^ (a.N - (g 20).toNat)))
    (h25 : g' 25 = BitVec.ofNat 64 (a.N - (g 20).toNat)) {done : (Nat → BitVec 64) → Nat → Bool}
    (hd : ∀ x, done g' x = false) : SwP r done S a m0 g' d' := by
  obtain ⟨-, -, hfL, hLN, h21c, f, hf, htgt⟩ := hI
  obtain ⟨f', hf', hnext⟩ := runLayersLoop_next (AdditiveNtt.standard a.dim) a.N a.outer a.sub (liveM a)
    hLN hf (inBuf a g d.dmem) (bufAt d.dmem a.bufPtr a.numNtts)
  have hio : inBuf a g d.dmem = bufAt d.dmem (inP a g) a.numNtts := by
    unfold inBuf inP; split_ifs <;> rfl
  unfold SwP
  rw [h20, h21, h22, h23, h24, h25]
  refine ⟨hb', hG', hfL, hLN, hr, h21c, rfl, rfl, rfl, rfl, inBuf a g d.dmem, bufAt d.dmem a.bufPtr a.numNtts, f',
    by rw [← hr]; exact hf', fun q hq l hl => by rw [htgt q hq l hl, hnext, hr], fun q hq l hl _ => ?_,
    fun q hq l hl => ?_⟩
  · show bufAt d'.dmem (inP a g') a.numNtts q l = _
    rw [show inP a g' = inP a g by unfold inP; rw [h21], hio]
    exact bufAt_keep_off h hS h0 hs (inP_off h h21c) hq hl
  · simp only [hd, Bool.false_eq_true, ite_false]
    exact bufAt_keep_off h hS h0 hs (pre_mem h).2.2.2.1 hq hl

/-! ## The head's leaves -/

/-- The head's facts: its regions, layer, `N`, the stack arguments' words. -/
theorem head_vals (h : RunLayersPre S a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g st) :
    c44.regions g = R8 m0 ∧ (c44.envAt k g st.data).vars 20 = BitVec.ofNat 64 (g 20).toNat ∧
      (c44.envAt k g st.data).vars 9 = BitVec.ofNat 64 a.N ∧
      (Sym.load 2 0 8).eval (c44.envAt k g st.data) = BitVec.ofNat 64 a.numNtts ∧
      (Sym.load 2 16 8).eval (c44.envAt k g st.data) = BitVec.ofNat 64 a.outer ∧
      (Sym.load 2 32 8).eval (c44.envAt k g st.data) = BitVec.ofNat 64 (stackArg m0 5) ∧
      (Sym.load 2 40 8).eval (c44.envAt k g st.data) = BitVec.ofNat 64 (stackArg m0 6) := by
  obtain ⟨hb0, hG, -⟩ := hA.p
  obtain ⟨-, -, -, -, -, hr9, h1, -, h3, -⟩ := pre_main h
  have hR : c44.regions g = R8 m0 := R8_of rfl hA.fixed.base_eq hG
  refine ⟨hR, ofNat_of_toNat rfl, (hA.fixed.regs .r9).trans (ofNat_of_toNat hr9), ?_, ?_,
    load2 (j := 4) h hR hb0 (by decide), load2 (j := 5) h hR hb0 (by decide)⟩
  · rw [← h1]; exact load2 (j := 0) h hR hb0 (by decide)
  · rw [← h3]; exact load2 (j := 2) h hR hb0 (by decide)

omit [Host] in
/-- With live rows and none of them, a sweep keeps every row. -/
theorem mask_nil {p : BitVec 64} (hp : a.live = some (p, [])) (k : Nat) (X Y : Buf) :
    liveMask (liveM a) k X Y = Y := by
  funext q l
  simp [liveMask, liveBlock, liveM, hp]

/-- **On to the next head**, no live row: the buffer kept. -/
theorem head_next (h : RunLayersPre S a m0) (hS : 224 ≤ S) {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g st)
    (hm : Match (c44.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + c44.i)) {r : Nat}
    (hok : edgeOkF 20 (σNext r) c44 c44 3 Sy [(0, 0, 224)] = true)
    (hcv : (c44.dirty ++ [(0, 0, 224)]).all (covered (σNext r) [] c44 c44) = true)
    (hr : radixLayers (a.N - (g 20).toNat) = r) (hlt : (g 20).toNat + r < a.N) {p : BitVec 64}
    (hp : a.live = some (p, [])) :
    ∃ g', At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g' st' ∧ μHead a g' < μHead a g := by
  obtain ⟨hb0, hG, hfL, hLN, h21c, f, hf, htgt⟩ := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ho, -, hN, -⟩ := pre_main h
  obtain ⟨hR, v20, -⟩ := head_vals h hA
  let E := c44.envAt k g st.data
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232) := by
    show (c44.regions g)[0]? = _; rw [hR]; rfl
  have hw := writes_of_edgeOkF hok
  have hb := base_step hb0 rfl rfl hA.wf hm hw fun x hx => .inr (lim0_scr h hS h0 hx)
  have hs := hm.sameOutside_within hA.wf hw
  have e20 : gOf (σNext r) E 20 = BitVec.ofNat 64 ((g 20).toNat + r) := next20 v20 (by omega)
  have e20n : (gOf (σNext r) E 20).toNat = (g 20).toNat + r := by
    rw [e20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e21 : gOf (σNext r) E 21 = 0 := by unfold σNext; split <;> rfl
  have hG' : G8 m0 (gOf (σNext r) E) := by unfold σNext; split <;> exact hG
  have hR' : c44.regions (gOf (σNext r) E) = R8 m0 := R8_of rfl hA.fixed.base_eq hG'
  obtain ⟨f', hf', hnext⟩ := runLayersLoop_next (AdditiveNtt.standard a.dim) a.N a.outer a.sub (liveM a) hLN hf
    (inBuf a g st.data.dmem) (bufAt st.data.dmem a.bufPtr a.numNtts)
  have hr1 := radixLayers_pos (a.N - (g 20).toNat) (by omega)
  refine ⟨_, hA.nextF (B := c44) hm hpc (k0 := 20) (σ := σNext r) (p := 3) (lim := [(0, 0, 224)]) hok
    (fresh2_none (by decide)) (argAl_ok hR') (fun q hq => by cases hq)
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)) fun hx => hx.elim)
    ⟨hb, hG', by rw [e20n]; omega, by rw [e20n]; exact hlt, .inl e21, f', by rw [e20n, ← hr]; exact hf',
      fun q hq l hl => ?_⟩,
    (μHead_next (by rw [e20n]; omega) (by rw [e20n]; omega)).trans_le (Nat.le_add_right _ _)⟩
  rw [htgt q hq l hl, hnext, mask_nil hp, e20n, hr]
  unfold inBuf
  rw [e21]
  simp only [↓reduceIte]
  refine runLayersLoop_congr a.dim a.N a.outer a.sub (pre_dim h).1 (liveM a) a.numNtts _ _ _ _ _ _ (by omega)
    (fun q' hq' j hj => ?_) q hq l hl
  have := bufAt_keep h hS h0 hs hq' hj
  exact ⟨this.symm, this.symm⟩

/-- **The return from the head**, no live row and no layer left after the sweep's. -/
theorem head_ret (h : RunLayersPre S a m0) (hS : 224 ≤ S) {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g st)
    (hm : Match (c44.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c44.envAt k g st.data)))
    (hok : exitOk 224 c44.toCut Sy (.var 16) [(0, 0, 224)] = true) {r : Nat}
    (hr : radixLayers (a.N - (g 20).toNat) = r) (hge : a.N ≤ (g 20).toNat + r) {p : BitVec 64}
    (hp : a.live = some (p, [])) : Fin S a m0 st' := by
  obtain ⟨hb0, hG, hfL, hLN, h21c, f, hf, htgt⟩ := hA.p
  obtain ⟨hR, -⟩ := head_vals h hA
  obtain ⟨f', hf', hnext⟩ := runLayersLoop_next (AdditiveNtt.standard a.dim) a.N a.outer a.sub (liveM a) hLN hf
    (inBuf a g st.data.dmem) (bufAt st.data.dmem a.bufPtr a.numNtts)
  refine ret_fin h hS hA hR hb0 hm hpc hok fun q hq l hl => ?_
  rw [htgt q hq l hl, hnext, mask_nil hp, hr, runLayersLoop_stop _ _ _ _ _ (by omega)]

/-- The rows the code may read are below `2^64` words: `num_ntts · 2^(N - L)` among them. -/
theorem be_lt (h : RunLayersPre S a m0) {L : Nat} (ho : a.outer ≤ L) :
    a.numNtts * 2 ^ (a.N - L) < 2 ^ 64 := by
  obtain ⟨-, -, -, hlen, -⟩ := pre_main h
  obtain ⟨hbnw, -⟩ := buf_off h
  have : a.numNtts * 2 ^ (a.N - L) ≤ a.buf.length := by
    rw [hlen, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  unfold bufLen at hbnw
  have := a.bufPtr.isLt
  omega

/-- **To a sweep's loop**: the leaf's ghosts `σSw r`, its other ghosts the head's. -/
theorem head_sw (h : RunLayersPre S a m0) (hS : 224 ≤ S) {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g st)
    (hm : Match (c44.envAt k g st.data) Sy st'.data) {σ : List (Nat × Sym)} {r : Nat}
    (hw : writesWithin Sy [(0, 0, 224)] = true) (hr : radixLayers (a.N - (g 20).toNat) = r)
    (hσ : ∀ j, j < 22 → gOf σ (c44.envAt k g st.data) j = g j)
    (hσ22 : sv σ 22 = nbS) (hσ23 : sv σ 23 = chS r) (hσ24 : sv σ 24 = beS) (hσ25 : sv σ 25 = shS)
    {done : (Nat → BitVec 64) → Nat → Bool} (hd : ∀ x, done (gOf σ (c44.envAt k g st.data)) x = false) :
    SwP r done S a m0 (gOf σ (c44.envAt k g st.data)) st'.data := by
  obtain ⟨hb0, hG, hfL, hLN, -⟩ := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ho, -, hN, -⟩ := pre_main h
  obtain ⟨hR, v20, v9, v0, v16, -⟩ := head_vals h hA
  let E := c44.envAt k g st.data
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232) := by
    show (c44.regions g)[0]? = _; rw [hR]; rfl
  have hb := base_step hb0 rfl rfl hA.wf hm hw fun x hx => .inr (lim0_scr h hS h0 hx)
  obtain ⟨n22, n25, n24, n23⟩ := sw_vals (r := r) v20 v9 v16 v0 hLN hN (by omega) (be_lt h (by omega))
    (hr ▸ radixLayers_le _)
  exact swP_start h hS h0 hA.p (hm.sameOutside_within hA.wf hw) hb ⟨hσ 18 (by omega) ▸ hG.1, hσ 19 (by omega) ▸ hG.2⟩
    (hσ 20 (by omega)) (hσ 21 (by omega)) hr
    (by show (sv σ 22).eval E = _; rw [hσ22]; exact n22) (by show (sv σ 23).eval E = _; rw [hσ23]; exact n23)
    (by show (sv σ 24).eval E = _; rw [hσ24]; exact n24) (by show (sv σ 25).eval E = _; rw [hσ25]; exact n25) hd

/-- No live rows' address: no live rows. -/
theorem live_none (h : RunLayersPre S a m0) (h5 : decide (stackArg m0 5 = 0) = true) : a.live = none := by
  have hl := pre_live h
  revert hl
  cases a.live with
  | none => intro; rfl
  | some q =>
    obtain ⟨p, rs⟩ := q
    intro hq
    have h0 : p.toNat = (0 : BitVec 64).toNat := hq.1.symm.trans (of_decide_eq_true h5)
    exact absurd (BitVec.eq_of_toNat_eq h0) hq.2.1

/-- **To every block's loop** (`c250`, `c261`, `c275`), without live rows. -/
theorem head_all (h : RunLayersPre S a m0) (hS : 224 ≤ S) {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g st)
    (hm : Match (c44.envAt k g st.data) Sy st'.data) {B : Cut2} (hpc : st'.pc = Host.addrOf (k + B.i)) {r : Nat}
    (hBrs : B.rs = rs2) (hBal : B.aliases = argAl) (hBbd : B.bounds = [])
    (hok : edgeOkF 20 (σAll r) c44 B 3 Sy [(0, 0, 224)] = true)
    (hcv : (c44.dirty ++ [(0, 0, 224)]).all (covered (σAll r) [] c44 B) = true)
    (hr : radixLayers (a.N - (g 20).toNat) = r) (hnl : a.live = none) :
    ∃ g', At2 k m0 224 (Out S a m0) NoH B (AllP r S a m0) g' st' ∧ μAll a g' < μHead a g := by
  obtain ⟨-, hG, -⟩ := hA.p
  let E := c44.envAt k g st.data
  have hw := writes_of_edgeOkF hok
  have hlow : ∀ j, j < 22 → gOf (σAll r) E j = g j := fun j hj => gOf_below hj fun q hq => by
    simp only [σAll, σSw, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  have e26 : gOf (σAll r) E 26 = BitVec.ofNat 64 0 := rfl
  have hsw := head_sw h hS hA hm (σ := σAll r) hw hr hlow rfl rfl rfl rfl (done := doneA)
    (fun x => by show decide (x < (gOf (σAll r) E 26).toNat) = false; rw [e26]; simp)
  have hR' : B.regions (gOf (σAll r) E) = R8 m0 :=
    R8_of hBrs ((hlow 17 (by omega)).trans hA.fixed.base_eq) hsw.2.1
  refine ⟨_, hA.nextF (B := B) hm hpc (k0 := 20) (σ := σAll r) (p := 3) (lim := [(0, 0, 224)]) hok
    (fresh2_none (by rw [hBrs]; decide)) (fun q hq => argAl_ok hR' q (hBal ▸ hq))
    (fun q hq => by rw [hBbd] at hq; cases hq)
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)) fun hx => hx.elim)
    ⟨hsw, ?_, hnl⟩, lt_μHead (hlow 20 (by omega)) (by
      have := inner_lt (gOf (σAll r) (c44.envAt k g st.data) 22) (c := 3) (by decide); omega)⟩
  rw [e26, hlow 20 (by omega)]
  simp

/-- The live rows' first row: data memory, off the stack, apart from the buffer. -/
theorem row_facts (h : RunLayersPre S a m0) {p : BitVec 64} {rs : List Nat} (hp : a.live = some (p, rs))
    {i : Nat} (hi : i < rs.length) :
    Mapped m0.dmem (p + BitVec.ofNat 64 (8 * i)) 8 ∧ (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i ∧
      p.toNat + 8 * rs.length ≤ 2 ^ 64 ∧
      (p.toNat + 8 * rs.length ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ p.toNat) ∧
      Apart p (8 * rs.length) a.bufPtr (bufLen a) := by
  obtain ⟨hS0, -⟩ := stack_facts h
  have hl := pre_live h
  rw [hp] at hl
  obtain ⟨-, -, -, hu, -, -, hoff, hap⟩ := hl
  rw [offStack_iff hS0] at hoff
  exact ⟨fun j hj => by rw [addr_add]; exact usize_mapped (hu i hi) (by omega) (by omega),
    toNat_add_ofNat _ _ (by omega), hoff.1, hoff.2, hap⟩

omit [Host] in
/-- The stack arguments' aliases, at a cut with `R8`'s regions and more. -/
theorem argAl_ok' [Kraken.Labels] {B : Cut} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    {L : List (BitVec 64 × Nat)} (hR : B.regions g = R8 m0 ++ L) :
    ∀ q ∈ argAl, q.1.eval (B.env g d ret) = (B.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h0 : (B.env g d ret).base 0 = rspOf m0 - BitVec.ofNat 64 224 := by rw [base_of hR]; rfl
  have h2 : (B.env g d ret).base 2 = rspOf m0 + BitVec.ofNat 64 8 := by rw [base_of hR]; rfl
  intro q hq
  simp only [argAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · show (B.env g d ret).base 0 + _ = (B.env g d ret).base 2 + _
    rw [h0, h2, BitVec.add_assoc]
    exact shift_eq _ (by decide)

/-- **To the live loop** (`c117`, `c173`, `c229`), its first row a region. -/
theorem head_live (h : RunLayersPre S a m0) (hS : 224 ≤ S) {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g st)
    (hm : Match (c44.envAt k g st.data) Sy st'.data) {B : Cut2} (hpc : st'.pc = Host.addrOf (k + B.i)) {r : Nat}
    (hBrs : B.rs = rs2 ++ [(32, 8)]) (hBal : B.aliases = argAl ++ [(.var 27, 3, 0)]) (hBbd : B.bounds = [])
    (hBro : B.ro = [1, 2, 3]) (hBborn : B.born = [])
    (hok : edgeOkF 20 (σLive r) c44 B 3 Sy [(0, 0, 224)] = true)
    (hcv : (c44.dirty ++ [(0, 0, 224)]).all (covered (σLive r) [] c44 B) = true)
    (hr : radixLayers (a.N - (g 20).toNat) = r) {p : BitVec 64} {rs : List Nat} (hp : a.live = some (p, rs))
    (hne : 0 < rs.length) :
    ∃ g', At2 k m0 224 (Out S a m0) NoH B (LvP r S a m0) g' st' ∧ μLv a g' < μHead a g := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, v32, v40⟩ := head_vals h hA
  obtain ⟨hbnw, -⟩ := buf_off h
  have hl := pre_live h
  rw [hp] at hl
  obtain ⟨h5, -, h6, -⟩ := hl
  obtain ⟨hmap, -, hpnw, hpoff, hpap⟩ := row_facts h hp hne
  let E := c44.envAt k g st.data
  have hw := writes_of_edgeOkF hok
  have hlow : ∀ j, j < 22 → gOf (σLive r) E j = g j := fun j hj => gOf_below hj fun q hq => by
    simp only [σLive, σSw, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  have e27 : gOf (σLive r) E 27 = p := by
    show (Sym.load 2 32 8).eval E = p
    rw [v32, h5, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e32 : gOf (σLive r) E 32 = p := e27
  have e28n : (gOf (σLive r) E 28).toNat = rs.length := by
    show ((Sym.load 2 40 8).eval E).toNat = _
    rw [v40, h6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega)]
  have hsw := head_sw h hS hA hm (σ := σLive r) hw hr hlow rfl rfl rfl rfl (done := doneL a)
    (fun x => by
      unfold doneL
      rw [show (gOf (σLive r) (c44.envAt k g st.data) 28).toNat = rs.length from e28n]
      simp [liveRows, hp, liveDone])
  have hR' : B.regions (gOf (σLive r) E) = R8 m0 ++ [(p, 8)] := by
    show B.rs.map (fun q => (gOf (σLive r) E q.1, q.2)) = _
    rw [hBrs]
    show [(gOf (σLive r) E 17, 232), (gOf (σLive r) E 18, 8), (gOf (σLive r) E 19, 48),
      (gOf (σLive r) E 32, 8)] = _
    rw [hlow 17 (by omega), hA.fixed.base_eq, hsw.2.1.1, hsw.2.1.2, e32]
    rfl
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hp0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
  rw [hp0] at hmap
  refine ⟨_, hA.nextF (B := B) hm hpc (k0 := 20) (σ := σLive r) (p := 3) (lim := [(0, 0, 224)]) hok
    ?_ (fun q hq => ?_) (fun q hq => by rw [hBbd] at hq; cases hq)
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)) fun hx => hx.elim)
    ⟨hsw, p, rs, hp, by rw [e28n], by rw [e28n]; exact hne, by rw [e27, e28n, Nat.sub_self]; simp,
      e32.trans e27.symm, ?_⟩, lt_μHead (hlow 20 (by omega)) (inner_lt _ (by decide))⟩
  · intro r3 hr3 b n hb
    have hlt := regions_lt (B := B.toCut) hb
    have hl4 : B.rs.length = 4 := by rw [hBrs]; rfl
    obtain rfl : r3 = 3 := by omega
    rw [hR'] at hb
    cases hb
    refine ⟨fun i hi => hk _ (hmap i hi), by unfold NoWrap; omega, fun r2 b2 n2 hne2 hb2 hor => ?_,
      fun _ i hi hout => ?_, fun hb => by simp [hBborn] at hb⟩
    · have hr2 : r2 ∉ B.ro := hor.resolve_left (by rw [hBro]; simp)
      rw [hBro] at hr2
      have hlt2 := regions_lt (B := B.toCut) hb2
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr2
      obtain rfl : r2 = 0 := by omega
      rw [hR'] at hb2
      cases hb2
      unfold Apart
      rw [rsp_sub (by omega)]
      omega
    · rw [out_iff h hS, toNat_add_ofNat _ _ (by omega)] at hout
      rcases hout with hout | hout
      · omega
      · rw [inRange_iff hbnw, toNat_add_ofNat _ _ (by omega)] at hout
        unfold Apart at hpap
        omega
  · rw [hBal] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact argAl_ok' hR' q hq
    · simp only [List.mem_singleton] at hq
      subst hq
      have hb3 : (B.envAt k (gOf (σLive r) E) st'.data).base 3 = p := (base_of hR' 3).trans rfl
      show gOf (σLive r) E 27 = (B.envAt k (gOf (σLive r) E) st'.data).base 3 + BitVec.ofInt 64 0
      rw [hb3, e27]
      simp
  · show RunStart rs _ (rs.length - (gOf (σLive r) E 28).toNat)
    rw [e28n, Nat.sub_self]
    intro h0
    exact absurd h0 (Nat.lt_irrefl 0)

/-! ## From the head -/

omit [Host] in
theorem beq_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun he => hxy (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this)
    simp [this, hxy]

/-- Where the head goes. -/
def After44 (k S : Nat) (a : RunLayersArgs) (m0 : MachineData) (g0 : Nat → BitVec 64) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g st ∧ μHead a g < μHead a g0) ∨
    (∃ g, At2 k m0 224 (Out S a m0) NoH c250 (AllP 3 S a m0) g st ∧ μAll a g < μHead a g0) ∨
    (∃ g, At2 k m0 224 (Out S a m0) NoH c261 (AllP 2 S a m0) g st ∧ μAll a g < μHead a g0) ∨
    (∃ g, At2 k m0 224 (Out S a m0) NoH c275 (AllP 1 S a m0) g st ∧ μAll a g < μHead a g0) ∨
    (∃ g, At2 k m0 224 (Out S a m0) NoH c117 (LvP 3 S a m0) g st ∧ μLv a g < μHead a g0) ∨
    (∃ g, At2 k m0 224 (Out S a m0) NoH c173 (LvP 2 S a m0) g st ∧ μLv a g < μHead a g0) ∨
    (∃ g, At2 k m0 224 (Out S a m0) NoH c229 (LvP 1 S a m0) g st ∧ μLv a g < μHead a g0)

/-- **From the layers' head.** -/
theorem c44_step (hp : Placed code k) (h : RunLayersPre S a m0) (hS : 224 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g st) :
    Eventually (step1 Host.exe) (After44 k S a m0 g) st := by
  obtain ⟨-, -, hfL, hLN, -⟩ := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ho, -, hN, -⟩ := pre_main h
  obtain ⟨-, v20, v9, -, -, v32, v40⟩ := head_vals h hA
  let E := c44.envAt k g st.data
  have hleft : leftSym.eval E = BitVec.ofNat 64 (a.N - (g 20).toNat) := by
    show BinOp.apply .sub .W64 (E.vars 9) (E.vars 20) = _
    rw [sub64, v9, v20, ofNat_sub (by omega) (by omega)]
  have vrad := radSym_eval E hleft (by omega)
  have hr0 := radixLayers_pos (a.N - (g 20).toNat) (by omega)
  have hr3 := radixLayers_le_three (a.N - (g 20).toNat)
  have hrad : ∀ c < 4, ∀ b, (SBool.cmp .eq .W64 (radSym leftSym) (.lit c)).eval E = b →
      decide (radixLayers (a.N - (g 20).toNat) = c) = b := fun c hc b hb => by
    have hb' : CmpOp.apply .eq .W64 ((radSym leftSym).eval E) ((Sym.lit c).eval E) = b := hb
    rw [vrad, show (Sym.lit c).eval E = BitVec.ofNat 64 c from rfl, eq64, beq_ofNat (by omega) (by omega)] at hb'
    exact hb'
  have hradn : ∀ c < 4, ∀ b, (SBool.not (SBool.cmp .eq .W64 (radSym leftSym) (.lit c))).eval E = b →
      decide (radixLayers (a.N - (g 20).toNat) = c) = !b := fun c hc b hb => by
    have hb' : (!(SBool.cmp .eq .W64 (radSym leftSym) (.lit c)).eval E) = b := hb
    rw [hrad c hc _ rfl]
    subst hb'; simp
  have hw5 : stackArg m0 5 < 2 ^ 64 := LeafHash.wordOf_lt _ _ le_rfl
  have hw6 : stackArg m0 6 < 2 ^ 64 := LeafHash.wordOf_lt _ _ le_rfl
  have hz5 : ∀ b, (SBool.cmp .eq .W64 (.load 2 32 8) (.lit 0)).eval E = b → decide (stackArg m0 5 = 0) = b :=
    fun b hb => by
      have hb' : CmpOp.apply .eq .W64 ((Sym.load 2 32 8).eval E) ((Sym.lit 0).eval E) = b := hb
      rw [v32, show (Sym.lit 0).eval E = BitVec.ofNat 64 0 from rfl, eq64, beq_ofNat hw5 (by decide)] at hb'
      exact hb'
  have hz6 : ∀ b, (SBool.cmp .eq .W64 (.load 2 40 8) (.lit 0)).eval E = b → decide (stackArg m0 6 = 0) = b :=
    fun b hb => by
      have hb' : CmpOp.apply .eq .W64 ((Sym.load 2 40 8).eval E) ((Sym.lit 0).eval E) = b := hb
      rw [v40, show (Sym.lit 0).eval E = BitVec.ofNat 64 0 from rfl, eq64, beq_ofNat hw6 (by decide)] at hb'
      exact hb'
  have hnx : ∀ r < 4, ∀ (x : Sym), x.eval E = BitVec.ofNat 64 ((g 20).toNat + r) → ∀ b,
      (SBool.not (SBool.cmp .ult .W64 x (.var 9))).eval E = b → decide (a.N ≤ (g 20).toNat + r) = b :=
    fun r hr x hx b hb => by
      have hb' : (!CmpOp.apply .ult .W64 (x.eval E) (E.vars 9)) = b := hb
      rw [hx, v9, ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hb'
      subst hb'
      by_cases hlt : (g 20).toNat + r < a.N <;> simp [hlt]; omega
  have x1 : (Sym.bin .add .W64 (.var 20) (.lit 1)).eval E = BitVec.ofNat 64 ((g 20).toNat + 1) := by
    show BinOp.apply .add .W64 (E.vars 20) (BitVec.ofNat 64 1) = _
    rw [add64, v20, ← BitVec.ofNat_add]
  have xr : ∀ r, (Sym.bin .add .W64 (.lit r) (.var 20)).eval E = BitVec.ofNat 64 ((g 20).toNat + r) := fun r => by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 r) (E.vars 20) = _
    rw [add64, v20, ← BitVec.ofNat_add, Nat.add_comm]
  have hl := pre_live h
  have hlv : ∀ b6 : Bool, decide (stackArg m0 5 = 0) = false → decide (stackArg m0 6 = 0) = b6 →
      ∃ p rs, a.live = some (p, rs) ∧ decide (rs.length = 0) = b6 := fun b6 h5 h6 => by
    revert hl
    cases a.live with
    | none => intro hq; exact absurd hq (of_decide_eq_false h5)
    | some q =>
      obtain ⟨p, rs⟩ := q
      intro hq
      exact ⟨p, rs, rfl, by rw [← hq.2.2.1, h6]⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w44
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- radix 4, every block
    have r2 := of_decide_eq_true (hrad 2 (by decide) _ hc.2.1)
    exact .done _ (.inr (.inr (.inr (.inl (head_all (B := c261) h hS hA hm hpc rfl rfl rfl e44a v44a r2 (live_none h (hz5 _ hc.1)))))))
  · -- radix 4, no live row: the return
    have hge := of_decide_eq_true (hnx 2 (by decide) _ (xr 2) _ hc.1)
    obtain ⟨p, rs, hp, h0⟩ := hlv true (hz5 _ hc.2.2.1) (hz6 _ hc.2.1)
    have r2 := of_decide_eq_true (hrad 2 (by decide) _ hc.2.2.2.1)
    rw [List.length_eq_zero_iff.mp (of_decide_eq_true h0)] at hp
    exact .done _ (.inl (head_ret h hS hA hm hpc x44a r2 hge hp))
  · -- radix 4, no live row: the next head
    have hlt := of_decide_eq_false (hnx 2 (by decide) _ (xr 2) _ hc.1)
    obtain ⟨p, rs, hp, h0⟩ := hlv true (hz5 _ hc.2.2.1) (hz6 _ hc.2.1)
    have r2 := of_decide_eq_true (hrad 2 (by decide) _ hc.2.2.2.1)
    rw [List.length_eq_zero_iff.mp (of_decide_eq_true h0)] at hp
    exact .done _ (.inr (.inl (head_next h hS hA hm hpc e44b v44b r2 (by omega) hp)))
  · -- radix 4, live
    obtain ⟨p, rs, hp, h0⟩ := hlv false (hz5 _ hc.2.1) (hz6 _ hc.1)
    have r2 := of_decide_eq_true (hrad 2 (by decide) _ hc.2.2.1)
    exact .done _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl (head_live (B := c173) h hS hA hm hpc rfl rfl rfl rfl rfl e44c
      (by decide) r2 hp (Nat.pos_of_ne_zero (of_decide_eq_false h0))))))))))
  · -- a lone layer, every block
    have n3 := of_decide_eq_false (hradn 3 (by decide) _ hc.2.1)
    have n2 := of_decide_eq_false (hrad 2 (by decide) _ hc.2.2.1)
    exact .done _ (.inr (.inr (.inr (.inr (.inl (head_all (B := c275) h hS hA hm hpc rfl rfl rfl e44d v44d
      (by omega) (live_none h (hz5 _ hc.1))))))))
  · -- a lone layer, no live row: the return
    have hge := of_decide_eq_true (hnx 1 (by decide) _ x1 _ hc.1)
    obtain ⟨p, rs, hp, h0⟩ := hlv true (hz5 _ hc.2.2.1) (hz6 _ hc.2.1)
    have n3 := of_decide_eq_false (hradn 3 (by decide) _ hc.2.2.2.1)
    have n2 := of_decide_eq_false (hrad 2 (by decide) _ hc.2.2.2.2.1)
    rw [List.length_eq_zero_iff.mp (of_decide_eq_true h0)] at hp
    exact .done _ (.inl (head_ret h hS hA hm hpc x44b (by omega) hge hp))
  · -- a lone layer, no live row: the next head
    have hlt := of_decide_eq_false (hnx 1 (by decide) _ x1 _ hc.1)
    obtain ⟨p, rs, hp, h0⟩ := hlv true (hz5 _ hc.2.2.1) (hz6 _ hc.2.1)
    have n3 := of_decide_eq_false (hradn 3 (by decide) _ hc.2.2.2.1)
    have n2 := of_decide_eq_false (hrad 2 (by decide) _ hc.2.2.2.2.1)
    rw [List.length_eq_zero_iff.mp (of_decide_eq_true h0)] at hp
    exact .done _ (.inr (.inl (head_next h hS hA hm hpc e44e v44e (by omega) (by omega) hp)))
  · -- a lone layer, live
    obtain ⟨p, rs, hp, h0⟩ := hlv false (hz5 _ hc.2.1) (hz6 _ hc.1)
    have n3 := of_decide_eq_false (hradn 3 (by decide) _ hc.2.2.1)
    have n2 := of_decide_eq_false (hrad 2 (by decide) _ hc.2.2.2.1)
    exact .done _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (head_live (B := c229) h hS hA hm hpc rfl rfl rfl rfl rfl e44f
      (by decide) (by omega) hp (Nat.pos_of_ne_zero (of_decide_eq_false h0))))))))))
  · -- radix 8, every block
    have e3 := of_decide_eq_true (hradn 3 (by decide) _ hc.2.1)
    exact .done _ (.inr (.inr (.inl (head_all (B := c250) h hS hA hm hpc rfl rfl rfl e44g v44g e3 (live_none h (hz5 _ hc.1))))))
  · -- radix 8, no live row: the return
    have hge := of_decide_eq_true (hnx 3 (by decide) _ (xr 3) _ hc.1)
    obtain ⟨p, rs, hp, h0⟩ := hlv true (hz5 _ hc.2.2.1) (hz6 _ hc.2.1)
    have e3 := of_decide_eq_true (hradn 3 (by decide) _ hc.2.2.2.1)
    rw [List.length_eq_zero_iff.mp (of_decide_eq_true h0)] at hp
    exact .done _ (.inl (head_ret h hS hA hm hpc x44c e3 hge hp))
  · -- radix 8, no live row: the next head
    have hlt := of_decide_eq_false (hnx 3 (by decide) _ (xr 3) _ hc.1)
    obtain ⟨p, rs, hp, h0⟩ := hlv true (hz5 _ hc.2.2.1) (hz6 _ hc.2.1)
    have e3 := of_decide_eq_true (hradn 3 (by decide) _ hc.2.2.2.1)
    rw [List.length_eq_zero_iff.mp (of_decide_eq_true h0)] at hp
    exact .done _ (.inr (.inl (head_next h hS hA hm hpc e44h v44h e3 (by omega) hp)))
  · -- radix 8, live
    obtain ⟨p, rs, hp, h0⟩ := hlv false (hz5 _ hc.2.1) (hz6 _ hc.1)
    have e3 := of_decide_eq_true (hradn 3 (by decide) _ hc.2.2.1)
    exact .done _ (.inr (.inr (.inr (.inr (.inr (.inl (head_live (B := c117) h hS hA hm hpc rfl rfl rfl rfl rfl e44i
      (by decide) e3 hp (Nat.pos_of_ne_zero (of_decide_eq_false h0)))))))))

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
