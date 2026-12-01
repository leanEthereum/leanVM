module

public import X86.Cfg.SimBoundaryWalks
public import X86.Cfg.Sim2Alloc
public import X86.Pilot.GrowNNAmortized
public import X86.Pilot.GPowersTask

/-!
# `cpu::layout::boundary_blocks`, by symbolic cuts

`boundary_blocks(pull, log_bytecode, log_mem)` builds the shared blocks of one side: `g_pow` for the final pc when
pulling, four `malloc`s (a trap on null), one `grow_amortized` (the bytecode block's `extend`). The contract: the
result `Vec<Block>` in `out`, its words as `cX` lists them over four fresh blocks, each live in the registry; the
callers' blocks keep their entries; every byte outside `out`, the blocks, the registry and the stack as it was.
-/

namespace X86.Cfg.Boundary

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
open X86.Code.F.Layout_boundary_blocks_9b0efd2c (code jumps)

@[expose] public section

def gpL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field5g_pow"
def gaL : Label :=
  "_RNvMs8_NtCsaWpKMZoDXGk_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCsfS5akGJsFWA_8verifier"
def aBytes : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0, 1] ++ List.replicate 23 0
def cBytes : List UInt8 := [5, 0, 8, 0]

/-- The four blocks: their base ghosts and sizes. -/
def blocks : List (Nat × Nat) := [(26, 512), (28, 240), (29, 96), (30, 160)]

section
variable [AllocModel] [XHostV]

def W (m : MachineData) : BitVec 64 := winBase m 128 200
def O (m : MachineData) : List (BitVec 64 × Nat) := allocO m 128 200
def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def aT : BitVec 64 := (Labels.label lAnon).toBitVec
def cT : BitVec 64 := (Labels.label lCpi).toBitVec
/-- `pull`: ESI nonzero. -/
abbrev pull (m : MachineData) : Prop := (reg m .rsi).toNat % 2 ^ 32 ≠ 0
/-- `g_pow`'s argument, `(1 << log_bytecode) - 1` as the binary computes it. -/
def eFin (m : MachineData) : Nat :=
  (UnOp.apply .not .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (reg m .rdx))).toNat % 2 ^ 32
/-- The state's value: the final pc when pulling, else one. -/
def stV (m : MachineData) : BitVec 64 := if pull m then GPowersTask.gpowE m (eFin m) else 1

/-- The coordinates `pull` picks: the state's tag (21), the memory's (22) and bytecode's (23) counts, the state (24). -/
def flagF (m : MachineData) (g : Nat → BitVec 64) : Prop :=
  (pull m → g 21 = 1 ∧ g 22 = 3 ∧ g 23 = 2 ∧ g 24 = stV m) ∧ (¬pull m → g 21 = 0 ∧ g 22 = 1 ∧ g 23 = 1 ∧ g 24 = 1)

/-- The precondition: the stack (`stack + 328` bytes below the return address) and `out`, the constants and `g_pow`'s
tables, data memory, not wrapping, apart from each other and the registry; the stack aligned as at a call, DF clear. -/
structure Pre (m : MachineData) : Prop where
  win : AllocWin m 128 200
  fMap : Mapped m.dmem (rspOf m - BitVec.ofNat 64 128) 136
  al : (rspOf m).toNat % 16 = 8
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W m) (stack + 336)
  oG : Apart (outOf m) 24 base size
  aAt : BytesAt m.dmem aT aBytes
  aNw : NoWrap aT 32
  aW : Apart aT 32 (W m) (stack + 336)
  aG : Apart aT 32 base size
  aO : Apart aT 32 (outOf m) 24
  cAt : BytesAt m.dmem cT cBytes
  cNw : NoWrap cT 4
  cW : Apart cT 4 (W m) (stack + 336)
  cG : Apart cT 4 base size
  cO : Apart cT 4 (outOf m) 24
  ac : Apart aT 32 cT 4
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  mNw : NoWrap GPow.mT 8
  lW : Apart GPow.loT 524288 (W m) (stack + 336)
  hW : Apart GPow.hiT 524288 (W m) (stack + 336)
  mW : Apart GPow.mT 8 (W m) (stack + 336)
  lh : Apart GPow.loT 524288 GPow.hiT 524288

/-- The callers' blocks keep their entries in the registry. -/
def LiveKeep (m d : MachineData) : Prop := ∀ q, Mapped m.dmem q 1 → live d.dmem q = live m.dmem q

/-- The postcondition: ghosts `G` (the entry's registers, the frame's base, the constants, `flagF`, the bytecode
block's capacity 16, the blocks' bases) under which `cX`'s words are the memory's; each block fresh, live with its
size, data memory, not wrapping, apart from the registry; the callers' entries kept; every byte outside `out`, the
blocks, the registry and the stack as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  ∃ G : Nat → BitVec 64, (∀ r : Reg64, G r.idx = reg m r) ∧ G 17 = rspOf m - BitVec.ofNat 64 128 ∧ G 18 = aT ∧
    G 19 = cT ∧ flagF m G ∧ G 27 = 16 ∧
    (∀ q ∈ blocks, live m'.dmem (G q.1) = some q.2 ∧ Mapped m'.dmem (G q.1) q.2 ∧ NoWrap (G q.1) q.2 ∧
      Apart (G q.1) q.2 base size ∧ ∀ i < q.2, m.dmem.get? (G q.1 + BitVec.ofNat 64 i) = none) ∧
    (∀ w ∈ cX.words, ∀ i < w.n, m'.dmem.get? ((cX.env G m' 0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (cX.env G m' 0)) i)) ∧
    LiveKeep m m' ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (outOf m) 24 a ∨ (∃ q ∈ blocks, InRange (G q.1) q.2 a) ∨
      InRange base size a ∨ InRange (W m) (stack + 328) a) ∧
    Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The cuts. -/
def node : Nat → Cut2
  | 0 => c0
  | 1 => cG
  | 2 => c4
  | 3 => cM1
  | 4 => cGA
  | 5 => cM2
  | 6 => cM3
  | _ => cM4

/-- A block: nonnull, live with its size. -/
def Blk (g : Nat → BitVec 64) (d : MachineData) (j n : Nat) : Prop := g j ≠ 0 ∧ live d.dmem (g j) = some n

/-- Each cut's facts. -/
def fact (m : MachineData) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => fun _ d => d = m
  | 1 => fun g d => LiveKeep m d ∧ pull m ∧ g 20 = stV m
  | 2 => fun g d => LiveKeep m d ∧ flagF m g
  | 3 => fun g d => LiveKeep m d ∧ flagF m g ∧ Blk g d 25 96
  | 4 => fun g d => LiveKeep m d ∧ flagF m g ∧ g 31 = BitVec.allOnes 64 ∧ g 27 = 16 ∧ live d.dmem (g 26) = some 512
  | 5 => fun g d => LiveKeep m d ∧ flagF m g ∧ g 27 = 16 ∧ live d.dmem (g 26) = some 512 ∧ Blk g d 28 240
  | 6 => fun g d => LiveKeep m d ∧ flagF m g ∧ g 27 = 16 ∧ live d.dmem (g 26) = some 512 ∧ Blk g d 28 240 ∧
    Blk g d 29 96
  | _ => fun g d => LiveKeep m d ∧ flagF m g ∧ g 27 = 16 ∧ live d.dmem (g 26) = some 512 ∧ Blk g d 28 240 ∧
    Blk g d 29 96 ∧ Blk g d 30 160

abbrev AtB (k : Nat) (m : MachineData) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m 128 (O m) (node j) (fact m j) g st

/-! ## Kit -/

variable {k : Nat} {m : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {S : SState} {d1 : MachineData}

/-- Leaf ranges inside their regions. -/
def fits (A : Cut) (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => decide (q.2.2 ≤ sizeAt A q.1)

/-- A range apart from the regions a walk writes keeps its bytes across it. -/
theorem keep_apart (hA : At2 k m 128 (O m) A P g st) (hm : Match (A.envAt k g st.data) S d1)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true) (hfit : fits A.toCut lim = true)
    {x : BitVec 64} {n : Nat} (hx : NoWrap x n)
    (hap : ∀ q ∈ lim, ∀ (b : BitVec 64) (nr : Nat), (A.regions g)[q.1]? = some (b, nr) → Apart b nr x n) :
    ∀ i < n, d1.dmem.get? (x + BitVec.ofNat 64 i) = st.data.dmem.get? (x + BitVec.ofNat 64 i) := by
  intro i hi
  refine hm.sameOutside_within hA.wf hlim _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  have hf := List.all_eq_true.mp hfit q hq
  simp only [decide_eq_true_eq] at hf
  have hs := sizeAt_of (c := A.toCut) hb
  have := hap q hq b sz hb
  unfold NoWrap at hx
  unfold Apart at this
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

omit [XHostV] in
theorem reg_mem (m : MachineData) : ((base, size) : BitVec 64 × Nat) ∈ O m :=
  List.mem_cons_of_mem _ List.mem_cons_self

/-- A walk keeps the registry. -/
theorem live_leaf (hA : At2 k m 128 (O m) A P g st) (hm : Match (A.envAt k g st.data) S d1)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true) (hfit : fits A.toCut lim = true) :
    ∀ q, live d1.dmem q = live st.data.dmem q := fun q => by
  rw [live_congr fun i hi => keep_apart hA hm hlim hfit base_nw
    (fun q _ b nr hb => hA.outer q.1 b nr hb _ (reg_mem m)) i hi]

omit [XHostV] in
/-- `malloc` keeps the entries of blocks already data memory. -/
theorem adds_keep {d d' : DataMem} {p : BitVec 64} {n : Nat} (hn : 0 < n) (hF : Alloc.Fresh d d' p n)
    (ha : Adds d d' p n) {q : BitVec 64} (hq : (d.get? q).isSome) : live d' q = live d q := by
  refine ha.2 q fun h => ?_
  subst h
  have := hF.2.1 0 hn
  rw [BitVec.add_zero] at this
  rw [this] at hq
  cases hq

omit [AllocModel] [XHostV] in
theorem nz_cond [Labels] {env : Env} {x : Sym}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = true) : x.eval env = 0 := by
  change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (x.eval env) (x.eval env)) (BitVec.ofNat 64 0) = true at h
  simpa [CmpOp.apply, BinOp.apply] using h

omit [AllocModel] [XHostV] in
/-- A region's base, by its ghost. -/
theorem base_of {c : Cut} {r j n : Nat} (h : c.rs[r]? = some (j, n)) (env : Nat → BitVec 64) :
    (c.regions env)[r]? = some (env j, n) := by
  rw [Cut.regions_get, h]
  rfl

end

end

end X86.Cfg.Boundary
