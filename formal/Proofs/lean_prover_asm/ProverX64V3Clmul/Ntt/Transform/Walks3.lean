module

public import ProverX64V3Clmul.Ntt.Transform.Walks2
public meta import ProverX64V3Clmul.Ntt.Transform.Walks2

/-!
# `transform`'s gathered passes: the walks around their dispatch

The passes' loop (`.L…_80`, `c461`) from the dispatch's `__tls_get_addr` (`c439`): a pass's setup to
its dispatch's head (`c602`), through the division at 485 (`divq`, ghosts `90`, `91`, `w486`) or 490
(`divl`, `92`, `93`, `w491`); from the dispatch's end (`c457`) to the next pass (`c461`) or the
passes' end (`c816`). The dispatch itself, `c602` to `c457`, is a segment (`Segments.gathered`). The
leaf at 473's panic (`.L…_312`) is a stop.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform

set_option Elab.async false

@[expose] public section

/-- The walks' cuts: the passes' loop's and the stops. -/
def gCuts : List Nat := [461, 602, 457, 816] ++ stopSites

/-- The 8-byte word a state wrote at region `r`'s `off` (`0` if none). -/
def wordV (S : SState) (r off : Nat) : Sym :=
  match findWrite r off S.mem with
  | some (v, 0) => v
  | _ => .lit 0

/-! ## `c439` to the passes' loop (`c461`) -/

sym_walk w439 := run code jt gCuts c439.i c439.S

/-- The edge into the loop: R9 `start` (ghost `2`), `IN_TASK`'s address at `(%rsp)` (440, the block of thread-local
storage, ghost `30`, plus `IN_TASK`'s offset), the source's tag. -/
def σ461 : List (Nat × Sym) :=
  [(80, .var 2), (81, .bin .add .W64 (.var 30) (.label ProverAsm.Runtime.inTaskDtpoffLabel)), (82, .var 32)]

theorem w439_0 : edgeOk2 σ461 c439 c461 7 w439.S0 limF = true := by
  decide +kernel

/-! ## A pass's setup (`c461`) to its dispatch's head (`c602`) -/

sym_walk w461 := run code jt gCuts c461.i c461.S

sym_walk w486 := run code jt gCuts 486 (afterDiv 90 91 w461.S1)

sym_walk w491 := run code jt gCuts 491 (afterDiv 92 93 w461.S1)

/-- The edge into `c602`: R12, R14, RBX, R15, the pass's words. -/
def σ602 (S : SState) : List (Nat × Sym) :=
  [(83, regV S .r12), (84, regV S .r14), (85, regV S .rbx), (86, regV S .r15), (130, wordV S 0 16),
    (131, wordV S 0 520)] ++ passOffs.mapIdx fun i o ↦ (100 + i, wordV S 0 o)

theorem w486_0 : edgeOk2 (σ602 w486.S0) c461 c602 7 w486.S0 limS = true := by decide +kernel
theorem w486_1 : edgeOk2 (σ602 w486.S1) c461 c602 7 w486.S1 limS = true := by decide +kernel
theorem w486_2 : edgeOk2 (σ602 w486.S2) c461 c602 7 w486.S2 limS = true := by decide +kernel
theorem w486_3 : edgeOk2 (σ602 w486.S3) c461 c602 7 w486.S3 limS = true := by decide +kernel
theorem w486_4 : edgeOk2 (σ602 w486.S4) c461 c602 7 w486.S4 limS = true := by decide +kernel
theorem w486_5 : edgeOk2 (σ602 w486.S5) c461 c602 7 w486.S5 limS = true := by decide +kernel

theorem w491_0 : edgeOk2 (σ602 w491.S0) c461 c602 7 w491.S0 limS = true := by decide +kernel
theorem w491_1 : edgeOk2 (σ602 w491.S1) c461 c602 7 w491.S1 limS = true := by decide +kernel
theorem w491_2 : edgeOk2 (σ602 w491.S2) c461 c602 7 w491.S2 limS = true := by decide +kernel
theorem w491_3 : edgeOk2 (σ602 w491.S3) c461 c602 7 w491.S3 limS = true := by decide +kernel
theorem w491_4 : edgeOk2 (σ602 w491.S4) c461 c602 7 w491.S4 limS = true := by decide +kernel
theorem w491_5 : edgeOk2 (σ602 w491.S5) c461 c602 7 w491.S5 limS = true := by decide +kernel

/-! ## The pass's batch at `c602` -/

/-- A byte merged into a word is its low byte. -/
theorem replaceLow8 (x : BitVec 64) (v : BitVec 8) : (x.replaceLow v).toNat % 256 = v.toNat := by
  have h : (x.replaceLow v).setWidth 8 = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.replaceLow, BitVec.drop, hi, show i < 64 by omega]
    rw [BitVec.getElem_append]
    simp [hi]
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_setWidth] at this

/-- The batch's registers at a leaf: R15 `8` or `1` and RBX's low byte `1` or `0` under one test. -/
def tagOk (S : SState) : Bool :=
  match regV S .r15, regV S .rbx with
  | .ite c (.lit 8) (.lit 1), .bin .merge .W8 _ (.ite c' (.lit 1) (.lit 0)) => decide (c' = c)
  | _, _ => false

/-- **The pass's batch** at a leaf with `tagOk`: RBX's low byte `1` and R15 `8`, or `0` and `1`
(the ghosts `85`, `86` of `σ602`, `Ntt.Transform.GaTag`). -/
theorem tag_of_ok [Kraken.Labels] {S : SState} (h : tagOk S = true) (env : Env) :
    (((regV S .rbx).eval env).toNat % 256 = 1 ∧ (regV S .r15).eval env = 8#64) ∨
      (((regV S .rbx).eval env).toNat % 256 = 0 ∧ (regV S .r15).eval env = 1#64) := by
  unfold tagOk at h
  split at h
  next c x c' h15 hbx =>
    rw [h15, hbx]
    simp only [decide_eq_true_eq] at h
    subst h
    show ((x.eval env).replaceLow (low .W8 (if c'.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))).toNat % 256 = 1 ∧
        (if c'.eval env then BitVec.ofNat 64 8 else BitVec.ofNat 64 1) = 8#64 ∨
      ((x.eval env).replaceLow (low .W8 (if c'.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))).toNat % 256 = 0 ∧
        (if c'.eval env then BitVec.ofNat 64 8 else BitVec.ofNat 64 1) = 1#64
    rw [replaceLow8]
    cases c'.eval env
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  next => exact absurd h Bool.false_ne_true

/-! ## The pass's words at `c602` -/

/-- `log_d - layer` masked to `6` bits, the pass's blocks' shift. -/
def gaSh : Sym := .bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.var 21) (.var 80))) (.lit 63)

/-- The pass's layers: `min(max_g, deep_start - layer)`. -/
def gaG : Sym :=
  .ite (.cmp .ult .W64 (.var 27) (.bin .sub .W64 (.var 26) (.var 80))) (.var 27) (.bin .sub .W64 (.var 26) (.var 80))

/-- `log_step`: `log_d - layer - g`. -/
def gaLs : Sym := .bin .sub .W64 (.bin .sub .W64 (.var 21) (.var 80)) gaG

/-- The source's tag is `3` (`Lanes`). -/
def gaT3 : SBool := .cmp .eq .W64 (.var 82) (.lit 3)

/-- The window's `num_ntts`. -/
def gaNn : Sym := .load 1 16 8

/-- The pass's first block: the window's first row shifted. -/
def gaFb : Sym := .bin .shr .W64 (.load 1 24 8) gaSh

/-- The pass's blocks: the window's rows (ghost `q`, a division's quotient) shifted. -/
def gaNb (q : Nat) : Sym := .bin .shr .W64 (.var q) gaSh

/-- A group's row width: `64` for a `Lanes` pass, else `num_ntts`. -/
def gaWid : Sym := .ite gaT3 (.lit 64) gaNn

/-- The window's words 64-byte aligned: `(w + 56) & !63 = w`. -/
def gaStB : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.load 1 0 8) (.lit 56)) (.lit 18446744073709551552)) (.load 1 0 8)

/-- The stream test's byte. -/
def gaSt : Sym := .bin .merge .W8 (.lit 0) (.ite gaStB (.lit 1) (.lit 0))

/-- The source a pass's setup reads: the window's own blocks (`rep`), the lanes (`lanes`), the window's first
block (`inPl`). -/
inductive GK where
  | rep
  | lanes
  | inPl
  deriving DecidableEq

/-- A group's words: the row width by `2^g`. -/
def gaGrp : GK → Sym
  | .inPl => .bin .shl .W64 gaNn gaG
  | _ => .bin .shl .W64 gaWid gaG

/-- The stream's word at `504(%rsp)` (`st` the test ran). -/
def gaS176 : Bool → Sym
  | false => .ite gaT3 (.lit 8) gaNn
  | true => .ite gaT3 (.lit 8) (.ite (.not (.cmp .eq .W8 (.bin .and .W8 gaSt gaSt) (.lit 0))) (.lit 8) gaNn)

/-- The stream byte (`512(%rsp)`). -/
def gaByte : Bool → Sym
  | false => .lit 0
  | true => .un .trunc .W8 gaSt

/-- The word at `144(%rsp)`: a group's words, but none for the window's own blocks. -/
def gaW101 : GK → Sym
  | .rep => .lit 0
  | k => gaGrp k

/-- The pass's message words (`360(%rsp)` to `376(%rsp)`): the lanes', else the frame's. -/
def gaW110 : GK → Sym
  | .lanes => .load 3 8 8
  | _ => .lit 0

def gaW111 : GK → Sym
  | .lanes => .load 3 16 8
  | _ => .load 0 216 8

def gaW112 : GK → Sym
  | .lanes => .load 3 24 8
  | _ => .load 0 224 8

/-- The scratch's words (`496(%rsp)`): a group's, but none for one block of a staged pass. -/
def gaW127 (q : Nat) : GK → Sym
  | .rep => gaGrp .rep
  | k => .ite (.cmp .ult .W64 (gaNb q) (.lit 2)) (.lit 0)
      (.ite (.cmp .ult .W64 gaFb (.bin .add .W64 (gaNb q) gaFb)) (gaGrp k) (.lit 0))

/-- **The edge into `c602` laid out**, for the source `k`, the window's rows in ghost `q` and the stream test run
(`st`): the pass's layers, its tasks' shift, the batch (RBX as the leaf left it), the frame words (`passOffs`, the
ghosts `100` to `129`), the stream byte. -/
def σT (S : SState) (q : Nat) (k : GK) (st : Bool) : List (Nat × Sym) :=
  [(83, gaG), (84, .bin .shl .W64 (.lit 1) gaLs), (85, regV S .rbx), (86, .ite gaT3 (.lit 8) (.lit 1)),
    (130, wordV S 0 16), (131, gaByte st),
    (100, .load 1 0 8), (101, gaW101 k), (102, .ptr 0 328), (103, .ptr 1 0), (104, .ptr 2 0), (105, .ptr 0 88),
    (106, .var 82), (107, .load 3 8 8), (108, .load 3 16 8), (109, .load 3 24 8), (110, gaW110 k), (111, gaW111 k),
    (112, gaW112 k), (113, gaLs), (114, .bin .shl .W64 (.lit 1) gaSh), (115, gaNn), (116, .var 80), (117, gaG),
    (118, gaNn), (119, gaFb), (120, gaFb), (121, .bin .add .W64 (gaNb q) gaFb), (122, .bin .shl .W64 (.lit 1) gaSh),
    (123, .bin .shl .W64 (.lit 1) gaLs), (124, gaWid), (125, .ite gaT3 (.lit 8) (.lit 1)),
    (126, match k with | .rep => .lit 0 | _ => gaGrp k), (127, gaW127 q k), (128, gaS176 st),
    (129, .ite gaT3 gaNn (gaS176 st))]

/-- The leaf's batch and edge: `σT`, R15 `8` for a `Lanes` pass, else `1`, and `tagOk`. -/
def LeafT (S : SState) (q : Nat) (k : GK) (st : Bool) : Prop :=
  σ602 S = σT S q k st ∧ regV S .r15 = .ite gaT3 (.lit 8) (.lit 1) ∧ tagOk S = true

/-! Each leaf into `c602` is `LeafT`'s: the `486` leaves with the quotient `90`, the `491` leaves with `92`;
states `0`, `1` the window's own blocks, `2`, `3` the lanes, `4`, `5` the first block; odd states ran the stream
test. -/

theorem w486T_0 : LeafT w486.S0 90 .rep false := by
  unfold LeafT
  decide +kernel

theorem w486T_1 : LeafT w486.S1 90 .rep true := by
  unfold LeafT
  decide +kernel

theorem w486T_2 : LeafT w486.S2 90 .lanes false := by
  unfold LeafT
  decide +kernel

theorem w486T_3 : LeafT w486.S3 90 .lanes true := by
  unfold LeafT
  decide +kernel

theorem w486T_4 : LeafT w486.S4 90 .inPl false := by
  unfold LeafT
  decide +kernel

theorem w486T_5 : LeafT w486.S5 90 .inPl true := by
  unfold LeafT
  decide +kernel

theorem w491T_0 : LeafT w491.S0 92 .rep false := by
  unfold LeafT
  decide +kernel

theorem w491T_1 : LeafT w491.S1 92 .rep true := by
  unfold LeafT
  decide +kernel

theorem w491T_2 : LeafT w491.S2 92 .lanes false := by
  unfold LeafT
  decide +kernel

theorem w491T_3 : LeafT w491.S3 92 .lanes true := by
  unfold LeafT
  decide +kernel

theorem w491T_4 : LeafT w491.S4 92 .inPl false := by
  unfold LeafT
  decide +kernel

theorem w491T_5 : LeafT w491.S5 92 .inPl true := by
  unfold LeafT
  decide +kernel

/-- `c461`'s state reads none of its divisions' ghosts, `90` to `93`. -/
theorem c461_free : stFree (some 90) c461.S = true ∧ stFree (some 91) c461.S = true ∧
    stFree (some 92) c461.S = true ∧ stFree (some 93) c461.S = true := by
  decide +kernel

/-- The divisions at 485 (`divq`) and 490 (`divl`), by R11. -/
theorem code_div461 : code[485]? = some (divDir .W64 .r11) ∧ code[490]? = some (divDir .W32 .r11) := by
  decide +kernel

/-- At the divisions: RAX the window's length, RDX `0`, R11 its `num_ntts`. -/
theorem w461_div : w461.S1.reg .rax = some (.load 1 8 8) ∧ w461.S1.reg .rdx = some (.lit 0) ∧
    w461.S1.reg .r11 = some (.load 1 16 8) := by
  decide +kernel

/-! ## A pass's end (`c457`): the next pass (`c461`) or the passes' end (`c816`) -/

sym_walk w457 := run code jt gCuts c457.i c457.S

theorem w457_0 : edgeOk2 [(33, .lit 0)] c457 c816 7 w457.S0 limF = true := by decide +kernel

/-- The edge to the next pass: its first layer the pass's plus its layers (R9), the source's tag `0`. -/
def σ457 : List (Nat × Sym) := [(80, .bin .add .W64 (.var 80) (.var 83)), (82, .lit 0)]

theorem w457_1 : edgeOk2 σ457 c457 c461 7 w457.S0 limF = true := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
