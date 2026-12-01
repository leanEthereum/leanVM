module

public import X86.Pilot.ConstraintsProveFold3Kit

/-!
# `constraints::prove`: the fold at eight rows left, its cuts

At `m = 3` table `t`'s state is not a `StateAt` between the length's write (704) and the header's copy (722 to
726), so the cuts there keep the rounds' facts at `dispatch`'s return (`d0`, `F702`'s memory) and what changed since
(`WrF`): `A718` (`unpack` returned: its vector at frame 320, the folded rows one per vector in a fresh block `Bn`
added to the owned ones), `A722` (the old state's block freed). `To718Ok` (`w702y` to 711, `w711`, `unpack`),
`To722Ok` (`w718y`, `free`) and `From722Ok` (`w722`: the header copied, `inRounds_swap`; the weight's `field::mul`)
compose to `FoldTail3Ok` (`fold3_of`).
-/

namespace X86.Pilot.ConstraintsProveFold3Defs

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProveBindDefs
open X86.Pilot.ConstraintsProveFoldDefs X86.Pilot.ConstraintsProveFold3Kit
open X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- The owned blocks at `d0` but table `t`'s state's. -/
def restB (m : MachineData) (d0 : DataMem) (tp : BitVec 64) (t : Nat) : List (BitVec 64 × Nat) :=
  [(tp, 72 * nA m), blkR d0 (fa m 472) 16, blkR d0 (fa m 584) 16] ++
    (stBlksIn d0 tp 0 t ++ stBlksIn d0 tp (t + 1) (nA m))

/-- Table `t`'s width. -/
def wOf (m : MachineData) (j : Nat) (s : RS) (t : Nat) : Nat := (tbOf m j s t).air.form.width

section
variable [XHostV] [AllocModel]

/-- What the cuts of the fold at eight rows keep from `dispatch`'s return (`d0`, where table `t`'s state is `st0`
folded in its low half). -/
structure G3 (K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (t : Nat) (d0 : DataMem)
    (st0 : State) : Prop where
  lt : j < nOf m
  tl : t < nA m
  sl : s.tabs.length = nA m
  joins : mOf m j < (tbOf m j s t).air.tau
  h3 : mOf m j = 3
  hs0 : (tbOf m j s t).state = some st0
  rd0 : InRounds K m tp d0 ((l656 m j s r t).set t (tabH r (tbOf m j s t))) (fun _ => mOf m j) (rows656 m j t)
    (nextOf m j s r).eqr (nextOf m j s r).chi
  ko0 : KeptOut m.dmem d0 (PsBlocks m)
  ne0 : word d0 (tabA tp t) ≠ BitVec.allOnes 64
  bo0 : (blkR d0 (tabA tp t) 128).2 ≠ 0

/-- **`unpack` returned** (718): the table at R13, `72 (nA - t)` in RBX, `r`'s high limb in R12, the variable in R15;
the binds' words; `unpack`'s vector at frame 320 (`8 w` rows one per vector, 32-byte aligned, holding the folded
state); since `d0` only `WrF` written, data memory and its registry kept; table `t`'s words 0 and 8 as at `d0`; the
owned blocks the new one, the old state's, the rest. -/
structure A718 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (t : Nat) (d0 : DataMem)
    (st0 : State) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 718)
  bd : Body K m st
  g : G3 K m tp j s r t d0 st0
  r13 : reg st.data .r13 = tabA tp t
  rbx : reg st.data .rbx = BitVec.ofNat 64 (72 * (nA m - t))
  r12 : reg st.data .r12 = FieldPowers.hi r
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mOf m j)
  ws : WordsAt st.data.dmem (G m) (wsB m tp j s r)
  fr : SameOutside d0 st.data.dmem (WrF K m tp t d0)
  kp : Kept d0 st.data.dmem
  lv : ∀ q, (d0.get? q).isSome → live st.data.dmem q = live d0 q
  w0 : word st.data.dmem (tabA tp t) = word d0 (tabA tp t)
  w8 : word st.data.dmem (tabA tp t + BitVec.ofNat 64 8) = word d0 (tabA tp t + BitVec.ofNat 64 8)
  vcap : word st.data.dmem (fa m 320) = BitVec.ofNat 64 (8 * wOf m j s t)
  vlen : word st.data.dmem (fa m 336) = BitVec.ofNat 64 (8 * wOf m j s t)
  nal : (ptrAt st.data.dmem (fa m 320)).toNat % 32 = 0
  vals : ∀ c < wOf m j s t, ∀ i < 8,
    word128 st.data.dmem (at' (ptrAt st.data.dmem (fa m 320)) (128 * (i * wOf m j s t + c))) =
      stAt (st0.map (foldCol r)) c i
  hp : Heap K m st.data.dmem ((ptrAt st.data.dmem (fa m 320), 128 * (8 * wOf m j s t)) :: blkR d0 (tabA tp t) 128 ::
    restB m d0 tp t)
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j - 1) (nextOf m j s r)) (psAt m st.data.dmem)

/-- **The old state's block freed** (722): as `A718`, the old block gone from the owned ones, its bytes and its
registry entry written. -/
structure A722 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (t : Nat) (d0 : DataMem)
    (st0 : State) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 722)
  bd : Body K m st
  g : G3 K m tp j s r t d0 st0
  r13 : reg st.data .r13 = tabA tp t
  rbx : reg st.data .rbx = BitVec.ofNat 64 (72 * (nA m - t))
  r12 : reg st.data .r12 = FieldPowers.hi r
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mOf m j)
  ws : WordsAt st.data.dmem (G m) (wsB m tp j s r)
  fr : SameOutside d0 st.data.dmem (WrF K m tp t d0)
  lv : ∀ q, (d0.get? q).isSome → q ≠ (blkR d0 (tabA tp t) 128).1 → live st.data.dmem q = live d0 q
  vcap : word st.data.dmem (fa m 320) = BitVec.ofNat 64 (8 * wOf m j s t)
  vlen : word st.data.dmem (fa m 336) = BitVec.ofNat 64 (8 * wOf m j s t)
  nal : (ptrAt st.data.dmem (fa m 320)).toNat % 32 = 0
  vals : ∀ c < wOf m j s t, ∀ i < 8,
    word128 st.data.dmem (at' (ptrAt st.data.dmem (fa m 320)) (128 * (i * wOf m j s t + c))) =
      stAt (st0.map (foldCol r)) c i
  hp : Heap K m st.data.dmem ((ptrAt st.data.dmem (fa m 320), 128 * (8 * wOf m j s t)) :: restB m d0 tp t)
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j - 1) (nextOf m j s r)) (psAt m st.data.dmem)

variable (k K Kc D : Nat)

/-- **To `unpack`'s return** (702 to 718, `m = 3`). -/
def To718Ok : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s r t st,
  F702 k K m tp j s r t st → mOf m j = 3 →
  Eventually stepX (fun st' => ∃ st0, A718 k K m tp j s r t st.data.dmem st0 st') st

/-- **To the old block's `free` return** (718 to 722). -/
def To722Ok : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s r t d0 st0 st,
  A718 k K m tp j s r t d0 st0 st → Eventually stepX (A722 k K m tp j s r t d0 st0) st

/-- **From the old block's `free`** (722 to 735). -/
def From722Ok : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s r t d0 st0 st,
  A722 k K m tp j s r t d0 st0 st → Eventually stepX (E735 k K m tp j s r t) st

variable {k K Kc D}

theorem fold3_of (h1 : To718Ok k K Kc D) (h2 : To722Ok k K Kc D) (h3 : From722Ok k K Kc D) :
    FoldTail3Ok k K Kc D :=
  fun hp hc m hpre tp j s r t st h hm => Eventually.bind (h1 hp hc m hpre tp j s r t st h hm)
    fun st1 ⟨st0, h1'⟩ => Eventually.bind (h2 hp hc m hpre tp j s r t _ st0 st1 h1')
      fun st2 h2' => h3 hp hc m hpre tp j s r t _ st0 st2 h2'

end

end

end X86.Pilot.ConstraintsProveFold3Defs
