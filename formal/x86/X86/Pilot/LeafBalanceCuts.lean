module

public import X86.Pilot.LeafBalanceDefs
public import X86.Pilot.PSumDefs
public import X86.Pilot.LeafBalanceEqTab
public import X86.Pilot.FmNewDefs
public import X86.Pilot.TmDefs
public import X86.Pilot.GrindZero
public import X86.Pilot.GrindNDefs
public import X86.Pilot.GFrGrind
public import X86.Pilot.SampleVec
public import X86.Pilot.Sample
public import X86.Pilot.FromElemF128Defs
public import X86.Pilot.VecClone
public import X86.Pilot.RustAlloc
public import X86.Pilot.GrowNNOne
public import X86.Pilot.DispatchKit
public import X86.Pilot.ProductsTask
public import X86.Pilot.Filled16
public import X86.Pilot.NC13SpecY
public import X86.Pilot.NC13Model
public import X86.Pilot.Memcpy
public import X86.Pilot.SpecExtendWithDefs
public import X86.Pilot.CoarsenDefs
public import X86.Pilot.DropVec2
public import X86.Pilot.DropNicheCopies
public import X86.Pilot.FieldMul
public import X86.Pilot.AddScalarDefs
public import X86.Pilot.AddScalarsDefs
public import X86.Pilot.FieldDot
public import X86.Pilot.EqSumsAdPre
public import X86.Pilot.SpecExtend2Defs
public import X86.Code.F.Leaf_prove_balance
public import X86.Code.F.Try_map
public import X86.Code.F.Grind
public import X86.Code.F.Sample_vec
public import X86.Code.F.Sample
public import X86.Code.F.From_elem_2
public import X86.Code.F.Clone
public import X86.Code.F.Rustc_rust_alloc
public import X86.Code.F.Grow_one_12
public import X86.Code.F.Grow_one_13
public import X86.Code.F.Grow_one_14
public import X86.Code.F.New
public import X86.Code.F.New_call_13
public import X86.Code.F.New_call_17
public import X86.Code.F.New_call_18
public import X86.Code.F.New_call_22
public import X86.Code.F.Spec_extend_with
public import X86.Code.F.Gkr_coarsen
public import X86.Code.F.Ptr_drop_glue_10
public import X86.Code.F.Ptr_drop_glue_14
public import X86.Code.F.Field_mul
public import X86.Code.F.Add_scalar
public import X86.Code.F.Add_scalars
public import X86.Code.F.Multilinear_eq_table
public import X86.Code.F.Multilinear_eq_sums
public import X86.Code.F.Field_dot
public import X86.Code.F.Spec_extend_2
public import X86.Code.F.Sumcheck_product_sumcheck

/-!
# `prove_balance`: the interface (cuts, steps, composition)

The function (`Leaf_prove_balance`, 1703 directives) is cut at the heads of its outer loops, each holding the model's
state reached so far, the frame's words, the vectors' headers and blocks (`Own`) and what every cut keeps (`Body`).
RSP is `B m` (the entry's RSP less the six pushes, aligned down to 32, less 2368) at every cut; frame offsets are
from `B m`. The transcript's state is held by `ContO`: the rest of the model's program runs from it, and its every
run ends one of the whole program's runs.

- `CT t` (153, `.L…_7`): `build_leaves` at tree `t`, the trees' fields built, trees `< t`'s leaves at `672 + 48 t`;
- `CL t` (460, `.L…_52`): `prove_products`' levels at tree `t`, trees `< t`'s levels at `400 + 24 t`;
- `CR t` (665, `.L…_76`): the roots at tree `t`, the levels at `1728 + 24 t`, trees `< t`'s roots at `672 + 16 t`;
- `CG p ls` (779, `.L…_102`): a GKR layer from the point `p`, the trees' levels left `ls`;
- `CS p ls λ j r L chi` (872, `.L…_111`): its sumcheck at round `j`, the layer's rows `L` at `400 + 48 t`;
- `CB ζ t cl` (1441, `.L…_184`): `claim_boundary` at tree `t`, the claims `cl` at 1408.

The steps (`EntryOk` to `BoundaryOk`) each run from one cut to the next ones; `spec_of_steps` composes them, by
`Sym.loop` over each loop's remaining count, into the contract. The callees' contracts are `Calls`: the proved ones as
their program theorems state them, `eq_table`'s as `EqTab` states it, `Formula::new`'s as `FmNew` states it,
`product_sumcheck`'s as `PSumDefs` states it (its moves are `PSum.prodSumM`'s; `Callees.productSumcheck` is what
`BoundaryOk` relates them to), `eq_sums`' as `LeafBalanceCallees` states it, `dispatch`'s.
-/

namespace X86.Pilot.LeafBalanceCuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceCallees X86.Pilot.LeafBalanceDefs
open X86.Pilot.StackOpenDefs (esAt wsAt vecE at' psOf PsBytes PSOk)
open X86.Code.F.Leaf_prove_balance (code)

@[expose] public section

/-! ## Transcript -/

/-- The run of `rest` from `σ` ends, and each of its ends is one of `whole`'s from `s0`. -/
def ContO (whole : Mv Out) (s0 : PS) (rest : Mv Out) (σ : PS) : Prop :=
  (∃ r s', Runs rest σ r s') ∧ ∀ r s', Runs rest σ r s' → Runs whole s0 r s'

/-- A layer's step: binary at the first layer of an odd depth. -/
def stepOf (mu : Nat) (point : List V) : Nat := if point = [] ∧ mu % 2 = 1 then 1 else 2

/-! ## The callees -/

section
variable [XHost] [AllocModel]

/-- **The callees' contracts**: the proved ones as their program theorems state them, `dispatch`'s for every task
family (`D` its frames' stack), `eq_table`'s as `EqTab` states it (`LeafBalanceEqTab`), `Formula::new`'s as `FmNew`
states it, `product_sumcheck`'s as `PSumDefs` states it, `eq_sums`' as `EqSumsAd.PreW` states it (`Kc` bytes of
stack) and the grind with a nonzero count (`GrindN.Pre'`, `Kg` bytes of stack, at least `D + 3696`). -/
structure Calls (C : LeafBalanceModel.Callees) (Kc Kg D : Nat) : Prop where
  tm : Spec (Labels.label X86.Code.F.Try_map.sym) TryMap.Pre TryMap.Post
  g0 : Spec (Labels.label X86.Code.F.Grind.sym) GrindZero.Pre GrindZero.Post
  gN : Spec (Labels.label X86.Code.F.Grind.sym) (GrindN.Pre' Kg D) (GrindN.Post Kg)
  kG : D + 3696 ≤ Kg
  sv : Spec (Labels.label X86.Code.F.Sample_vec.sym) SampleVec.Pre SampleVec.Post
  sm : Spec (Labels.label X86.Code.F.Sample.sym) Sample.Pre Sample.Post
  fe : Spec (Labels.label X86.Code.F.From_elem_2.sym) FromElemF128.Pre FromElemF128.Post
  cl : Spec (Labels.label X86.Code.F.Clone.sym) VecClone.Pre VecClone.Post
  ra : Spec (Labels.label X86.Code.F.Rustc_rust_alloc.sym) RustAlloc.Pre (NonNull RustAlloc.Post)
  g12 : Spec (Labels.label X86.Code.F.Grow_one_12.sym) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)
  g13 : Spec (Labels.label X86.Code.F.Grow_one_13.sym) (GrowOne.PreNN 8 64) (GrowOne.Post 8 64)
  g14 : Spec (Labels.label X86.Code.F.Grow_one_14.sym) (GrowOne.PreNN 8 48) (GrowOne.Post 8 48)
  fn : ∀ b, Spec (Labels.label X86.Code.F.New.sym) (FmNew.Pre Kc b) (FmNew.Post Kc b)
  dsp : DispatchKit.DispatchSpec D
  tLeaves : Spec (Labels.label X86.Code.F.New_call_18.sym) NC18Model.Pre NC18Model.Post
  tProducts : Spec (Labels.label X86.Code.F.New_call_17.sym) ProductsTask.Pre ProductsTask.Post
  tFilled : Spec (Labels.label X86.Code.F.New_call_22.sym) Filled16.Pre Filled16.Post
  tPass : Spec (Labels.label X86.Code.F.New_call_13.sym) NC13SpecY.PreY NC13Model.Post
  mc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post
  sew : Spec (Labels.label X86.Code.F.Spec_extend_with.sym) SpecExtendWith.Pre SpecExtendWith.Post
  co : Spec (Labels.label X86.Code.F.Gkr_coarsen.sym) Coarsen.Pre Coarsen.Post
  d10 : Spec (Labels.label X86.Code.F.Ptr_drop_glue_10.sym) DropVec2.Pre DropVec2.Post
  d14 : Spec (Labels.label X86.Code.F.Ptr_drop_glue_14.sym) (DropNiche.Pre DropNiche.splitEq)
    (DropNiche.Post DropNiche.splitEq)
  mul : Spec (Labels.label X86.Code.F.Field_mul.sym) FieldMul.Pre FieldMul.Post
  as1 : Spec (Labels.label X86.Code.F.Add_scalar.sym) AddScalar.Pre AddScalar.Post
  asN : Spec (Labels.label X86.Code.F.Add_scalars.sym) AddScalars.Pre AddScalars.Post
  et : Spec (Labels.label X86.Code.F.Multilinear_eq_table.sym) (EqTab.Pre D) (EqTab.Post D)
  es : Spec (Labels.label X86.Code.F.Multilinear_eq_sums.sym) (EqSumsAd.PreW Kc) (EqSumsAd.PostW Kc)
  dot : Spec (Labels.label X86.Code.F.Field_dot.sym) FieldDot.Pre FieldDot.Post
  se2 : Spec (Labels.label X86.Code.F.Spec_extend_2.sym) SpecExtend2.Pre SpecExtend2.Post
  psc : Spec (Labels.label X86.Code.F.Sumcheck_product_sumcheck.sym) PSumDefs.Pre PSumDefs.Post
  mal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)
  fr : Spec (Labels.label "free") FreePre FreePost

/-! ## What every cut keeps -/

/-- RSP in the body, the frame's base. -/
def B (m : MachineData) : BitVec 64 := ((rspOf m - 48#64) &&& BitVec.ofInt 64 (-32)) - 2368#64
/-- Frame address `o`. -/
def fa (m : MachineData) (o : Nat) : BitVec 64 := B m + BitVec.ofNat 64 o
/-- The saves' base. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - 48#64

/-- The caller's words: the six saves, the return address. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, reg m .rbx), (8, reg m .r12), (16, reg m .r13), (24, reg m .r14), (32, reg m .r15), (40, reg m .rbp),
    (48, word m.dmem (rspOf m))]

/-- The frame words every cut keeps: the prover state, the columns' pointer, the committed columns' count, the
public columns, the slot. -/
def fixW (m : MachineData) : List (Nat × BitVec 64) :=
  [(48, psR m), (144, colsP m), (152, BitVec.ofNat 64 (colsN m - 16)),
    (368, colsP m + BitVec.ofNat 64 (16 * (colsN m - 16))), (624, outOf m)]

/-- **What every cut keeps**: RSP and RBP, the caller's words, the frame's fixed words, DF; every byte outside the
writable ranges and bytes not data memory as at the entry; data memory outside the prover state's old blocks kept;
the prover state's vectors well formed, nothing held, at most four scalars pending; the bytes `psOf` reads data
memory, outside the stack and the registry, the stream's and the hints' outside the state's first 232; the vectors'
blocks outside the stack, the state and the slot, the entry's or new; the hints apart from the stream. -/
structure Body (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = B m
  rbp : reg st.data .rbp = rspOf m - 8#64
  saves : WordsAt st.data.dmem (SA m) (svWs m)
  ws : WordsAt st.data.dmem (B m) (fixW m)
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (Wr K m)
  ko : ∀ q, ¬PsBlk m q → (m.dmem.get? q).isSome → (st.data.dmem.get? q).isSome
  psOk : PSOk st.data.dmem (psR m)
  ground : word st.data.dmem (psR m) = 0
  psS : ∀ q, PsBytes st.data.dmem (psR m) q → (st.data.dmem.get? q).isSome ∧
    ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q
  psV : ∀ q, (StackOpenHead.MkBytes st.data.dmem (psR m) q ∨ StackOpenHead.StBytes st.data.dmem (psR m) q) →
    ¬InRange (psR m) 232 q
  pc : ∀ q, PsCap st.data.dmem (psR m) q → ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange (psR m) 280 q ∧
    ¬InRange (outOf m) 312 q
  n4 : (psOf st.data.dmem (psR m)).t.n ≤ 4
  /-- The prover state's vectors' blocks: the entry's or not data memory then. -/
  so : ∀ q, PsCap st.data.dmem (psR m) q → PsBlk m q ∨ m.dmem.get? q = none
  mks : MkSep st.data.dmem (psR m)

/-- The vectors' blocks a cut owns: live, data memory, new since the entry (or in the prover state's old blocks, which
an allocation may reuse once freed), pairwise apart and apart from the slot, the stack, the registry, the prover state,
the bytes `psOf` reads and the prover state's vectors' blocks. -/
structure Own (K : Nat) (m : MachineData) (d : DataMem) (rs : List (BitVec 64 × Nat)) : Prop where
  live : ∀ r ∈ rs, r.2 ≠ 0 → live d r.1 = some r.2 ∧ Mapped d r.1 r.2 ∧ NoWrap r.1 r.2
  new : ∀ r ∈ rs, ∀ i < r.2, m.dmem.get? (at' r.1 i) = none ∨ PsBlk m (at' r.1 i)
  sep : (rs ++ [(outOf m, 312), Stack K m, (base, size), (psR m, 280)]).Pairwise fun a b =>
    a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2
  ps : ∀ r ∈ rs, ∀ i < r.2, ¬PsBytes d (psR m) (at' r.1 i)
  pc : ∀ r ∈ rs, ∀ i < r.2, ¬PsCap d (psR m) (at' r.1 i)

/-- A vector of runs (`Range<usize>`, 16 bytes) at `v`. -/
def OnesAt (d : DataMem) (v : BitVec 64) (ones : Ones) : Prop :=
  VecAt d v 16 ∧ (List.range (lenAt d v)).map (pairAt d (ptrAt d v)) = ones

/-- A tree's values and runs at `v` (two vectors, 48 bytes). -/
def LvAt (d : DataMem) (v : BitVec 64) (lv : List V × Ones) : Prop :=
  VecAt d v 16 ∧ vecE d v = lv.1 ∧ OnesAt d (at' v 24) lv.2

/-- A vector of levels at `v`. -/
def LevelsAt (d : DataMem) (v : BitVec 64) (ls : List (List V × Ones)) : Prop :=
  VecAt d v 48 ∧ lenAt d v = ls.length ∧ ∀ i (h : i < ls.length), LvAt d (at' (ptrAt d v) (48 * i)) ls[i]

/-- A tree's values' and runs' blocks at `v`. -/
def lvBlks (d : DataMem) (v : BitVec 64) : List (BitVec 64 × Nat) := [blkR d v 16, blkR d (at' v 24) 16]

/-- A vector of levels' blocks at `v`. -/
def levBlks (d : DataMem) (v : BitVec 64) : List (BitVec 64 × Nat) :=
  blkR d v 48 :: (List.range (lenAt d v)).flatMap fun i => lvBlks d (at' (ptrAt d v) (48 * i))

/-- The three trees' fields at 2080. -/
def TreesAt (d : DataMem) (m : MachineData) (I : In) (al : List V) (be : V) : Prop :=
  ∀ t < 3, TreeAt d m I al be (fa m (2080 + 88 * t)) t

/-- The points of a run: `Cont` from the entry's transcript. -/
def CT0 (C : LeafBalanceModel.Callees) (I : In) (m : MachineData) (rest : Mv Out) (d : DataMem) : Prop :=
  ContO (proveBalance C I) (psOf m.dmem (psR m)) rest (psOf d (psR m))

/-! ## The cuts -/

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- **`build_leaves`' tree loop** (153) at tree `t`, `α` and `β` sampled. -/
structure CT (m : MachineData) (al : List V) (be : V) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 153)
  bd : Body K m st
  lt : t < 3
  al16 : al.length = 16
  r13 : reg st.data .r13 = BitVec.ofNat 64 t
  r15 : reg st.data .r15 = fa m (1408 + 8 * t)
  r12 : reg st.data .r12 = 0#64
  ws : WordsAt st.data.dmem (B m) [(1408, fa m 2080), (1416, fa m 2168), (1424, fa m 2256),
    (128, BitVec.ofNat 64 (colsN m))]
  tr : TreesAt st.data.dmem m I al be
  lv : ∀ t' < t, LvAt st.data.dmem (fa m (672 + 48 * t')) (leavesT I al be t')
  own : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++
    (List.range t).flatMap fun t' => lvBlks st.data.dmem (fa m (672 + 48 * t')))
  cont : CT0 C I m (afterLeaves C I al be) st.data.dmem

/-- **`prove_products`' levels loop** (460) at tree `t`: RAX `48 t`. -/
structure CL (m : MachineData) (al : List V) (be : V) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 460)
  bd : Body K m st
  lt : t < 3
  r15 : reg st.data .r15 = BitVec.ofNat 64 t
  rax : reg st.data .rax = BitVec.ofNat 64 (48 * t)
  rcx : reg st.data .rcx = fa m (720 + 48 * t)
  ws : WordsAt st.data.dmem (B m) [(80, BitVec.ofNat 64 (muP I al be)), (104, BitVec.ofNat 64 (muP I al be / 2)),
    (616, BitVec.ofNat 64 (2 ^ 60 - 128))]
  tr : TreesAt st.data.dmem m I al be
  lv : ∀ t', t ≤ t' → t' < 3 → LvAt st.data.dmem (fa m (672 + 48 * t')) (leavesT I al be t')
  lvs : ∀ t' < t, LevelsAt st.data.dmem (fa m (400 + 24 * t')) (levelsT I al be t')
  own : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++
    ((List.range 3).filter (t ≤ ·)).flatMap (fun t' => lvBlks st.data.dmem (fa m (672 + 48 * t'))) ++
    (List.range t).flatMap fun t' => levBlks st.data.dmem (fa m (400 + 24 * t')))
  cont : CT0 C I m (afterLeaves C I al be) st.data.dmem

/-- **The roots' loop** (665) at tree `t`: RBX the reference to tree `t`'s levels. -/
structure CR (m : MachineData) (al : List V) (be : V) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 665)
  bd : Body K m st
  lt : t < 3
  r13 : reg st.data .r13 = BitVec.ofNat 64 t
  rbx : reg st.data .rbx = fa m (400 + 8 * t)
  ws : WordsAt st.data.dmem (B m) [(80, BitVec.ofNat 64 (muP I al be)), (400, fa m 1728), (408, fa m 1752),
    (416, fa m 1776)]
  tr : TreesAt st.data.dmem m I al be
  lvs : ∀ t' < 3, LevelsAt st.data.dmem (fa m (1728 + 24 * t'))
    (if t' < t then stackOf (muP I al be) (levelsT I al be t') else levelsT I al be t')
  roots : ∀ t' < t, pair (word st.data.dmem (fa m (680 + 16 * t'))) (word st.data.dmem (fa m (672 + 16 * t'))) =
    rootT I al be t'
  own : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++
    (List.range 3).flatMap fun t' => levBlks st.data.dmem (fa m (1728 + 24 * t')))
  cont : CT0 C I m (afterLeaves C I al be) st.data.dmem

/-- The point's vector: capacity in R13, pointer at 16, length in R12. -/
def PtAt (d : DataMem) (m : MachineData) (cap : BitVec 64) (len : Nat) (point : List V) : Prop :=
  len = point.length ∧ esAt d (word d (fa m 16)) len = point ∧ len ≤ cap.toNat ∧ 16 * cap.toNat < 2 ^ 63

/-- Every level of each tree a multiple of `BLOCK` values. -/
def RM (ls : List (List (List V × Ones))) : Prop := ∀ t < 3, ∀ lv ∈ ls.getD t [], lv.1.length % 128 = 0

/-- Each tree's rows a multiple of `BLOCK` values. -/
def RowsM (L : LSt) : Prop := ∀ t < 3, (L.rows.getD t []).length % 128 = 0

/-- **A GKR layer** (779) from `point`, the levels left `ls` (as many for each tree, push's nonempty); RSI frame 672
(the tops' copy), R14 the mask `2^59 - 128`. -/
structure CG (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 779)
  bd : Body K m st
  ne : ls.getD 0 [] ≠ []
  n3 : ls.length = 3 ∧ RM ls
  eqn : ∀ t < 3, (ls.getD t []).length = (ls.getD 0 []).length
  pt : PtAt st.data.dmem m (reg st.data .r13) (reg st.data .r12).toNat point
  rsi : reg st.data .rsi = fa m 672
  ws : WordsAt st.data.dmem (B m) [(80, BitVec.ofNat 64 (muP I al be)), (96, BitVec.ofNat 64 (2 ^ 59 - 128))]
  tr : TreesAt st.data.dmem m I al be
  lvs : ∀ t < 3, LevelsAt st.data.dmem (fa m (1728 + 24 * t)) (ls.getD t [])
  own : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++
    (word st.data.dmem (fa m 16), 16 * (reg st.data .r13).toNat) ::
    (List.range 3).flatMap fun t => levBlks st.data.dmem (fa m (1728 + 24 * t)))
  cont : ∃ n, CT0 C I m ((gkrM (muP I al be) n point ls).bind (bdryM C I al be)) st.data.dmem
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ 59 - 128)
  /-- The points stay short: `eq_table` takes at most 58 coordinates. -/
  pb : point.length + 2 * (ls.getD 0 []).length ≤ 61
  /-- The point's block apart from the registry. -/
  pg : (reg st.data .r13).toNat ≠ 0 → Apart (word st.data.dmem (fa m 16)) (16 * (reg st.data .r13).toNat) base size

/-- **A layer's sumcheck round** (872) at round `j`, `λ` sampled, `r` the previous challenge, `L` the layer's rows
(at `400 + 48 t`, the spare buffers at `544 + 24 t`), `chi` the challenges (at 376); RCX `j`, R12 the rounds, R15
`chi`'s pointer, R14 the mask `2^59 - 128`. The point's vector: pointer at 88, capacity at 128. -/
structure CS (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 872)
  bd : Body K m st
  le : j ≤ point.length
  n3 : ls.length = 3 ∧ L.rows.length = 3 ∧ L.ones.length = 3 ∧ RowsM L ∧ RM ls
  rcx : reg st.data .rcx = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = BitVec.ofNat 64 point.length
  r15 : reg st.data .r15 = ptrAt st.data.dmem (fa m 376)
  ws : WordsAt st.data.dmem (B m) [(24, FieldPowers.lo lam), (112, FieldPowers.hi lam),
    (32, BitVec.ofNat 64 point.length), (80, BitVec.ofNat 64 (muP I al be)), (96, BitVec.ofNat 64 (2 ^ 59 - 128)),
    (136, BitVec.ofNat 64 (stepOf (muP I al be) point))]
  rv : (word st.data.dmem (fa m 8) &&& 1#64) = (if r.isSome then 1#64 else 0#64) ∧
    ∀ x, r = some x → word st.data.dmem (fa m 104) = FieldPowers.lo x ∧
      word st.data.dmem (fa m 64) = FieldPowers.hi x
  pt : esAt st.data.dmem (word st.data.dmem (fa m 88)) point.length = point ∧
    point.length ≤ (word st.data.dmem (fa m 128)).toNat ∧ 16 * (word st.data.dmem (fa m 128)).toNat < 2 ^ 63
  chiV : VecAt st.data.dmem (fa m 376) 16 ∧ vecE st.data.dmem (fa m 376) = chi ∧ chi.length = j ∧
    point.length ≤ capAt st.data.dmem (fa m 376)
  rows : ∀ t < 3, LvAt st.data.dmem (fa m (400 + 48 * t)) (L.rows.getD t [], L.ones.getD t [])
  spare : ∀ t < 3, VecAt st.data.dmem (fa m (544 + 24 * t)) 16
  tr : TreesAt st.data.dmem m I al be
  lvs : ∀ t < 3, LevelsAt st.data.dmem (fa m (1728 + 24 * t)) ((ls.getD t []).dropLast)
  own : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++
    (word st.data.dmem (fa m 88), 16 * (word st.data.dmem (fa m 128)).toNat) :: blkR st.data.dmem (fa m 376) 16 ::
    (List.range 3).flatMap (fun t => lvBlks st.data.dmem (fa m (400 + 48 * t)) ++
      [blkR st.data.dmem (fa m (544 + 24 * t)) 16] ++ levBlks st.data.dmem (fa m (1728 + 24 * t))))
  cont : ∃ n, CT0 C I m (((roundsM point lam (point.length + 1 - j) j r L chi).bind
    (layerFin (stepOf (muP I al be) point))).bind fun p =>
      (gkrM (muP I al be) n p (ls.map List.dropLast)).bind (bdryM C I al be)) st.data.dmem
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ 59 - 128)
  pb : ls.getD 0 [] ≠ [] ∧ point.length + 2 * (ls.getD 0 []).length ≤ 61
  pg : (word st.data.dmem (fa m 128)).toNat ≠ 0 →
    Apart (word st.data.dmem (fa m 88)) (16 * (word st.data.dmem (fa m 128)).toNat) base size

/-- **`claim_boundary`'s tree loop** (1441) at tree `t`: RAX `88 t`, R12 and RDX the claims' pointer and length; `ζ`'s
vector: pointer at 16, length at 32, capacity at 64. -/
structure CB (m : MachineData) (al : List V) (be : V) (zeta : List V) (t : Nat) (cl : List LeafBalanceModel.Claim)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1441)
  bd : Body K m st
  lt : t < 3
  rax : reg st.data .rax = BitVec.ofNat 64 (88 * t)
  r12 : reg st.data .r12 = ptrAt st.data.dmem (fa m 1408)
  rdx : reg st.data .rdx = BitVec.ofNat 64 cl.length
  zt : esAt st.data.dmem (word st.data.dmem (fa m 16)) zeta.length = zeta ∧
    (word st.data.dmem (fa m 32)).toNat = zeta.length ∧ zeta.length ≤ (word st.data.dmem (fa m 64)).toNat ∧
    16 * (word st.data.dmem (fa m 64)).toNat < 2 ^ 63
  cls : VecAt st.data.dmem (fa m 1408) 16 ∧ lenAt st.data.dmem (fa m 1408) = cl.length ∧
    (List.range cl.length).map (pairAt st.data.dmem (ptrAt st.data.dmem (fa m 1408))) = cl
  tr : TreesAt st.data.dmem m I al be
  own : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++
    [(word st.data.dmem (fa m 16), 16 * (word st.data.dmem (fa m 64)).toNat), blkR st.data.dmem (fa m 1408) 16])
  cont : CT0 C I m (bdryFrom C I al be zeta t cl) st.data.dmem

/-- The contract's goal. -/
def Done (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post C I K m st.data

/-! ## The steps -/

variable (Kc Kg D : Nat)

/-- **The entry** (0 to 153): the prologue, `blocks.map(layout)`, the layouts' checks, the grind, `α`, `β`, the count
tree's weights (`from_elem`), `α`'s clone, the trees' fields. -/
def EntryOk : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m →
  Eventually stepX (fun st => ∃ al be, CT C I k K m al be 0 st) ⟨m, Host.addrOf k⟩

/-- **A tree's leaves** (153 to 153, or past the last: the leaves' checks, to 460): the formulas (`__rust_alloc`, the
blocks by size with `Formula::new` and the pushes), the leaves (`__rust_alloc`, `dispatch`, or `malloc` for none),
the formulas freed. -/
def TreeOk : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be t st,
  CT C I k K m al be t st →
  Eventually stepX (fun st' => CT C I k K m al be (t + 1) st' ∨ (t = 2 ∧ CL C I k K m al be 0 st')) st

/-- **A tree's levels** (460 to 460 or 665): the leaves padded (`spec_extend_with`), the levels' vector (`malloc`),
`coarsen`, the products' levels (`__rust_alloc`, `dispatch`, `coarsen`, the pushes), the runs freed. -/
def LevelOk : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be t st,
  CL C I k K m al be t st →
  Eventually stepX (fun st' => CL C I k K m al be (t + 1) st' ∨ (t = 2 ∧ CR C I k K m al be 0 st')) st

/-- **A tree's root** (665 to 665, or past the last: the roots' check and sends, to 779, or the levels dropped, to
1441): the top popped, its runs freed, its product (`mul`), pushed back alone or freed. -/
def RootOk : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be t st,
  CR C I k K m al be t st →
  Eventually stepX (fun st' => CR C I k K m al be (t + 1) st' ∨
    (t = 2 ∧ (CG C I k K m al be [] (stacksT I al be) st' ∨ CB C I k K m al be [] 0 [] st'))) st

/-- **A layer's start** (779 to 872): the tops popped, the layer's buffers, the grind and `λ`, `chi`'s vector. -/
def LayerOk : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls st,
  CG C I k K m al be point ls st →
  Eventually stepX (fun st' => ∃ lam, CS C I k K m al be point ls lam 0 none (popL ls) [] st') st

/-- **A round** (872 to 872; past the last: the children sent, `u`, the next point, to 779, or the levels dropped, to
1441): `SplitEq::new` (`eq_table` twice), the pass (the spare buffers by `filled`, `dispatch` of the pass, the
messages added, the rows swapped and `coarsen`), the coefficients (`mul`), `add_scalars`, the grind, the challenge,
`chi`'s push, `SplitEq`'s drop. -/
def RoundOk : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi st,
  CS C I k K m al be point ls lam j r L chi st →
  Eventually stepX (fun st' => (∃ x L', j < point.length ∧
      CS C I k K m al be point ls lam (j + 1) (some x) L' (chi ++ [x]) st') ∨
    (∃ p, CG C I k K m al be p (ls.map List.dropLast) st') ∨ (∃ p, CB C I k K m al be p 0 [] st')) st

/-- **A tree's boundary blocks** (1441 to 1441, or past the last: the bytecode share (`eq_sums`, `dot`,
`add_scalar`, `product_sumcheck`) and the result, to the return): per boundary block, its new claims and columns,
`eq_sums`, `add_scalars`. -/
def BoundaryOk : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be zeta t cl st,
  CB C I k K m al be zeta t cl st →
  Eventually stepX (fun st' => (∃ cl', CB C I k K m al be zeta (t + 1) cl' st') ∨ (t = 2 ∧ Done C I K m st')) st

/-! ## The composition -/

variable {C I k K Kc Kg D}

theorem treeLoop (h : TreeOk C I k K Kc Kg D) (hp : Placed code k) (hc : Calls C Kc Kg D) {m : MachineData}
    (hpre : Pre C I K m) {al : List V} {be : V} {t : Nat} {st : MachineState} (h0 : CT C I k K m al be t st) :
    Eventually stepX (CL C I k K m al be 0) st :=
  Sym.loop (Q := CL C I k K m al be 0) (fun r st => ∃ t, r = 3 - t ∧ CT C I k K m al be t st)
    (fun _ st ⟨t, hr, ht⟩ => Eventually.mono (h hp hc m hpre al be t st ht) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := ht.lt; have := h'.lt; omega, t + 1, rfl, h'⟩) fun h' => .inl h'.2)
    ⟨t, rfl, h0⟩

theorem levelLoop (h : LevelOk C I k K Kc Kg D) (hp : Placed code k) (hc : Calls C Kc Kg D) {m : MachineData}
    (hpre : Pre C I K m) {al : List V} {be : V} {t : Nat} {st : MachineState} (h0 : CL C I k K m al be t st) :
    Eventually stepX (CR C I k K m al be 0) st :=
  Sym.loop (Q := CR C I k K m al be 0) (fun r st => ∃ t, r = 3 - t ∧ CL C I k K m al be t st)
    (fun _ st ⟨t, hr, ht⟩ => Eventually.mono (h hp hc m hpre al be t st ht) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := ht.lt; have := h'.lt; omega, t + 1, rfl, h'⟩) fun h' => .inl h'.2)
    ⟨t, rfl, h0⟩

theorem rootLoop (h : RootOk C I k K Kc Kg D) (hp : Placed code k) (hc : Calls C Kc Kg D) {m : MachineData}
    (hpre : Pre C I K m) {al : List V} {be : V} {t : Nat} {st : MachineState} (h0 : CR C I k K m al be t st) :
    Eventually stepX (fun st' => CG C I k K m al be [] (stacksT I al be) st' ∨ CB C I k K m al be [] 0 [] st') st :=
  Sym.loop (fun r st => ∃ t, r = 3 - t ∧ CR C I k K m al be t st)
    (fun _ st ⟨t, hr, ht⟩ => Eventually.mono (h hp hc m hpre al be t st ht) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := ht.lt; have := h'.lt; omega, t + 1, rfl, h'⟩) fun h' => .inl h'.2)
    ⟨t, rfl, h0⟩

/-- A layer's rounds, to the next layer or the boundary. -/
theorem roundLoop (h : RoundOk C I k K Kc Kg D) (hp : Placed code k) (hc : Calls C Kc Kg D) {m : MachineData}
    (hpre : Pre C I K m) {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V}
    {j : Nat} {r : Option V} {L : LSt} {chi : List V} {st : MachineState}
    (h0 : CS C I k K m al be point ls lam j r L chi st) :
    Eventually stepX (fun st' => (∃ p, CG C I k K m al be p (ls.map List.dropLast) st') ∨
      ∃ p, CB C I k K m al be p 0 [] st') st :=
  Sym.loop (fun n st => ∃ j r L chi, n = point.length + 1 - j ∧ CS C I k K m al be point ls lam j r L chi st)
    (fun _ st ⟨j, r, L, chi, hn, hj⟩ => Eventually.mono (h hp hc m hpre al be point ls lam j r L chi st hj)
      fun st' h' => by
        rcases h' with ⟨x, L', hlt, h'⟩ | h' | h'
        · exact .inr ⟨_, by omega, j + 1, some x, L', chi ++ [x], rfl, h'⟩
        · exact .inl (.inl h')
        · exact .inl (.inr h'))
    ⟨j, r, L, chi, rfl, h0⟩

omit [XHost] [AllocModel] in
theorem getD_map_dropLast (ls : List (List (List V × Ones))) :
    (ls.map List.dropLast).getD 0 [] = (ls.getD 0 []).dropLast := by
  cases ls <;> rfl

/-- The layers, to the boundary. -/
theorem gkrLoop (hl : LayerOk C I k K Kc Kg D) (hr : RoundOk C I k K Kc Kg D) (hp : Placed code k)
    (hc : Calls C Kc Kg D) {m : MachineData} (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {st : MachineState} (h0 : CG C I k K m al be point ls st) :
    Eventually stepX (fun st' => ∃ p, CB C I k K m al be p 0 [] st') st :=
  Sym.loop (fun n st => ∃ point ls, n = (ls.getD 0 []).length ∧ CG C I k K m al be point ls st)
    (fun _ st ⟨point, ls, hn, hg⟩ => Eventually.bind (hl hp hc m hpre al be point ls st hg) fun st1 ⟨lam, h1⟩ =>
      Eventually.mono (roundLoop hr hp hc hpre h1) fun st' h' => by
        rcases h' with ⟨p, h'⟩ | h'
        · refine .inr ⟨_, ?_, p, ls.map List.dropLast, rfl, h'⟩
          rw [hn, getD_map_dropLast, List.length_dropLast]
          have : (ls.getD 0 []).length ≠ 0 := fun h0 => hg.ne (List.eq_nil_of_length_eq_zero h0)
          omega
        · exact .inl h')
    ⟨point, ls, rfl, h0⟩

theorem bdryLoop (h : BoundaryOk C I k K Kc Kg D) (hp : Placed code k) (hc : Calls C Kc Kg D) {m : MachineData}
    (hpre : Pre C I K m) {al : List V} {be : V} {zeta : List V} {t : Nat} {cl : List LeafBalanceModel.Claim}
    {st : MachineState} (h0 : CB C I k K m al be zeta t cl st) : Eventually stepX (Done C I K m) st :=
  Sym.loop (fun n st => ∃ t cl, n = 3 - t ∧ CB C I k K m al be zeta t cl st)
    (fun _ st ⟨t, cl, hn, hb⟩ => Eventually.mono (h hp hc m hpre al be zeta t cl st hb) fun st' h' => by
      rcases h' with ⟨cl', h'⟩ | h'
      · exact .inr ⟨_, by have := hb.lt; have := h'.lt; omega, t + 1, cl', rfl, h'⟩
      · exact .inl h'.2)
    ⟨t, cl, rfl, h0⟩

/-- **The steps left**, together. -/
structure Steps (C : LeafBalanceModel.Callees) (I : In) (k K Kc Kg D : Nat) : Prop where
  entry : EntryOk C I k K Kc Kg D
  tree : TreeOk C I k K Kc Kg D
  level : LevelOk C I k K Kc Kg D
  root : RootOk C I k K Kc Kg D
  layer : LayerOk C I k K Kc Kg D
  round : RoundOk C I k K Kc Kg D
  bdry : BoundaryOk C I k K Kc Kg D

/-- **The contract from the steps.** -/
theorem spec (hp : Placed code k) (hc : Calls C Kc Kg D) (hs : Steps C I k K Kc Kg D) :
    Spec (Host.addrOf k) (Pre C I K) (Post C I K) := by
  intro m hpre
  refine Eventually.bind (hs.entry hp hc m hpre) fun st1 ⟨al, be, h1⟩ => ?_
  refine Eventually.bind (treeLoop hs.tree hp hc hpre h1) fun st2 h2 => ?_
  refine Eventually.bind (levelLoop hs.level hp hc hpre h2) fun st3 h3 => ?_
  refine Eventually.bind (rootLoop hs.root hp hc hpre h3) fun st4 h4 => ?_
  have h5 : Eventually stepX (fun st => ∃ p, CB C I k K m al be p 0 [] st) st4 :=
    h4.elim (gkrLoop hs.layer hs.round hp hc hpre) fun h => .done _ ⟨[], h⟩
  refine Eventually.bind h5 fun st6 ⟨p, h6⟩ => ?_
  exact bdryLoop hs.bdry hp hc hpre h6

end

end

end X86.Pilot.LeafBalanceCuts
