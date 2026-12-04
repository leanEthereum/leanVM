import Rv64mcFaithful.ProofF.Whir.StackedOpening.Lemmas

/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA8I

  **A8's interface** (labels 620 to 733 and R19, 1488 to 1555): the states where A8's four modules meet. `S8b`
  (label 655, after `high`'s read) and `S8c` (label 683, after the grind and the bounds check) hand A8a to A8b and
  A8b to A8c; `E1494`, `E1498`, `E1503` and `E1508` are R19's entries from the `Err` arms of `read_ood`,
  `grind_check`, `sample_queries` and `merkle`, which A8d takes to `D0`. Each entry carries the level's frame and the
  blocks `D0` frees (`B8`), the vectors read so far that R19 frees, and the result word with the Model `none` and no
  panic (`ErrW`). A callee-returned vector's capacity is existential (`SlotsVecH`, `EVecAtH`).

  ## Main definitions

  * `LvE`, `ErrW`, `B8`, `E1494`, `E1498`, `E1503`, `E1508`
  * `afterGrind`, `afterGrindFail`, `afterHigh`, `afterHighFail`: `nonFinalBody`'s rest and panic after `high` and
    after the grind
  * `S8b`, `S8c`
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open LeanVM.Protocol.Verifier (FoldRound)

/-! ## R19's entries -/

/-- **`Lv` but the transcript** (an `Err` post says nothing of it). -/
def LvE (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (alphas : List E)
    (glued : List Model.GluedClaimRust) (root : List (BitVec 8)) (more : List Hole) (δ : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  LvOk X cfg ℓ ∧ (∀ g ∈ glued, GluedFits X cfg ℓ alphas g) ∧
    ∃ bV bS bR bF bA bG, VFr X cfg sc r M bV bS bR bF ∧ LcAt X M ℓ alphas glued root bA bG ∧
    Hp X M (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more) (δ + grownP alphas.length glued.length)

/-- **An `Err` word `w`**: the Model `none`, no panic, `w` not `Ok`'s niche (what `Res` needs on that side). -/
def ErrW (X : Ctx) (w : Word) : Prop :=
  X.run = none ∧ ¬ vsoFail X.t X.d X.cs X.regs ∧ w ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag

/-- **What `D0` frees, at a non-final level's reads** with the blocks `more` read so far: the level's frame
(`LvE`), `rounds` (`bRd`), the subspace (`bSub`), the halves' `Vec` at `0x128`, `0x0` (`bH`), `JAt`, the rounds'
pointer in `x21`, the allocator's static in `x23`. -/
def B8 (X : Ctx) (more : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ cfg sc ℓ al gl root δ f rs sub bRd bSub bH hv, LvE X cfg sc ℓ al gl root (bRd ++ bSub ++ bH ++ more) δ r M ∧
    RdAt X M f rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH ∧ JAt X M ∧
    r .x21 = M.getMem (X.at_ 0x298) ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap

/-- **1494, `read_ood`'s `Err`** (from 665): `high` owned (`0xa8`, `0x158`, `0x150`), the word in `0xc8`. -/
def E1494 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ high bHi, B8 X bHi r M ∧ SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) high bHi ∧
    ErrW X (M.getMem (X.at_ 0xc8))

/-- **1498, `grind_check(17)`'s `Err`** (from 673): `high` and the OOD point (`0x70`, `0xc8`, `0x68`) owned, the
word in `x10`. -/
def E1498 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ high z bHi bO, B8 X (bHi ++ bO) r M ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) high bHi ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO ∧ ErrW X (r .x10)

/-- **1503, `sample_queries`' `Err`** (from 692): `high` and the OOD point owned, the word in `0x148`. -/
def E1503 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ high z bHi bO, B8 X (bHi ++ bO) r M ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) high bHi ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO ∧ ErrW X (M.getMem (X.at_ 0x148))

/-- **1508, `merkle`'s `Err`** (from 729): `high`, the OOD point, the queries (`0x38`, `0x148`, `0x140`) and the
weights (`0x2e8`) owned, the word in `0x118`. -/
def E1508 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ high z qs ws bHi bO bQ bW, B8 X (bHi ++ bO ++ bQ ++ bW) r M ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) high bHi ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO ∧
    SlotsVecH 8 WEl X M 0x38 0x148 (some 0x140) qs bQ ∧ EVecAtH M (X.at_ 0x2e8) ws bW ∧
    ErrW X (M.getMem (X.at_ 0x118))

/-! ## The Model after `high` and after the grind -/

/-- `nonFinalBody` after the grind: the queries, `lambda`, the weights, `merkle`, then `afterReads`. -/
def afterGrind (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (root : List (BitVec 8)) (high z : List E)
    (v : E) : Model.TM Unit := do
  let queries ← Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)
  let lambda ← Model.TM.sample
  let queryWeights := (Model.powersM (Model.limbs lambda) queries.length).map Model.ofLimbsW
  let words ← Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) queries (leafWordsOf ℓ (foldOf cfg ℓ))
  afterReads X.logN cfg (basisRust X.cs sc) ℓ ((pairsOf cfg).drop (ℓ + 1)) s c al rs (X.logN - al.length) sub root
    high z v queries lambda queryWeights words

/-- `afterGrind`'s panic (`nonFinalBodyFail`'s from the queries on). -/
def afterGrindFail (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (root : List (BitVec 8)) (high z : List E)
    (v : E) : Model.TState → Prop :=
  Then (Model.sampleQueriesRust (blOf X.logN (rateOf cfg ℓ) al) (cfg.queries.getD ℓ 0)) (fun _ => False)
    fun queries =>
  Then Model.TM.sample (fun _ => False) fun lambda =>
  let queryWeights := (Model.powersM (Model.limbs lambda) queries.length).map Model.ofLimbsW
  Then (Model.TM.merkle s.currentRoot (blOf X.logN (rateOf cfg ℓ) al) queries (leafWordsOf ℓ (foldOf cfg ℓ)))
    (fun _ => False) fun words =>
  afterReadsFail (nextOf X cfg sc ℓ) ℓ s c al rs (X.logN - al.length) sub root high z v queries lambda queryWeights
    words

/-- `nonFinalBody` after `high`: `read_ood`, the grind, then `afterGrind`. -/
def afterHigh (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (root : List (BitVec 8)) (high : List E) :
    Model.TM Unit := do
  let (z, v) ← Model.readOodRust (X.logN - al.length) 15
  Model.TM.grindCheck 17
  afterGrind X cfg sc ℓ s c al rs sub root high z v

/-- `afterHigh`'s panic. -/
def afterHighFail (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (root : List (BitVec 8)) (high : List E) :
    Model.TState → Prop :=
  Then (Model.readOodRust (X.logN - al.length) 15) (readOodFail (X.logN - al.length)) fun ood =>
  Then (Model.TM.grindCheck 17) (grindFail 17) fun _ =>
  afterGrindFail X cfg sc ℓ s c al rs sub root high ood.1 ood.2

/-! ## The hand-overs -/

/-- **What `S8b` and `S8c` keep**: the level after `Subspace::new` (`Sub`'s frame but `RF`), the halves' `Vec` at
`0x128`, `0x0` (two elements) whose limbs make `root` (`digestFromHalvesRust`), its first three words in `0x48`,
`0x50`, `0x58` and the fourth in `x8`, `high` at `0xa8`, `0x158`, `0x150` (`f` elements), the blocks `more` after
`high`'s, the transcript at `t`; `μ` in `x9`, `leaf_words` in `x18`, `block_length` in `x20`, the rounds' pointer in
`x21`, `Kp`. -/
def H8 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (root : List (BitVec 8)) (high : List E)
    (more : List Hole) (δ : Nat) (t : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Model.SubspaceRust.new (X.logN - al.length) = some sub ∧ ℓ ≠ cfg.folds.length - 1 ∧
    (∃ bRd bSub bH bHi hv, Lv X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bH ++ bHi ++ more) δ t r M ∧
      RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ hv.length = 2 ∧
      SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH ∧
      root = Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0)) ∧
      M.getMem (X.at_ 0x48) = (Model.limbs (hv.getD 0 0)).1 ∧ M.getMem (X.at_ 0x50) = (Model.limbs (hv.getD 0 0)).2 ∧
      M.getMem (X.at_ 0x58) = (Model.limbs (hv.getD 1 0)).1 ∧ r .x8 = (Model.limbs (hv.getD 1 0)).2 ∧
      SlotsVecH GenF.Layouts.E.byteSize EEl X M 0xa8 0x158 (some 0x150) high bHi) ∧
    high.length = foldOf cfg ℓ ∧ rs.length = foldOf cfg ℓ ∧ Cf1 X M cfg (ℓ + 1) ∧ ESl X M 0x1d0 0x1c8 c ∧
    RpAt X M ∧ JAt X M ∧ LvlAt X M al (some (foldOf cfg ℓ)) (X.logN - al.length) ∧
    al.length = aBefore cfg ℓ + foldOf cfg ℓ ∧ s.glued.length = 2 * ℓ ∧ Kp X r ∧
    r .x9 = BitVec.ofNat 64 (X.logN - al.length) ∧ r .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ)) ∧
    r .x20 = blOf X.logN (rateOf cfg ℓ) al ∧ r .x21 = M.getMem (X.at_ 0x298)

/-- The budget after `high`'s read: `Sub`'s, the halves' and `high`'s growth. -/
def highP (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  prefixP X.logN cfg X.cs ℓ + commonP (foldOf cfg ℓ) (X.logN - al.length) + collectP 2 + collectP (foldOf cfg ℓ)

/-- **`S8b`** (label 655, A8a to A8b): `H8` with nothing after `high`, the rest `afterHigh`. -/
def S8b (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t root high, H8 X cfg sc ℓ s c al rs sub root high [] (highP X cfg ℓ al) t r M ∧
    Rest X (afterHigh X cfg sc ℓ s c al rs sub root high) t ∧
    PRest X (afterHighFail X cfg sc ℓ s c al rs sub root high) t

/-- **`S8c`** (label 683, A8b to A8c): `H8` with the OOD point at `0x70`, `0xc8`, `0x68` (`μ` elements) owning `bO`,
its value in `x27`, `x19`, `queries[ℓ]` in `x13`; the rest `afterGrind`. -/
def S8c (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t root high z v bO, H8 X cfg sc ℓ s c al rs sub root high bO
      (highP X cfg ℓ al + readOodP (X.logN - al.length)) t r M ∧
    SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x70 0xc8 (some 0x68) z bO ∧ z.length = X.logN - al.length ∧
    EReg r .x27 .x19 v ∧ r .x13 = BitVec.ofNat 64 (cfg.queries.getD ℓ 0) ∧
    Rest X (afterGrind X cfg sc ℓ s c al rs sub root high z v) t ∧
    PRest X (afterGrindFail X cfg sc ℓ s c al rs sub root high z v) t

/-! ## The exits to `D3` and `D0` -/

section Exits

open _root_.Rv64mc.ProofF.StackedOpening (Mid blkS blkJ blocks vecBlocks HeapSt St)

/-- **The subspace's blocks** in the drops' order: the roots' (`0x220`), then the inverses' through their copy
(`JAt`, the size in bytes `v18 = [0x40]`). -/
theorem sub_blocks8 {X : Ctx} {M : MachineState} {sub : Model.SubspaceRust} {bSub : List Hole} {v18 : Word}
    (hS : SubspaceAtH M (X.at_ 0x220) sub bSub) (hJ : JAt X M) (h18 : v18 = M.getMem (X.at_ 0x40)) :
    blkS M X.sp 0x220 0x228 3 ++ blkJ M X.sp v18 = bSub := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := hS
  obtain ⟨j130, j138, j40⟩ := hJ
  have e1 := pvecSl_blocks (sh := 3) (c := 0x220) (by simpa [KVecAtH, GenF.Layouts.Subspace.roots] using h1)
  have e2 := pvec_blocks (sh := 3) (by simpa [KVecAtH, GenF.Layouts.Subspace.inverses, Ctx.at_add] using h2)
  rw [e1]
  refine congrArg (b1 ++ ·) ?_
  rw [← e2]
  unfold blkJ
  rw [show X.sp + 0x138#64 = X.at_ 0x138 from rfl, show X.sp + 0x130#64 = X.at_ 0x130 from rfl, h18, j40, j138,
    j130, show X.at_ 0x238 + 8#64 = X.at_ 0x240 by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Ctx.at_add]]
  congr 1
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
  rfl

/-- **The drops' state from a level's frame**: the blocks still to free `pre ++ blocks`, `pre` the function's
blocks of the level's reads, `Res` of the result `w`. -/
theorem dr_of8 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {bV bS bR bF bA bG bRd pre lv : List Hole} {g : LHeap}
    {r : Reg → Word} {M : MachineState} {f : Nat} {rs : List FoldRound} {w : Word}
    (h15 : X.regs .x15 = BitVec.ofNat 64 X.n) (hV : VFr X cfg sc r M bV bS bR bF)
    (hLc : LcAt X M ℓ al gl root bA bG) (hAt : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ pre) ++ X.live))
    (hRd : RdAt X M f rs bRd) (h21 : r .x21 = M.getMem (X.at_ 0x298))
    (h23 : r .x23 = BitVec.ofNat 64 X.env.alloc.heap) (hR : Res X w M) :
    Dr X (pre ++ blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280))) (r .x8) (r .x9) (r .x22) w r M ∧ GlOk X M := by
  obtain ⟨hF, ⟨⟨-, -, a110, af0⟩, -⟩, ⟨hvb, hvlt, -⟩, ⟨hsv, -⟩, ⟨hcR, hcF, -⟩⟩ := hV
  obtain ⟨-, hlA, -, hlG, -⟩ := hLc
  obtain ⟨hG, hGl⟩ := glued_blocks hlG
  have eA : _root_.Rv64mc.ProofF.StackedOpening.blkA M X.sp (r .x21) = bRd := by
    rw [h21]
    have := pvec_blocks (sh := 5) hRd.1
    rwa [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Ctx.at_add] at this
  have eAl : blkS M X.sp 0x260 0x268 4 = bA := pvecSl_blocks (sh := 4) hlA
  have eS : blkS M X.sp 0x1f0 0x1f8 4 = bS := pvecSl_blocks (sh := 4) hsv
  have eR : blkS M X.sp 0xa0 0xd8 3 = bR := slots_blocks (sh := 3) hcR
  have eF : blkS M X.sp 0xd0 0xb8 3 = bF := slots_blocks (sh := 3) hcF
  have eV : _root_.Rv64mc.ProofF.StackedOpening.blkG M X.sp = bV := by
    unfold _root_.Rv64mc.ProofF.StackedOpening.blkG
    rw [show X.sp + 0x110#64 = X.at_ 0x110 from rfl, show X.sp + 0x108#64 = X.at_ 0x108 from rfl,
      show X.sp + 0xf0#64 = X.at_ 0xf0 from rfl, a110, h15, af0]
    simp only [GenF.Layouts.E.byteSize] at hvb hvlt af0 ⊢
    refine vecBlocks_of (by omega) ?_ (by omega) hvb
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  set rem := pre ++ blocks M X.sp (r .x21) (M.getMem (X.at_ 0x280)) with hrem
  have hp : rem.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (bRd ++ pre)) := by
    rw [hrem]
    unfold blocks
    rw [show X.sp + 0x288#64 = X.at_ 0x288 from rfl, eA, eAl, eR, eF, eS, eV]
    have h1 := (hG.append_right (bA ++ (bR ++ (bF ++ (bS ++ (bV ++ [])))))).append_left bRd
    rw [List.append_assoc] at h1
    refine (h1.append_left pre).trans (List.perm_iff_count.2 fun a => ?_)
    simp only [List.count_append, List.append_nil]
    omega
  have hlv : lv.Perm (rem ++ X.live) := hperm.trans (hp.symm.append_right _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSt, -⟩ := id hF
  exact ⟨⟨hF, ⟨⟨hF.1, h23, FrameW.refl _ _, hSt, rfl⟩, rfl, rfl, rfl,
    ⟨rem ++ X.live, ⟨g, allocAt_perm hAt hlv⟩, (hlv.nodup_iff.1 (canon_nodup hAt.1.2.2.1)).of_append_left,
      fun b hb => List.mem_append_left _ hb, diff_append_self _ _⟩⟩, hR⟩, hGl⟩

/-- **`D3` from a level's frame** after `Subspace::new` (the halves not read): the result in `x22`. -/
theorem d3At_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {δ f : Nat} {rs : List FoldRound}
    {sub : Model.SubspaceRust} {bRd bSub : List Hole} {r : Reg → Word} {M : MachineState}
    (h15 : X.regs .x15 = BitVec.ofNat 64 X.n) (hN : LvE X cfg sc ℓ al gl root (bRd ++ bSub) δ r M)
    (hRd : RdAt X M f rs bRd) (hS : SubspaceAtH M (X.at_ 0x220) sub bSub) (hJ : JAt X M)
    (h18 : r .x18 = M.getMem (X.at_ 0x40)) (h21 : r .x21 = M.getMem (X.at_ 0x298))
    (h23 : r .x23 = BitVec.ofNat 64 X.env.alloc.heap) (hR : Res X (r .x22) M) : D3At X r M := by
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, -, -⟩⟩ := hN
  have e := sub_blocks8 hS hJ h18
  obtain ⟨hD, hGl⟩ := dr_of8 (pre := bSub) h15 hV hLc hAt (by simpa only [List.append_assoc] using hperm) hRd h21
    h23 hR
  refine ⟨r .x8, r .x9, ?_, hGl⟩
  rw [← List.append_assoc, e]
  exact hD

/-- **`D0` from a level's frame** with the halves' `Vec` at `0x128`, `0x0` and the blocks `more` freed: the result
in `x9`. -/
theorem d0At_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {δ f : Nat} {rs : List FoldRound}
    {sub : Model.SubspaceRust} {bRd bSub bH : List Hole} {hv : List E} {r : Reg → Word} {M : MachineState}
    (h15 : X.regs .x15 = BitVec.ofNat 64 X.n) (hN : LvE X cfg sc ℓ al gl root (bRd ++ bSub ++ bH) δ r M)
    (hRd : RdAt X M f rs bRd) (hS : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hH : SlotsVecH GenF.Layouts.E.byteSize EEl X M 0x128 0x0 none hv bH) (hJ : JAt X M)
    (h18 : r .x18 = M.getMem (X.at_ 0x40)) (h21 : r .x21 = M.getMem (X.at_ 0x298))
    (h23 : r .x23 = BitVec.ofNat 64 X.env.alloc.heap) (hR : Res X (r .x9) M) : D0At X r M := by
  obtain ⟨-, -, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, -, -⟩⟩ := hN
  have e := sub_blocks8 hS hJ h18
  have eH : blkS M X.sp 0x128 0 4 = bH := slots_blocks (sh := 4) hH
  obtain ⟨hD, hGl⟩ := dr_of8 (pre := bH ++ bSub) h15 hV hLc hAt (hperm.trans (List.perm_iff_count.2 fun a => by
    simp only [List.count_append]; omega)) hRd h21 h23 hR
  refine ⟨r .x8, r .x22, ?_, hGl⟩
  rw [← List.append_assoc, ← List.append_assoc, List.append_assoc (blkS M X.sp 0x128 0 4), e, eH]
  exact hD

end Exits

end Rv64mc.ProofF.Whir.StackedOpening
