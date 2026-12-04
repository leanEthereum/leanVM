/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.Call

  **The calls of `flushes_arith`, from the frame kit** (`Layout/Frame/Call.lean`, `CallL2.lean`, `Alloc.lean`),
  stated over `flushes_arith`'s own `Ok`/`OkP`, `Base`, `Stops` and `At`: `col`, `prod`, `add_scaled` (`Ok`'s
  callees), `state_derived`, `bytecode`, `memory_cols`, `memory` (`OkP`'s), and the inlined allocation sites (the
  allocator called with its result's header in a scratch slot, `used` updated). Each takes the result's slot below
  the saves (`o + n ≤ 0x138`); the continuation gets `Base` at the bound raised by the callee's peak, the result at
  its slot, the callee-saved registers (`AbiRegs`, from which `sret` in `s1` is kept), and `KpO`.

  The drops' `deallocate` sites are `Lemmas.lean`'s `fa_free_post`; `E::pow` writes only its stack and `halt` stops,
  both taken inside an executor run (`rv_symTH … using`), as `tables`' parts do.

  ## Main results

  * `fa_col_call`, `fa_prod_call`, `fa_addScaled_call`
  * `fa_stateDerived_call`, `fa_bytecode_call`, `fa_memoryCols_call`, `fa_memory_call`
  * `fa_allocS`, `fa_allocG`
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.Lemmas
import Rv64mcFaithful.ProofF.Layout.Frame.CallL2

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl asP)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-! ## `Ok`'s callees -/

/-- **A `col` call** (`ColC`): `col(a1, a2)` into the slot `sp + o`, at `D + colP`. -/
theorem fa_col_call (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.col.idx) {o : Nat}
    (ho2 : o + 24 ≤ 0x138) (ho8 : o % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (hk : ∀ r' M' g' lv' bc, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + colP) (B ++ bc) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (colRust (r .x11).toNat (r .x12).toNat) bc → AbiRegs V.sp r r' →
      KpO V lv o 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.callees.col
  exact Frame.col_call hO.ctx hCC hn hP hS (base_iff.1 hB) hi hc (Nat.zero_le o) ho2 ho8 h10
    fun r' M' g' lv' bc h1 h3 h4 h5 => hk r' M' g' lv' bc (base_iff.2 h1) h3 h4 h5

/-- **A `prod` call** (`ProdC`): `prod(a1, a2, a3)` into the slot `sp + o`, at `D + prodP`. -/
theorem fa_prod_call (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.prod.idx) {o : Nat}
    (ho2 : o + 24 ≤ 0x138) (ho8 : o % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (hk : ∀ r' M' g' lv' bc, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + prodP) (B ++ bc) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (prodRust (r .x11).toNat (r .x12).toNat (r .x13).toNat) bc → AbiRegs V.sp r r' →
      KpO V lv o 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.callees.prod
  exact Frame.prod_call hO.ctx hCC hn hP hS (base_iff.1 hB) hi hc (Nat.zero_le o) ho2 ho8 h10
    fun r' M' g' lv' bc h1 h3 h4 h5 => hk r' M' g' lv' bc (base_iff.2 h1) h3 h4 h5

/-- **A `+` of two `Form`s at frame slots** (`add_scaled(&mut self, &other, ONE)`): `self`, `f` with `lf` terms at
`sp + o`, owning the last blocks `bs` of `Base`; `other`, `g` with one term of degree `deg` at `sp + o2`, its blocks
among the others `Bo`; at `D + asP lf deg`. -/
theorem fa_addScaled_call (hO : Ok V L need) {f g : Form} {t : List Nat × LeanVM.Parameters.E} {lf deg : Nat}
    (hlf : f.terms.length = lf) (hg : g.terms = [t]) (hd : t.1.length = deg) {D P : Nat}
    (hP : D + asP lf deg ≤ P) (hS : Stops V P) {Bo bs gbs : List Hole} {r : Reg → Word} {M : MachineState}
    {gh : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ bs) r M gh lv) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.addScaled.idx) {o o2 : Nat} (ho2 : o + 24 ≤ 0x138)
    (ho8 : o % 8 = 0) (hq2 : o2 + 24 ≤ 0x1a0) (hq8 : o2 % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (h11 : r .x11 = sl V.sp o2) (h12 : r .x12 = 1#64) (h13 : r .x13 = 0#64) (hF : FormAtH M (sl V.sp o) f bs)
    (hG : FormAtH M (sl V.sp o2) g gbs) (hgb : ∀ b ∈ gbs, b ∈ Bo)
    (hk : ∀ r' M' g' lv' bufs, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + asP lf deg) (Bo ++ bufs) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (addRust f g) bufs → AbiRegs V.sp r r' → KpO V Bo o 24 M M' →
      At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.callees.addScaled
  exact Frame.addScaled_call hO.ctx hCC hn hlf hg hd hP hS (base_iff.1 hB) hi hc (Nat.zero_le o) ho2 ho8 hq2 hq8
    h10 h11 h12 h13 hF hG hgb fun r' M' g' lv' bufs h1 h3 h4 h5 => hk r' M' g' lv' bufs (base_iff.2 h1) h3 h4 h5

/-! ## `OkP`'s callees -/

/-- **A `state_derived(&mut sp[o], sp[o1], sp[o2])` call**: the `Flushes` `f` at `sp + o` owning `bF`, the moved
`npc` at `sp + o1` owning `nb` and `nfp` at `sp + o2` owning `fb`, `Base`'s blocks `Bo ++ bF ++ nb ++ fb` up to
order; at `D + stateDerivedP …`, the new `Flushes` over `Bo ++ bs`. -/
theorem fa_stateDerived_call (hO : OkP V L need) {f : Flushes} {npc nfp : Form} {D P : Nat}
    (hP : D + stateDerivedP f.push.length f.pull.length ≤ P) (hS : Stops V P)
    {B Bo bF nb fb : List Hole} {r : Reg → Word} {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M gh lv) (hBp : B.Perm (Bo ++ bF ++ nb ++ fb)) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.stateDerived.idx) {o o1 o2 : Nat}
    (ho2 : o + 48 ≤ 0x138) (ho8 : o % 8 = 0) (hn2 : o1 + 24 ≤ 0x1a0) (hn8 : o1 % 8 = 0) (hf2 : o2 + 24 ≤ 0x1a0)
    (hf8 : o2 % 8 = 0) (h10 : r .x10 = sl V.sp o) (h11 : r .x11 = sl V.sp o1) (h12 : r .x12 = sl V.sp o2)
    (hF : FlushesAtH M (sl V.sp o) f bF) (hN : FormAtH M (sl V.sp o1) npc nb)
    (hFp : FormAtH M (sl V.sp o2) nfp fb)
    (hk : ∀ r' M' g' lv' bs, Base V.env V.sp V.R0 V.m0 V.live V.τ
        (D + stateDerivedP f.push.length f.pull.length) (Bo ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp o) (FlushesRust.stateDerived f 0 1 npc nfp) bs → AbiRegs V.sp r r' →
      KpO V Bo o 48 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.l2.stateDerived
  exact Frame.stateDerived_call hO.ctx hCC hn hP hS (base_iff.1 hB) hBp hi hc (Nat.zero_le o) ho2 ho8 hn2 hn8 hf2
    hf8 h10 h11 h12 hF hN hFp fun r' M' g' lv' bs h1 h3 h4 h5 => hk r' M' g' lv' bs (base_iff.2 h1) h3 h4 h5

/-- **A `bytecode(&mut sp[o], cnt, opc, sp[ov])` call**: the `Flushes` `f` at `sp + o` owning `bF`, the moved
operands `ops` (a `Vec<Form>` whose header is at `sp + ov`) owning `obs`, `Base`'s blocks `Bo ++ bF ++ obs` up to
order; at `D + bytecodeP …`, the new `Flushes` over `Bo ++ bs`. -/
theorem fa_bytecode_call (hO : OkP V L need) {f : Flushes} {ops : List Form} {cnt opc D P : Nat}
    (hP : D + bytecodeP f.push.length f.pull.length cnt opc ops ≤ P) (hS : Stops V P)
    {B Bo bF obs : List Hole} {r : Reg → Word} {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M gh lv) (hBp : B.Perm (Bo ++ bF ++ obs)) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.bytecode.idx) {o ov : Nat} (ho2 : o + 48 ≤ 0x138)
    (ho8 : o % 8 = 0) (hv2 : ov + 24 ≤ 0x1a0) (hv8 : ov % 8 = 0)
    (h10 : r .x10 = sl V.sp o) (h11 : (r .x11).toNat = cnt) (h12 : (r .x12).toNat = opc)
    (h13 : r .x13 = sl V.sp ov) (hF : FlushesAtH M (sl V.sp o) f bF) (hV : FormsAtH M (sl V.sp ov) ops obs)
    (hk : ∀ r' M' g' lv' bs, Base V.env V.sp V.R0 V.m0 V.live V.τ
        (D + bytecodeP f.push.length f.pull.length cnt opc ops) (Bo ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp o) (FlushesRust.bytecode f 0 cnt opc ops) bs → AbiRegs V.sp r r' →
      KpO V Bo o 48 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.l2.bytecode
  exact Frame.bytecode_call hO.ctx hCC hn hP hS (base_iff.1 hB) hBp hi hc (Nat.zero_le o) ho2 ho8 hv2 hv8 h10 h11
    h12 h13 hF hV fun r' M' g' lv' bs h1 h3 h4 h5 => hk r' M' g' lv' bs (base_iff.2 h1) h3 h4 h5

/-- **A `memory_cols(&mut sp[o], sp[oa], cnt, cols)` call**: the `Flushes` `f` at `sp + o` owning `bF`, the moved
`address` at `sp + oa` owning `abs`, `Base`'s blocks `Bo ++ bF ++ abs` up to order; the columns `cols` a static
slice; at `D + memoryColsP …`, the new `Flushes` over `Bo ++ bs`. -/
theorem fa_memoryCols_call (hO : OkP V L need) {f : Flushes} {address : Form} {cols : List Word} {cnt D P : Nat}
    (hP : D + memoryColsP f.push.length f.pull.length address cnt (cols.map BitVec.toNat) ≤ P) (hS : Stops V P)
    {B Bo bF abs : List Hole} {r : Reg → Word} {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M gh lv) (hBp : B.Perm (Bo ++ bF ++ abs)) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.memoryCols.idx) {o oa : Nat} (ho2 : o + 48 ≤ 0x138)
    (ho8 : o % 8 = 0) (ha2 : oa + 24 ≤ 0x1a0) (ha8 : oa % 8 = 0)
    (h10 : r .x10 = sl V.sp o) (h11 : r .x11 = sl V.sp oa) (h12 : (r .x12).toNat = cnt)
    (h13 : DataWords V.env (r .x13) cols) (h14 : r .x14 = BitVec.ofNat 64 cols.length) (hl1 : 1 ≤ cols.length)
    (hl2 : cols.length < 2 ^ 64)
    (hF : FlushesAtH M (sl V.sp o) f bF) (hA : FormAtH M (sl V.sp oa) address abs)
    (hk : ∀ r' M' g' lv' bs, Base V.env V.sp V.R0 V.m0 V.live V.τ
        (D + memoryColsP f.push.length f.pull.length address cnt (cols.map BitVec.toNat)) (Bo ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp o) (FlushesRust.memoryCols f address cnt (cols.map BitVec.toNat)) bs →
      AbiRegs V.sp r r' → KpO V Bo o 48 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.l2.memoryCols
  exact Frame.memoryCols_call hO.ctx hCC hn hP hS (base_iff.1 hB) hBp hi hc (Nat.zero_le o) ho2 ho8 ha2 ha8 h10 h11
    h12 h13 h14 hl1 hl2 hF hA fun r' M' g' lv' bs h1 h3 h4 h5 => hk r' M' g' lv' bs (base_iff.2 h1) h3 h4 h5

/-- **A `memory(&mut sp[o], sp[oa], cnt, &sp[ov])` call**: the `Flushes` `f` at `sp + o` owning `bF`, the moved
`address` at `sp + oa` owning `abs`, `Base`'s blocks `Bo ++ bF ++ abs` up to order; the borrowed `values` (two
`Form`s) at `sp + ov`, their blocks among `Bo`; at `D + memoryP …`, the new `Flushes` over `Bo ++ bs`. -/
theorem fa_memory_call (hO : OkP V L need) {f : Flushes} {address : Form} {values : List Form} {cnt D P : Nat}
    (hP : D + memoryP f.push.length f.pull.length address cnt values ≤ P) (hS : Stops V P)
    {B Bo bF abs vbs : List Hole} {r : Reg → Word} {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M gh lv) (hBp : B.Perm (Bo ++ bF ++ abs)) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.memory.idx) {o oa ov : Nat} (ho2 : o + 48 ≤ 0x138)
    (ho8 : o % 8 = 0) (ha2 : oa + 24 ≤ 0x1a0) (ha8 : oa % 8 = 0) (hv2 : ov + 48 ≤ 0x1a0) (hv8 : ov % 8 = 0)
    (h10 : r .x10 = sl V.sp o) (h11 : r .x11 = sl V.sp oa) (h12 : (r .x12).toNat = cnt)
    (h13 : r .x13 = sl V.sp ov)
    (hF : FlushesAtH M (sl V.sp o) f bF) (hA : FormAtH M (sl V.sp oa) address abs) (hvl : values.length = 2)
    (hV : FormSliceAtH M (sl V.sp ov) values vbs) (hvb : ∀ b ∈ vbs, b ∈ Bo)
    (hk : ∀ r' M' g' lv' bs, Base V.env V.sp V.R0 V.m0 V.live V.τ
        (D + memoryP f.push.length f.pull.length address cnt values) (Bo ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp o) (FlushesRust.memory f address cnt values) bs →
      AbiRegs V.sp r r' → KpO V Bo o 48 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hCC, hn⟩ := hO.l2.memory
  exact Frame.memory_call hO.ctx hCC hn hP hS (base_iff.1 hB) hBp hi hc (Nat.zero_le o) ho2 ho8 ha2 ha8 hv2 hv8 h10
    h11 h12 h13 hF hA hvl hV hvb fun r' M' g' lv' bs h1 h3 h4 h5 => hk r' M' g' lv' bs (base_iff.2 h1) h3 h4 h5

/-! ## The inlined allocation sites -/

/-- **An inlined allocation of `s` bytes, its result in the slot `sp + o`**, `used` updated after it, `sret` still
in `s1`: `Base` at `D + alignSize s` with the block added, and `KpO` for the blocks in use before. -/
theorem fa_allocS (hO : Ok V L need) {D s o : Nat} (ho2 : o + 24 ≤ 0x138) {B : List Hole}
    {r r' : Reg → Word} {M m1 : MachineState} {g g' : LHeap} {lv : List Hole} {q : Nat} {v : Word}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + BitVec.ofNat 64 o ∨
      a = V.sp + BitVec.ofNat 64 o + 8 ∨ a = V.sp + BitVec.ofNat 64 o + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g' (m1.setMem 2684362760#64 v))
    (hst : V.env.Static (m1.setMem 2684362760#64 v)) (hc : m1.code = M.code) (h2 : r' .x2 = V.sp)
    (h9 : r' .x9 = V.R0 .x10) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r'
      (m1.setMem 2684362760#64 v) g' (⟨q, alignSize s⟩ :: lv) ∧ KpO V lv o 24 M (m1.setMem 2684362760#64 v) := by
  obtain ⟨hB', hK⟩ := Frame.allocS hO.ctx (Nat.zero_le o) ho2 (base_iff.1 hB) hf1 hD hst hc h2 h9
  exact ⟨base_iff.2 hB', hK⟩

/-- **An inlined allocation of `s` bytes, its result in the slots `[o, o + 24)`, then stores into the new block and
into the frame window `[w0, w1)`**, both within `[lo, hi)` below the saves, `sret` still in `s1`: `Base` at
`D + alignSize s` with the block added, and `KpG` of the two windows for the blocks in use before. -/
theorem fa_allocG (hO : Ok V L need) {D s o w0 w1 lo hi : Nat} {B : List Hole} {r r' : Reg → Word}
    {M m1 M' : MachineState} {g g' : LHeap} {lv : List Hole} {q : Nat} {v : Word}
    (hhi : hi ≤ 0x138) (ho1 : lo ≤ o) (ho2 : o + 24 ≤ hi) (hw1 : lo ≤ w0) (hw2 : w1 ≤ hi)
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = sl V.sp o ∨ a = sl V.sp o + 8 ∨ a = sl V.sp o + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize s) ∨ FW V w0 w1 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M')
    (hst : V.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) (h9 : r' .x9 = V.R0 .x10) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r' M' g'
      (⟨q, alignSize s⟩ :: lv) ∧
      KpG V lv (fun o' => (o ≤ o' ∧ o' < o + 24) ∨ (w0 ≤ o' ∧ o' < w1)) M M' := by
  obtain ⟨hB', hK⟩ := Frame.allocG hO.ctx (Nat.zero_le lo) hhi ho1 ho2 hw1 hw2 (base_iff.1 hB) hf1 hD hf2 hst hc h2
    h9
  exact ⟨base_iff.2 hB', hK⟩

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.fa_col_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.fa_col_call

/--
info: 'Rv64mc.ProofF.Layout.FlushesArith.fa_memory_call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.fa_memory_call
