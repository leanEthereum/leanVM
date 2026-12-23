module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.PackedEq.Contract
public import ProverX64V3Clmul.Mle.PackedEq.Exec
public import ProverX64V3Clmul.Mle.EqTab.Proof

/-!
# `packed_eq`'s packing loop (x86-64)

From the loop's head (directive 48) with `c < W` blocks packed (`LoopAt`), `wLoop` packs block `c`:
the eight entries of `buf` from `buf + 192 c` (their `F192` words, `EqEval.EAt`) into the
`Weights8` at `p + 192 c` (`blockAt`), as `ProverAsm.FieldE.Weights8.new` lays them out (`blockOf`); the
blend of two words leaves each word whole (`blendS_eval`). `loop_run` runs the blocks from `c` to
`W` and continues at directive 80 with all `W` packed: the weights at `p` are `packedEq r`
(`weightsAt_done`).
-/

namespace ProverX64V3Clmul.Mle.PackedEq

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
  ProverX64V3Clmul.Field.MultilinearPackedEq
open ProverX64V3Clmul.Mle.EqEval (EAt load_eq_wordOf')
open ProverX64V3Clmul.Mle.FillDbl (addr_ofNat_add wordAt_of_find)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add eq_add_of_inRange)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- Block `c` of the weights at `p`, as `weightsAt` reads it. -/
def blockAt (d : DataMem) (p : BitVec 64) (c : Nat) : ProverAsm.FieldE.Weights8 :=
  ⟨fun q ↦ word64 d (p + BitVec.ofNat 64 (192 * c + 8 * q.val)),
    fun q ↦ word64 d (p + BitVec.ofNat 64 (192 * c + 64 + 8 * q.val)),
    fun q ↦ word64 d (p + BitVec.ofNat 64 (192 * c + 128 + 8 * q.val))⟩

/-- Block `c` of `packed_eq(r)`: entries `8 c` to `8 c + 7` of the `eq` table. -/
def blockOf (r : List E) (c : Nat) : ProverAsm.FieldE.Weights8 :=
  ProverAsm.FieldE.Weights8.new fun i ↦ ProverAsm.Mle.F192.ofE (ProverAsm.Mle.eqWeight r (8 * c + i.val))

/-- **The loop's state at its head**, `c` blocks packed: the registers, memory the same as at the
loop's entry `m6` outside the blocks packed, which hold `blockOf`. -/
structure LoopAt [Kraken.Labels] (buf p out F rbp0 : BitVec 64) (W : Nat) (r : List E)
    (m6 : MachineData) (c : Nat) (m : MachineData) : Prop where
  rax : reg m .rax = p
  rbx : reg m .rbx = buf
  rcx : reg m .rcx = BitVec.ofNat 64 (192 * c)
  r12 : reg m .r12 = BitVec.ofNat 64 (192 * W)
  r14 : reg m .r14 = out
  r15 : reg m .r15 = BitVec.ofNat 64 W
  rbp : reg m .rbp = rbp0
  rsp : reg m .rsp = F + 8#64
  df : m.df = false
  kept : Kept m6.dmem m.dmem
  same : SameOutside m6.dmem m.dmem (InRange p (192 * c))
  done : ∀ c' < c, blockAt m.dmem p c' = blockOf r c'

/-- What the loop needs of `buf` and `p` at its entry `m6`: `W > 0` blocks, both `192 W` bytes,
mapped, not wrapping around, apart; `p` 64-aligned; `buf` the `eq` table of `r`. -/
structure LoopOk [Kraken.Labels] (buf p : BitVec 64) (W : Nat) (r : List E) (m6 : MachineData) :
    Prop where
  pos : 0 < W
  len : 2 ^ r.length = 8 * W
  al : p.toNat % 64 = 0
  pm : Mapped m6.dmem p (192 * W)
  pnw : NoWrap p (192 * W)
  bm : Mapped m6.dmem buf (192 * W)
  bnw : NoWrap buf (192 * W)
  ap : Apart buf (192 * W) p (192 * W)
  eq : ∀ x < 8 * W, EAt m6.dmem (buf + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x)

end

public section

variable {p : BitVec 64} {W : Nat} {r : List E}

/-- The blend joins a word's low half to its high half: the word. -/
theorem blend_eq (x : BitVec 64) :
    BinOp.apply .or .W64 (UnOp.apply .trunc .W32 x)
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = x := by
  simp only [BinOp.apply, UnOp.apply, FillDbl.shiftCount_ofNat (show 32 < 64 by omega),
    low, ext, Width.bits]
  ext i hi
  simp only [BitVec.getElem_setWidth]
  by_cases h : i < 32
  · simp [h, BitVec.getLsbD_eq_getElem hi]
  · simp [h]
    rw [show 32 + (i - 32) = i by omega]
    simp [hi]

theorem blendS_eval [Kraken.Labels] (env : Env) (o : Nat) :
    (blendS o).eval env = (Sym.load 0 o 8).eval env := by
  simp only [blendS, Sym.eval, blend_eq]

/-- The weights at `p` are `W` blocks. -/
theorem weightsAt_eq (d : DataMem) (p : BitVec 64) (W : Nat) :
    weightsAt d p W = (List.range W).map (blockAt d p) := rfl

/-- **`packed_eq(r)` by blocks.** -/
theorem packedEq_eq (threads : Nat) (r : List E) :
    ProverAsm.Mle.packedEq threads r = (List.range (2 ^ r.length / 8)).map (blockOf r) := by
  refine List.map_congr_left fun c hc ↦ ?_
  rw [List.mem_range] at hc
  unfold blockOf
  congr 1
  funext i
  rw [ProverAsm.Mle.eqTableM_eq, ProverAsm.Mle.eqTable_getD _ (by have := i.isLt; omega)]

/-! ## One block -/

/-- Word `t < 3` of an element. -/
def coef (e : ProverAsm.FieldE.F192) : Nat → BitVec 64
  | 0 => e.c0
  | 1 => e.c1
  | _ => e.c2

/-- Block `c` read in two memories that agree on its `192` bytes. -/
theorem blockAt_congr {d d' : DataMem} {c : Nat} (hp : NoWrap p (192 * (c + 1)))
    (hd : ∀ q, InRange p (192 * (c + 1)) q → d.get? q = d'.get? q) :
    blockAt d p c = blockAt d' p c := by
  have hr : ∀ off, off + 8 ≤ 192 * (c + 1) →
      word64 d (p + BitVec.ofNat 64 off) = word64 d' (p + BitVec.ofNat 64 off) := fun off h ↦ by
    rw [word64, word64, wordOf_congr (d' := d') fun i hi ↦ by
      rw [addr_ofNat_add]
      exact hd _ (ProverX64V3Clmul.Mle.EqTabSer.inRange_add hp (by omega))]
  unfold blockAt
  congr 1 <;> funext q <;> exact hr _ (by have := q.isLt; omega)

/-- `x &&& 31` is zero for `x` a multiple of `32`. -/
theorem and31_eq {x : BitVec 64} (h : x.toNat % 32 = 0) : (x &&& BitVec.ofNat 64 31).toNat = 0 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (31 : Nat) % 2 ^ 64 = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact h

/-- **All blocks packed**: the weights at `p` are `packed_eq(r)`. -/
theorem weightsAt_done {d : DataMem} (hd : ∀ c < W, blockAt d p c = blockOf r c)
    (hW : 2 ^ r.length / 8 = W) (threads : Nat) :
    weightsAt d p W = ProverAsm.Mle.packedEq threads r := by
  rw [weightsAt_eq, packedEq_eq, hW]
  exact List.map_congr_left fun c hc ↦ hd c (List.mem_range.mp hc)

end

public section

variable [Kraken.Labels] {buf p out F rbp0 : BitVec 64} {W : Nat} {r : List E} {m6 : MachineData}

/-- **A word of `buf`**, in memory that agrees with the loop's entry on `buf`: word `t` of entry
`x` of the `eq` table. -/
theorem entryWord (ok : LoopOk buf p W r m6) {d : DataMem}
    (hd : ∀ q, InRange buf (192 * W) q → d.get? q = m6.dmem.get? q) {x t : Nat} (hx : x < 8 * W)
    (ht : t < 3) :
    BitVec.ofNat 64 (wordOf d (buf + BitVec.ofNat 64 (24 * x + 8 * t)) 8) =
      coef (ProverAsm.Mle.F192.ofE (ProverAsm.Mle.eqWeight r x)) t := by
  have hE := ok.eq x hx
  rw [wordOf_congr (d' := m6.dmem) fun i hi ↦ by
    rw [addr_ofNat_add]
    exact hd _ (ProverX64V3Clmul.Mle.EqTabSer.inRange_add ok.bnw (by omega))]
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · rw [Nat.mul_zero, Nat.add_zero, hE.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  · have := hE.2.1.2
    rw [h8, addr_ofNat_add] at this
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  · have := hE.2.2.2
    rw [h16, addr_ofNat_add] at this
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

/-- **The block packed**: its words, the loop's loads of `buf`'s block `c`, are `blockOf r c`. -/
theorem block_eq (ok : LoopOk buf p W r m6) {d d' : DataMem} {c : Nat} (hc : c < W)
    (hd : ∀ q, InRange buf (192 * W) q → d.get? q = m6.dmem.get? q)
    (hlo : ∀ q < 8, word64 d' (p + BitVec.ofNat 64 (192 * c + 8 * q)) =
      BitVec.ofNat 64 (wordOf d (buf + BitVec.ofNat 64 (192 * c + loOff q)) 8))
    (hhi : ∀ q < 8, word64 d' (p + BitVec.ofNat 64 (192 * c + 64 + 8 * q)) =
      BitVec.ofNat 64 (wordOf d (buf + BitVec.ofNat 64 (192 * c + hiOff q)) 8))
    (hc2 : ∀ q < 8, word64 d' (p + BitVec.ofNat 64 (192 * c + 128 + 8 * q)) =
      BitVec.ofNat 64 (wordOf d (buf + BitVec.ofNat 64 (192 * c + c2Off q)) 8)) :
    blockAt d' p c = blockOf r c := by
  unfold blockAt blockOf ProverAsm.FieldE.Weights8.new
  simp only [ProverAsm.FieldE.Weights8.mk.injEq]
  refine ⟨funext fun q ↦ ?_, funext fun q ↦ ?_, funext fun q ↦ ?_⟩
  · rw [hlo q q.isLt, loOff]
    rcases Nat.mod_two_eq_zero_or_one q.val with h | h
    · rw [show 192 * c + (24 * (2 * (q.val / 2)) + 8 * (q.val % 2)) =
          24 * (8 * c + 2 * (q.val / 2)) + 8 * 0 by omega,
        entryWord ok hd (by omega) (by omega)]
      simp [h, coef]
    · rw [show 192 * c + (24 * (2 * (q.val / 2)) + 8 * (q.val % 2)) =
          24 * (8 * c + 2 * (q.val / 2)) + 8 * 1 by omega,
        entryWord ok hd (by omega) (by omega)]
      simp [h, coef]
  · rw [hhi q q.isLt, hiOff]
    rcases Nat.mod_two_eq_zero_or_one q.val with h | h
    · rw [show 192 * c + (24 * (2 * (q.val / 2) + 1) + 8 * (q.val % 2)) =
          24 * (8 * c + (2 * (q.val / 2) + 1)) + 8 * 0 by omega,
        entryWord ok hd (by omega) (by omega)]
      simp [h, coef]
    · rw [show 192 * c + (24 * (2 * (q.val / 2) + 1) + 8 * (q.val % 2)) =
          24 * (8 * c + (2 * (q.val / 2) + 1)) + 8 * 1 by omega,
        entryWord ok hd (by omega) (by omega)]
      simp [h, coef]
  · rw [hc2 q q.isLt, c2Off, show 192 * c + (24 * q.val + 16) = 24 * (8 * c + q.val) + 8 * 2 by omega,
      entryWord ok hd (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one q.val with h | h
    · simp only [h, ↓reduceIte, coef]
      congr 3
      omega
    · simp only [h, one_ne_zero, ↓reduceIte, coef]
      congr 3
      omega

end

public section

variable [Host] {k : Nat} {buf p out F rbp0 : BitVec 64} {W : Nat} {r : List E} {m6 : MachineData}

/-- **The loop**: from its head with `c < W` blocks packed, it packs the rest and reaches
directive 80 with all `W` packed. -/
theorem loop_run (hp : Placed code k) (ok : LoopOk buf p W r m6) {R : MachineState → Prop}
    (cont : ∀ st, st.pc = Host.addrOf (k + 80) → LoopAt buf p out F rbp0 W r m6 W st.data →
      Eventually (step1 Host.exe) R st) :
    ∀ n c (st : MachineState), W - c = n → c < W → st.pc = Host.addrOf (k + 48) →
      LoopAt buf p out F rbp0 W r m6 c st.data → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro c st h hc; omega
  | succ n ih =>
  intro c st hn hc hpc L
  set m := st.data with hmdef
  have hpnw := ok.pnw
  have hbnw := ok.bnw
  unfold NoWrap at hpnw hbnw
  have hap := ok.ap
  unfold Apart at hap
  have hplt := p.isLt
  have hblt := buf.isLt
  have h192W : 192 * W < 2 ^ 64 := by omega
  set A := buf + BitVec.ofNat 64 (192 * c) with hAdef
  set B := p + BitVec.ofNat 64 (192 * c) with hBdef
  have hA : A.toNat = buf.toNat + 192 * c := toNat_add (by omega)
  have hB : B.toNat = p.toNat + 192 * c := toNat_add (by omega)
  -- `buf` and `p` as at the loop's entry, but for the blocks packed.
  have hbufM : ∀ q, InRange buf (192 * W) q → m.dmem.get? q = m6.dmem.get? q := fun q hq ↦
    L.same q fun h ↦ by
      rw [Runtime.inRange_iff (by omega)] at hq h
      omega
  let env : Env := Env.ofMachine m [(A, 192), (B, 192)] (fun _ ↦ 0) 0
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ ?_, by unfold NoWrap; rw [hA]; omega⟩,
      ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [hB]; omega⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    · have := L.kept _ (ok.bm (192 * c + i) (by omega))
      rwa [← addr_ofNat_add] at this
    · have := L.kept _ (ok.pm (192 * c + i) (by omega))
      rwa [← addr_ofNat_add] at this
    · show Apart A 192 B 192
      unfold Apart
      rw [hA, hB]
      omega
  have hm : Match env loopS m :=
    match_ofMachine (m := m) (regions := [(A, 192), (B, 192)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [192, 192]) (known := []) (labels := []) (bounds := [alignFact 1 32])
      (aliases := [(.bin .add .W64 (.reg .rbx) (.reg .rcx), 0, 0),
        (.bin .add .W64 (.reg .rax) (.reg .rcx), 1, 0)]) ⟨rfl, rfl, trivial⟩ trivial trivial
      ⟨by
        simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, Nat.reduceSub]
        show ((B + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 31).toNat < 1
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
          and31_eq (by rw [hB]; have := ok.al; omega)]
        omega, trivial⟩
      ⟨by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        show reg m .rbx + reg m .rcx = A + BitVec.ofInt 64 0
        rw [L.rbx, L.rcx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero],
        by
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
          show reg m .rax + reg m .rcx = B + BitVec.ofInt 64 0
          rw [L.rax, L.rcx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
  obtain ⟨hmem, hrcx, hkeep⟩ := loopStep
  -- The step's effect, at either leaf.
  have step : ∀ st' : MachineState, Match env wLoop.S0 st'.data →
      LoopAt buf p out F rbp0 W r m6 (c + 1) st'.data := fun st' hm' ↦ by
    have hreg : ∀ q ∈ [Reg64.rax, .rbx, .rsp, .rbp, .r12, .r14, .r15], reg st'.data q = reg m q :=
      fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hq
    have hsame : SameOutside m.dmem st'.data.dmem (InRange B 192) := fun q hq ↦
      hm'.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
        rw [hmem] at hw
        obtain ⟨hr, hwn⟩ := packWrites_in w hw
        rw [hr] at hb
        simp only [env, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [Runtime.inRange_iff (by omega)]
        omega)
    have hword : ∀ (o : Nat) (v : Sym), o + 8 ≤ 192 → (∀ t < 8, findWrite 1 (o + t) packWrites = some (v, t)) →
        word64 st'.data.dmem (p + BitVec.ofNat 64 (192 * c + o)) = v.eval env := fun o v ho hf ↦ by
      have h := wordAt_of_find hm' (q := 1) (b := B) (sz := 192) rfl ho (by rw [hmem]; exact hf)
      rw [addr_ofNat_add] at h
      rw [word64, h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hload : ∀ o, (Sym.load 0 o 8).eval env =
        BitVec.ofNat 64 (wordOf m.dmem (buf + BitVec.ofNat 64 (192 * c + o)) 8) := fun o ↦ by
      rw [Sym.eval, load_eq_wordOf']
      show BitVec.ofNat 64 (wordOf m.dmem (A + BitVec.ofNat 64 o) 8) = _
      rw [addr_ofNat_add]
    refine ⟨(hreg .rax (by simp)).trans L.rax, (hreg .rbx (by simp)).trans L.rbx, ?_,
      (hreg .r12 (by simp)).trans L.r12, (hreg .r14 (by simp)).trans L.r14,
      (hreg .r15 (by simp)).trans L.r15, (hreg .rbp (by simp)).trans L.rbp,
      (hreg .rsp (by simp)).trans L.rsp, hm'.df.trans L.df,
      fun q h ↦ hm'.kept hwf q (L.kept q h), fun q hq ↦ ?_, fun c' hc' ↦ ?_⟩
    · refine (hm'.regs _ _ hrcx).trans ?_
      simp only [rcxS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show BitVec.ofNat 64 192 + reg m .rcx = _
      rw [L.rcx, ← BitVec.ofNat_add]
      congr 1
      ring
    · rw [hsame q fun h ↦ hq (by
        rw [Runtime.inRange_iff (by omega)] at h ⊢
        rw [hB] at h
        omega)]
      exact L.same q fun h ↦ hq (by
        rw [Runtime.inRange_iff (by omega)] at h ⊢
        omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hc' | hceq
      · rw [blockAt_congr (d' := m.dmem) (by unfold NoWrap; omega) fun q hq ↦ hsame q fun h ↦ by
          rw [Runtime.inRange_iff (by omega)] at h hq
          rw [hB] at h
          omega]
        exact L.done c' hc'
      · rw [hceq]
        refine block_eq ok hc hbufM (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun q hq ↦ ?_
        · rw [hword (8 * q) _ (by omega) fun t ht ↦ (packWrites_find q hq t ht).1, blendS_eval,
            hload]
        · rw [show 192 * c + 64 + 8 * q = 192 * c + (64 + 8 * q) by omega,
            hword (64 + 8 * q) _ (by omega) fun t ht ↦ (packWrites_find q hq t ht).2.1, blendS_eval,
            hload]
        · rw [show 192 * c + 128 + 8 * q = 192 * c + (128 + 8 * q) by omega,
            hword (128 + 8 * q) _ (by omega) fun t ht ↦ (packWrites_find q hq t ht).2.2, hload]
  -- The loop's test: `R12 = RCX + 192`, the next offset, iff all blocks are packed.
  have hr12 : env.regs .r12 = BitVec.ofNat 64 (192 * W) := L.r12
  have hrcx0 : env.regs .rcx = BitVec.ofNat 64 (192 * c) := L.rcx
  have hv : (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 192) (.reg .rcx))).eval env =
      (BitVec.ofNat 64 (192 * W) == BitVec.ofNat 64 (192 * (c + 1))) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    rw [hr12, hrcx0, ← BitVec.ofNat_add, show 192 + 192 * c = 192 * (c + 1) by ring]
  have htest : (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 192) (.reg .rcx))).eval env =
      true ↔ c + 1 = W := by
    rw [hv, beq_iff_eq]
    constructor
    · intro h
      have h2 : 192 * (c + 1) < 2 ^ 64 := by omega
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h192W, Nat.mod_eq_of_lt h2] at this
      omega
    · intro h
      rw [h]
  refine walk_then hp wLoop hwf.toWFRo ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · obtain ⟨hm', hc', hpc'⟩ := h
    have hx : (!(SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 192) (.reg .rcx))).eval env) =
        true := hc'.1
    have hne : c + 1 ≠ W := fun h ↦ by
      rw [htest.mpr h] at hx
      exact Bool.false_ne_true hx
    exact ih (c + 1) st' (by omega) (by omega) hpc' (step st' hm')
  · obtain ⟨hm', hc', hpc'⟩ := h
    have hx : (!(SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 192) (.reg .rcx))).eval env) =
        false := hc'.1
    have he : c + 1 = W := htest.mp (by
      cases h : (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 192) (.reg .rcx))).eval env
      · rw [h] at hx; exact absurd hx (by decide)
      · rfl)
    exact cont st' hpc' (he ▸ step st' hm')


end

end ProverX64V3Clmul.Mle.PackedEq
