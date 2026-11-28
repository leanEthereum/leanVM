module

public import X86.Sym
public import X86.Sym.LaneSimp
public import X86.Spec.Mem
public import X86.Code.F.Mul_base_unreduced
public meta import X86.Code.F.Mul_base_unreduced
public meta import X86.Sym

/-!
# Pilot: `F128x8::mul_base_unreduced`

`F128x8::mul_base_unreduced(self, k) -> Acc8` (`crates/stable_prover/primitives/src/field/lanes/x86.rs`): `self`'s
eight elements `(a e, b e)` are the 128 bytes at RSI, its factors `k e` the 64-bit lanes of YMM0 then YMM1, and the
result the 256 bytes at RDI. Register `r` of the result is element `2 r` and `2 r + 1`'s products `a e * k e` (its
low 32 bytes) and `b e * k e` (its high 32 bytes), carry-less and unreduced (`outWord`).

`spec`: the function, placed anywhere in any program, returns with those 256 bytes at RDI. The executor runs its
one block (`run`) from the entry state; `outs` checks each of the 32 words it stores, and the lane lemmas
(`X86.Sym.LaneSimp`) reduce each to a half of one carry-less product.
-/

namespace X86.Pilot.MulBaseUnreduced

open X86.Sym

@[expose] public section

/-- The state at the entry: the input at RSI, the output at RDI and the return address at RSP in regions 0, 1 and
2, the first two 32-byte aligned. -/
def S0 : SState :=
  ((init [128, 256, 8] [(.rsi, .ptr 0 0), (.rdi, .ptr 1 0), (.rsp, .ptr 2 0)]).withAlign 0 5).withAlign 1 5

sym_block run := exec X86.Code.F.Mul_base_unreduced.code S0

/-- The precondition: the input (128 bytes at RSI) and the output (256 bytes at RDI) data memory, 32-byte aligned,
apart from each other and from the return address at RSP; none wraps around. -/
def Pre (m : MachineData) : Prop :=
  let i := reg m .rsi; let o := reg m .rdi; let s := rspOf m
  Mapped m.dmem i 128 ∧ NoWrap i 128 ∧ i.toNat % 2 ^ 5 = 0 ∧
  Mapped m.dmem o 256 ∧ NoWrap o 256 ∧ o.toNat % 2 ^ 5 = 0 ∧
  Mapped m.dmem s 8 ∧ NoWrap s 8 ∧ Apart i 128 o 256 ∧ Apart i 128 s 8 ∧ Apart o 256 s 8

/-- The 8 bytes at `a`. -/
def word (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofInt 64 ((Mem.loadInt d a 8).getD 0)

/-- Factor `e`: lane `e % 4` of YMM0 for `e < 4`, of YMM1 after. -/
def factor (m : MachineData) (e : Nat) : BitVec 64 :=
  (m.zmms.get512 (if e < 4 then .mm0 else .mm1)).extractLsb' (64 * (e % 4)) 64

/-- Word `j` of the result: in register `j / 8`, the high half when `j / 4` is odd, element `e`'s product. -/
def outWord (m : MachineData) (j : Nat) : BitVec 64 :=
  let e := 2 * (j / 8) + j / 2 % 2
  (BitVec.clmul (word m.dmem (reg m .rsi + BitVec.ofNat 64 (8 * (2 * e + j / 4 % 2)))) (factor m e)).extractLsb'
    (64 * (j % 2)) 64

/-- The postcondition: the 256 bytes at RDI are the products. -/
def Post (m m' : MachineData) : Prop :=
  ∀ j, j < 32 → Mem.loadInt m'.dmem (reg m .rdi + BitVec.ofNat 64 (8 * j)) 8 = some ((outWord m j).toNat : Int)

/-- The value the block stores in word `j` of the output: a lane of a `vpclmulqdq` of four input words and a
`vpermq` of YMM0 or YMM1. -/
def outSym (j : Nat) : Sym :=
  let r := j / 8
  let o := 32 * r
  .vlane (.un .low .W256 (.bin (.clmul (if j / 4 % 2 = 0 then 0 else 17)) .W256
    (.un .low .W256 (.lanes4 (.load 0 o 8) (.load 0 (o + 8) 8) (.load 0 (o + 16) 8) (.load 0 (o + 24) 8)))
    (.un (.permq (if r % 2 = 0 then 80 else 250)) .W256 (.reg (if r < 2 then .mm0 else .mm1))))) (j % 4)

/-- The block stores `outSym j` in word `j`. -/
theorem outs : ∀ j, j < 32 → (exec X86.Code.F.Mul_base_unreduced.code S0).map
    (fun p => loadSym p.1.mem 1 (8 * j) 8) = some (outSym j) := by decide

/-- The environment's 8 bytes of a mapped region, as the machine's. -/
theorem load_eq {m : MachineData} {R : List (BitVec 64 × Nat)} {r : Nat} {b : BitVec 64} {n off : Nat}
    (hr : R[r]? = some (b, n)) (hmap : Mapped m.dmem b n) (hoff : off + 8 ≤ n) :
    (Env.ofMachine m R).load r off 8 = word m.dmem (b + BitVec.ofNat 64 off) := by
  have hb : (Env.ofMachine m R).base r = b := Env.base_eq hr
  have hget : ∀ i < 8, m.dmem.get? (b + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      some ((m.dmem.get? (b + BitVec.ofNat 64 (off + i))).getD 0) := fun i hi => by
    rw [← add_ofNat_add]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap (off + i) (by omega))
    rw [hy]
    rfl
  unfold word Env.load
  rw [loadInt_of_get? _ _ 8 _ hget, hb]
  rfl

/-- Word `j`'s value, `j < 32`. -/
macro "word_simp" : tactic => `(tactic| (
  simp (disch := decide) only [outSym, outWord, factor, Sym.eval, VSym.eval, VUn.apply, VBin.apply, lane_vext,
    BitVec.extractLsb'_clmulLanes_at, BitVec.lane_eq_extractLsb', lane_vlow, BitVec.extractLsb'_ofLanes64_at,
    BitVec.getLsbD_ofNat8_toNat, BitVec.zeroExtend_eq_setWidth, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceAdd, Nat.reducePow, Nat.reduceShiftRight, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
  repeat (first
    | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64] | rw [BitVec.extractLsb'_lanes4_128]
    | rw [BitVec.extractLsb'_lanes4_192])))

/-- **The contract**: placed anywhere, the function returns with the products at RDI. -/
theorem spec [Host] {k : Nat} (hp : Placed X86.Code.F.Mul_base_unreduced.code k) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hmi, hni, hai, hmo, hno, hao, hms, hns, hio, his, hos⟩ := hpre
  let R : List (BitVec 64 × Nat) := [(reg m .rsi, 128), (reg m .rdi, 256), (rspOf m, 8)]
  have hwf : (Env.ofMachine m R).WF :=
    Env.wf_of ⟨⟨hmi, hni⟩, ⟨hmo, hno⟩, ⟨hms, hns⟩, trivial⟩ (by simp [R, List.pairwise_cons, hio, his, hos])
  have hm0 : Match (Env.ofMachine m R) (init [128, 256, 8] [(.rsi, .ptr 0 0), (.rdi, .ptr 1 0), (.rsp, .ptr 2 0)])
      m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨(BitVec.add_zero _).symm.trans rfl, (BitVec.add_zero _).symm.trans rfl,
        (BitVec.add_zero _).symm.trans rfl, trivial⟩ trivial trivial trivial
  have hm : Match (Env.ofMachine m R) S0 m := (hm0.withAlign (r := 0) hai).withAlign (r := 1) hao
  refine exec_then hp.1 run hwf (fun l h => by cases h) hm fun st hm' hpc => .done _ ⟨?_, ?_, ?_⟩
  · -- `ret` to the address at RSP.
    rw [hpc]
    show Int64.ofBitVec ((Env.ofMachine m R).load 2 0 8) = _
    rw [load_eq (r := 2) rfl hms (by decide), BitVec.add_zero]
    rfl
  · -- RSP 8 above.
    exact (hm'.regs .rsp _ rfl).trans rfl
  · intro j hj
    have hj' : j ∈ List.range 32 := List.mem_range.mpr hj
    rw [show List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
      24, 25, 26, 27, 28, 29, 30, 31] from rfl] at hj'
    have hr := Match.read hm' hwf (r := 1) (o := 8 * j) (n := 8) rfl (by omega) (by decide)
    have ho := outs j hj
    rw [run, Option.map_some, Option.some.injEq] at ho
    show Mem.loadInt _ ((Env.ofMachine m R).base 1 + _) 8 = _
    rw [hr, ho]
    refine congrArg (fun x : BitVec 64 => some (x.toNat : Int)) ?_
    have hl : ∀ off, off + 8 ≤ 128 → (Env.ofMachine m R).load 0 off 8 = word m.dmem (reg m .rsi + BitVec.ofNat 64 off) :=
      fun off h => load_eq rfl hmi h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals word_simp; all_goals simp (disch := decide) only [hl]; all_goals rfl

end

end X86.Pilot.MulBaseUnreduced
