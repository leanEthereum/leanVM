module

public import ProverX64V3Clmul.Shim.Drop.Run
public import ProverX64V3Clmul.Shim.Drop.Hints.Model

/-!
# A drop's block environments

Each block of a drop glue runs, from a start state of the symbolic executor, in an environment
whose region 0 is the drop's frame (`FE`): the facts every drop's proof uses of these environments,
for any frame `F`: their well-formedness from their regions' (`wf0` to `wf3`), the loads of the
frame's words (`FW`, `load_frame`, `load_frameN`) and of the other regions' (`load_rest`), the tests
the blocks make of a word (`eq0`, `and_self_eq0`, `sub1_eq0`), a start state holding `free`'s
address in its GOT slot (`m_got`).
-/

namespace ProverX64V3Clmul.Shim.Drop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End
open ProverX64V3Clmul.Shim.Drop.Hints (wordOf_lt)

@[expose] public section

/-- A block's environment: region 0 the frame of `F`, then `rest`, the return address `ret`. -/
abbrev FE (F : Fr) (m0 m : MachineData) (rest : List Blk) (ret : BitVec 64 := 0) : Env :=
  Env.ofMachine m (frm F m0 :: rest) (fun _ ↦ 0) ret

/-- The frame's word at `off` holds `v`. -/
abbrev FW [Kraken.Labels] (F : Fr) (m0 : MachineData) (d : DataMem) (off v : Nat) : Prop :=
  wordOf d (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 off) 8 = v

/-- The start state of a block that reads only the frame, of `fs` bytes: RSP 8 into it. -/
def frS (fs : Nat) : SState := init [fs] [(.rsp, .ptr 0 8)]

/-- The start state of a block that reads a `Vec`'s capacity and buffer (region 1, 16 bytes), the
register `cur` at its buffer, `fr` holding `free`'s address. -/
def curS (fs : Nat) (cur fr : Reg64) : SState :=
  init [fs, 16] [(.rsp, .ptr 0 8), (cur, .ptr 1 8), (fr, .label "free")]

end

public section

variable {F : Fr} {m0 : MachineData}

/-- A load is the word `wordOf` reads. -/
theorem loadW [Kraken.Labels] (env : Env) (r off n : Nat) :
    env.load r off n = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) n) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- A register of a list of another (`Reg64`'s `BEq` is not lawful, so `decide` cannot show `∈`). -/
theorem reg_sub {l l' : List Reg64} (h : (l.all fun x ↦ l'.any (· == x)) = true) {r : Reg64}
    (hr : r ∈ l) : r ∈ l' := by
  obtain ⟨y, hy, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h r hr)
  rwa [← Reg64.eq_of_beq he]

/-- A register of a list without RSP is not RSP. -/
theorem reg_ne {l : List Reg64} (h : (l.all fun x ↦ !(x == .rsp)) = true) {r : Reg64}
    (hr : r ∈ l) : r ≠ .rsp := by
  rintro rfl
  exact absurd (List.all_eq_true.mp h _ hr) (by decide)

theorem within_self {a : BitVec 64} {n : Nat} : Within a n a n := by
  unfold Within; omega

/-- `ofNat` of a word read from memory is below `2 ^ 64`. -/
theorem wordOf8_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 :=
  wordOf_lt d a 8

theorem toNat_ofNat_word (d : DataMem) (a : BitVec 64) :
    (BitVec.ofNat 64 (wordOf d a 8)).toNat = wordOf d a 8 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf8_lt d a)]

theorem fieldOf_lt (d : DataMem) (a : BitVec 64) (j : Nat) : fieldOf d a j < 2 ^ 64 :=
  wordOf8_lt _ _

theorem toNat_field (d : DataMem) (a : BitVec 64) (j : Nat) :
    (BitVec.ofNat 64 (fieldOf d a j)).toNat = fieldOf d a j := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fieldOf_lt d a j)]

theorem wf1 [Kraken.Labels] {m : MachineData} {ret : BitVec 64} {a : Blk}
    (hf : Mapped m.dmem (frm F m0).1 (frm F m0).2 ∧ NoWrap (frm F m0).1 (frm F m0).2)
    (ha : (Mapped m.dmem a.1 a.2 ∧ NoWrap a.1 a.2) ∧ Apart (frm F m0).1 (frm F m0).2 a.1 a.2) :
    (FE F m0 m [a] ret).WF :=
  wf_of_list (fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hf
      · rw [List.mem_singleton] at hx; subst hx; exact ha.1)
    (List.pairwise_pair.mpr ha.2)

theorem wf2 [Kraken.Labels] {m : MachineData} {ret : BitVec 64} {a b : Blk}
    (hf : Mapped m.dmem (frm F m0).1 (frm F m0).2 ∧ NoWrap (frm F m0).1 (frm F m0).2)
    (ha : (Mapped m.dmem a.1 a.2 ∧ NoWrap a.1 a.2) ∧ Apart (frm F m0).1 (frm F m0).2 a.1 a.2)
    (hb : (Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2) ∧ Apart (frm F m0).1 (frm F m0).2 b.1 b.2)
    (hab : Apart a.1 a.2 b.1 b.2) :
    (FE F m0 m [a, b] ret).WF := by
  refine wf_of_list (fun x hx ↦ ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hf, ha.1, hb.1]
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨ha.2, hb.2⟩, hab⟩

theorem wf3 [Kraken.Labels] {m : MachineData} {ret : BitVec 64} {a b c : Blk}
    (hf : Mapped m.dmem (frm F m0).1 (frm F m0).2 ∧ NoWrap (frm F m0).1 (frm F m0).2)
    (ha : (Mapped m.dmem a.1 a.2 ∧ NoWrap a.1 a.2) ∧ Apart (frm F m0).1 (frm F m0).2 a.1 a.2)
    (hb : (Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2) ∧ Apart (frm F m0).1 (frm F m0).2 b.1 b.2)
    (hc : (Mapped m.dmem c.1 c.2 ∧ NoWrap c.1 c.2) ∧ Apart (frm F m0).1 (frm F m0).2 c.1 c.2)
    (hab : Apart a.1 a.2 b.1 b.2) (hac : Apart a.1 a.2 c.1 c.2) (hbc : Apart b.1 b.2 c.1 c.2) :
    (FE F m0 m [a, b, c] ret).WF := by
  refine wf_of_list (fun x hx ↦ ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hf, ha.1, hb.1, hc.1]
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨ha.2, hb.2, hc.2⟩, ⟨hab, hac⟩, hbc⟩

theorem wf0 [Kraken.Labels] {m : MachineData} {ret : BitVec 64}
    (hf : Mapped m.dmem (frm F m0).1 (frm F m0).2 ∧ NoWrap (frm F m0).1 (frm F m0).2) :
    (FE F m0 m [] ret).WF :=
  wf_of_list (fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact hf) (List.pairwise_singleton _ _)

/-! ## Words -/

/-- A 16-aligned address satisfies `alignFact`. -/
theorem align16 [Kraken.Labels] {env : Env} {r : Nat} (h : (env.base r).toNat % 16 = 0) :
    ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero,
    show (16 - 1) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h]
  decide

/-- An alias of a frame word: the load of the frame's word at `off` is the value it holds. -/
theorem load_frame [Kraken.Labels] {m : MachineData} {rest : List Blk} {ret : BitVec 64} {off : Nat}
    {v : BitVec 64} (hv : FW F m0 m.dmem off v.toNat) : (FE F m0 m rest ret).load 0 off 8 = v := by
  rw [loadW]
  show BitVec.ofNat 64 (wordOf m.dmem (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 off) 8) = v
  rw [hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The load of region `r + 1`'s word at `off`. -/
theorem load_rest [Kraken.Labels] {m : MachineData} {rest : List Blk} {ret : BitVec 64} {r off n : Nat}
    {b : BitVec 64} {sz : Nat} (ha : rest[r]? = some (b, sz)) :
    (FE F m0 m rest ret).load (r + 1) off n = BitVec.ofNat 64 (wordOf m.dmem (b + BitVec.ofNat 64 off) n) := by
  rw [loadW]
  simp [FE, Env.base_ofMachine_eq, ha]

/-- The load of the frame's word at `off`. -/
theorem load_frameN [Kraken.Labels] {m : MachineData} {rest : List Blk} {ret : BitVec 64} {off v : Nat}
    (hv : FW F m0 m.dmem off v) : (FE F m0 m rest ret).load 0 off 8 = BitVec.ofNat 64 v := by
  rw [loadW]
  show BitVec.ofNat 64 (wordOf m.dmem (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 off) 8) = _
  rw [hv]

/-- A count one less. -/
theorem sub1_toNat {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    (BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)).toNat = n - 1 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A count one less is zero exactly when it was one. -/
theorem sub1_eq0 {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (n = 1) := by
  rw [CmpOp.apply, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
    sub1_toNat h1 hn]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

/-- A word is zero exactly when its `test` says so. -/
theorem and_self_eq0 (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  rw [CmpOp.apply, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [← BitVec.toNat_inj]
  rfl

/-- A word compared with zero. -/
theorem eq0 (x : BitVec 64) :
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  rw [CmpOp.apply, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  rfl

/-- A state whose `free` GOT slot (region `r + 1`) holds `free`'s address. -/
theorem m_got [Kraken.Labels] (ret : BitVec 64) {m : MachineData} {S0 : SState} {rest : List Blk} {r : Nat} (hm : Match (FE F m0 m rest ret) S0 m)
    (hgr : rest[r]? = some (gotAddr "free", 8))
    (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) :
    Match (FE F m0 m rest ret) (S0.withKnownBytes (r + 1) 0 8 (.label "free")) m :=
  hm.withKnownBytes fun j hj ↦ by
    simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ, hgr,
      Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
    exact hg j hj

/-- A byte of an area within another is in it. -/
theorem Within.inRange_of {a' b : BitVec 64} {n m : Nat} (h : Within a' n b m) (hb : NoWrap b m)
    {x : BitVec 64} (hx : InRange a' n x) : InRange b m x := by
  have ha := h.noWrap hb
  unfold NoWrap at ha hb
  unfold Within at h
  rw [Runtime.inRange_iff ha] at hx
  rw [Runtime.inRange_iff hb]
  omega

/-- An area within another, apart from the GOT slots. -/
theorem gotApart_within [Kraken.Labels] {a' b : BitVec 64} {n m : Nat} (h : Within a' n b m) (hb : NoWrap b m)
    (hg : GotApart b m) : GotApart a' n :=
  fun l hl i hi hx ↦ hg l hl i hi (Within.inRange_of h hb hx)

end

public section
variable [Host] {F : Fr} {rt : Runtime} {S : Nat} {σ : RtState} {objs all : List Blk} {m0 : MachineData}

/-- **A word of the locals**, the same in two memories that agree on the locals. -/
theorem Pre.loc_word (V : Pre F rt S σ objs all m0) {d d' : DataMem}
    (hl : ∀ a, Loc F m0 a → d'.get? a = d.get? a) {off : Nat} (h8 : 8 ≤ off) (hle : off + 8 ≤ 8 + F.L) :
    wordOf d' (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 off) 8 =
      wordOf d (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 off) 8 :=
  wordOf_eq_of fun i hi ↦ hl _ (by
    have := V.T; have := V.top; have hb := V.base; have := V.ok.loc
    unfold Loc
    rw [add_add_ofNat, inRange_num (toNat_sub_of_le (by omega)) (by omega),
      toNat_add_of_lt (by rw [hb]; omega), hb]
    omega)

end

end ProverX64V3Clmul.Shim.Drop
