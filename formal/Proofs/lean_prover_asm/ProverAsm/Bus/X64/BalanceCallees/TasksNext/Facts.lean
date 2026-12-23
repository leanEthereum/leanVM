module

public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Walks
public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Arith
public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Model
public import ProverAsm.Contract.Bus.BalanceCallees

/-!
# `FlatMap<…build_leaves…>::next`: the facts the cuts share

- `fpre_of`: `TasksNextPre` is the frame library's precondition on the result and the iterator;
- `load_usize`, `load_byte`: a cut's loads of the iterator's words and tag bytes;
- `Wr`, `inLim_wr`: the bytes a walk writes are the stack's, the result's or the iterator's;
- `BufsAt`, `bufs_keep`, `usize_keep`: the buffers' words, which no walk writes;
- `usize_untouched`, `byte_untouched`: the iterator's words a leaf left alone.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.TasksNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Model.Bus.Leaves hiding off
open ProverAsm.Bus.X64.LayoutTables (untouched untouched_spec word_of_usizeAt usizeAt_of_bytes UsizeAt.of_eq)
open ProverAsm.Runtime.X64.FinishGrow (inRange_nat rsp_sub toNat_off)

@[expose] public section

/-- The buffers' words at `d`: each shape's `κ` and each group's length. -/
def BufsAt (d : DataMem) (it : TasksIt) (shapes : List (Nat × Nat)) (groups : List (List LeafBlock)) : Prop :=
  (∀ i (h : i < shapes.length), UsizeAt d (off it.sp (16 * i)) shapes[i].1) ∧
    ∀ i (h : i < groups.length), UsizeAt d (off it.gp (24 * i + 16)) groups[i].length

/-- The bytes a walk may write: the stack with the return address, the result and the iterator. -/
def Wr (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratchRet m0 S p ∨ InRange (reg m0 .rdi) 32 p ∨ InRange (reg m0 .rsi) 152 p

end

public section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {shapes : List (Nat × Nat)}
  {groups : List (List LeafBlock)} {it : TasksIt} {m0 : MachineData}

theorem regions_mem (h : TasksNextPre rt S σ shapes groups it m0) {x : BitVec 64 × Nat}
    (hx : x ∈ [(reg m0 .rdi, 32), (reg m0 .rsi, 152), (it.sp, 16 * shapes.length), (it.gp, 24 * groups.length)]) :
    OffStack m0 S x.1 x.2 ∧ (∀ i < x.2, ¬σ.own (off x.1 i)) ∧ GotApart x.1 x.2 :=
  h.2.2.2.2.2.2.1 x hx

/-- `TasksNextPre` is the frame library's precondition. -/
theorem fpre_of (h : TasksNextPre rt S σ shapes groups it m0) : FPre rt S σ objs m0 := by
  have r0 := regions_mem h (x := (reg m0 .rdi, 32)) List.mem_cons_self
  have r1 := regions_mem h (x := (reg m0 .rsi, 152)) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hrt, hdf, h32, h152, -, -, -, hpw⟩ := h
  refine ⟨hdf, hrt, fun o ho => ?_, ?_⟩
  · simp only [objAddrs, objs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨h32, r0.1.1, r0.1.2, r0.2.1, r0.2.2⟩
    · exact ⟨h152, r1.1.1, r1.1.2, r1.2.1, r1.2.2⟩
  · have := List.pairwise_cons.mp hpw
    simp only [objAddrs, objs, List.map_cons, List.map_nil]
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩
    simp only [List.mem_singleton] at hy
    subst hy
    exact this.1 _ List.mem_cons_self

omit [Host] in
/-- A byte of one of two ranges apart, neither wrapping, is not a byte of the other. -/
theorem not_inRange {a b p : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n') (hab : Apart a n b n')
    (hp : InRange a n p) : ¬InRange b n' p := by
  rw [inRange_nat ha] at hp
  rw [inRange_nat hb]
  unfold Apart at hab
  omega

/-- **No byte of the buffers is one a walk writes.** -/
theorem not_wr (h : TasksNextPre rt S σ shapes groups it m0) {x : BitVec 64 × Nat}
    (hx : x ∈ [(it.sp, 16 * shapes.length), (it.gp, 24 * groups.length)]) {p : BitVec 64}
    (hp : InRange x.1 x.2 p) : ¬Wr S m0 p := by
  have hx' : x ∈ [(reg m0 .rdi, 32), (reg m0 .rsi, 152), (it.sp, 16 * shapes.length),
      (it.gp, 24 * groups.length)] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  obtain ⟨⟨hnw, hst⟩, -, -⟩ := regions_mem h hx'
  obtain ⟨⟨hn0, -⟩, -, -⟩ := regions_mem h (x := (reg m0 .rdi, 32)) List.mem_cons_self
  obtain ⟨⟨hn1, -⟩, -, -⟩ := regions_mem h (x := (reg m0 .rsi, 152)) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hS0, hS1, -⟩ := h.1.1
  have hpw := h.2.2.2.2.2.2.2
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw
  have hsn : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by unfold NoWrap; rw [rsp_sub hS0]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rintro (hw | hw | hw)
  · exact not_inRange hnw hsn hst hp hw
  · rcases hx with rfl | rfl
    · exact not_inRange hnw hn0 hpw.1.2.1.symm hp hw
    · exact not_inRange hnw hn0 hpw.1.2.2.symm hp hw
  · rcases hx with rfl | rfl
    · exact not_inRange hnw hn1 hpw.2.1.1.symm hp hw
    · exact not_inRange hnw hn1 hpw.2.1.2.symm hp hw

/-- **The buffers' words are kept** across memory that differs only where a walk writes. -/
theorem bufs_keep (h : TasksNextPre rt S σ shapes groups it m0) {d d' : DataMem} (hb : BufsAt d it shapes groups)
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hW : ∀ p, W p → Wr S m0 p) : BufsAt d' it shapes groups := by
  obtain ⟨⟨hsn, -⟩, -, -⟩ := regions_mem h (x := (it.sp, 16 * shapes.length)) (by simp)
  obtain ⟨⟨hgn, -⟩, -, -⟩ := regions_mem h (x := (it.gp, 24 * groups.length)) (by simp)
  refine ⟨fun i hi => UsizeAt.of_eq (hb.1 i hi) fun j hj => hs _ fun hw => not_wr h (x := (it.sp, 16 * shapes.length))
      (by simp) ?_ (hW _ hw), fun i hi => UsizeAt.of_eq (hb.2 i hi) fun j hj => hs _ fun hw => not_wr h
      (x := (it.gp, 24 * groups.length)) (by simp) ?_ (hW _ hw)⟩
  · dsimp only
    rw [off, addr_add, inRange_nat hsn, toNat_off hsn (by omega)]
    omega
  · dsimp only
    rw [off, addr_add, inRange_nat hgn, toNat_off hgn (by omega)]
    omega

/-- **A byte a walk wrote** in its ranges `L` over the frame, the result and the iterator (regions `0` to `2`, as
the entry's) is one of `Wr`. -/
theorem inLim_wr (h : TasksNextPre rt S σ shapes groups it m0) (hS : 112 ≤ S) {env : Env}
    {L : List (Nat × Nat × Nat)} (he : ∀ q ∈ L, env.regions[q.1]? = (frameRs 112 objs m0)[q.1]?)
    (hL : L.all (okq 112 objs [1, 2]) = true) {a : BitVec 64} (ha : InLim env L a) : Wr S m0 a := by
  have ha' : InLim { env with regions := frameRs 112 objs m0 } L a := by
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
    exact ⟨q, hq, b, sz, (he q hq) ▸ hb, h1, h2⟩
  rcases (inLim_out (fpre_of h) hS rfl hL ha').1 with hw | ⟨j, hj, o, hj0, ho, hin⟩
  · exact .inl hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · simp only [objs, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ho
      subst ho
      exact .inr (.inl hin)
    · simp only [objs, Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at ho
      subst ho
      exact .inr (.inr hin)

end

public section
variable [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData}

omit [Kraken.Labels] in
/-- A cut's 8-byte load of a `usize`. -/
theorem load_usize {r : Nat} {b : BitVec 64} {n o v : Nat} (hb : env.regions[r]? = some (b, n))
    (h : UsizeAt env.mem0 (off b o) v) : env.load r o 8 = BitVec.ofNat 64 v := by
  have hm : Mapped env.mem0 (env.base r + BitVec.ofNat 64 o) 8 := fun i hi => by
    rw [Env.base_eq hb, ProverAsm.Bus.X64.LayoutTables.bytes_of_usizeAt h i hi]; rfl
  rw [ProverAsm.Bus.X64.LayoutTables.load_word hm, Env.base_eq hb]
  exact word_of_usizeAt h

omit [Kraken.Labels] in
/-- A cut's 1-byte load. -/
theorem load_byte {r : Nat} {b : BitVec 64} {n o : Nat} {t : UInt8} (hb : env.regions[r]? = some (b, n))
    (h : BytesAt env.mem0 (off b o) [t]) : env.load r o 1 = BitVec.ofNat 64 t.toNat := by
  rw [Env.load_of_bytesAt (bs := [t]) (n := 1) rfl (by rw [Env.base_eq hb]; exact h)]
  simp [Int.ofBytes]

/-- **A `usize` a leaf left alone** is the cut's. -/
theorem usize_untouched (hm : Match env Sy m) {r : Nat} {b : BitVec 64} {sz o n w v : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hu : untouched Sy r o n = true) (h1 : o ≤ w) (h2 : w + 8 ≤ o + n)
    (h3 : o + n ≤ sz) (h : UsizeAt env.mem0 (off b w) v) : UsizeAt m.dmem (off b w) v :=
  UsizeAt.of_eq h fun i hi => by
    have := ProverAsm.Bus.X64.LayoutTables.untouched_same hm hb h3 hu (w - o + i) (by omega)
    rwa [addr_add, show o + (w - o + i) = w + i by omega, ← addr_add] at this

/-- **Bytes a leaf left alone** are the cut's. -/
theorem bytes_untouched (hm : Match env Sy m) {r : Nat} {b : BitVec 64} {sz o n w : Nat} {bs : List UInt8}
    (hb : env.regions[r]? = some (b, sz)) (hu : untouched Sy r o n = true) (h1 : o ≤ w) (h2 : w + bs.length ≤ o + n)
    (h3 : o + n ≤ sz) (h : BytesAt env.mem0 (off b w) bs) : BytesAt m.dmem (off b w) bs := fun i hi => by
  have := ProverAsm.Bus.X64.LayoutTables.untouched_same hm hb h3 hu (w - o + i) (by omega)
  rw [addr_add, show o + (w - o + i) = w + i by omega, ← addr_add] at this
  rw [this]
  exact h i hi

/-- **A byte a leaf wrote.** -/
theorem byte_wrote (hm : Match env Sy m) {r : Nat} {b : BitVec 64} {sz w : Nat} {t : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hw : findWrite r w Sy.mem = some (.lit t, 0)) (h : w < sz)
    (ht : t < 256) : BytesAt m.dmem (off b w) [UInt8.ofNat t] := fun i hi => by
  obtain rfl : i = 0 := by simpa using hi
  rw [off, BitVec.add_zero, hm.mem r b sz hb w h]
  unfold memByte
  rw [hw]
  show some (Sym.byteOf (BitVec.ofNat 64 t) 0) = some (UInt8.ofNat t)
  simp only [Sym.byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]

end

end ProverAsm.Bus.X64.BalanceCallees.TasksNext
