module

public import ProverAsm.Layout.X64.GPowInit.FromIter.Cuts
public import ProverAsm.Bus.X64.Coarsen.Push
public import ProverAsm.Contract.Layout.GPowInit
public import ProverAsm.Bus.X64.LayoutTables.FieldSym
public import ProverAsm.Bus.X64.LayoutTables.EMul.Arith
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.Runtime.Hole

/-!
# `spec_from_iter`: the facts its cuts carry

The frame is `coarsen`'s, so its lemmas serve (`Coarsen.Base`, `FromIterPre.base`): the outer memory `Out`, the heap
part `Hp`, the bytes the function only reads (`Mine`), the runtime along the function (`RtAt`, `NewBlk`). Here:

- the model: the words of `K`s (`W`), a product reduced as the code reduces it (`eval_mul`: `Lin.reduceShortS` of
  `clmul`'s words), `powersFrom` one term further (`powersFrom_succ`), the `K`s of a block across writes elsewhere and
  pushed one more (`KsAt.move`, `KsAt.push`);
- the inputs (`Inp`): `ps`, `x` and `n` in ghosts 19 to 21, `s` and `clmul`'s constants the function's to read;
- the cuts' invariants, `PA` … `PT`, over the length `i` (ghost 33) and the `Vec` so far (`VecL`), each with the
  hole left alone since the entry (`HoleKept`): a walk writes only its regions, data memory (`hole_walk`), and
  `clmul`'s, `malloc`'s and `do_reserve_and_handle`'s posts keep it.
-/

namespace ProverAsm.Layout.X64.GPowInit.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout.GPowInit
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.Coarsen (Out Hp Mine Base)
open NativeRustcVm.Field (clmul reduce kmul kmul_lane reduce_clmul)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)

set_option Elab.async false

@[expose] public section

/-! ## The model -/

/-- A `K`'s word. -/
abbrev W (x : K) : BitVec 64 := x.lane.toBitVec

theorem neg64 (x : BitVec 64) : UnOp.apply .neg .W64 x = -x := by
  simp [UnOp.apply, low, ext]

theorem toUInt64_W (x : K) : (W x).toNat.toUInt64 = x.lane := UInt64.ofNat_toNat

/-- **A reduced product**: a word `Lin.check` equates with `Lin.reduceShortS` of the ghosts `i`, `j`, which hold
`clmul`'s words of `a` and `b`, is the word of `a * b`. -/
theorem eval_mul [Kraken.Labels] {env : Env} {e : Sym} {i j : Nat}
    (hc : Lin.check 64 e (Lin.reduceShortS (.var i) (.var j)) = true) {a b : K}
    (hi : env.vars i = (clmul (W a) (W b)).1) (hj : env.vars j = (clmul (W a) (W b)).2) :
    e.eval env = W (a * b) := by
  rw [Lin.eval_eq_of_check hc env, ProverAsm.Bus.X64.LayoutTables.eval_redS env _ _ (by
    show env.vars j >>> 63 = 0#64
    rw [hj]; exact ProverAsm.Bus.X64.LayoutTables.EMul.clmul_high63 _ _)]
  show reduce (env.vars i) (env.vars j) = _
  rw [hi, hj, reduce_clmul, kmul_lane]

theorem powersFrom_length (x s : K) (n : Nat) : (powersFrom x s n).length = n := by
  simp [powersFrom]

/-- `powersFrom` one term further. -/
theorem powersFrom_succ (x s : K) (n : Nat) :
    powersFrom x s (n + 1) = powersFrom x s n ++ [x * s ^ n] := by
  simp [powersFrom, List.range_succ]

/-- A `K`'s bytes are its word's. -/
theorem toBytes_eq (x : K) : x.toBytes = LeanVM.Protocol.KeccakHash.wordBytes (W x).toNat.toUInt64 := by
  rw [toUInt64_W]; rfl

theorem length_flatMap_toBytes (xs : List K) : (xs.flatMap K.toBytes).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, toBytes_eq, List.length_cons]
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
    omega

/-- **One `K`** in memory is its word. -/
theorem KsAt.usize {d : DataMem} {a : BitVec 64} {x : K} (h : KsAt d a [x]) : UsizeAt d a (W x).toNat :=
  ⟨(W x).isLt, fun i hi => by
    have := h.2 i (by simpa [toBytes_eq] using hi)
    simpa [toBytes_eq] using this⟩

/-- **`K`s moved**: their bytes at `a'` in `d'` are those at `a` in `d`. -/
theorem KsAt.move {d d' : DataMem} {a a' : BitVec 64} {xs : List K} (h : KsAt d a xs)
    (hnw : NoWrap a' (8 * xs.length))
    (he : ∀ i < 8 * xs.length, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    KsAt d' a' xs :=
  ⟨hnw, fun i hi => by
    rw [he i (by rw [length_flatMap_toBytes] at hi; exact hi)]
    exact h.2 i hi⟩

/-- **A `K` pushed**: the `K`s and one more after them. -/
theorem KsAt.push {d : DataMem} {a : BitVec 64} {xs : List K} {y : K} (h : KsAt d a xs)
    (hnw : NoWrap a (8 * (xs.length + 1)))
    (hy : UsizeAt d (a + BitVec.ofNat 64 (8 * xs.length)) (W y).toNat) : KsAt d a (xs ++ [y]) := by
  refine ⟨by simpa using hnw, ?_⟩
  rw [List.flatMap_append, List.flatMap_singleton]
  intro i hi
  rw [List.length_append, length_flatMap_toBytes] at hi
  by_cases hlt : i < 8 * xs.length
  · rw [List.getElem_append_left (by rw [length_flatMap_toBytes]; exact hlt)]
    exact h.2 i (by rw [length_flatMap_toBytes]; exact hlt)
  · rw [List.getElem_append_right (by rw [length_flatMap_toBytes]; omega)]
    have := hy.2 (i - 8 * xs.length) (by rw [← toBytes_eq]; simp [K.toBytes] at hi ⊢; omega)
    rw [addr_add, show 8 * xs.length + (i - 8 * xs.length) = i by omega] at this
    rw [this]
    simp only [length_flatMap_toBytes, toBytes_eq]

/-- The first terms. -/
theorem powersFrom_one (x s : K) : powersFrom x s 1 = [x] := by simp [powersFrom]

theorem powersFrom_two (x s : K) : powersFrom x s 2 = [x, x * s] := by simp [powersFrom, List.range_succ]

/-- **Two `K`s** from their words. -/
theorem ksAt_two {d : DataMem} {p : BitVec 64} {x y : K} (hnw : NoWrap p 16) (hx : UsizeAt d p (W x).toNat)
    (hy : UsizeAt d (p + BitVec.ofNat 64 8) (W y).toNat) : KsAt d p [x, y] := by
  have h0 : KsAt d p [] := ⟨by unfold NoWrap at hnw ⊢; simp; omega, fun i hi => by simp at hi⟩
  have h1 := KsAt.push h0 (y := x) (by unfold NoWrap at hnw ⊢; simp; omega)
    (by simpa [show BitVec.ofNat 64 0 = 0#64 from rfl] using hx)
  exact KsAt.push h1 (by unfold NoWrap at hnw ⊢; simp; omega) (by simpa using hy)

/-! ## The inputs -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {x s : K} {ps : BitVec 64} {n : Nat}
  {m0 : MachineData}

/-- The entry state gives the frame lemmas theirs. -/
theorem _root_.ProverAsm.Contract.Layout.GPowInit.FromIterPre.base
    (hpre : FromIterPre rt S σ0 x s ps n m0) : Base rt S σ0 m0 := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, ⟨hall, -⟩, hmap, -⟩ := hpre
  exact ⟨hrt, hmap, fun r hr => hall r (by rw [List.mem_singleton.mp hr]; simp),
    List.pairwise_singleton _ _⟩

/-- The stack's bounds at the entry. -/
theorem stack_bounds (hpre : FromIterPre rt S σ0 x s ps n m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ProverAsm.Bus.X64.Coarsen.stack_facts hpre.base

/-- A range apart from the stack is apart from the frame. -/
theorem apart_frame (hB : Base rt S σ0 m0) (hS : 96 ≤ S) {b : BitVec 64} {nb : Nat}
    (h : Apart b nb (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) : Apart b nb (rspOf m0 - BitVec.ofNat 64 96) 104 := by
  obtain ⟨hS0, hS1⟩ := ProverAsm.Bus.X64.Coarsen.stack_facts hB
  unfold Apart at h ⊢
  rw [toNat_sub_ofNat hS0] at h
  rw [toNat_sub_ofNat (by omega)]
  omega

/-- **`s` is the function's to read**: its 8 bytes. -/
theorem s_mine (hpre : FromIterPre rt S σ0 x s ps n m0) {i : Nat} (hi : i < 8) :
    Mine σ0 S m0 (ps + BitVec.ofNat 64 i) := by
  have hB := hpre.base
  obtain ⟨-, -, -, -, -, -, -, -, hs, ⟨hall, -⟩, -⟩ := hpre
  obtain ⟨hoff, hown, -⟩ := hall (ps, 8) (by simp)
  have hu := KsAt.usize hs
  exact ProverAsm.Bus.X64.Coarsen.mine_of_region hB (fun i hi => by
    rw [ProverAsm.Bus.X64.bytes_of_usizeAt hu i hi]; rfl) hoff hown hi

omit [Host] in
/-- Four words' bytes are data memory. -/
theorem mapped_of_words {d : DataMem} {a : BitVec 64} (h : ∀ j < 4, ∃ v, UsizeAt d (off a (8 * j)) v) :
    Mapped d a 32 := fun i hi => by
  obtain ⟨v, hv⟩ := h (i / 8) (by omega)
  have := ProverAsm.Bus.X64.bytes_of_usizeAt hv (i % 8) (by omega)
  rw [off, addr_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  rw [this]; rfl

/-- The iterator's bytes are data memory. -/
theorem it_mapped (hpre : FromIterPre rt S σ0 x s ps n m0) : Mapped m0.dmem (reg m0 .rsi) 32 := by
  obtain ⟨-, -, -, -, h0, h8, h16, h24, -⟩ := hpre
  refine mapped_of_words fun j hj => ?_
  match j, hj with
  | 0, _ => exact ⟨1, by rw [off, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; exact h0⟩
  | 1, _ => exact ⟨_, KsAt.usize h8⟩
  | 2, _ => exact ⟨_, h16⟩
  | 3, _ => exact ⟨_, h24⟩

/-- **The iterator is the function's to read**: its 32 bytes. -/
theorem it_mine (hpre : FromIterPre rt S σ0 x s ps n m0) {i : Nat} (hi : i < 32) :
    Mine σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  have hm := it_mapped hpre
  have hB := hpre.base
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hall, -⟩, -⟩ := hpre
  obtain ⟨hoff, hown, -⟩ := hall (reg m0 .rsi, 32) (by simp)
  exact ProverAsm.Bus.X64.Coarsen.mine_of_region hB hm hoff hown hi

/-- **`clmul`'s constants are the function's to read.** -/
theorem tab_mine (hpre : FromIterPre rt S σ0 x s ps n m0) {tb : Label × List UInt8} (htb : tb ∈ ProverAsm.Statement.Bus.clmulRodata)
    {i : Nat} (hi : i < tb.2.length) : Mine σ0 S m0 ((Kraken.label! tb.1).toBitVec + BitVec.ofNat 64 i) := by
  have hB := hpre.base
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htab, hsafe⟩ := hpre
  obtain ⟨-, hmap, hnw, hap⟩ := htab tb htb
  refine ProverAsm.Bus.X64.Coarsen.mine_of_region hB hmap ⟨hnw, ?_⟩ (hsafe tb htb) hi
  simpa [Statement.stackOf] using hap

end

/-! ## The hole -/

section
variable [Kraken.Labels]

/-- **A walk keeps the hole**: a byte that is not data memory where the walk starts (`env.mem0`, the memory at
`d`) is not data memory after it. A byte of a region was data memory (`Env.WFRo.mapped`); memory outside the
regions is `env.mem0`'s (`Match.outside`). -/
theorem hole_walk {env : Env} {Sy : SState} {d d' : MachineData} (hm : Match env Sy d') (hwf : env.WFRo)
    (he : env.mem0 = d.dmem) : HoleKept d d' := fun p _ h0 => by
  rw [← he] at h0
  by_cases hin : ∃ (r : Nat) (b : BitVec 64) (sz : Nat), env.regions[r]? = some (b, sz) ∧
      b.toNat ≤ p.toNat ∧ p.toNat < b.toNat + sz
  · obtain ⟨r, b, sz, hb, h1, h2⟩ := hin
    have hmp := hwf.mapped r b sz hb (p.toNat - b.toNat) (by omega)
    rw [← Env.addr_in_ro hwf hb h1, Option.isNone_iff_eq_none.mp h0] at hmp
    cases hmp
  · rw [hm.outside p fun r b sz hb hc => hin ⟨r, b, sz, hb, hc⟩]
    exact h0

end

/-! ## The cuts' invariants -/

/-- The inputs in the ghosts: the address of `s` (19), `x`'s word (20), `n` (21). -/
def Inp (x : K) (ps : BitVec 64) (n : Nat) (g : Nat → BitVec 64) : Prop :=
  g 19 = ps ∧ g 20 = W x ∧ (g 21).toNat = n

/-- The loop's ghosts at the length `i` (33): `2 ≤ i < n`, `-n` (34), the term to store `x · s^i` (30) and
`clmul`'s words of it times `s` (31, 32). -/
def Lp (x s : K) (n : Nat) (g : Nat → BitVec 64) : Prop :=
  2 ≤ (g 33).toNat ∧ (g 33).toNat < n ∧ g 34 = -g 21 ∧ g 30 = W (x * s ^ (g 33).toNat) ∧
    g 31 = (clmul (W (x * s ^ (g 33).toNat)) (W s)).1 ∧ g 32 = (clmul (W (x * s ^ (g 33).toNat)) (W s)).2

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (x s : K) (ps : BitVec 64) (n : Nat) (m0 : MachineData)

/-- **The `Vec` so far**, its capacity at ghost `cp`, its pointer at `pp`, its length `i`: the runtime at some `σ`
whose live blocks are the entry's and the `Vec`'s, a block it handed out during the call, holding `powersFrom x s i`.
-/
def VecL (cp pp i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ, RtAt rt σ0 m0 σ d ∧ σ.live = (g pp, 8 * (g cp).toNat) :: σ0.live ∧
    NewBlk σ0 m0 σ d (g pp) (8 * (g cp).toNat) ∧ KsAt d.dmem (g pp) (powersFrom x s i) ∧
    i ≤ (g cp).toNat ∧ 8 * (g cp).toNat < 2 ^ 63 ∧ 0 < (g cp).toNat

/-- At `a`: the hole kept, the runtime as at the entry, the inputs. -/
def PA (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  HoleKept m0 d ∧ d.df = false ∧ RtAt rt σ0 m0 σ0 d ∧ Inp x ps n g

/-- `s`'s word (22) and `clmul`'s words of `x · s` (23, 24). -/
def Prod1 (g : Nat → BitVec 64) : Prop :=
  g 22 = W s ∧ g 23 = (clmul (W x) (W s)).1 ∧ g 24 = (clmul (W x) (W s)).2

/-- At `c1`: `PA`'s, and the first product. -/
def PC1 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PA rt σ0 x ps n m0 g d ∧ Prod1 x s g

/-- After `malloc`: the hole kept; RAX (25) null with the live blocks as they were, or a new live block of 32
bytes. -/
def PPm (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  HoleKept m0 d ∧ d.df = false ∧ Inp x ps n g ∧ Prod1 x s g ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧
    ((g 25 = 0 ∧ σ1.live = σ0.live) ∨ (g 25 ≠ 0 ∧ σ1.live = (g 25, 32) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 25) 32))

/-- At `blk`: the hole kept, the new block of 32 bytes at ghost 25. -/
def PBlk (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  HoleKept m0 d ∧ d.df = false ∧ Inp x ps n g ∧ Prod1 x s g ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧
    σ1.live = (g 25, 32) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 25) 32

/-- At `c2`: the hole kept, the `Vec` of capacity 4 (29) at the block (28) holding `x`, `x · s`, `n > 2`, and
`clmul`'s words of `x · s · s` (26, 27). -/
def PC2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  HoleKept m0 d ∧ d.df = false ∧ Inp x ps n g ∧ g 22 = W s ∧ 2 < n ∧ (g 29).toNat = 4 ∧
    VecL rt σ0 x s m0 29 28 2 g d ∧ g 26 = (clmul (W (x * s)) (W s)).1 ∧ g 27 = (clmul (W (x * s)) (W s)).2

/-- At `h`: the hole kept, the loop's ghosts, the `Vec` of capacity 36 at 35. -/
def PH (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  HoleKept m0 d ∧ d.df = false ∧ Inp x ps n g ∧ Lp x s n g ∧ VecL rt σ0 x s m0 36 35 (g 33).toNat g d

/-- At `rv`: the hole kept, the `Vec` regrown (37, 38) with room for one more. -/
def PRv (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  HoleKept m0 d ∧ d.df = false ∧ Inp x ps n g ∧ Lp x s n g ∧ VecL rt σ0 x s m0 37 38 (g 33).toNat g d ∧
    (g 33).toNat < (g 37).toNat

/-- At `t`: as `h` (the hole kept), with room for one more, the slot (39) after the terms. -/
def PT (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  HoleKept m0 d ∧ d.df = false ∧ Inp x ps n g ∧ Lp x s n g ∧ VecL rt σ0 x s m0 36 35 (g 33).toNat g d ∧
    (g 33).toNat < (g 36).toNat ∧ g 39 = g 35 + BitVec.ofNat 64 (8 * (g 33).toNat)

end

/-! ## The return -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {x s : K} {ps : BitVec 64} {n : Nat}
  {m0 m' : MachineData}

/-- `VecL` under other ghosts for its capacity and pointer. -/
theorem VecL.congr {cp pp cp' pp' i : Nat} {g g' : Nat → BitVec 64} {d : MachineData}
    (hv : VecL rt σ0 x s m0 cp pp i g d) (hc : g' cp' = g cp) (hp : g' pp' = g pp) :
    VecL rt σ0 x s m0 cp' pp' i g' d := by
  unfold VecL at hv ⊢
  rw [hc, hp]
  exact hv

/-- **The `Vec` across writes to the function's own bytes.** -/
theorem VecL.frame (hB : Base rt S σ0 m0) {cp pp i : Nat} {g : Nat → BitVec 64} {d d' : MachineData}
    (hv : VecL rt σ0 x s m0 cp pp i g d) {R : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → ProverAsm.Bus.X64.Coarsen.Wr S m0 a) :
    VecL rt σ0 x s m0 cp pp i g d' := by
  obtain ⟨σ, hrt, hl, hnb, hks, hle, hcap, hpos⟩ := hv
  obtain ⟨hrt', hnb', he⟩ := ProverAsm.Bus.X64.Coarsen.rtBlk_frame hB hrt hnb hso hk hR
  exact ⟨σ, hrt', hl, hnb', KsAt.move hks hks.1 fun j hj => he j (by
    rw [powersFrom_length] at hj; omega), hle, hcap, hpos⟩

/-- **The return's postcondition**: the `Vec` of `powersFrom x s n` in a block of `8 · cap` bytes the function
allocated, its header at the result, the hole kept. -/
theorem post_of (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S) {p : BitVec 64} {cap : Nat}
    (hsv : Saved m0 m') (hdf : m'.df = false)
    (hso : SameOutside m0.dmem m'.dmem (fun a => InRange (rspOf m0 - BitVec.ofNat 64 96) 96 a ∨
      InRange (reg m0 .rdi) 24 a ∨ σ0.own a ∨ Unm m0 a ∨ Out σ0 S m0 a))
    (hrt : RtAt rt σ0 m0 σ m') (hlive : σ.live = (p, 8 * cap) :: σ0.live) (hnb : NewBlk σ0 m0 σ m' p (8 * cap))
    (hcap : 0 < cap) (hle : n ≤ cap) (hc : UsizeAt m'.dmem (reg m0 .rdi) cap)
    (hp : UsizeAt m'.dmem (off (reg m0 .rdi) 8) p.toNat) (hl : UsizeAt m'.dmem (off (reg m0 .rdi) 16) n)
    (hks : KsAt m'.dmem p (powersFrom x s n)) (hh : HoleKept m0 m') : FromIterPost rt S σ0 x s n m0 m' := by
  have hB := hpre.base
  have hmem : (p, 8 * cap) ∈ σ.live := by rw [hlive]; exact List.mem_cons_self
  refine ⟨σ, p, cap, hdf, ⟨hsv, hrt.1, hrt.2.1.1, hso.mono fun a h => ?_, fun a h => ?_, hrt.2.1.2⟩,
    fun a h => hrt.2.2 a h, hlive, hle, hc, hp, hl,
    ⟨ProverAsm.Bus.X64.Coarsen.handed_of_newBlk hB hnb, hmem, fun h0 => ?_⟩, hks, hh⟩
  · rcases h with h | h | h | h | h
    · exact .inr (.inl (ProverAsm.Bus.X64.Coarsen.frame_scratch hB hS h))
    · exact .inr (.inr (.inl h))
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · rcases ProverAsm.Bus.X64.Coarsen.out_scratch hB h with h | h
      · exact .inl h
      · exact .inr (.inl h)
  · rcases hrt.2.2 a h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · -- a live block at the entry is data memory and none of the runtime's
    obtain ⟨hrt0, -⟩ := hB
    have hm := (hrt0.2.2.1.2.2 _ h0).1 0 (by omega)
    have ho := hrt0.2.2.1.1 _ h0 0 (by omega)
    rcases (hnb.2.2 0 (by omega)).1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

end

end

end ProverAsm.Layout.X64.GPowInit.FromIter
