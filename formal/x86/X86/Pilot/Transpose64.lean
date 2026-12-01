module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Witness_transpose64_595313c2
public meta import X86.Code.F.Witness_transpose64_595313c2
public meta import X86.Sym
public meta import X86.Sym.Facts

/-!
# Pilot: `keccak_gkr::witness::transpose64`, a 64 by 64 bit matrix transposed in place

`transpose64(a)` (`crates/stable_prover/keccak_gkr/src/witness.rs`): six levels of block swaps, level `l` swapping
the off-diagonal `j` by `j` blocks (`j = 32 >> l`) of every `2j` by `2j` block under its mask. Every loop has a
constant trip count, so one walk unrolls all 192 swaps (the masks a table the binary copies from `.Lanon...6`, read
at `label + 16` too). The Rust algorithm is stated once over any word type (`Ops`): on 64-bit words it is the
contract; on symbolic words it is decided equal to the walk's output, and evaluation carries one to the other
(`trans_map`).
-/

namespace X86.Pilot.Transpose64

open X86.Sym X86.Code.F.Witness_transpose64_595313c2

@[expose] public section

/-- The operations of one swap over a word type. -/
structure Ops (α : Type) where
  zero : α
  xor : α → α → α
  and : α → Nat → α
  shr : α → Nat → α
  shl : α → Nat → α

/-- The Rust's `MASKS`. -/
def masks : List Nat := [0x00000000ffffffff, 0x0000ffff0000ffff, 0x00ff00ff00ff00ff, 0x0f0f0f0f0f0f0f0f,
  0x3333333333333333, 0x5555555555555555]

/-- Rows `p` and `p + j` of a block swapped under `mask`: `t = ((a >> j) ^ b) & mask; b ^= t; a ^= t << j`. -/
def swap {α : Type} (o : Ops α) (j mask : Nat) (l : List α) (p : Nat) : List α :=
  let a := l.getD p o.zero
  let b := l.getD (p + j) o.zero
  let t := o.and (o.xor (o.shr a j) b) mask
  (l.set (p + j) (o.xor b t)).set p (o.xor a (o.shl t j))

/-- The rows `p` of level `lv`: each block's first `j` rows, blocks of `2j` in order. -/
def rows (lv : Nat) : List Nat :=
  let j := 32 >>> lv
  (List.range (64 / (2 * j))).flatMap fun blk => (List.range j).map fun i => 2 * j * blk + i

/-- Level `lv`. -/
def level {α : Type} (o : Ops α) (l : List α) (lv : Nat) : List α :=
  (rows lv).foldl (fun l p => swap o (32 >>> lv) (masks.getD lv 0) l p) l

/-- `transpose64`. -/
def trans {α : Type} (o : Ops α) (l : List α) : List α := (List.range 6).foldl (level o) l

/-- The Rust's words. -/
def bvOps : Ops (BitVec 64) where
  zero := 0
  xor a b := a ^^^ b
  and a m := a &&& BitVec.ofNat 64 m
  shr a j := a >>> j
  shl a j := a <<< j

/-- The executor's terms. -/
def symOps : Ops Sym where
  zero := .lit 0
  xor a b := .bin .xor .W64 a b
  and a m := .bin .and .W64 a (.lit m)
  shr a j := .bin .shr .W64 a (.lit j)
  shl a j := .bin .shl .W64 a (.lit j)

theorem swap_map {α β : Type} (o : Ops α) (o' : Ops β) (f : α → β) (hz : f o.zero = o'.zero)
    (hx : ∀ a b, f (o.xor a b) = o'.xor (f a) (f b)) (ha : ∀ a m, f (o.and a m) = o'.and (f a) m)
    (hr : ∀ a j, j < 64 → f (o.shr a j) = o'.shr (f a) j) (hl : ∀ a j, j < 64 → f (o.shl a j) = o'.shl (f a) j)
    {j : Nat} (hj : j < 64) (mask : Nat) (l : List α) (p : Nat) :
    (swap o j mask l p).map f = swap o' j mask (l.map f) p := by
  have hg : ∀ q, (l.map f).getD q o'.zero = f (l.getD q o.zero) := fun q => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[q]? <;> simp [hz]
  simp only [swap, List.map_set, hg, hx, ha, hr _ _ hj, hl _ _ hj]

theorem trans_map {α β : Type} (o : Ops α) (o' : Ops β) (f : α → β) (hz : f o.zero = o'.zero)
    (hx : ∀ a b, f (o.xor a b) = o'.xor (f a) (f b)) (ha : ∀ a m, f (o.and a m) = o'.and (f a) m)
    (hr : ∀ a j, j < 64 → f (o.shr a j) = o'.shr (f a) j) (hl : ∀ a j, j < 64 → f (o.shl a j) = o'.shl (f a) j)
    (l : List α) : (trans o l).map f = trans o' (l.map f) := by
  have hlv : ∀ lv l, (level o l lv).map f = level o' (l.map f) lv := fun lv l => by
    unfold level
    generalize rows lv = ps
    induction ps generalizing l with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldl_cons]
      rw [ih, swap_map o o' f hz hx ha hr hl (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by decide))]
  unfold trans
  generalize List.range 6 = lvs
  induction lvs generalizing l with
  | nil => rfl
  | cons lv lvs ih => simp only [List.foldl_cons]; rw [ih, hlv]

def maskL : Label := ".Lanon.d45d72142d0d"

/-- The masks' bytes. -/
def maskBytes : List UInt8 := masks.flatMap fun w => (List.range 8).map fun i => UInt8.ofNat (w / 256 ^ i)

theorem maskBytes_length : maskBytes.length = 48 := rfl

def maskKnown : List Write := (List.range 6).map fun i => ⟨2, 8 * i, 8, .lit (masks.getD i 0)⟩

theorem mask_ok : knownOk 2 maskBytes maskKnown = true := by decide +kernel

/-- The rows (region 0), the pushes, locals and return address (region 1), the masks (region 2). -/
def S0 : SState := (init [512, 104, 48] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 96)] [(maskL, 2)]).withKnownList maskKnown

sym_walk wT := run code jumps [] 0 S0

/-- The rows as the walk starts. -/
def initS : List Sym := (List.range 64).map fun i => .load 0 (8 * i) 8

theorem wT_words : ((List.range 64).all fun i =>
    loadSym wT.S0.mem 0 (8 * i) 8 == (trans symOps initS).getD i (.lit 0)) = true := by decide +kernel

theorem wT_regs : (wT.S0.reg .rsp == some (.ptr 1 104) && csOk wT.S0 &&
    writesWithin wT.S0 [(0, 0, 512), (1, 0, 96)] && wT.S0.regions == [512, 104, 48]) = true := by decide +kernel

section
variable [XHostV]

def aOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- The pushes' and locals' 96 bytes below RSP. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 96
def tbl : BitVec 64 := (Labels.label maskL).toBitVec

/-- The rows before. -/
def words (m : MachineData) : List (BitVec 64) := (List.range 64).map fun i => word m.dmem (aOf m + BitVec.ofNat 64 (8 * i))

/-- The precondition: the rows, the stack from 96 below RSP to the return address, and the masks data memory, apart,
not wrapping; the masks' bytes at their label. -/
structure Pre (m : MachineData) : Prop where
  aMap : Mapped m.dmem (aOf m) 512
  aNw : NoWrap (aOf m) 512
  kMap : Mapped m.dmem (B m) 104
  kNw : NoWrap (B m) 104
  tAt : BytesAt m.dmem tbl maskBytes
  tNw : NoWrap tbl 48
  ak : Apart (aOf m) 512 (B m) 104
  aT : Apart (aOf m) 512 tbl 48
  kt : Apart (B m) 104 tbl 48

/-- The postcondition: row `i` is the Rust's transposed row; every byte but the rows' and the stack's below RSP as it
was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i < 64, word m'.dmem (aOf m + BitVec.ofNat 64 (8 * i)) = (trans bvOps (words m)).getD i 0) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (aOf m) 512 p ∨ InRange (B m) 96 p) ∧ Saved m m'

omit [XHostV] in
theorem sc : ∀ j < 64, (BitVec.setWidth Width.W8.bits (BitVec.ofNat 64 j)).toNat &&& 63 = j := by decide

omit [XHostV] in
theorem setW64 (x : BitVec 64) : BitVec.setWidth Width.W64.bits x = x := BitVec.setWidth_eq x

omit [XHostV] in
theorem b_add (m : MachineData) : B m + BitVec.ofNat 64 96 = rspOf m := BitVec.sub_add_cancel _ _

theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hmapT : Mapped m.dmem tbl 48 := fun i hi => by
    rw [hpre.tAt i (by rw [maskBytes_length]; exact hi)]
    rfl
  let E := Env.ofMachine m [(aOf m, 512), (B m, 104), (tbl, 48)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.aMap, hpre.aNw⟩, ⟨hpre.kMap, hpre.kNw⟩, ⟨hmapT, hpre.tNw⟩, trivial⟩
    (by simp [E, hpre.ak, hpre.aT, hpre.kt])
  have hm : Match E S0 m := by
    have h0 : Match E (init [512, 104, 48] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 96)] [(maskL, 2)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        ((eval_ptr rfl 96).trans (b_add m)).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    exact h0.withKnownTable (r := 2) (by rw [Env.base_eq (b := tbl) (n := 48) rfl]; exact hpre.tAt) mask_ok
  have hok := wT_regs
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hsp, hcs⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wT hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 1 96 8).eval E) := hpc'
  have hf : SameOutside m.dmem st'.data.dmem (fun p => InRange (aOf m) 512 p ∨ InRange (B m) 96 p) :=
    (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      have a0 := hpre.aNw
      have k0 := hpre.kNw
      unfold NoWrap at a0 k0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Prod.mk.injEq] at hbq <;>
        obtain ⟨rfl, rfl⟩ := hbq <;> dsimp only at h1 h2
      · exact .inl ((inRange_iff a0).mpr ⟨by omega, by omega⟩)
      · exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  refine ⟨?_, ?_, fun i hi => ?_, hf, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
  · rw [hpc0, show (Sym.load 1 96 8).eval E = E.load 1 96 8 from rfl, load_eq (r := 1) rfl hpre.kMap (by decide),
      b_add]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 1) (sz := 104) rfl 104).trans ?_
    rw [← b_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hw := beq_iff_eq.mp (List.all_eq_true.mp wT_words i (List.mem_range.mpr hi))
    rw [hm'.word hwf (r := 0) (o := 8 * i) (sz := 512) (by rw [hr]; rfl) rfl (by omega), hw]
    have hmap := trans_map symOps bvOps (fun s => s.eval E) rfl (fun _ _ => by
        simp only [symOps, bvOps, Sym.eval, BinOp.apply, low_W64, ext_W64])
      (fun _ _ => by simp only [symOps, bvOps, Sym.eval, BinOp.apply, low_W64, ext_W64])
      (fun a j hj => by
        simp only [symOps, bvOps, Sym.eval, BinOp.apply, ext_W64, shiftCount, shiftMask, low]
        rw [sc j hj, setW64]
        rfl)
      (fun a j hj => by
        simp only [symOps, bvOps, Sym.eval, BinOp.apply, ext_W64, shiftCount, shiftMask, low]
        rw [sc j hj, setW64])
      initS
    have hinit : initS.map (fun s => s.eval E) = words m := by
      unfold initS words
      rw [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      have := List.mem_range.mp ht
      exact load_eq (r := 0) rfl hpre.aMap (by omega)
    rw [hinit] at hmap
    rw [← hmap, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (trans symOps initS)[i]? <;> rfl

end

end

end X86.Pilot.Transpose64
