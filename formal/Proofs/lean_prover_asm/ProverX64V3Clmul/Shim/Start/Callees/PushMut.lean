module

public import ProverX64V3Clmul.Shim.Start.Callees
public import ProverX64V3Clmul.Shim.Callees.Frame
public meta import ProverX64V3Clmul.Shim.Callees.Frame
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy

/-!
# `Vec<T>::push_mut`, its three copies

`push_mut(vec, elem)` (RDI, RSI) pushes the element's `size` bytes into the `Vec` (`PushMutSpec`).
It pushes R15, R14 and RBX, loads the length, and calls `grow_one` when it equals the capacity
(dead: the contract's `Vec` has room); at `.LBB_2` (directive 11) it copies the element into slot
`len` of the buffer and stores `len + 1`.

The cuts: the entry (`entryC`, the frame of 32 bytes: the pushes and `grow_one`'s return slot; the
`Vec` and the element, read only); `slot` at directive 11, region 3 the slot (ghost 20, the buffer
plus `size · len`), the length in R15 (ghost 21), the slot's address an alias. One proof
(`push_mut_gen`) serves the copies for `isa::RHint` (40 bytes), `Vec<F192>` (24) and
`(String, Vec<Vec<F192>>)` (48), each given its two walks' checks.
-/

namespace ProverX64V3Clmul.Shim.Start.PushMut

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Statement.TranscriptTier (InRegions Disjoint stackRegion NotOwned)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Runtime.LibcWitness (wordOf_lt)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

/-- The `Vec` (RDI) and the element (RSI). -/
abbrev objs (size : Nat) : List (Reg64 × Nat) := [(.rdi, 24), (.rsi, size)]

/-- The entry: the frame (three pushes and `grow_one`'s return slot), the `Vec`, the element (read
only); the call of `grow_one` returns to directive 11. -/
abbrev entry (size : Nat) : Cut2 := entryC 32 (objs size) 11 [2]

/-- The registers the walks keep. -/
def keep : List (Reg64 × Sym) :=
  [(.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx)]

/-- The pushes and the return address in the frame. -/
def pushW : List Write :=
  [⟨0, 32, 8, .var 16⟩, ⟨0, 24, 8, .var Reg64.r15.idx⟩, ⟨0, 16, 8, .var Reg64.r14.idx⟩,
    ⟨0, 8, 8, .var Reg64.rbx.idx⟩]

/-- The slot's address from the buffer (word 1 of the `Vec`) and the copy's scaling `off` of the
length. -/
def slotAt (off : Sym → Sym) (len : Sym) : Sym := .bin .add .W64 (.load 1 8 8) (off len)

/-- **`.LBB_2`** (directive 11): R14 the `Vec`, RBX the element, R15 the length (ghost 21); region 3
the slot (ghost 20), its address an alias. -/
def slot (size : Nat) (off : Sym → Sym) : Cut2 where
  i := 11
  rs := [(17, 40), (Reg64.rdi.idx, 24), (Reg64.rsi.idx, size), (20, size)]
  regs := (.rsp, .ptr 0 8) :: (.r14, .ptr 1 0) :: (.rbx, .ptr 2 0) :: (.r15, .var 21) :: keep
  words := pushW
  aliases := [(slotAt off (.var 21), 3, 0)]
  dirty := [(0, 0, 32)]
  ro := [2]

/-- The ghosts at `slot` from the entry. -/
def σS (off : Sym → Sym) : List (Nat × Sym) := [(20, slotAt off (.load 1 16 8)), (21, .load 1 16 8)]

/-- The return writes the length and the slot. -/
def lim (size : Nat) : List (Nat × Nat × Nat) := [(1, 16, 24), (3, 0, size)]

/-- The entry's condition: the length is not the capacity. -/
abbrev cc : SBool := (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).not

/-- **What `push_mut_gen` needs of a copy**: its code with the entry label, its two walks and
their checks, the scaling `off` of the length by the element's size. -/
structure Copy where
  code : List Directive
  sym : Label
  size : Nat
  off : Sym → Sym
  grow : Label
  SE0 : SState
  SE1 : SState
  SS : SState

/-- The checks of a copy. -/
structure Copy.Ok (c : Copy) : Prop where
  sym : c.code[0]? = some (.label c.sym)
  wE : run c.code (jumpTable c.code) [11] (entry c.size).i (entry c.size).S =
    some [⟨[(cc, true)], c.SE0, .at 11⟩, ⟨[(cc, false)], c.SE1, .call c.grow 11⟩]
  wE0 : writesWithin c.SE0 [(0, 0, 32)] = true
  edge : edgeOk2 (σS c.off) (entry c.size) (slot c.size c.off) 3 c.SE0 [(0, 0, 32)] = true
  cov : ((entry c.size).dirty ++ [(0, 0, 32)]).all
    (covered (σS c.off) [] (entry c.size) (slot c.size c.off)) = true
  e1 : ∀ i < 24, findWrite 1 i c.SE0.mem = none
  e2 : ∀ i < c.size, findWrite 2 i c.SE0.mem = none
  wS : run c.code (jumpTable c.code) [] (slot c.size c.off).i (slot c.size c.off).S =
    some [⟨[], c.SS, .ret (.var 16)⟩]
  exit : exitOk 32 (slot c.size c.off).toCut c.SS (.var 16) (lim c.size) = true
  x1 : ∀ i < 16, findWrite 1 i c.SS.mem = none
  xl : ∀ t < 8, findWrite 1 (16 + t) c.SS.mem = some (.bin .add .W64 (.var 21) (.lit 1), t)
  xs : ∀ i < c.size, findWrite 3 i c.SS.mem = some (.load 2 (i / 8 * 8) 8, i % 8)
  off : ∀ [Kraken.Labels] (env : Env) (x : Sym), (c.off x).eval env = x.eval env * BitVec.ofNat 64 c.size
  pos : 0 < c.size
  mul8 : c.size % 8 = 0

end

/-! ## Arithmetic and ranges -/

/-- A range inside another, both not wrapping. -/
theorem inRange_mono {a b p : BitVec 64} {n m : Nat} (ha : NoWrap a n) (hb : NoWrap b m)
    (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat + n ≤ b.toNat + m) (h : InRange a n p) : InRange b m p := by
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at h
  rw [inRange_iff hb]
  omega

/-- Byte `i` of a range that does not wrap. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (ha : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at ha
  rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte between `b + lo` and `b + hi` of a range `[b, b + n)` with `hi ≤ n` that does not wrap.
Stated over arbitrary numbers so that `omega` sees no concrete address (rule 34a). -/
theorem inRange_of_sub {b a : BitVec 64} {n lo hi : Nat} (hb : NoWrap b n)
    (hlo : b.toNat + lo ≤ a.toNat) (hhi : a.toNat < b.toNat + hi) (hle : hi ≤ n) : InRange b n a := by
  unfold NoWrap at hb
  rw [inRange_iff hb]
  omega

/-- A byte of `[a, a + n)` is no byte of a range apart from it. -/
theorem not_in_apart {a b p : BitVec 64} {n m : Nat} (ha : NoWrap a n) (hb : NoWrap b m)
    (hap : Apart a n b m) (h : InRange a n p) : ¬InRange b m p := by
  unfold NoWrap at ha hb
  unfold Apart at hap
  rw [inRange_iff ha] at h
  rw [inRange_iff hb]
  omega

/-! ## The proof -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {m0 : MachineData}

/-- The `Vec`'s words at the entry. -/
abbrev vecA (m0 : MachineData) : BitVec 64 := reg m0 .rdi
abbrev capN (m0 : MachineData) : Nat := fieldOf m0.dmem (vecA m0) 0
abbrev ptrB (m0 : MachineData) : BitVec 64 := BitVec.ofNat 64 (fieldOf m0.dmem (vecA m0) 1)
abbrev lenN (m0 : MachineData) : Nat := fieldOf m0.dmem (vecA m0) 2
/-- The slot. -/
abbrev slotB (size : Nat) (m0 : MachineData) : BitVec 64 :=
  ptrB m0 + BitVec.ofNat 64 (size * lenN m0)

/-- `push_mut`'s precondition, as `PushMutSpec` states it. -/
def Pre [Kraken.Labels] (size : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (e : List UInt8)
    (m : MachineData) : Prop :=
  let v := reg m .rdi; let cap := fieldOf m.dmem v 0
  let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1); let len := fieldOf m.dmem v 2
  FPre rt S σ [(.rdi, 24)] m ∧ e.length = size ∧ BytesAt m.dmem (reg m .rsi) e ∧
    len < cap ∧ size * cap < 2 ^ 63 ∧ (ptr, size * cap) ∈ σ.live ∧
    Disjoint [(reg m .rsi, size), (ptr, size * cap), (v, 24), stackRegion m S] ∧
    NotOwned σ [(reg m .rsi, size)] ∧ GotApart (reg m .rsi) size

/-- What the precondition gives, in numbers. -/
structure Facts (size : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (e : List UInt8)
    (m0 : MachineData) : Prop where
  fpre : FPre rt S σ (objs size) m0
  len : e.length = size
  bytes : BytesAt m0.dmem (reg m0 .rsi) e
  lt : lenN m0 < capN m0
  live : (ptrB m0, size * capN m0) ∈ σ.live
  nwB : (ptrB m0).toNat + size * capN m0 ≤ 2 ^ 64
  aBS : Apart (ptrB m0) (size * capN m0) (rspOf m0 - BitVec.ofNat 64 S) (S + 8)
  aBV : Apart (ptrB m0) (size * capN m0) (vecA m0) 24
  aBE : Apart (ptrB m0) (size * capN m0) (reg m0 .rsi) size
  hS : 32 ≤ S
  pos : 0 < size

theorem facts {size : Nat} {e : List UInt8} (h : Pre size rt S σ e m0) (hS : 32 ≤ S) (hpos : 0 < size) :
    Facts size rt S σ e m0 := by
  obtain ⟨hF, hlen, hby, hlt, -, hlive, ⟨hnw, hpw⟩, hno, hgot⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.pairwise_cons, List.Pairwise.nil, and_true] at hnw hpw
  obtain ⟨⟨hEB, hEV, hES⟩, ⟨hBV, hBS⟩, hVS, -⟩ := hpw
  obtain ⟨hdf, hrt, hobj, -⟩ := hF
  have hv := hobj _ List.mem_cons_self
  refine ⟨⟨hdf, hrt, ?_, ?_⟩, hlen, hby, hlt, hlive, hnw.2.1, hBS, hBV, ?_, hS, hpos⟩
  · intro o ho
    simp only [objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact hv
    · refine ⟨fun i hi ↦ ?_, hnw.1, hES, fun i hi h ↦ hno _ ⟨_, List.mem_cons_self, inRange_add hnw.1 hi⟩ h,
        hgot⟩
      have := hby i (by rw [hlen]; exact hi)
      rw [this]; rfl
  · simp only [objAddrs, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
      implies_true]
    unfold Apart at hEV ⊢
    omega
  · unfold Apart at hEB ⊢
    simp only [ptrB, capN, vecA] at hEB ⊢
    omega

end


public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {m0 : MachineData} {size : Nat}
  {e : List UInt8}

namespace Facts
variable (F : Facts size rt S σ e m0)
include F

theorem stk : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := ⟨F.fpre.2.1.1.1, F.fpre.2.1.1.2.1⟩

theorem len_lt : lenN m0 + 1 ≤ capN m0 := F.lt

theorem sl_lt : size * lenN m0 + size ≤ size * capN m0 := by
  have := Nat.mul_le_mul_left size F.len_lt
  rw [Nat.mul_add, Nat.mul_one] at this
  exact this

theorem cap_lt : size * capN m0 < 2 ^ 63 := by
  have := (F.fpre.2.1.2.2.1.2.2 _ F.live).2.2.2.1
  exact this

/-- The slot's address, in numbers. -/
theorem slot_toNat : (slotB size m0).toNat = (ptrB m0).toNat + size * lenN m0 := by
  have h1 := F.sl_lt
  have h2 := F.nwB
  have h4 := F.cap_lt
  have h5 := F.pos
  have h3 : (BitVec.ofNat 64 (size * lenN m0)).toNat = size * lenN m0 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h3, Nat.mod_eq_of_lt (by omega)]

theorem slot_nw : NoWrap (slotB size m0) size := by
  have h5 := F.pos
  have h1 := F.sl_lt
  have h2 := F.nwB
  unfold NoWrap
  rw [F.slot_toNat]
  omega

theorem slot_in {p : BitVec 64} (h : InRange (slotB size m0) size p) :
    InRange (ptrB m0) (size * capN m0) p := by
  have h1 := F.sl_lt
  have h2 := F.nwB
  exact inRange_mono F.slot_nw (by unfold NoWrap; omega) (by rw [F.slot_toNat]; omega)
    (by rw [F.slot_toNat]; omega) h

end Facts

omit [Host] in
/-- Byte `i` of the slot is byte `size · len + i` of the buffer. -/
theorem slot_byte (i : Nat) :
    slotB size m0 + BitVec.ofNat 64 i = ptrB m0 + BitVec.ofNat 64 (size * lenN m0 + i) :=
  addr_add _ _ _

/-- The facts at `slot`: DF clear; the runtime at `σ`; ghost 20 the slot, 21 the length; the
`Vec`'s first two words and the element as at the entry. -/
def Ps [Kraken.Labels] (size : Nat) (rt : Runtime) (σ : RtState) (e : List UInt8) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RtAt rt σ m0 [] σ d ∧ g 20 = slotB size m0 ∧ g 21 = BitVec.ofNat 64 (lenN m0) ∧
    (∀ i < 16, d.dmem.get? (vecA m0 + BitVec.ofNat 64 i) = m0.dmem.get? (vecA m0 + BitVec.ofNat 64 i)) ∧
    BytesAt d.dmem (reg m0 .rsi) e

omit [Host] in
theorem slot_regions (off : Sym → Sym) (g : Nat → BitVec 64) :
    (slot size off).regions g = [(g 17, 40), (g 5, 24), (g 4, size), (g 20, size)] := rfl

/-- The entry's regions. -/
theorem entry_regs (m0 : MachineData) :
    ((entry size).envAt k (g0 32 m0) m0).regions =
      [(rspOf m0 - BitVec.ofNat 64 32, 40), (reg m0 .rdi, 24), (reg m0 .rsi, size)] :=
  entry_regions 32 (objs size) 11 [2] m0

/-- A word of the `Vec` at the entry. -/
theorem entry_load (m0 : MachineData) (j : Nat) :
    ((entry size).envAt k (g0 32 m0) m0).load 1 (8 * j) 8 =
      BitVec.ofNat 64 (fieldOf m0.dmem (vecA m0) j) := by
  rw [load8, Env.base_eq (b := reg m0 .rdi) (n := 24) (by rw [entry_regs (size := size)]; rfl)]
  rfl

end


/-- Two memories that agree on a word's bytes agree on the word. -/
theorem wordOf_congr {d d' : DataMem} {a : BitVec 64}
    (h : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    wordOf d' a 8 = wordOf d a 8 := by
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [h i (List.mem_range.mp hi)]

/-- A product's `BitVec`. -/
theorem ofNat_mul (a b : Nat) : BitVec.ofNat 64 (a * b) = BitVec.ofNat 64 b * BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [Nat.mul_comm]

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {m0 : MachineData} {e : List UInt8}

/-- The entry's environment. -/
abbrev envE (k size : Nat) (m0 : MachineData) : Env := (entry size).envAt k (g0 32 m0) m0

/-- **Into `slot`**: from the entry's leaf at directive 11. -/
theorem to_slot {c : Copy} (hc : c.Ok) (F : Facts c.size rt S σ e m0)
    (hA : At2 k m0 32 (Out σ S 32 m0 []) NoH (entry c.size) (fun _ d ↦ d.df = false) (g0 32 m0)
      ⟨m0, Host.addrOf k⟩)
    {st1 : MachineState} (hm : Match (envE k c.size m0) c.SE0 st1.data)
    (hpc : st1.pc = Host.addrOf (k + (slot c.size c.off).i)) :
    At2 k m0 32 (Out σ S 32 m0 []) NoH (slot c.size c.off) (Ps c.size rt σ e m0)
      (gOf (σS c.off) (envE k c.size m0)) st1 := by
  set A := envE k c.size m0 with hAe
  set g' := gOf (σS c.off) A with hg'
  have hfx : (σS c.off).all (fun q => decide (18 ≤ q.1)) = true := rfl
  have hlow : ∀ j < 18, g' j = g0 32 m0 j := fun j hj => by
    show (sv (σS c.off) j).eval _ = _
    rw [fixed_sv hfx hj]
    rfl
  have h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 32 := (hlow 17 (by decide)).trans hA.fixed.base_eq
  have h5 : g' 5 = reg m0 .rdi := (hlow 5 (by decide)).trans (hA.fixed.regs .rdi)
  have h4 : g' 4 = reg m0 .rsi := (hlow 4 (by decide)).trans (hA.fixed.regs .rsi)
  have hreg : A.regions = [(rspOf m0 - BitVec.ofNat 64 32, 40), (reg m0 .rdi, 24),
      (reg m0 .rsi, c.size)] := entry_regs m0
  have hl8 : A.load 1 8 8 = ptrB m0 := entry_load (size := c.size) m0 1
  have hl16 : A.load 1 16 8 = BitVec.ofNat 64 (lenN m0) := entry_load (size := c.size) m0 2
  have h21 : g' 21 = BitVec.ofNat 64 (lenN m0) := hl16
  have h20 : g' 20 = slotB c.size m0 := by
    show (slotAt c.off (.load 1 16 8)).eval A = _
    simp only [slotAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hc.off, show (Sym.load 1 16 8).eval A = A.load 1 16 8 from rfl, hl8, hl16, slotB, ofNat_mul]
  -- the `Vec` and the element, untouched by the entry's walk
  have hb1 : A.regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  have hb2 : A.regions[2]? = some (reg m0 .rsi, c.size) := by rw [hreg]; rfl
  have hvec : ∀ i < 24, st1.data.dmem.get? (vecA m0 + BitVec.ofNat 64 i) =
      m0.dmem.get? (vecA m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hm.mem 1 _ 24 hb1 i hi]
    unfold memByte
    rw [hc.e1 i hi]
    rfl
  have helt : BytesAt st1.data.dmem (reg m0 .rsi) e := fun i hi ↦ by
    have hi' : i < c.size := F.len ▸ hi
    rw [hm.mem 2 _ c.size hb2 i hi']
    unfold memByte
    rw [hc.e2 i hi']
    exact F.bytes i hi
  -- the runtime
  have hS := F.hS
  have hso := hm.sameOutside_within hA.wf hc.wE0
  have hrt0 : RtAt rt σ m0 [] σ m0 :=
    ⟨F.fpre.2.1.2.1, F.fpre.2.1.2.2.1, ProverAsm.Runtime.RtTail.refl F.fpre.2.1.2.2.2.2.1,
      fun a h => .inl h⟩
  have hrt : RtAt rt σ m0 [] σ st1.data :=
    hrt0.frame hso (hm.kept_ro hA.wf)
      (fun a h => inLim_ent F.fpre (oldOk_nil _ _ _) hS hreg (wr := []) rfl h)
      (inLim_not_got F.fpre hS hreg (wr := []) rfl)
  -- region 3, the slot
  have hlive := F.fpre.2.1.2.2.1
  have hbl := hlive.2.2 _ F.live
  have nwB := F.nwB
  have hsl := F.sl_lt
  have hslN := F.slot_toNat
  have hstk := F.stk
  have aBS := F.aBS
  have aBV : Apart (ptrB m0) (c.size * capN m0) (reg m0 .rdi) 24 := F.aBV
  have aBE := F.aBE
  have hfr : Fresh2 m0 st1.data (Out σ S 32 m0 []) (slot c.size c.off) g' 3 := by
    intro r hr b n hb
    rw [slot_regions] at hb
    match r, hr, hb with
    | 3, _, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h20]
      refine ⟨fun i hi => ?_, F.slot_nw, fun r2 b2 n2 hne hb2 _ => ?_,
        fun _ i hi => ?_, fun h => absurd h (by simp [slot])⟩
      · rw [slot_byte]
        exact hm.kept_ro hA.wf _ (hbl.1 _ (by omega))
      · rw [slot_regions] at hb2
        unfold Apart at aBS aBV aBE ⊢
        rw [hslN]
        match r2, hb2 with
        | 0, hb2 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [h17, rsp_sub (by omega)]
          rw [rsp_sub (by omega)] at aBS
          omega
        | 1, hb2 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [h5]
          omega
        | 2, hb2 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [h4]
          omega
        | 3, _ => exact absurd rfl hne
        | r2 + 4, hb2 => simp at hb2
      · rw [slot_byte]
        rintro (h | h | ⟨_, h, _⟩)
        · exact hlive.1 _ F.live _ (by omega) h
        · have hin : InRange (ptrB m0) (c.size * capN m0) (ptrB m0 + BitVec.ofNat 64 (c.size * lenN m0 + i)) :=
            inRange_add (by unfold NoWrap; omega) (by omega)
          refine not_in_apart (by unfold NoWrap; omega) (by unfold NoWrap; rw [rsp_sub hstk.1]; omega)
            aBS hin (inRange_mono (by unfold NoWrap; rw [rsp_sub hstk.1]; omega)
              (by unfold NoWrap; rw [rsp_sub hstk.1]; omega) le_rfl (by omega) h)
        · cases h
    | r + 4, _, hb => simp at hb
  refine hA.next hm hpc hc.edge hfr (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) hc.cov (h.elim id False.elim)))
    ⟨hm.df.trans hA.p, hrt, h20, h21, fun i hi => hvec i (by omega), helt⟩
  simp only [slot, List.mem_singleton] at hq
  subst hq
  set B := (slot c.size c.off).envAt k g' st1.data
  have hbB1 : B.regions[1]? = some (reg m0 .rdi, 24) := by
    show ((slot c.size c.off).regions g')[1]? = _
    rw [slot_regions, h5]; rfl
  have hB8 : B.load 1 8 8 = ptrB m0 := by
    rw [load8, Env.base_eq hbB1, show B.mem0 = st1.data.dmem from rfl,
      wordOf_congr (d := m0.dmem) fun i hi => by rw [addr_add]; exact hvec (8 + i) (by omega)]
    rfl
  show (slotAt c.off (.var 21)).eval B = B.base 3 + BitVec.ofInt 64 0
  simp only [slotAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hc.off, hB8, show Sym.eval B (.var 21) = g' 21 from rfl, h21,
    show B.base 3 = g' 20 from by
      show (((slot c.size c.off).regions g')[3]?.map (·.1)).getD 0 = _; rw [slot_regions]; rfl, h20,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, slotB, ofNat_mul]

end


public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {m0 : MachineData} {e : List UInt8}
  {size : Nat}

/-- **`push_mut`'s postcondition**, as `PushMutSpec` states it. -/
def Post [Kraken.Labels] (size : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (e : List UInt8)
    (m m' : MachineData) : Prop :=
  let v := reg m .rdi; let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1)
  let len := fieldOf m.dmem v 2
  m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun p ↦ InRange v 24 p ∨
      InRange (ptr + BitVec.ofNat 64 (size * len)) size p) m m' ∧ NoGift σ σ' m ∧
    σ'.live = σ.live ∧ fieldOf m'.dmem v 0 = fieldOf m.dmem v 0 ∧
    fieldOf m'.dmem v 1 = fieldOf m.dmem v 1 ∧ fieldOf m'.dmem v 2 = len + 1 ∧
    BytesAt m'.dmem (ptr + BitVec.ofNat 64 (size * len)) e

namespace Facts
variable (F : Facts size rt S σ e m0)
include F

/-- The slot's bytes are the function's. -/
theorem slot_ent {i : Nat} (hi : i < size) : Ent σ S 32 m0 [] (slotB size m0 + BitVec.ofNat 64 i) := by
  have hlive := F.fpre.2.1.2.2.1
  have hbl := hlive.2.2 _ F.live
  have hsl := F.sl_lt
  have nwB := F.nwB
  have hstk := F.stk
  have aBS := F.aBS
  have hS := F.hS
  rw [slot_byte]
  refine ent_of F.fpre (hbl.1 _ (by omega)) (hlive.1 _ F.live _ (by omega)) (fun h ↦ ?_)
    (fun r hr ↦ by cases hr)
  unfold Apart at aBS
  rw [rsp_sub hstk.1, toNat_add_ofNat _ _ (by omega)] at *
  simp only at hbl
  omega

/-- The slot's bytes are none of the GOT slots'. -/
theorem slot_got {p : BitVec 64} (h : InRange (slotB size m0) size p) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, p = gotAddr l + BitVec.ofNat 64 i → False := by
  intro l hl i hi hp
  have := F.fpre.2.1.2.2.2.2.1.2.1 _ F.live l hl i hi
  exact this (hp ▸ F.slot_in h)

end Facts

omit [Host] in
/-- `n + 1` as a word, in numbers. Rule 34a: the bound goes by lemmas, and no `2 ^ 64` literal
reaches `omega`. -/
theorem ofNat_add_one_toNat {n : Nat} (h : n + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 1).toNat = n + 1 := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_succ_lt h)
  have h1 : (BitVec.ofNat 64 1).toNat = 1 :=
    (BitVec.toNat_ofNat 1 64).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left 1 n) h))
  rw [BitVec.toNat_add_of_lt (by rw [hn, h1]; exact h), hn, h1]

omit [Host] in
/-- **The length the return stores**, `len + 1`: word 2 of the `Vec` (region 1) is R15 plus one.
The sum goes by `Sym.eval`'s and `BinOp.apply`'s equations, not by a definitional unfolding of
`low`/`ext` (`setWidth`), which the kernel cannot check in bounded memory. -/
theorem exit_len [Kraken.Labels] {B : Env} {SS : SState} {d : MachineData} {v : BitVec 64} {n : Nat}
    (hm : Match B SS d) (hb : B.regions[1]? = some (v, 24))
    (hx : ∀ t < 8, findWrite 1 (16 + t) SS.mem = some (.bin .add .W64 (.var 21) (.lit 1), t))
    (h21 : B.vars 21 = BitVec.ofNat 64 n) (hl : n + 1 < 2 ^ 64) :
    fieldOf d.dmem v 2 = n + 1 := by
  have hw := wordAt_leaf hm hb (off := 16) (by decide) hx
  have hv : (Sym.bin .add .W64 (.var 21) (.lit 1)).eval B =
      BitVec.ofNat 64 n + BitVec.ofNat 64 1 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h21]
  show wordOf _ (_ + BitVec.ofNat 64 16) 8 = _
  rw [hw.2, hv, ofNat_add_one_toNat hl]

/-- **From `slot`**: the element copied to the slot, the length `len + 1`, the return. -/
theorem slot_exit {c : Copy} (hc : c.Ok) (hp : Placed c.code k) (F : Facts c.size rt S σ e m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 32 (Out σ S 32 m0 []) NoH (slot c.size c.off) (Ps c.size rt σ e m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        Post c.size rt S σ e m0 st'.data) st := by
  obtain ⟨hdf, hrt, h20, h21, hv16, hel⟩ := hA.p
  refine At2.walk hp hA hc.wS ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hc.exit
  have hwl : writesWithin c.SS (lim c.size) = true := by
    have := hc.exit
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  set B := (slot c.size c.off).envAt k g st.data with hBe
  have hso := hm.sameOutside_within hA.wf hwl
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 32 := hA.fixed.base_eq
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h4' : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hregB : B.regions = [(rspOf m0 - BitVec.ofNat 64 32, 40), (reg m0 .rdi, 24),
      (reg m0 .rsi, c.size), (slotB c.size m0, c.size)] := by
    show (slot c.size c.off).regions g = _
    rw [slot_regions, h17, h5, h4', h20]
  have hb1 : B.regions[1]? = some (reg m0 .rdi, 24) := by rw [hregB]; rfl
  have hb2 : B.regions[2]? = some (reg m0 .rsi, c.size) := by rw [hregB]; rfl
  have hb3 : B.regions[3]? = some (slotB c.size m0, c.size) := by rw [hregB]; rfl
  have hS := F.hS
  have hstk := F.stk
  have hsl := F.sl_lt
  have hslN := F.slot_toNat
  have hsnw := F.slot_nw
  have hob := (F.fpre.2.2.1 (reg m0 .rdi, 24) List.mem_cons_self)
  have nwV : NoWrap (reg m0 .rdi) 24 := hob.2.1
  have hentV := (frame_facts F.fpre (oldOk_nil _ _ _) (fsz := 32) hS).1 (reg m0 .rdi, 24)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  -- what the return wrote: the function's, none of the GOT slots
  have hW : ∀ a, (∃ p ∈ lim c.size, ∃ b sz, B.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) →
      (InRange (reg m0 .rdi) 24 a ∨ InRange (slotB c.size m0) c.size a) := by
    rintro a ⟨q, hq, b, sz, hb, hlo, hhi⟩
    simp only [lim, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hb1] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl (inRange_of_sub nwV hlo hhi (by decide))
    · rw [hb3] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (inRange_of_sub hsnw hlo hhi (Nat.le_refl _))
  have hrt' := hrt.frame hso (hm.kept_ro hA.wf) (fun a h ↦ by
      rcases hW a h with h | h
      · obtain ⟨i, hi, rfl⟩ := inRange_exists' nwV h
        exact hentV.2 i hi
      · obtain ⟨i, hi, rfl⟩ := inRange_exists' hsnw h
        exact F.slot_ent hi)
    (fun l hl i hi h ↦ by
      rcases hW _ h with h | h
      · exact hob.2.2.2.2 l hl i hi h
      · exact F.slot_got h l hl i hi rfl)
  have hvb : ∀ i < 16, st'.data.dmem.get? (vecA m0 + BitVec.ofNat 64 i) =
      m0.dmem.get? (vecA m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hm.mem 1 _ 24 hb1 i (by omega)]
    unfold memByte
    rw [hc.x1 i hi]
    exact hv16 i hi
  refine ⟨h1, h2, hm.df.trans hdf, σ, ⟨⟨h3.1, fun p _ ↦ h3.2 p⟩, hrt'.1, hrt'.2.1, h4.mono fun a h ↦ ?_,
    fun a h ↦ .inl h, hrt'.2.2.1⟩, fun a h ↦ .inl h, rfl, ?_, ?_, ?_, ?_⟩
  · -- the frame
    rcases h with ⟨q, hq, b, sz, hb, hlo, hhi⟩ | h | (h | h | h) | h
    · simp only [slot, lim, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [show B.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 32, 40) by rw [hregB]; rfl] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hstk.1]; omega), rsp_sub hstk.1]
        rw [rsp_sub (by omega)] at hlo hhi
        simp only at hlo hhi
        omega
      · exact .inr (.inr (.inl (hW a ⟨_, List.mem_cons_self, b, sz, hb, hlo, hhi⟩)))
      · exact .inr (.inr (.inl (hW a ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, b, sz, hb, hlo, hhi⟩)))
    · exact h.elim
    · exact .inl h
    · refine .inr (.inl ?_)
      unfold scratch
      exact inRange_mono (by unfold NoWrap; rw [rsp_sub hstk.1]; omega)
        (by unfold NoWrap; rw [rsp_sub hstk.1]; omega) le_rfl (by omega) h
    · obtain ⟨_, h, _⟩ := h; cases h
    · exact .inr (.inr (.inr h))
  -- the capacity and the pointer
  · exact wordOf_congr fun i hi ↦ by rw [addr_add]; exact hvb (8 * 0 + i) (by omega)
  · exact wordOf_congr fun i hi ↦ by rw [addr_add]; exact hvb (8 * 1 + i) (by omega)
  · -- the length
    have hl : lenN m0 + 1 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_mul_of_pos_left _ F.pos) (Nat.mul_le_mul_left c.size F.len_lt))
        (Nat.lt_trans F.cap_lt (Nat.pow_lt_pow_right (by decide) (by decide)))
    exact exit_len hm hb1 hc.xl h21 hl
  · -- the slot
    intro i hi
    have hi' : i < c.size := F.len ▸ hi
    show st'.data.dmem.get? (slotB c.size m0 + _) = _
    rw [hm.mem 3 _ c.size hb3 i hi']
    unfold memByte
    rw [hc.xs i hi']
    simp only
    rw [show Sym.eval B (.load 2 (i / 8 * 8) 8) = B.load 2 (i / 8 * 8) 8 from rfl,
      byteOf_load (Nat.mod_lt _ (by decide)) (le_refl _), Env.base_eq hb2,
      show i / 8 * 8 + i % 8 = i by omega, show B.mem0 = st.data.dmem from rfl, hel i hi]
    rfl

end


public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- **A copy of `push_mut` meets `PushMutSpec`**, given its walks' checks; `grow_one`'s call is
dead (the length is below the capacity). -/
theorem push_mut_gen {c : Copy} (hc : c.Ok) (hp : Placed c.code k) (hS : 32 ≤ S) :
    PushMutSpec c.sym c.size rt S := by
  intro σ e m0 hpre
  have F := facts (size := c.size) hpre hS hc.pos
  rw [show Kraken.label! c.sym = Host.addrOf k from hp.label (j := 0) hc.sym]
  have hA := entry_at (k := k) 11 [2] F.fpre (oldOk_nil _ _ _) hS
  refine At2.walk hp hA hc.wE ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ slot_exit hc hp F (to_slot hc F hA hm hpc), fun st1 ⟨_, hcc, _⟩ ↦ ?_,
      trivial⟩
  exfalso
  have h : (cc.eval (envE k c.size m0)) = false := hcc.1
  have e2 : (envE k c.size m0).load 1 16 8 = BitVec.ofNat 64 (lenN m0) := entry_load m0 2
  have e0 : (envE k c.size m0).load 1 0 8 = BitVec.ofNat 64 (capN m0) := entry_load m0 0
  simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at h
  change (envE k c.size m0).load 1 16 8 = (envE k c.size m0).load 1 0 8 at h
  rw [e2, e0] at h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show lenN m0 < 2 ^ 64 from wordOf_lt _ _),
    Nat.mod_eq_of_lt (show capN m0 < 2 ^ 64 from wordOf_lt _ _)] at this
  have := F.lt
  omega

end

#guard_axioms push_mut_gen

end ProverX64V3Clmul.Shim.Start.PushMut
