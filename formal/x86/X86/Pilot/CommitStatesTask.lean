module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Spec.Frame
public import X86.Pilot.Memcpy
public import X86.Code.F.New_call_32d0c18a
public meta import X86.Code.F.New_call_32d0c18a
public meta import X86.Sym

/-!
# Pilot: the pool task of `keccak_gkr::witness::commit_states`

`parallel::chunks_mut(states, n, |slot, column| ...)` (`crates/stable_prover/keccak_gkr/src/witness.rs`,
`commit_states`; `chunks_mut` in `crates/stable_prover/parallel/src/lib.rs`) over its range `s..e`: column `slot` of
`states`, in blocks of 512 words, block `g` copied from `lanes[min(g, lanes.len() - 1)][512 slot..]` by `memcpy`.
The closure holds `&lanes` and the chunk view (base, width `n`, length). Walks: the entry, the outer head to the first
block, a block to its `memcpy`, and back from it to the next block, the next slot's head or the return; one loop over
the blocks of all slots.
-/

namespace X86.Pilot.CommitStatesTask

open X86.Sym X86.Code.F.New_call_32d0c18a

@[expose] public section

/-- At the entry: the frame (region 0, from RSP - 152: `memcpy`'s red zone, its return address, the locals, the
pushes, the return address), the closure (region 1). -/
def SA : SState := init [160, 32] [(.rsp, .ptr 0 152), (.rdi, .ptr 1 0)]
/-- At the outer head: the frame, `lanes` (region 1, at the frame's word 64). -/
def SO : SState := (init [160, 24] [(.rsp, .ptr 0 48)]).withAlias (.load 0 64 8) 1 0
/-- `min(g, lanes.len() - 1)`. -/
def cS : Sym := .ite (.cmp .ult .W64 (.reg .r15) (.reg .rbx)) (.reg .r15) (.reg .rbx)
/-- The address of that lane's header. -/
def hdrS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.bin .add .W64 cS (.bin .mul .W64 cS (.lit 2))) (.lit 8))
/-- At a block: the frame, `lanes`, the lane's header (region 2). -/
def SI : SState := ((init [160, 24, 24] [(.rsp, .ptr 0 48)]).withAlias (.load 0 64 8) 1 0).withAlias hdrS 2 0
/-- Back from `memcpy`: the frame. -/
def SB : SState := init [160] [(.rsp, .ptr 0 48)]

sym_walk wA := run code jumps [26] 0 SA
sym_walk wO := run code jumps [26, 46] 26 SO
sym_walk wI := run code jumps [] 46 SI
sym_walk wB := run code jumps [46, 26] 72 SB

/-- The column's length, `min(n, len - slot * n)`. -/
def colS : Sym := .ite (.cmp .ult .W64 (.load 0 88 8) (.bin .sub .W64 (.load 0 80 8) (.bin .mul .W64 (.reg .rsi)
  (.load 0 88 8)))) (.load 0 88 8) (.bin .sub .W64 (.load 0 80 8) (.bin .mul .W64 (.reg .rsi) (.load 0 88 8)))
/-- The block's length, `min(rest, 512)`. -/
def cntS : Sym := .ite (.cmp .ult .W64 (.reg .r12) (.lit 512)) (.reg .r12) (.lit 512)

def pushL : List (Reg64 × Nat) := [(.rbx, 104), (.r12, 112), (.r13, 120), (.r14, 128), (.r15, 136), (.rbp, 144)]

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 160) && csOk wA.S0 && writesWithin wA.S0 [(0, 96, 152)] &&
    wA.S0.regions == [160, 32] &&
    wA.S1.reg .rsi == some (.reg .rsi) && wA.S1.reg .rsp == some (.ptr 0 48) &&
    loadSym wA.S1.mem 0 64 8 == .load 1 0 8 && loadSym wA.S1.mem 0 72 8 == .load 1 8 8 &&
    loadSym wA.S1.mem 0 80 8 == .load 1 24 8 && loadSym wA.S1.mem 0 88 8 == .load 1 16 8 &&
    loadSym wA.S1.mem 0 96 8 == .reg .rdx && pushL.all (fun p => loadSym wA.S1.mem 0 p.2 8 == .reg p.1) &&
    writesWithin wA.S1 [(0, 64, 152)] && wA.S1.regions == [160, 32]) = true := by decide +kernel

theorem wO_ok : (wO.S2.reg .rdi == some (.bin .add .W64 (.load 0 72 8) (.bin .mul .W64 (.bin .mul .W64 (.reg .rsi)
      (.load 0 88 8)) (.lit 8))) &&
    wO.S2.reg .rbx == some (.bin .add .W64 (.load 1 16 8) (.lit 18446744073709551615)) &&
    wO.S2.reg .rbp == some (.load 1 16 8) && wO.S2.reg .r12 == some colS &&
    wO.S2.reg .r14 == some (.bin .shl .W64 (.reg .rsi) (.lit 9)) && wO.S2.reg .r15 == some (.lit 0) &&
    wO.S2.reg .rsp == some (.ptr 0 48) && loadSym wO.S2.mem 0 56 8 == .reg .rsi &&
    writesWithin wO.S2 [(0, 56, 64)] && wO.S2.regions == [160, 24]) = true := by decide +kernel

theorem wI_ok : (wI.S3.reg .rdi == some (.reg .rdi) &&
    wI.S3.reg .rsi == some (.bin .add .W64 (.load 2 8 8) (.bin .mul .W64 (.reg .r14) (.lit 8))) &&
    wI.S3.reg .rdx == some (.bin .shl .W64 cntS (.lit 3)) && wI.S3.reg .r12 == some (.bin .sub .W64 (.reg .r12) cntS) &&
    wI.S3.reg .r13 == some (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.un .trunc .W32 cntS) (.lit 8))) &&
    wI.S3.reg .r14 == some (.reg .r14) && wI.S3.reg .r15 == some (.reg .r15) && wI.S3.reg .rbx == some (.reg .rbx) &&
    wI.S3.reg .rbp == some (.reg .rbp) && wI.S3.reg .rsp == some (.ptr 0 40) &&
    writesWithin wI.S3 [(0, 40, 48)] && wI.S3.regions == [160, 24, 24]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rdi == some (.reg .r13) && wB.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    wB.S0.reg .r12 == some (.reg .r12) && wB.S0.reg .r14 == some (.reg .r14) && wB.S0.reg .rbx == some (.reg .rbx) &&
    wB.S0.reg .rbp == some (.reg .rbp) && wB.S0.reg .rsp == some (.ptr 0 48) && wB.S0.mem == [] &&
    pushL.all (fun p => wB.S1.reg p.1 == some (.load 0 p.2 8)) && wB.S1.reg .rsp == some (.ptr 0 160) &&
    wB.S1.mem == [] &&
    wB.S2.reg .rsi == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) && wB.S2.reg .rsp == some (.ptr 0 48) &&
    wB.S2.mem == []) = true := by decide +kernel

/-! ## The model -/

/-- The frame's base, RSP - 152. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 152
def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- `&lanes`, a `Vec<Vec<u64>>`. -/
def vOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m)
def baseOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 8)
def nOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 16)
def lenOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 24)
def lpOf (m : MachineData) : BitVec 64 := word m.dmem (vOf m + BitVec.ofNat 64 8)
def lnOf (m : MachineData) : BitVec 64 := word m.dmem (vOf m + BitVec.ofNat 64 16)
/-- Lane `q`'s header, its words and their count. -/
def hdrOf (m : MachineData) (q : Nat) : BitVec 64 := lpOf m + BitVec.ofNat 64 (24 * q)
def dpOf (m : MachineData) (q : Nat) : BitVec 64 := word m.dmem (hdrOf m q + BitVec.ofNat 64 8)
def dlOf (m : MachineData) (q : Nat) : Nat := (word m.dmem (hdrOf m q + BitVec.ofNat 64 16)).toNat
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def nN (m : MachineData) : Nat := (nOf m).toNat
def lN (m : MachineData) : Nat := (lenOf m).toNat
def LN (m : MachineData) : Nat := (lnOf m).toNat
/-- Column `t`'s length. -/
def colOf (m : MachineData) (t : Nat) : Nat := min (nN m) (lN m - t * nN m)
/-- The lane word `j` of a column comes from. -/
def gOf (m : MachineData) (j : Nat) : Nat := min (j / 512) (LN m - 1)
/-- Word `j` of column `t`: `lanes[min(j / 512, lanes.len() - 1)][512 t + j % 512]`. -/
def valOf (m : MachineData) (t j : Nat) : BitVec 64 := word m.dmem (dpOf m (gOf m j) + BitVec.ofNat 64 (8 * (512 * t + j % 512)))
/-- The range's columns. -/
def outOf (m : MachineData) : BitVec 64 := baseOf m + BitVec.ofNat 64 (8 * (sOf m * nN m))

/-- The precondition: the chunk width nonzero and the range's columns inside `states` (the view's invariants); at
least one lane, each with the range's 512-word blocks (`lanes[slot * BLOCK..][..BLOCK]`); every region data memory,
apart, not wrapping; RSP as the ABI has it at an entry, the direction flag clear. -/
structure Pre (m : MachineData) : Prop where
  n1 : 1 ≤ nN m
  cols : ∀ t, sOf m ≤ t → t < eOf m → t * nN m < lN m
  L1 : 1 ≤ LN m
  lens : ∀ q < LN m, 512 * eOf m ≤ dlOf m q
  kLo : 152 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  kMap : Mapped m.dmem (F m) 160
  kNw : NoWrap (F m) 160
  cMap : Mapped m.dmem (clOf m) 32
  cNw : NoWrap (clOf m) 32
  vMap : Mapped m.dmem (vOf m) 24
  vNw : NoWrap (vOf m) 24
  hMap : Mapped m.dmem (lpOf m) (24 * LN m)
  hNw : NoWrap (lpOf m) (24 * LN m)
  dMap : ∀ q < LN m, Mapped m.dmem (dpOf m q) (8 * dlOf m q)
  dNw : ∀ q < LN m, NoWrap (dpOf m q) (8 * dlOf m q)
  oMap : Mapped m.dmem (baseOf m) (8 * lN m)
  oNw : NoWrap (baseOf m) (8 * lN m)
  kc : Apart (F m) 160 (clOf m) 32
  kv : Apart (F m) 160 (vOf m) 24
  kh : Apart (F m) 160 (lpOf m) (24 * LN m)
  kd : ∀ q < LN m, Apart (F m) 160 (dpOf m q) (8 * dlOf m q)
  ko : Apart (F m) 160 (baseOf m) (8 * lN m)
  ov : Apart (baseOf m) (8 * lN m) (vOf m) 24
  oh : Apart (baseOf m) (8 * lN m) (lpOf m) (24 * LN m)
  od : ∀ q < LN m, Apart (baseOf m) (8 * lN m) (dpOf m q) (8 * dlOf m q)
  vh : Apart (vOf m) 24 (lpOf m) (24 * LN m)

/-- The postcondition: every column of the range holds its lane words; every byte but the columns' and the frame's
as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ t, sOf m ≤ t → t < eOf m → ∀ j < colOf m t,
    word m'.dmem (baseOf m + BitVec.ofNat 64 (8 * (t * nN m + j))) = valOf m t j) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) (8 * (min (eOf m * nN m) (lN m) - sOf m * nN m)) p ∨
    InRange (F m) 152 p) ∧ Saved m m'

/-- What every point keeps: the locals, the pushes, the return address, memory's domain, the direction flag. -/
structure Fix (m : MachineData) (d : MachineData) : Prop where
  s64 : word d.dmem (F m + BitVec.ofNat 64 64) = vOf m
  s72 : word d.dmem (F m + BitVec.ofNat 64 72) = baseOf m
  s80 : word d.dmem (F m + BitVec.ofNat 64 80) = lenOf m
  s88 : word d.dmem (F m + BitVec.ofNat 64 88) = nOf m
  s96 : word d.dmem (F m + BitVec.ofNat 64 96) = m.regs.get64 .rdx
  push : ∀ p ∈ pushL, word d.dmem (F m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  retS : word d.dmem (F m + BitVec.ofNat 64 152) = word m.dmem (rspOf m)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- Columns `s..t` written, and the first `x` words of column `t`; nothing else but the frame. -/
structure Prog (m : MachineData) (d : DataMem) (t x : Nat) : Prop where
  full : ∀ t' j, sOf m ≤ t' → t' < t → j < colOf m t' →
    word d (baseOf m + BitVec.ofNat 64 (8 * (t' * nN m + j))) = valOf m t' j
  part : ∀ j < x, word d (baseOf m + BitVec.ofNat 64 (8 * (t * nN m + j))) = valOf m t j
  frame : SameOutside m.dmem d (fun p => InRange (outOf m) (8 * (t * nN m + x - sOf m * nN m)) p ∨
    InRange (F m) 152 p)

section
variable [XHostV]

/-- At the outer head, slot `t`. -/
structure OHead (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 26)
  ge : sOf m ≤ t
  lt : t < eOf m
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 t
  rsp : rspOf st.data = F m + BitVec.ofNat 64 48
  fix : Fix m st.data
  prog : Prog m st.data.dmem t 0

/-- At a block: slot `t`, block `g`. -/
structure IHead (k : Nat) (m : MachineData) (t g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 46)
  ge : sOf m ≤ t
  lt : t < eOf m
  blk : 512 * g < colOf m t
  rdi : st.data.regs.get64 .rdi = baseOf m + BitVec.ofNat 64 (8 * (t * nN m + 512 * g))
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (colOf m t - 512 * g)
  rbp : st.data.regs.get64 .rbp = lnOf m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (LN m - 1)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (512 * t)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 g
  rsp : rspOf st.data = F m + BitVec.ofNat 64 48
  t56 : word st.data.dmem (F m + BitVec.ofNat 64 56) = BitVec.ofNat 64 t
  fix : Fix m st.data
  prog : Prog m st.data.dmem t (512 * g)

/-- Block `g`'s length. -/
def cntOf (m : MachineData) (t g : Nat) : Nat := min 512 (colOf m t - 512 * g)

/-- At `memcpy`'s entry for block `g` of slot `t`. -/
structure AtCall (k : Nat) (m : MachineData) (t g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label "memcpy"
  ret : retOf st.data = Host.addrOf (k + 72)
  ge : sOf m ≤ t
  lt : t < eOf m
  blk : 512 * g < colOf m t
  rdi : st.data.regs.get64 .rdi = baseOf m + BitVec.ofNat 64 (8 * (t * nN m + 512 * g))
  rsi : st.data.regs.get64 .rsi = dpOf m (gOf m (512 * g)) + BitVec.ofNat 64 (8 * (512 * t))
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * cntOf m t g)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (colOf m t - 512 * g - cntOf m t g)
  r13 : st.data.regs.get64 .r13 = baseOf m + BitVec.ofNat 64 (8 * (t * nN m + 512 * g + cntOf m t g))
  rbp : st.data.regs.get64 .rbp = lnOf m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (LN m - 1)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (512 * t)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 g
  rsp : rspOf st.data = F m + BitVec.ofNat 64 40
  t56 : word st.data.dmem (F m + BitVec.ofNat 64 56) = BitVec.ofNat 64 t
  fix : Fix m st.data
  prog : Prog m st.data.dmem t (512 * g)

/-- Back from `memcpy`: block `g` written. -/
structure At72 (k : Nat) (m : MachineData) (t g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 72)
  ge : sOf m ≤ t
  lt : t < eOf m
  blk : 512 * g < colOf m t
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (colOf m t - 512 * g - cntOf m t g)
  r13 : st.data.regs.get64 .r13 = baseOf m + BitVec.ofNat 64 (8 * (t * nN m + 512 * g + cntOf m t g))
  rbp : st.data.regs.get64 .rbp = lnOf m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (LN m - 1)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (512 * t)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 g
  rsp : rspOf st.data = F m + BitVec.ofNat 64 48
  t56 : word st.data.dmem (F m + BitVec.ofNat 64 56) = BitVec.ofNat 64 t
  fix : Fix m st.data
  prog : Prog m st.data.dmem t (512 * g + cntOf m t g)


/-! ## Helpers -/

omit [XHostV] in
theorem fk_add (m : MachineData) : F m + BitVec.ofNat 64 152 = rspOf m := BitVec.sub_add_cancel _ _

omit [XHostV] in
theorem fk_nat {m : MachineData} (hpre : Pre m) : (F m).toNat + 152 = (rspOf m).toNat := by
  have h := hpre.kLo
  unfold F
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
theorem notIn {a b : BitVec 64} {N n n' : Nat} (h : Apart a N b n') (ha : NoWrap a N) (hb : NoWrap b n') {o w j : Nat}
    (hn : n ≤ N) (hw : o + w ≤ n') (hj : j < w) : ¬InRange a n (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  unfold Apart NoWrap at *
  range_omega

omit [XHostV] in
theorem apR {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n') {o m : Nat}
    (hm : o + m ≤ n') (hn : 0 < n) (hp : 0 < m) : Apart a n (b + BitVec.ofNat 64 o) m := by
  have h' := h.shift ha hb (o := 0) (m := n) (o' := o) (m' := m) (by omega) hm hn hp
  rwa [BitVec.add_zero] at h'

omit [XHostV] in
/-- A byte of a region apart from `states` and the frame is outside a prefix of the columns and the frame. -/
theorem outside {m : MachineData} (hpre : Pre m) {X : Nat} (hX : 8 * (sOf m * nN m) + X ≤ 8 * lN m) {b : BitVec 64}
    {n' o j : Nat} (hob : Apart (baseOf m) (8 * lN m) b n') (hkb : Apart (F m) 160 b n') (hb : NoWrap b n')
    (hw : o + 8 ≤ n') (hj : j < 8) :
    ¬(InRange (outOf m) X (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (F m) 152 (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
  refine not_or.mpr ⟨fun h => ?_, notIn hkb hpre.kNw hb (by decide) hw hj⟩
  have o0 := hpre.oNw
  unfold NoWrap at o0
  exact notIn hob hpre.oNw hb (Nat.le_refl _) hw hj (h.widen hX (by unfold NoWrap; omega) (by
    rcases Nat.eq_zero_or_pos X with hz | hz
    · subst hz; exact absurd h (by unfold InRange; omega)
    · exact hz))

/-- What the turns read and never write. -/
structure Rd (m : MachineData) (d : DataMem) : Prop where
  v8 : word d (vOf m + BitVec.ofNat 64 8) = lpOf m
  v16 : word d (vOf m + BitVec.ofNat 64 16) = lnOf m
  h8 : ∀ q < LN m, word d (hdrOf m q + BitVec.ofNat 64 8) = dpOf m q
  h16 : ∀ q < LN m, word d (hdrOf m q + BitVec.ofNat 64 16) = word m.dmem (hdrOf m q + BitVec.ofNat 64 16)
  dw : ∀ q < LN m, ∀ o, o + 8 ≤ 8 * dlOf m q →
    word d (dpOf m q + BitVec.ofNat 64 o) = word m.dmem (dpOf m q + BitVec.ofNat 64 o)

omit [XHostV] in
theorem hdr_apart {m : MachineData} (hpre : Pre m) {q : Nat} (hq : q < LN m) :
    Apart (baseOf m) (8 * lN m) (hdrOf m q) 24 ∧ Apart (F m) 160 (hdrOf m q) 24 ∧ NoWrap (hdrOf m q) 24 ∧
      Apart (vOf m) 24 (hdrOf m q) 24 := by
  have oh := hpre.oh; have kh := hpre.kh; have vh := hpre.vh; have h0 := hpre.hNw
  unfold Apart NoWrap at *
  unfold hdrOf
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
theorem rd_of {m : MachineData} (hpre : Pre m) {X : Nat} (hX : 8 * (sOf m * nN m) + X ≤ 8 * lN m) {d : DataMem}
    (hf : SameOutside m.dmem d (fun p => InRange (outOf m) X p ∨ InRange (F m) 152 p)) : Rd m d := by
  refine ⟨hf.word fun j hj => outside hpre hX hpre.ov.symm.symm hpre.kv hpre.vNw (by decide) hj,
    hf.word fun j hj => outside hpre hX hpre.ov hpre.kv hpre.vNw (by decide) hj, fun q hq => ?_, fun q hq => ?_,
    fun q hq o ho => hf.word fun j hj => outside hpre hX (hpre.od q hq) (hpre.kd q hq) (hpre.dNw q hq) ho hj⟩
  · obtain ⟨h1, h2, h3, -⟩ := hdr_apart hpre hq
    exact (hf.word fun j hj => outside hpre hX h1 h2 h3 (by decide) hj).trans rfl
  · obtain ⟨h1, h2, h3, -⟩ := hdr_apart hpre hq
    exact hf.word fun j hj => outside hpre hX h1 h2 h3 (by decide) hj


omit [XHostV] in
/-- Writes that miss the locals, the pushes and the return address keep what every point keeps. -/
theorem fix_gen {m d d' : MachineData} (h : Fix m d) {R : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem R)
    (hout : ∀ o, 64 ≤ o → o + 8 ≤ 160 → ∀ j < 8, ¬R (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) : Fix m d' := by
  have hs : ∀ o, 64 ≤ o → o + 8 ≤ 160 → word d'.dmem (F m + BitVec.ofNat 64 o) = word d.dmem (F m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf.word (hout o h1 h2)
  refine ⟨(hs 64 (by decide) (by decide)).trans h.s64, (hs 72 (by decide) (by decide)).trans h.s72,
    (hs 80 (by decide) (by decide)).trans h.s80, (hs 88 (by decide) (by decide)).trans h.s88,
    (hs 96 (by decide) (by decide)).trans h.s96, fun p hp => ?_, (hs 152 (by decide) (by decide)).trans h.retS,
    h.kept.trans hk, hdf.trans h.df⟩
  have hb : 64 ≤ p.2 ∧ p.2 + 8 ≤ 160 := by
    simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (hs p.2 hb.1 hb.2).trans (h.push p hp)

omit [XHostV] in
/-- A walk's writes below the locals keep what every point keeps. -/
theorem fix_of {m d d' : MachineData} (hpre : Pre m) (h : Fix m d) {lo w : Nat} (hw : lo + w ≤ 64)
    (hf : SameOutside d.dmem d'.dmem (InRange (F m + BitVec.ofNat 64 lo) w)) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) : Fix m d' := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  exact fix_gen h hf (fun o h1 h2 j hj => by range_omega) hk hdf

omit [XHostV] in
/-- A walk's writes in the frame keep the columns written so far. -/
theorem prog_of {m : MachineData} {d d' : DataMem} (hpre : Pre m) {t x : Nat} (h : Prog m d t x)
    (hx : t * nN m + x ≤ lN m) {lo w : Nat} (hw : lo + w ≤ 152)
    (hf : SameOutside d d' (InRange (F m + BitVec.ofNat 64 lo) w)) : Prog m d' t x := by
  have k0 := hpre.kNw; have o0 := hpre.oNw; have ko := hpre.ko
  unfold NoWrap at k0 o0
  unfold Apart at ko
  have hw' : ∀ y, y < lN m → word d' (baseOf m + BitVec.ofNat 64 (8 * y)) = word d (baseOf m + BitVec.ofNat 64 (8 * y)) :=
    fun y hy => hf.word fun j hj => by range_omega
  have hcol : ∀ t', sOf m ≤ t' → t' < t → t' * nN m + colOf m t' ≤ t * nN m := fun t' _ h2 => by
    have : (t' + 1) * nN m ≤ t * nN m := Nat.mul_le_mul_right _ h2
    rw [Nat.succ_mul] at this
    unfold colOf
    omega
  refine ⟨fun t' j h1 h2 h3 => ?_, fun j hj => ?_, (h.frame.trans hf).mono fun p hp => ?_⟩
  · have := hcol t' h1 h2
    rw [hw' _ (by omega)]
    exact h.full t' j h1 h2 h3
  · rw [hw' _ (by omega)]
    exact h.part j hj
  · rcases hp with (hp | hp) | hp
    · exact .inl hp
    · exact .inr hp
    · exact .inr (hp.widen hw (hpre.kNw.mono (by omega)) (by
        rcases Nat.eq_zero_or_pos w with hz | hz
        · subst hz; exact absurd hp (by unfold InRange; omega)
        · exact hz))

omit [XHostV] in
theorem toNat_bv {x : BitVec 64} {a : Nat} (h : x.toNat = a) : x = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt x.isLt]

omit [XHostV] in
theorem ite_min (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (min a b) := by
  have e : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [e]
  by_cases h : a < b
  · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right (Nat.le_of_not_lt h)]

/-! ## The entry and the outer head -/

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data


/-- **The entry**: an empty range returns; else the outer head at `s`. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ OHead k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have hk := fk_nat hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(F m, 160), (clOf m, 32)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (by simp [E, hpre.kc])
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 152).trans (fk_add m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hl1 : ∀ o, o + 8 ≤ 32 → E.load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl hpre.cMap ho
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hww0⟩, hr0⟩, hsi1⟩, hsp1⟩, h64⟩, h72⟩, h80⟩, h88⟩, h96⟩, hpush⟩, hww1⟩, hr1⟩ := hok
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hf := hm'.sameOutside_range hwf hww0 (r := 0) (sz := 160) (lo := 96) (hi := 152) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    refine ⟨?_, ?_, fun t h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr (h.widen (by decide)
      (hpre.kNw.mono (by decide)) (by decide)), hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · rw [hpc', show (Sym.load 0 152 8).eval E = E.load 0 152 8 from rfl, load_eq (r := 0) rfl hpre.kMap (by decide),
        fk_add]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := E) (sz := 160) rfl 160).trans ?_
      rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hw0 : ∀ o, o + 8 ≤ 160 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 160) (by rw [hr1]; rfl) rfl ho
    have hf := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 160) (lo := 64) (hi := 152) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rsi _ hsi1).trans (toNat_bv rfl),
      (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 48), ⟨?_, ?_, ?_, ?_, ?_, fun p hp => ?_, ?_, hm'.kept hwf, hm'.df⟩,
      ⟨fun t' j h1 h2 => absurd h2 (by omega), fun j hj => absurd hj (Nat.not_lt_zero _),
        hf.mono fun p h => .inr (h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide))⟩⟩
    · rw [hw0 64 (by decide), h64]
      exact (hl1 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)
    · rw [hw0 72 (by decide), h72]
      exact hl1 8 (by decide)
    · rw [hw0 80 (by decide), h80]
      exact hl1 24 (by decide)
    · rw [hw0 88 (by decide), h88]
      exact hl1 16 (by decide)
    · rw [hw0 96 (by decide), h96]
      rfl
    · have hb : p.2 + 8 ≤ 160 := by
        simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hw0 _ hb, beq_iff_eq.mp (List.all_eq_true.mp hpush p hp)]
      rfl
    · rw [hf.word fun j hj => by range_omega, fk_add]
      rfl

/-- **The outer head**: slot `t`'s column, then its first block. -/
theorem outer {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (hH : OHead k m t st) : Eventually (stepX) (IHead k m t 0) st := by
  have hge := hH.ge
  have hlt := hH.lt
  have hc := hpre.cols t hge hlt
  have hn1 := hpre.n1
  have hL1 := hpre.L1
  have hst : sOf m * nN m ≤ t * nN m := Nat.mul_le_mul_right _ hge
  have hlN : lN m < 2 ^ 64 := (lenOf m).isLt
  have hnN : nN m < 2 ^ 64 := (nOf m).isLt
  have hLN : LN m < 2 ^ 64 := (lnOf m).isLt
  have h512 : 512 * eOf m < 2 ^ 64 := Nat.lt_of_le_of_lt (hpre.lens 0 (by omega)) (by unfold dlOf; exact BitVec.isLt _)
  have hR := rd_of hpre (X := 8 * (t * nN m + 0 - sOf m * nN m)) (by omega) hH.prog.frame
  have hkd := hH.fix.kept
  let E := Env.ofMachine st.data [(F m, 160), (vOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.kv])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hpre.vMap.of_kept hkd, hpre.vNw⟩, trivial⟩
  have hl0 : ∀ o, o + 8 ≤ 160 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) ho
  have hm : Match E SO st.data := by
    have h0 : Match E (init [160, 24] [(.rsp, .ptr 0 48)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show E.load 0 64 8 = E.base 1 + BitVec.ofInt 64 0
    rw [hl0 64 (by decide), hH.fix.s64, Env.base_eq (b := vOf m) (n := 24) rfl]
    exact (BitVec.add_zero _).symm
  have hrsi : E.regs .rsi = BitVec.ofNat 64 t := hH.rsi
  have hmul : BinOp.apply .mul .W64 (BitVec.ofNat 64 t) (nOf m) = BitVec.ofNat 64 (t * nN m) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply toNat_bv
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (show t * nN m < 2 ^ 64 by omega)
  have hsub : BinOp.apply .sub .W64 (lenOf m) (BitVec.ofNat 64 (t * nN m)) = BitVec.ofNat 64 (lN m - t * nN m) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply toNat_bv
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show t * nN m < 2 ^ 64 by omega)]
    unfold lN at hc ⊢
    omega
  have hcol : colS.eval E = BitVec.ofNat 64 (colOf m t) := by
    show (if CmpOp.apply .ult .W64 (E.load 0 88 8) (BinOp.apply .sub .W64 (E.load 0 80 8)
      (BinOp.apply .mul .W64 (E.regs .rsi) (E.load 0 88 8))) = true then E.load 0 88 8 else
      BinOp.apply .sub .W64 (E.load 0 80 8) (BinOp.apply .mul .W64 (E.regs .rsi) (E.load 0 88 8))) = _
    rw [hl0 88 (by decide), hl0 80 (by decide), hH.fix.s88, hH.fix.s80, hrsi, hmul, hsub]
    simp only [CmpOp.apply, low_W64]
    rw [show nOf m = BitVec.ofNat 64 (nN m) from toNat_bv rfl]
    exact ite_min _ _ hnN (by omega)
  have hcpos : 0 < colOf m t := by unfold colOf; omega
  have hcle : colOf m t < 2 ^ 64 := by unfold colOf; omega
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 colS colS) (.lit 0)).eval E = b → b = false := by
    intro b hb
    rw [← hb]
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (colS.eval E) (colS.eval E)) (BitVec.ofNat 64 0) = false
    rw [hcol]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcle] at this
    omega
  have hok := wO_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hbx⟩, hbp⟩, h12⟩, h14⟩, h15⟩, hsp⟩, h56⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wO hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_,
    fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · exact absurd (hz _ hc0.2.1) (by decide)
  · exact absurd (hz _ hc1.2.1) (by decide)
  · have hf := hm'.sameOutside_range hwf hww (r := 0) (sz := 160) (lo := 56) (hi := 64) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    simp only [Nat.reduceSub] at hf
    have hfix := fix_of hpre hH.fix (lo := 56) (w := 8) (by decide) hf (hm'.kept hwf) hm'.df
    refine ⟨hpc', hge, hlt, by rw [Nat.mul_zero]; exact hcpos, ?_, ?_, (hm'.regs .rbp _ hbp).trans
      ((load_eq (r := 1) rfl (hpre.vMap.of_kept hkd) (by decide)).trans hR.v16), ?_, ?_,
      (hm'.regs .r15 _ h15).trans rfl, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 48), ?_, hfix,
      by rw [Nat.mul_zero]; exact prog_of hpre hH.prog (by unfold colOf at hcpos; omega) (by decide) hf⟩
    · rw [hm'.regs .rdi _ hdi]
      show BinOp.apply .add .W64 (E.load 0 72 8) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (E.regs .rsi)
        (E.load 0 88 8)) (BitVec.ofNat 64 8)) = _
      rw [hl0 72 (by decide), hl0 88 (by decide), hH.fix.s72, hH.fix.s88, hrsi, hmul]
      simp only [BinOp.apply, low_W64, ext_W64, Nat.mul_zero, Nat.add_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [hm'.regs .r12 _ h12, hcol, Nat.mul_zero, Nat.sub_zero]
    · rw [hm'.regs .rbx _ hbx]
      show BinOp.apply .add .W64 (E.load 1 16 8) (BitVec.ofNat 64 18446744073709551615) = _
      rw [load_eq (r := 1) rfl (hpre.vMap.of_kept hkd) (by decide), hR.v16]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (BitVec.ofNat 64 18446744073709551615).toNat = 2 ^ 64 - 1 from rfl,
        BitVec.toNat_ofNat]
      unfold LN at hL1 hLN ⊢
      simp only [Width.bits]
      omega
    · rw [hm'.regs .r14 _ h14]
      show BinOp.apply .shl .W64 (E.regs .rsi) (BitVec.ofNat 64 9) = _
      rw [hrsi]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 9) = 9 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      omega
    · rw [hm'.word hwf (r := 0) (sz := 160) (by rw [hr]; rfl) rfl (by decide), h56]
      exact hrsi

omit [XHostV] in
theorem trunc32 {x : Nat} (hx : x < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
theorem g_eq {m : MachineData} (g : Nat) : gOf m (512 * g) = min g (LN m - 1) := by
  unfold gOf
  rw [Nat.mul_div_cancel_left g (by decide)]

/-! ## A block -/

/-- **A block to its `memcpy`**: the lane's header read, the bounds checked, the arguments set, the call. -/
theorem toCall {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t g : Nat} (st : MachineState)
    (hH : IHead k m t g st) : Eventually (stepX) (AtCall k m t g) st := by
  have hge := hH.ge
  have hlt := hH.lt
  have hblk := hH.blk
  have hc := hpre.cols t hge hlt
  have hL1 := hpre.L1
  have hlN : lN m < 2 ^ 64 := (lenOf m).isLt
  have hLN : LN m < 2 ^ 64 := (lnOf m).isLt
  have hcol : colOf m t ≤ lN m - t * nN m := Nat.min_le_right _ _
  have hst : sOf m * nN m ≤ t * nN m := Nat.mul_le_mul_right _ hge
  obtain ⟨c, hcd⟩ : ∃ c, c = gOf m (512 * g) := ⟨_, rfl⟩
  have hcm : c = min g (LN m - 1) := hcd.trans (g_eq g)
  have hcL : c < LN m := by omega
  have hdl := hpre.lens c hcL
  have hdl64 : dlOf m c < 2 ^ 64 := by unfold dlOf; exact BitVec.isLt _
  have hkd := hH.fix.kept
  have hR := rd_of hpre (X := 8 * (t * nN m + 512 * g - sOf m * nN m)) (by omega) hH.prog.frame
  obtain ⟨-, hkh, hnh, hvh⟩ := hdr_apart hpre hcL
  have hmh : Mapped m.dmem (hdrOf m c) 24 := hpre.hMap.shift (by omega)
  let E := Env.ofMachine st.data [(F m, 160), (vOf m, 24), (hdrOf m c, 24)] (fun _ => 0) (Host.addrOf (k + 72)).toBitVec
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.kv, hkh, hvh])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hpre.vMap.of_kept hkd, hpre.vNw⟩, ⟨hmh.of_kept hkd, hnh⟩, trivial⟩
  have hl0 : ∀ o, o + 8 ≤ 160 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) ho
  have hl2 : ∀ o, o + 8 ≤ 24 → E.load 2 o 8 = word st.data.dmem (hdrOf m c + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 2) rfl (hmh.of_kept hkd) ho
  have hcS : cS.eval E = BitVec.ofNat 64 c := by
    show (if CmpOp.apply .ult .W64 (E.regs .r15) (E.regs .rbx) = true then E.regs .r15 else E.regs .rbx) = _
    rw [show E.regs .r15 = _ from hH.r15, show E.regs .rbx = _ from hH.rbx]
    simp only [CmpOp.apply, low_W64]
    rw [ite_min _ _ (by omega) (by omega), hcm]
  have hm : Match E SI st.data := by
    have h0 : Match E (init [160, 24, 24] [(.rsp, .ptr 0 48)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show E.load 0 64 8 = E.base 1 + BitVec.ofInt 64 0
      rw [hl0 64 (by decide), hH.fix.s64, Env.base_eq (b := vOf m) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (cS.eval E)
        (BinOp.apply .mul .W64 (cS.eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = E.base 2 + BitVec.ofInt 64 0
      rw [hcS, load_eq (r := 1) rfl (hpre.vMap.of_kept hkd) (by decide), hR.v8,
        Env.base_eq (b := hdrOf m c) (n := 24) rfl]
      unfold hdrOf
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      omega
  have hdlw : (E.load 2 16 8).toNat = dlOf m c := by rw [hl2 16 (by decide), hR.h16 c hcL]; rfl
  have hr14 : E.regs .r14 = BitVec.ofNat 64 (512 * t) := hH.r14
  have h512 : 512 * t + 512 ≤ dlOf m c := by omega
  have hok := wI_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, h12⟩, h13⟩, h14⟩, h15⟩, hbx⟩, hbp⟩, hsp⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wI hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_,
    fun _ ⟨_, hc2, _⟩ => ?_, fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · exfalso
    have h : (!(CmpOp.apply .ult .W64 (cS.eval E) (E.regs .rbp))) = true := hc0.1
    rw [hcS, show E.regs .rbp = lnOf m from hH.rbp] at h
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not,
      Width.bits] at h
    unfold LN at hcL hLN
    omega
  · exfalso
    have h : ((!(CmpOp.apply .ult .W64 (E.regs .r14) (E.load 2 16 8))) &&
      !(CmpOp.apply .eq .W64 (E.regs .r14) (E.load 2 16 8))) = true := hc1.1
    rw [hr14] at h
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq] at h
    obtain ⟨h1, -⟩ := h
    rw [BitVec.toNat_ofNat, hdlw] at h1
    simp only [Width.bits] at h1
    omega
  · exfalso
    have h : (CmpOp.apply .ult .W64 (E.load 2 16 8) (BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 511)) ||
      CmpOp.apply .eq .W64 (E.load 2 16 8) (BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 511))) = true := hc2.1
    have hadd : BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 511) = BitVec.ofNat 64 (512 * t + 511) := by
      rw [hr14]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    rw [hadd] at h
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h | h
    · rw [hdlw, BitVec.toNat_ofNat] at h
      simp only [Width.bits] at h
      omega
    · have := congrArg BitVec.toNat h
      rw [hdlw, BitVec.toNat_ofNat] at this
      omega
  · have hpc'' : st'.pc = Labels.label "memcpy" ∧ retOf st'.data = Host.addrOf (k + 72) := hpc'
    have hf := hm'.sameOutside_range hwf hww (r := 0) (sz := 160) (lo := 40) (hi := 48) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    simp only [Nat.reduceSub] at hf
    have k0 := hpre.kNw
    unfold NoWrap at k0
    have hcnt : cntOf m t g ≤ 512 ∧ 1 ≤ cntOf m t g ∧ cntOf m t g ≤ colOf m t - 512 * g := by
      unfold cntOf; omega
    have hcntS : cntS.eval E = BitVec.ofNat 64 (cntOf m t g) := by
      show (if CmpOp.apply .ult .W64 (E.regs .r12) (BitVec.ofNat 64 512) = true then E.regs .r12
        else BitVec.ofNat 64 512) = _
      rw [show E.regs .r12 = _ from hH.r12]
      simp only [CmpOp.apply, low_W64]
      rw [ite_min _ _ (by omega) (by decide), cntOf, Nat.min_comm]
    refine ⟨hpc''.1, hpc''.2, hge, hlt, hblk, (hm'.regs .rdi _ hdi).trans hH.rdi, ?_, ?_, ?_, ?_,
      (hm'.regs .rbp _ hbp).trans hH.rbp, (hm'.regs .rbx _ hbx).trans hH.rbx, (hm'.regs .r14 _ h14).trans hH.r14,
      (hm'.regs .r15 _ h15).trans hH.r15, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 40),
      (hf.word fun j hj => by range_omega).trans hH.t56,
      fix_of hpre hH.fix (by decide) hf (hm'.kept hwf) hm'.df,
      prog_of hpre hH.prog (by omega) (by decide) hf⟩
    · rw [hm'.regs .rsi _ hsi, ← hcd]
      show BinOp.apply .add .W64 (E.load 2 8 8) (BinOp.apply .mul .W64 (E.regs .r14) (BitVec.ofNat 64 8)) = _
      rw [hl2 8 (by decide), hR.h8 c hcL, hr14]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [hm'.regs .rdx _ hdx]
      show BinOp.apply .shl .W64 (cntS.eval E) (BitVec.ofNat 64 3) = _
      rw [hcntS]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      omega
    · rw [hm'.regs .r12 _ h12]
      show BinOp.apply .sub .W64 (E.regs .r12) (cntS.eval E) = _
      rw [hcntS, show E.regs .r12 = _ from hH.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply toNat_bv
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · rw [hm'.regs .r13 _ h13]
      show BinOp.apply .add .W64 (E.regs .rdi) (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (cntS.eval E))
        (BitVec.ofNat 64 8)) = _
      rw [hcntS, trunc32 (by omega), show E.regs .rdi = _ from hH.rdi]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
      omega

/-- `memcpy`'s arguments at a block. -/
structure CallArgs (m d : MachineData) (t g : Nat) : Prop where
  dst : Memcpy.dst d = baseOf m + BitVec.ofNat 64 (8 * (t * nN m + 512 * g))
  src : Memcpy.src d = dpOf m (gOf m (512 * g)) + BitVec.ofNat 64 (8 * (512 * t))
  len : Memcpy.len d = 8 * cntOf m t g
  zone : Memcpy.zone d = F m

theorem args_of {k : Nat} {m : MachineData} {t g : Nat} {st : MachineState} (hH : AtCall k m t g st) :
    CallArgs m st.data t g := by
  have hcnt : cntOf m t g ≤ 512 := Nat.min_le_left _ _
  refine ⟨hH.rdi, hH.rsi, ?_, ?_⟩
  · unfold Memcpy.len reg
    rw [hH.rdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · unfold Memcpy.zone
    rw [hH.rsp, BitVec.add_sub_cancel]

omit [XHostV] in
/-- Facts of a block's bounds. -/
theorem blk_facts {m : MachineData} (hpre : Pre m) {t g : Nat} (hge : sOf m ≤ t) (hlt : t < eOf m)
    (hblk : 512 * g < colOf m t) :
    gOf m (512 * g) < LN m ∧ 512 * t + 512 ≤ dlOf m (gOf m (512 * g)) ∧ 1 ≤ cntOf m t g ∧ cntOf m t g ≤ 512 ∧
      t * nN m + 512 * g + cntOf m t g ≤ lN m ∧ sOf m * nN m ≤ t * nN m := by
  have hL1 := hpre.L1
  have hc := hpre.cols t hge hlt
  have hg : gOf m (512 * g) < LN m := by rw [g_eq]; omega
  have hdl := hpre.lens _ hg
  have hcol : colOf m t ≤ lN m - t * nN m := Nat.min_le_right _ _
  refine ⟨hg, by omega, by unfold cntOf; omega, Nat.min_le_left _ _, by unfold cntOf; omega,
    Nat.mul_le_mul_right _ hge⟩

/-- **`memcpy`'s precondition at a block.** -/
theorem callPre {k : Nat} {m : MachineData} (hpre : Pre m) {t g : Nat} {st : MachineState} (hH : AtCall k m t g st) :
    Memcpy.Pre st.data := by
  obtain ⟨hd, hs, hn, hz⟩ := args_of hH
  obtain ⟨hg, h512, hc1, hc5, hend, -⟩ := blk_facts hpre hH.ge hH.lt hH.blk
  have hkd := hH.fix.kept
  have hk := fk_nat hpre
  have hal := hpre.al
  have o0 := hpre.oNw; have k0 := hpre.kNw; have ko := hpre.ko; have d0 := hpre.dNw _ hg
  have kd := hpre.kd _ hg; have od := hpre.od _ hg
  unfold NoWrap at o0 k0 d0
  unfold Apart at ko kd od
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hH.fix.df.trans hpre.df⟩ <;> try rw [hd]
  all_goals try rw [hs]
  all_goals try rw [hn]
  all_goals try rw [hz]
  · exact (hpre.oMap.shift (by omega)).of_kept hkd
  · exact hpre.oNw.shift (by omega) (by omega)
  · exact ((hpre.dMap _ hg).shift (by omega)).of_kept hkd
  · exact (hpre.dNw _ hg).shift (by omega) (by omega)
  · unfold Apart
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · exact (hpre.kMap.mono (by decide)).of_kept hkd
  · exact hpre.kNw.mono (by decide)
  · unfold Apart
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · unfold Apart
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [hH.rsp, toNat_add_ofNat _ _ (by omega)]
    omega

/-- **Back from `memcpy`**: block `g` of column `t` written. -/
theorem at72_of {k : Nat} {m : MachineData} (hpre : Pre m) {t g : Nat} {st1 st2 : MachineState}
    (hH : AtCall k m t g st1) (hpc2 : st2.pc = Host.addrOf (k + 72)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : Memcpy.Post st1.data st2.data) : At72 k m t g st2 := by
  obtain ⟨hd, hs, hn, hz⟩ := args_of hH
  obtain ⟨hg, h512, hc1, hc5, hend, hst⟩ := blk_facts hpre hH.ge hH.lt hH.blk
  have hkd := hH.fix.kept
  have o0 := hpre.oNw; have k0 := hpre.kNw; have ko := hpre.ko; have d0 := hpre.dNw _ hg
  unfold NoWrap at o0 k0 d0
  unfold Apart at ko
  obtain ⟨hbytes, _, hfC, hsvC⟩ := hQ
  rw [hd, hs, hn] at hbytes
  rw [hd, hn, hz] at hfC
  have hk2 : Kept m.dmem st2.data.dmem := hkd.trans hsvC.2.1
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsvC.1
  -- A byte of the frame from 56 on is neither the block's nor `memcpy`'s red zone.
  have hout : ∀ o, 56 ≤ o → o + 8 ≤ 160 → ∀ j < 8,
      ¬(InRange (baseOf m + BitVec.ofNat 64 (8 * (t * nN m + 512 * g))) (8 * cntOf m t g)
        (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨ InRange (F m) 40 (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) :=
    fun o h1 h2 j hj => not_or.mpr ⟨by range_omega, by range_omega⟩
  -- A word of `states` before the block is neither.
  have hbef : ∀ y, y < t * nN m + 512 * g →
      word st2.data.dmem (baseOf m + BitVec.ofNat 64 (8 * y)) = word st1.data.dmem (baseOf m + BitVec.ofNat 64 (8 * y)) :=
    fun y hy => hfC.word fun j hj => not_or.mpr ⟨by range_omega, by range_omega⟩
  have hdm : Mapped st1.data.dmem (baseOf m + BitVec.ofNat 64 (8 * (t * nN m + 512 * g))) (8 * cntOf m t g) :=
    (hpre.oMap.shift (by omega)).of_kept hkd
  have hsm : Mapped st1.data.dmem (dpOf m (gOf m (512 * g)) + BitVec.ofNat 64 (8 * (512 * t))) (8 * cntOf m t g) :=
    ((hpre.dMap _ hg).shift (by omega)).of_kept hkd
  have hR := rd_of hpre (X := 8 * (t * nN m + 512 * g - sOf m * nN m)) (by omega) hH.prog.frame
  have hcol : ∀ t', sOf m ≤ t' → t' < t → t' * nN m + colOf m t' ≤ t * nN m := fun t' _ h2 => by
    have : (t' + 1) * nN m ≤ t * nN m := Nat.mul_le_mul_right _ h2
    rw [Nat.succ_mul] at this
    unfold colOf
    omega
  refine ⟨hpc2, hH.ge, hH.lt, hH.blk, (hcs .r12 rfl).trans hH.r12, (hcs .r13 rfl).trans hH.r13,
    (hcs .rbp rfl).trans hH.rbp, (hcs .rbx rfl).trans hH.rbx, (hcs .r14 rfl).trans hH.r14, (hcs .r15 rfl).trans hH.r15,
    hsp2.trans (by rw [hH.rsp, BitVec.add_assoc]; rfl), (hfC.word (hout 56 (by decide) (by decide))).trans hH.t56,
    fix_gen hH.fix hfC (fun o h1 h2 => hout o (by omega) h2) hsvC.2.1 hsvC.2.2,
    ⟨fun t' j h1 h2 h3 => ?_, fun j hj => ?_, (hH.prog.frame.trans hfC).mono fun p hp => ?_⟩⟩
  · have := hcol t' h1 h2
    rw [hbef _ (by omega)]
    exact hH.prog.full t' j h1 h2 h3
  · rcases Nat.lt_or_ge j (512 * g) with hj1 | hj1
    · rw [hbef _ (by omega)]
      exact hH.prog.part j hj1
    · obtain ⟨j', rfl⟩ : ∃ j', j = 512 * g + j' := ⟨j - 512 * g, by omega⟩
      have e1 : baseOf m + BitVec.ofNat 64 (8 * (t * nN m + (512 * g + j'))) =
          baseOf m + BitVec.ofNat 64 (8 * (t * nN m + 512 * g)) + BitVec.ofNat 64 (8 * j') := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega
      rw [e1, word_of_bytesOf hbytes hsm (hdm.of_kept hsvC.2.1) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
        hR.dw _ hg _ (by omega)]
      unfold valOf
      have hdiv : (512 * g + j') / 512 = g := by omega
      have hmod : (512 * g + j') % 512 = j' := by omega
      rw [show gOf m (512 * g + j') = gOf m (512 * g) by unfold gOf; rw [hdiv, Nat.mul_div_cancel_left g (by decide)],
        hmod]
      congr 3
      omega
  · rcases hp with (hp | hp) | hp | hp
    · exact .inl (hp.mono (by omega))
    · exact .inr hp
    · refine .inl ?_
      have e : baseOf m + BitVec.ofNat 64 (8 * (t * nN m + 512 * g)) =
          outOf m + BitVec.ofNat 64 (8 * (t * nN m + 512 * g - sOf m * nN m)) := by
        unfold outOf
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega
      rw [e] at hp
      exact hp.widen (by omega) (by unfold NoWrap outOf; rw [toNat_add_ofNat _ _ (by omega)]; omega) (by omega)
    · exact .inr (hp.mono (by decide))

omit [XHostV] in
/-- Memory and the direction flag as they were keep what every point keeps. -/
theorem fix_congr {m d d' : MachineData} (h : Fix m d) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) : Fix m d' :=
  fix_gen h (R := fun _ => False) (fun p _ => by rw [hd]) (fun _ _ _ _ _ h => h) (by rw [hd]; exact fun _ h => h) hdf

/-! ## Back from `memcpy` -/

/-- **Back from `memcpy`**: the next block, or the column done: the return, or the next slot's head. -/
theorem back {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t g : Nat} (st : MachineState)
    (hH : At72 k m t g st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ IHead k m t (g + 1) st' ∨ OHead k m (t + 1) st') st := by
  obtain ⟨hg, h512, hc1, hc5, hend, hst⟩ := blk_facts hpre hH.ge hH.lt hH.blk
  have hlt := hH.lt
  have hge := hH.ge
  have hc := hpre.cols t hge hlt
  have hcol : colOf m t ≤ lN m - t * nN m := Nat.min_le_right _ _
  have hcoln : colOf m t ≤ nN m := Nat.min_le_left _ _
  have hlN : lN m < 2 ^ 64 := (lenOf m).isLt
  have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hcnt : cntOf m t g = min 512 (colOf m t - 512 * g) := rfl
  have hkd := hH.fix.kept
  let E := Env.ofMachine st.data [(F m, 160)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial trivial
  have hl0 : ∀ o, o + 8 ≤ 160 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) ho
  have hz : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0))).eval E = b →
      (b = true ↔ colOf m t - 512 * g - cntOf m t g ≠ 0) := by
    intro b hb
    rw [← hb]
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .r12) (E.regs .r12)) (BitVec.ofNat 64 0))) = true ↔ _
    rw [show E.regs .r12 = _ from hH.r12]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq]
    constructor
    · intro h h'
      exact h (by rw [h'])
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
  have he : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 56 8) (.lit 1)) (.load 0 96 8)).eval E = b →
      (b = true ↔ t + 1 = eOf m) := by
    intro b hb
    rw [← hb]
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (E.load 0 56 8) (BitVec.ofNat 64 1)) (E.load 0 96 8) = true ↔ _
    rw [hl0 56 (by decide), hl0 96 (by decide), hH.t56, hH.fix.s96]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add, beq_iff_eq]
    unfold eOf
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold eOf at hlt; omega)] at this
      exact this
    · intro h
      rw [h]
      exact (toNat_bv rfl).symm
  have hok := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, h15⟩, h12⟩, h14⟩, hbx⟩, hbp⟩, hsp0⟩, hm0⟩, hpush⟩, hsp1⟩, hm1⟩, hsi2⟩, hsp2⟩, hm2⟩ := hok
  -- The column done.
  have hdone : ∀ (d : DataMem), Prog m d t (512 * g + cntOf m t g) → colOf m t - 512 * g - cntOf m t g = 0 →
      ∀ t', sOf m ≤ t' → t' ≤ t → ∀ j < colOf m t', word d (baseOf m + BitVec.ofNat 64 (8 * (t' * nN m + j))) =
        valOf m t' j := by
    intro d hP h0 t' h1 h2 j hj
    rcases Nat.lt_or_ge t' t with h | h
    · exact hP.full t' j h1 h hj
    · obtain rfl : t' = t := by omega
      exact hP.part j (by unfold cntOf at h0 ⊢; omega)
  refine walk_then hp wB hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · -- The next block.
    have hr := (hz _ hc.1).mp rfl
    have h512 : cntOf m t g = 512 := by unfold cntOf at hr ⊢; omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    have hP := hH.prog
    rw [h512, show 512 * g + 512 = 512 * (g + 1) by omega] at hP
    refine ⟨hpc', hge, hlt, by unfold cntOf at hr; omega, ?_, ?_, (hm'.regs .rbp _ hbp).trans hH.rbp,
      (hm'.regs .rbx _ hbx).trans hH.rbx, (hm'.regs .r14 _ h14).trans hH.r14, ?_,
      (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 48), by rw [hd]; exact hH.t56, fix_congr hH.fix hd hm'.df,
      by rw [hd]; exact hP⟩
    · rw [hm'.regs .rdi _ hdi, show (Sym.reg .r13).eval E = _ from hH.r13, h512,
        show t * nN m + 512 * g + 512 = t * nN m + 512 * (g + 1) by omega]
    · rw [hm'.regs .r12 _ h12, show (Sym.reg .r12).eval E = _ from hH.r12, h512,
        show colOf m t - 512 * g - 512 = colOf m t - 512 * (g + 1) by omega]
    · rw [hm'.regs .r15 _ h15]
      show BinOp.apply .add .W64 (E.regs .r15) (BitVec.ofNat 64 1) = _
      rw [show E.regs .r15 = _ from hH.r15]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · -- The return.
    have h0 : colOf m t - 512 * g - cntOf m t g = 0 := by
      have := hz _ hc.2.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hte := (he _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm1
    have hx : 512 * g + cntOf m t g = colOf m t := by unfold cntOf at h0 ⊢; omega
    have hsucc : (t + 1) * nN m = t * nN m + nN m := Nat.succ_mul _ _
    have hen : eOf m * nN m = (t + 1) * nN m := by rw [hte]
    refine ⟨?_, ?_, fun t' h1 h2 => hdone _ (hd ▸ hH.prog) h0 t' h1 (by omega), ?_, ?_⟩
    · rw [hpc', show (Sym.load 0 152 8).eval E = E.load 0 152 8 from rfl, hl0 152 (by decide), hH.fix.retS]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp1]
      refine (eval_ptr (env := E) (sz := 160) rfl 160).trans ?_
      rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hd]
      refine hH.prog.frame.mono fun p hp => ?_
      rcases hp with hp | hp
      · exact .inl (hp.mono (by rw [hx]; omega))
      · exact .inr hp
    · refine ⟨fun r hr => ?_, by rw [hd]; exact hkd, hm'.df.trans hH.fix.df⟩
      have hmem : ∃ o, (r, o) ∈ pushL := by
        cases r <;> simp_all [calleeSaved, pushL]
      obtain ⟨o, ho⟩ := hmem
      have hob : o + 8 ≤ 160 := by
        simp only [pushL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho
        rcases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
      rw [hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hpush _ ho)),
        show (Sym.load 0 o 8).eval E = E.load 0 o 8 from rfl, hl0 o hob]
      exact hH.fix.push _ ho
  · -- The next slot.
    have h0 : colOf m t - 512 * g - cntOf m t g = 0 := by
      have := hz _ hc.2.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hte : t + 1 ≠ eOf m := fun h => absurd ((he _ hc.1).mpr h) (by decide)
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm2
    have hx : 512 * g + cntOf m t g = colOf m t := by unfold cntOf at h0 ⊢; omega
    have hc' := hpre.cols (t + 1) (by omega) (by omega)
    have hsucc : (t + 1) * nN m = t * nN m + nN m := Nat.succ_mul _ _
    have hcn : colOf m t = nN m := by unfold colOf; omega
    refine ⟨hpc', by omega, by omega, ?_, (hm'.regs .rsp _ hsp2).trans (eval_ptr rfl 48),
      fix_congr hH.fix hd hm'.df, ⟨fun t' j h1 h2 h3 => ?_, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩⟩
    · rw [hm'.regs .rsi _ hsi2]
      show BinOp.apply .add .W64 (E.load 0 56 8) (BitVec.ofNat 64 1) = _
      rw [hl0 56 (by decide), hH.t56]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · rw [hd]
      exact hdone _ hH.prog h0 t' h1 (by omega) j h3
    · rw [hd]
      refine hH.prog.frame.mono fun p hp => ?_
      rcases hp with hp | hp
      · exact .inl (hp.mono (by rw [hx]; omega))
      · exact .inr hp

/-! ## The contract -/

/-- **The contract**: placed anywhere, the task writes each column of its range from the lanes, `memcpy`'s contract
a hypothesis. -/
theorem spec {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with hR | hO
  · exact .done _ hR
  refine Eventually.bind (outer hp hpre st hO) fun st1 hI => ?_
  exact Sym.loop (Q := Ret m) (fun μ st => ∃ t g, μ = (eOf m - t) * (lN m + 1) - g ∧ IHead k m t g st)
    (fun _ st ⟨t, g, hμ, hH⟩ => by
      have hblk := hH.blk
      have hlt := hH.lt
      have hcol : colOf m t ≤ lN m - t * nN m := Nat.min_le_right _ _
      have hW : (eOf m - t) * (lN m + 1) = (eOf m - (t + 1)) * (lN m + 1) + (lN m + 1) := by
        rw [show eOf m - t = (eOf m - (t + 1)) + 1 by omega, Nat.succ_mul]
      exact Eventually.bind (toCall hp hpre st hH) fun st2 hC =>
        call_leaf (env := Env.ofMachine st2.data [] (fun _ => 0) 0) (k := k) (i := 72) ⟨hC.pc, hC.ret⟩ hmc
          (callPre hpre hC) fun st3 hpc3 hsp3 hQ =>
          Eventually.bind (back hp hpre st3 (at72_of hpre hC hpc3 hsp3 hQ)) fun st4 h4 => by
            rcases h4 with hR | hI | hO
            · exact .done _ (.inl hR)
            · exact .done _ (.inr ⟨_, by omega, t, g + 1, rfl, hI⟩)
            · exact Eventually.mono (outer hp hpre st4 hO) fun st5 hI5 =>
                .inr ⟨_, by omega, t + 1, 0, rfl, hI5⟩)
    ⟨_, _, rfl, hI⟩

end

end

end X86.Pilot.CommitStatesTask
