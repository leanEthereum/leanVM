module

public import X86.Pilot.ColKappaWalks
public import X86.Pilot.MallocKit

/-!
# Pilot: `cpu::layout::col_kappa_sources`

`col_kappa_sources(log_bytecode)` (`crates/lean_vm_core/src/cpu/layout.rs`): `malloc(3792)`, a trap on null, the 158
entries filled, `out` set to `Vec { cap: 158, ptr, len: 158 }`. The walks are `ColKappaWalks`'; each loop's writes as
a function of the offset (`f1`, `f2`, `f3`), the block's words after them `val` of `fin`, which `fin_ok` decides equal
to the Rust's `colKappaSources`. Points: the tables' loop `Pt` with the first loop's words, the last loop's head with
the tables' words too.
-/

namespace X86.Pilot.ColKappa

open X86.Sym X86.Code.F.Layout_col_kappa_sources_b1db2fba X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

/-- A value the walks hold: a literal, or `log_bytecode` (R14). -/
def val (lb : BitVec 64) : Sym → BitVec 64
  | .lit n => BitVec.ofNat 64 n
  | .reg r => if r = .r14 then lb else 0
  | _ => 0

def isLR : Sym → Bool
  | .lit _ => true
  | .reg r => r == .r14
  | _ => false

theorem eval_val [Labels] {E : Env} {lb : BitVec 64} (h : E.regs .r14 = lb) {s : Sym} (hs : isLR s = true) :
    s.eval E = val lb s := by
  cases s
  case lit n => rfl
  case reg r =>
    have hr : r = .r14 := by cases r <;> first | rfl | exact absurd hs (by decide)
    subst hr
    simpa [val, Sym.eval] using h
  all_goals exact absurd hs (by simp [isLR])

/-- An adjustment's value. -/
def adjV (lb : BitVec 64) : Adj → BitVec 64
  | .k n => BitVec.ofNat 64 n
  | .logBytecode => lb

theorem val_adjS (lb : BitVec 64) (a : Adj) : val lb (adjS a) = adjV lb a := by
  cases a <;> simp [adjS, val, adjV]

theorem f1_lr : ((List.range 474).all fun w => isLR (f1 (8 * w))) = true := by decide +kernel
theorem f2_lr : ((List.range 474).all fun w => f2 (8 * w) == .load 2 (8 * w) 8 || isLR (f2 (8 * w))) = true := by
  decide +kernel
theorem f3_lr : ((List.range 474).all fun w => f3 (8 * w) == .load 2 (8 * w) 8 || isLR (f3 (8 * w))) = true := by
  decide +kernel

/-- The words after the first two loops. -/
def g2 (o : Nat) : Sym := if f2 o = .load 2 o 8 then f1 o else f2 o

/-- A walk's word in the block (region 2): its write, else the word before. -/
theorem blockWord [Labels] {d0 d : MachineData} {Rg : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine d0 Rg (fun _ => 0) 0) S d) (hwf : (Env.ofMachine d0 Rg (fun _ => 0) 0).WF)
    {q : BitVec 64} (hq : Rg[2]? = some (q, 3792)) (hr : S.regions[2]? = some 3792) (hmap : Mapped d0.dmem q 3792)
    {lb : BitVec 64} (hlb : reg d0 .r14 = lb) {f : Nat → Sym} {w : Nat} (hw : w < 474)
    (hS : loadSym S.mem 2 (8 * w) 8 = f (8 * w)) (hf : f (8 * w) = .load 2 (8 * w) 8 ∨ isLR (f (8 * w)) = true) :
    word d.dmem (q + BitVec.ofNat 64 (8 * w)) =
      if f (8 * w) = .load 2 (8 * w) 8 then word d0.dmem (q + BitVec.ofNat 64 (8 * w)) else val lb (f (8 * w)) := by
  rw [hm.word hwf (r := 2) (sz := 3792) hr hq (by omega), hS]
  split
  · rename_i h
    rw [h]
    exact load_eq (vars := fun _ => 0) (ret := 0) hq hmap (by omega)
  · rename_i h
    exact eval_val hlb (hf.resolve_left h)

def tb [Labels] (l : Label) : BitVec 64 := (Labels.label l).toBitVec

section
variable [AllocModel]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- `log_bytecode`. -/
def lbOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- The vector's buffer, as `out` holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r14), (32, word m.dmem (rspOf m))]

variable [XHostV]

/-- The precondition: the stack `malloc` and the pushes use (`Stk 32`); `out`'s 24 bytes data memory, not wrapping,
apart from the stack and the registry; the four tables the binary reads at their labels, apart from each other, the
stack, the registry and `out`. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 32 m
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 32 m) (stack + 40)
  oG : Apart (outOf m) 24 base size
  bAt : BytesAt m.dmem (tb t8L) basesBytes
  bNw : NoWrap (tb t8L) 48
  bW : Apart (tb t8L) 48 (W 32 m) (stack + 40)
  bG : Apart (tb t8L) 48 base size
  bO : Apart (tb t8L) 48 (outOf m) 24
  wAt : BytesAt m.dmem (tb t9L) widthsBytes
  wNw : NoWrap (tb t9L) 48
  wW : Apart (tb t9L) 48 (W 32 m) (stack + 40)
  wG : Apart (tb t9L) 48 base size
  wO : Apart (tb t9L) 48 (outOf m) 24
  pAt : BytesAt m.dmem (tb c2L) c2Bytes
  pNw : NoWrap (tb c2L) 4
  pW : Apart (tb c2L) 4 (W 32 m) (stack + 40)
  pG : Apart (tb c2L) 4 base size
  pO : Apart (tb c2L) 4 (outOf m) 24
  qAt : BytesAt m.dmem (tb c3L) c3Bytes
  qNw : NoWrap (tb c3L) 4
  qW : Apart (tb c3L) 4 (W 32 m) (stack + 40)
  qG : Apart (tb c3L) 4 base size
  qO : Apart (tb c3L) 4 (outOf m) 24
  bw : Apart (tb t8L) 48 (tb t9L) 48
  bp : Apart (tb t8L) 48 (tb c2L) 4
  bq : Apart (tb t8L) 48 (tb c3L) 4
  wp : Apart (tb t9L) 48 (tb c2L) 4
  wq : Apart (tb t9L) 48 (tb c3L) 4
  pq : Apart (tb c2L) 4 (tb c3L) 4

/-- Entry `j` of the block at `b`: `Some` the tag 1 and the pair, `None` the tag 0. -/
def entOk (d : DataMem) (b lb : BitVec 64) (j : Nat) : Prop := match colKappaSources[j]? with
  | some (some (s, a)) => word d (b + BitVec.ofNat 64 (24 * j)) = BitVec.ofNat 64 1 ∧
      word d (b + BitVec.ofNat 64 (24 * j + 8)) = BitVec.ofNat 64 s ∧
      word d (b + BitVec.ofNat 64 (24 * j + 16)) = adjV lb a
  | _ => word d (b + BitVec.ofNat 64 (24 * j)) = 0

/-- The postcondition: `out` is `Vec { cap: 158, ptr, len: 158 }`, `ptr` a fresh 16-byte aligned block of 3792 bytes
in the registry whose entry `j` is `col_kappa_sources(log_bytecode)[j]` (`Some` the tag 1 and the pair, `None` the
tag 0); every byte outside `out`, the block, the registry and the stack below the return address as it was; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 158 ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 158 ∧
    blk m m' ≠ 0 ∧ (blk m m').toNat % 16 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') 3792 ∧
    Adds m.dmem m'.dmem (blk m m') 3792 ∧
    (∀ j < nColumns, entOk m'.dmem (blk m m') (lbOf m) j) ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (outOf m) 24 a ∨ InRange (blk m m') 3792 a ∨ InRange base size a ∨
      InRange (W 32 m) (stack + 32) a) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- At an outer loop's head (`i` 31 or 57): the registers, the frame, the block. -/
structure Pt (k : Nat) (m : MachineData) (q : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = R 32 m + BitVec.ofNat 64 8
  rax : reg st.data .rax = q
  rcx : reg st.data .rcx = 0
  rbx : reg st.data .rbx = outOf m
  r14 : reg st.data .r14 = lbOf m
  cs : ∀ r ∈ kept4, reg st.data r = reg m r
  cf : CallFrame m (R 32 m) (ws m) st.data
  q0 : q ≠ 0
  al : q.toNat % 16 = 0
  fresh : Fresh m.dmem st.data.dmem q 3792
  adds : Adds m.dmem st.data.dmem q 3792
  frame : SameOutside m.dmem st.data.dmem (fun a => InRange q 3792 a ∨ InRange base size a ∨
    InRange (W 32 m) (stack + 32) a)

omit [XHostV] in
/-- A range apart from the window is apart from the frame. -/
theorem apartR {m : MachineData} (hs : Stk 32 m) {a : BitVec 64} {n : Nat} (ha : NoWrap a n) (hn : 0 < n)
    (h : Apart a n (W 32 m) (stack + 40)) : Apart (R 32 m) 40 a n := by
  have w0 := hs.wNw
  unfold NoWrap at w0
  have h' := Apart.part h ha (by unfold NoWrap; omega) (o := stack) (m := 40) (by omega) hn (by decide)
  rw [← r_eq] at h'
  exact h'.symm

/-- The tables, kept by the function's writes so far. -/
theorem tabs {m : MachineData} (hpre : Pre m) {d : DataMem} {q : BitVec 64} (hF : Fresh m.dmem d q 3792)
    (hf : SameOutside m.dmem d (fun a => InRange q 3792 a ∨ InRange base size a ∨ InRange (W 32 m) (stack + 32) a)) :
    BytesAt d (tb t8L) basesBytes ∧ BytesAt d (tb t9L) widthsBytes ∧ BytesAt d (tb c2L) c2Bytes ∧
      BytesAt d (tb c3L) c3Bytes := by
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  have side : ∀ {a : BitVec 64} {n : Nat} {bs : List UInt8}, BytesAt m.dmem a bs → bs.length = n → NoWrap a n →
      Apart a n base size → Apart a n (W 32 m) (stack + 40) → BytesAt d a bs := by
    intro a n bs hb hl hnw hg hw
    refine hb.of_sameOutside hf fun i hi hx => ?_
    rw [hl] at hi
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (by rw [hb i (by omega)]; rfl) hx
    · exact not_inRange_of_apart hg hnw base_nw hi hx
    · exact not_inRange_of_apart (hw.mono (Nat.le_refl _) (by omega)) hnw (hpre.stk.wNw.mono (by omega)) hi hx
  exact ⟨side hpre.bAt rfl hpre.bNw hpre.bG hpre.bW, side hpre.wAt rfl hpre.wNw hpre.wG hpre.wW,
    side hpre.pAt rfl hpre.pNw hpre.pG hpre.pW, side hpre.qAt rfl hpre.qNw hpre.qG hpre.qW⟩

end

end

end X86.Pilot.ColKappa
