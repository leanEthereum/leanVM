module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Spec.Frame
public import X86.Code.F.New_call_11
public meta import X86.Code.F.New_call_11
public meta import X86.Sym

/-!
# Pilot: the pool task of `layout::build`'s bytecode counters

`parallel::fill(windows[BYTECODE_FINAL_COUNTERS], |i| gpow[tr.bytecode_count[i] as usize])`
(`crates/stable_prover/lean_vm_core/src/cpu/layout.rs`, `fill` and `chunks_mut` in
`crates/stable_prover/parallel/src/lib.rs`) over its range `s..e`: slot `i` gets `gpow` at the count. The closure holds
the chunk view (base, width, length) and the build closure's captures (`&gpow`, `&tr`). `fill`'s chunks are of width 1,
which the binary reads from the view: a precondition. One walk per slot, the slot, the count and the power regions of
their own reached by aliases (the power's address is a load's value).
-/

namespace X86.Pilot.FillCounts

open X86.Sym X86.Code.F.New_call_11

@[expose] public section

/-- At the entry: the pushes and the return address (region 0), the closure (region 1), the captures (region 2, at
the closure's first word), the trace (region 3, at the captures' second word). -/
def F0 : SState := ((init [24, 32, 16, 168] [(.rsp, .ptr 0 16), (.rdi, .ptr 1 0)]).withAlias (.load 1 0 8) 2 0).withAlias
  (.load 2 8 8) 3 0

/-- Count `i`'s address. -/
def bcS : Sym := .bin .add .W64 (.load 1 152 8) (.bin .mul .W64 (.reg .rsi) (.lit 4))
/-- The power's address, at the count. -/
def gpS : Sym := .bin .add .W64 (.load 3 8 8) (.bin .mul .W64 (.load 2 0 4) (.lit 8))

/-- At the loop's head: the pushes and the return address (region 0), the trace (1), the count (2), `gpow` (3), the
power (4), the slot (5). -/
def FL : SState := (((((init [24, 168, 4, 24, 8, 8] [(.rsp, .ptr 0 0), (.rax, .lit 1), (.rdi, .lit 8)]).withAlias
  (.reg .rcx) 1 0).withAlias (.reg .r10) 3 0).withAlias (.reg .r11) 5 0).withAlias bcS 2 0).withAlias gpS 4 0

sym_walk fA := run code jumps [19] 0 F0
sym_walk fL := run code jumps [19] 19 FL

/-- The callee-saved registers the task does not push. -/
def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

def r8S : Sym := .ite (.or (.cmp .ult .W64 (.load 3 160 8) (.reg .rsi)) (.cmp .eq .W64 (.load 3 160 8) (.reg .rsi)))
  (.reg .rsi) (.load 3 160 8)

theorem fA_ok : (fA.S0.reg .rsp == some (.ptr 0 24) && csOk fA.S0 && writesWithin fA.S0 [(0, 0, 16)] &&
    fA.S0.regions == [24, 32, 16, 168] &&
    fA.S1.reg .rax == some (.load 1 16 8) && fA.S1.reg .rcx == some (.load 2 8 8) && fA.S1.reg .rdx == some (.reg .rdx) &&
    fA.S1.reg .rsi == some (.reg .rsi) && fA.S1.reg .rdi == some (.bin .mul .W64 (.load 1 16 8) (.lit 8)) &&
    fA.S1.reg .r8 == some r8S &&
    fA.S1.reg .r9 == some (.bin .sub .W64 (.load 1 24 8) (.bin .mul .W64 (.load 1 16 8) (.reg .rsi))) &&
    fA.S1.reg .r10 == some (.load 2 0 8) &&
    fA.S1.reg .r11 == some (.bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.bin .mul .W64 (.load 1 16 8) (.reg .rsi))
      (.lit 8))) &&
    fA.S1.reg .rsp == some (.ptr 0 0) && kept4.all (fun q => fA.S1.reg q == some (.reg q)) &&
    loadSym fA.S1.mem 0 0 8 == .reg .rbx && loadSym fA.S1.mem 0 8 8 == .reg .r14 &&
    writesWithin fA.S1 [(0, 0, 16)] && fA.S1.regions == [24, 32, 16, 168]) = true := by decide +kernel

theorem fL_ok : (fL.S3.reg .rax == some (.lit 1) && fL.S3.reg .rcx == some (.reg .rcx) &&
    fL.S3.reg .rdx == some (.reg .rdx) && fL.S3.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    fL.S3.reg .rdi == some (.lit 8) && fL.S3.reg .r8 == some (.reg .r8) &&
    fL.S3.reg .r9 == some (.bin .sub .W64 (.reg .r9) (.lit 1)) && fL.S3.reg .r10 == some (.reg .r10) &&
    fL.S3.reg .r11 == some (.bin .add .W64 (.lit 8) (.reg .r11)) && fL.S3.reg .rsp == some (.ptr 0 0) &&
    kept4.all (fun q => fL.S3.reg q == some (.reg q)) && loadSym fL.S3.mem 5 0 8 == .load 4 0 8 &&
    writesWithin fL.S3 [(5, 0, 8)] && fL.S3.regions == [24, 168, 4, 24, 8, 8] &&
    fL.S4.reg .rsp == some (.ptr 0 24) && fL.S4.reg .rbx == some (.load 0 0 8) &&
    fL.S4.reg .r14 == some (.load 0 8 8) && kept4.all (fun q => fL.S4.reg q == some (.reg q)) &&
    loadSym fL.S4.mem 5 0 8 == .load 4 0 8 && writesWithin fL.S4 [(5, 0, 8)] &&
    fL.S4.regions == [24, 168, 4, 24, 8, 8]) = true := by decide +kernel

section
variable [Host]

def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- The pushes' slots, below RSP. -/
def Fk (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 16
def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def capsOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m)
def baseOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 8)
def wOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 16)
def lenOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 24)
def gvOf (m : MachineData) : BitVec 64 := word m.dmem (capsOf m)
def trOf (m : MachineData) : BitVec 64 := word m.dmem (capsOf m + BitVec.ofNat 64 8)
def bcOf (m : MachineData) : BitVec 64 := word m.dmem (trOf m + BitVec.ofNat 64 152)
def bcLenOf (m : MachineData) : BitVec 64 := word m.dmem (trOf m + BitVec.ofNat 64 160)
def gpOf (m : MachineData) : BitVec 64 := word m.dmem (gvOf m + BitVec.ofNat 64 8)
def gpLenOf (m : MachineData) : BitVec 64 := word m.dmem (gvOf m + BitVec.ofNat 64 16)
/-- `tr.bytecode_count[t]`, a `u32`. -/
def bcAt (m : MachineData) (t : Nat) : BitVec 64 := wordN m.dmem (bcOf m + BitVec.ofNat 64 (4 * t)) 4
/-- `gpow[tr.bytecode_count[t]]`. -/
def valAt (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (gpOf m + BitVec.ofNat 64 (8 * (bcAt m t).toNat))
/-- The slots of the range. -/
def outOf (m : MachineData) : BitVec 64 := baseOf m + BitVec.ofNat 64 (8 * sOf m)

/-- The precondition: chunks of width 1; the range within the slots and the counts, each count within `gpow`; every
region data memory, apart, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  w1 : wOf m = 1
  eL : eOf m ≤ (lenOf m).toNat
  eB : eOf m ≤ (bcLenOf m).toNat
  idx : ∀ t, sOf m ≤ t → t < eOf m → (bcAt m t).toNat < (gpLenOf m).toNat
  kLo : 16 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (Fk m) 24
  kNw : NoWrap (Fk m) 24
  cMap : Mapped m.dmem (clOf m) 32
  cNw : NoWrap (clOf m) 32
  pMap : Mapped m.dmem (capsOf m) 16
  pNw : NoWrap (capsOf m) 16
  tMap : Mapped m.dmem (trOf m) 168
  tNw : NoWrap (trOf m) 168
  gMap : Mapped m.dmem (gvOf m) 24
  gNw : NoWrap (gvOf m) 24
  bMap : Mapped m.dmem (bcOf m) (4 * (bcLenOf m).toNat)
  bNw : NoWrap (bcOf m) (4 * (bcLenOf m).toNat)
  qMap : Mapped m.dmem (gpOf m) (8 * (gpLenOf m).toNat)
  qNw : NoWrap (gpOf m) (8 * (gpLenOf m).toNat)
  oMap : Mapped m.dmem (outOf m) (8 * (eOf m - sOf m))
  oNw : NoWrap (outOf m) (8 * (eOf m - sOf m))
  kc : Apart (Fk m) 24 (clOf m) 32
  kp : Apart (Fk m) 24 (capsOf m) 16
  kt : Apart (Fk m) 24 (trOf m) 168
  kg : Apart (Fk m) 24 (gvOf m) 24
  kb : Apart (Fk m) 24 (bcOf m) (4 * (bcLenOf m).toNat)
  kq : Apart (Fk m) 24 (gpOf m) (8 * (gpLenOf m).toNat)
  ko : Apart (Fk m) 24 (outOf m) (8 * (eOf m - sOf m))
  cp : Apart (clOf m) 32 (capsOf m) 16
  ct : Apart (clOf m) 32 (trOf m) 168
  pt : Apart (capsOf m) 16 (trOf m) 168
  tg : Apart (trOf m) 168 (gvOf m) 24
  tb : Apart (trOf m) 168 (bcOf m) (4 * (bcLenOf m).toNat)
  tq : Apart (trOf m) 168 (gpOf m) (8 * (gpLenOf m).toNat)
  to : Apart (trOf m) 168 (outOf m) (8 * (eOf m - sOf m))
  gb : Apart (gvOf m) 24 (bcOf m) (4 * (bcLenOf m).toNat)
  gq : Apart (gvOf m) 24 (gpOf m) (8 * (gpLenOf m).toNat)
  go : Apart (gvOf m) 24 (outOf m) (8 * (eOf m - sOf m))
  bq : Apart (bcOf m) (4 * (bcLenOf m).toNat) (gpOf m) (8 * (gpLenOf m).toNat)
  bo : Apart (bcOf m) (4 * (bcLenOf m).toNat) (outOf m) (8 * (eOf m - sOf m))
  qo : Apart (gpOf m) (8 * (gpLenOf m).toNat) (outOf m) (8 * (eOf m - sOf m))

/-- The postcondition: each slot of the range holds `gpow` at its count; every byte but the range's slots and the
pushes' as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ t, sOf m ≤ t → t < eOf m → word m'.dmem (baseOf m + BitVec.ofNat 64 (8 * t)) = valAt m t) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) (8 * (eOf m - sOf m)) p ∨ InRange (Fk m) 16 p) ∧
    Saved m m'

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

omit [Host] in
theorem fk_add (m : MachineData) : Fk m + BitVec.ofNat 64 16 = rspOf m := BitVec.sub_add_cancel _ _

omit [Host] in
theorem fk_nat {m : MachineData} (hpre : Pre m) : (Fk m).toNat + 16 = (rspOf m).toNat := by
  have h := hpre.kLo
  unfold Fk
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The return address, 16 above the pushes' slots. -/
theorem ret_at {d : MachineData} {R : List (BitVec 64 × Nat)} {S : SState} {st : MachineState} {m : MachineData}
    (hm : Match (Env.ofMachine d R (fun _ => 0) 0) S st.data) (hr : R[0]? = some (Fk m, 24))
    (hmap : Mapped d.dmem (Fk m) 24) (hret : word d.dmem (Fk m + BitVec.ofNat 64 16) = word m.dmem (rspOf m))
    (hsp : S.reg .rsp = some (.ptr 0 24))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 16 8).eval (Env.ofMachine d R (fun _ => 0) 0))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 := by
  refine ⟨?_, ?_⟩
  · rw [hpc, show (Sym.load 0 16 8).eval (Env.ofMachine d R (fun _ => 0) 0) =
      (Env.ofMachine d R (fun _ => 0) 0).load 0 16 8 from rfl, load_eq hr hmap (by decide), hret]
    rfl
  · rw [show rspOf st.data = _ from hm.regs .rsp _ hsp]
    refine (eval_ptr (env := Env.ofMachine d R (fun _ => 0) 0) (sz := 24) hr 24).trans ?_
    rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- A byte of a range apart from another range is not in a part of it. -/
theorem notIn {a b : BitVec 64} {N n n' : Nat} (h : Apart a N b n') (ha : NoWrap a N) (hb : NoWrap b n') {o w j : Nat}
    (hn : n ≤ N) (hw : o + w ≤ n') (hj : j < w) : ¬InRange a n (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  unfold Apart NoWrap at *
  range_omega

omit [Host] in
/-- A range apart from another is apart from its parts. -/
theorem apR {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n') {o m : Nat}
    (hm : o + m ≤ n') (hn : 0 < n) (hp : 0 < m) : Apart a n (b + BitVec.ofNat 64 o) m := by
  have h' := h.shift ha hb (o := 0) (m := n) (o' := o) (m' := m) (by omega) hm hn hp
  rwa [BitVec.add_zero] at h'

/-- At the loop's head, slots `s..i` filled. -/
structure NHead (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 19)
  ge : sOf m ≤ i
  lt : i < eOf m
  rax : st.data.regs.get64 .rax = 1
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 8
  rcx : st.data.regs.get64 .rcx = trOf m
  rdx : st.data.regs.get64 .rdx = m.regs.get64 .rdx
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i
  r8 : st.data.regs.get64 .r8 = bcLenOf m
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 ((lenOf m).toNat - i)
  r10 : st.data.regs.get64 .r10 = gvOf m
  r11 : st.data.regs.get64 .r11 = baseOf m + BitVec.ofNat 64 (8 * i)
  rsp : rspOf st.data = Fk m
  sbx : word st.data.dmem (Fk m) = m.regs.get64 .rbx
  s14 : word st.data.dmem (Fk m + BitVec.ofNat 64 8) = m.regs.get64 .r14
  cs : ∀ r ∈ kept4, st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  done : ∀ t, sOf m ≤ t → t < i → word st.data.dmem (baseOf m + BitVec.ofNat 64 (8 * t)) = valAt m t
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (outOf m) (8 * (i - sOf m)) p ∨ InRange (Fk m) 16 p)
  kept : Kept m.dmem st.data.dmem

/-- Slot `i`'s environment. -/
abbrev EL (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(Fk m, 24), (trOf m, 168), (bcOf m + BitVec.ofNat 64 (4 * i), 4), (gvOf m, 24),
    (gpOf m + BitVec.ofNat 64 (8 * (bcAt m i).toNat), 8), (baseOf m + BitVec.ofNat 64 (8 * i), 8)] (fun _ => 0) 0

/-- The regions a turn reads keep their bytes. -/
structure Rd (m : MachineData) (d : DataMem) (i : Nat) : Prop where
  tr152 : word d (trOf m + BitVec.ofNat 64 152) = bcOf m
  gv8 : word d (gvOf m + BitVec.ofNat 64 8) = gpOf m
  gv16 : word d (gvOf m + BitVec.ofNat 64 16) = gpLenOf m
  bc : wordN d (bcOf m + BitVec.ofNat 64 (4 * i)) 4 = bcAt m i
  gp : word d (gpOf m + BitVec.ofNat 64 (8 * (bcAt m i).toNat)) = valAt m i
  ret : word d (Fk m + BitVec.ofNat 64 16) = word m.dmem (rspOf m)

omit [Host] in
theorem rd_of {m : MachineData} (hpre : Pre m) {i : Nat} (hge : sOf m ≤ i) (hlt : i < eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (fun p => InRange (outOf m) (8 * (i - sOf m)) p ∨ InRange (Fk m) 16 p)) :
    Rd m d i := by
  have hc := hpre.idx i hge hlt
  have eB := hpre.eB
  have hL : 8 * (i - sOf m) ≤ 8 * (eOf m - sOf m) := by omega
  refine ⟨hf.word fun j hj => not_or.mpr ⟨notIn hpre.to.symm hpre.oNw hpre.tNw hL (by decide) hj,
      notIn hpre.kt hpre.kNw hpre.tNw (by decide) (by decide) hj⟩,
    hf.word fun j hj => not_or.mpr ⟨notIn hpre.go.symm hpre.oNw hpre.gNw hL (by decide) hj,
      notIn hpre.kg hpre.kNw hpre.gNw (by decide) (by decide) hj⟩,
    hf.word fun j hj => not_or.mpr ⟨notIn hpre.go.symm hpre.oNw hpre.gNw hL (by decide) hj,
      notIn hpre.kg hpre.kNw hpre.gNw (by decide) (by decide) hj⟩,
    hf.wordN fun j hj => not_or.mpr ⟨notIn hpre.bo.symm hpre.oNw hpre.bNw hL (by omega) hj,
      notIn hpre.kb hpre.kNw hpre.bNw (by decide) (by omega) hj⟩,
    hf.word fun j hj => not_or.mpr ⟨notIn hpre.qo.symm hpre.oNw hpre.qNw hL (by omega) hj,
      notIn hpre.kq hpre.kNw hpre.qNw (by decide) (by omega) hj⟩,
    (hf.word fun j hj => not_or.mpr ⟨notIn hpre.ko.symm hpre.oNw hpre.kNw hL (by decide) hj, ?_⟩).trans
      (by rw [fk_add])⟩
  have k0 := hpre.kNw
  unfold NoWrap at k0
  range_omega

omit [Host] in
theorem fA_wf {m : MachineData} (hpre : Pre m) :
    (Env.ofMachine m [(Fk m, 24), (clOf m, 32), (capsOf m, 16), (trOf m, 168)] (fun _ => 0) 0).WF :=
  Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, ⟨hpre.pMap, hpre.pNw⟩, ⟨hpre.tMap, hpre.tNw⟩, trivial⟩
    (by simp [hpre.kc, hpre.kp, hpre.kt, hpre.cp, hpre.ct, hpre.pt])

omit [Host] in
theorem wf_EL {m : MachineData} (hpre : Pre m) {i : Nat} (hge : sOf m ≤ i) (hlt : i < eOf m) {d : MachineData}
    (hkd : Kept m.dmem d.dmem) : (EL m d i).WF := by
  have hc := hpre.idx i hge hlt
  have eB := hpre.eB
  have hout : baseOf m + BitVec.ofNat 64 (8 * i) = outOf m + BitVec.ofNat 64 (8 * (i - sOf m)) := by
    unfold outOf
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * sOf m + 8 * (i - sOf m) = 8 * i by omega]
  have a1 : Apart (Fk m) 24 (trOf m) 168 := hpre.kt
  have a2 : Apart (Fk m) 24 (bcOf m + BitVec.ofNat 64 (4 * i)) 4 :=
    apR hpre.kb hpre.kNw hpre.bNw (by omega) (by decide) (by decide)
  have a3 : Apart (Fk m) 24 (gvOf m) 24 := hpre.kg
  have a4 : Apart (Fk m) 24 (gpOf m + BitVec.ofNat 64 (8 * (bcAt m i).toNat)) 8 :=
    apR hpre.kq hpre.kNw hpre.qNw (by omega) (by decide) (by decide)
  have a5 : Apart (Fk m) 24 (baseOf m + BitVec.ofNat 64 (8 * i)) 8 := by
    rw [hout]; exact apR hpre.ko hpre.kNw hpre.oNw (by omega) (by decide) (by decide)
  have a6 : Apart (trOf m) 168 (bcOf m + BitVec.ofNat 64 (4 * i)) 4 :=
    apR hpre.tb hpre.tNw hpre.bNw (by omega) (by decide) (by decide)
  have a7 : Apart (trOf m) 168 (gvOf m) 24 := hpre.tg
  have a8 : Apart (trOf m) 168 (gpOf m + BitVec.ofNat 64 (8 * (bcAt m i).toNat)) 8 :=
    apR hpre.tq hpre.tNw hpre.qNw (by omega) (by decide) (by decide)
  have a9 : Apart (trOf m) 168 (baseOf m + BitVec.ofNat 64 (8 * i)) 8 := by
    rw [hout]; exact apR hpre.to hpre.tNw hpre.oNw (by omega) (by decide) (by decide)
  have a10 : Apart (bcOf m + BitVec.ofNat 64 (4 * i)) 4 (gvOf m) 24 :=
    (apR hpre.gb hpre.gNw hpre.bNw (by omega) (by decide) (by decide)).symm
  have a11 : Apart (bcOf m + BitVec.ofNat 64 (4 * i)) 4 (gpOf m + BitVec.ofNat 64 (8 * (bcAt m i).toNat)) 8 :=
    hpre.bq.shift hpre.bNw hpre.qNw (by omega) (by omega) (by decide) (by decide)
  have a12 : Apart (bcOf m + BitVec.ofNat 64 (4 * i)) 4 (baseOf m + BitVec.ofNat 64 (8 * i)) 8 := by
    rw [hout]; exact hpre.bo.shift hpre.bNw hpre.oNw (by omega) (by omega) (by decide) (by decide)
  have a13 : Apart (gvOf m) 24 (gpOf m + BitVec.ofNat 64 (8 * (bcAt m i).toNat)) 8 :=
    apR hpre.gq hpre.gNw hpre.qNw (by omega) (by decide) (by decide)
  have a14 : Apart (gvOf m) 24 (baseOf m + BitVec.ofNat 64 (8 * i)) 8 := by
    rw [hout]; exact apR hpre.go hpre.gNw hpre.oNw (by omega) (by decide) (by decide)
  have a15 : Apart (gpOf m + BitVec.ofNat 64 (8 * (bcAt m i).toNat)) 8 (baseOf m + BitVec.ofNat 64 (8 * i)) 8 := by
    rw [hout]; exact hpre.qo.shift hpre.qNw hpre.oNw (by omega) (by omega) (by decide) (by decide)
  have hm0 := hpre.kMap.of_kept hkd
  have hm1 := hpre.tMap.of_kept hkd
  have hm2 := (hpre.bMap.shift (o := 4 * i) (n' := 4) (by omega)).of_kept hkd
  have hm3 := hpre.gMap.of_kept hkd
  have hm4 := (hpre.qMap.shift (o := 8 * (bcAt m i).toNat) (n' := 8) (by omega)).of_kept hkd
  have hm5 := hout ▸ (hpre.oMap.shift (o := 8 * (i - sOf m)) (n' := 8) (by omega)).of_kept hkd
  exact Env.wf_of ⟨⟨hm0, hpre.kNw⟩, ⟨hm1, hpre.tNw⟩, ⟨hm2, hpre.bNw.shift (by omega) (by omega)⟩, ⟨hm3, hpre.gNw⟩,
    ⟨hm4, hpre.qNw.shift (by omega) (by omega)⟩, ⟨hm5, hout ▸ hpre.oNw.shift (by omega) (by omega)⟩, trivial⟩
    (by simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15])

theorem match_EL {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hH : NHead k m i st)
    (hR : Rd m st.data.dmem i) : Match (EL m st.data i) FL st.data := by
  have hc := hpre.idx i hH.ge hH.lt
  have b0 := hpre.bNw; have q0 := hpre.qNw; have eB := hpre.eB; have hlt := hH.lt
  unfold NoWrap at b0 q0
  have h0 : Match (EL m st.data i) (init [24, 168, 4, 24, 8, 8] [(.rsp, .ptr 0 0), (.rax, .lit 1), (.rdi, .lit 8)])
      st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans ((eval_ptr rfl 0).trans
      (BitVec.add_zero _)).symm, hH.rax, hH.rdi, trivial⟩ trivial trivial trivial
  have hl4 : (EL m st.data i).load 2 0 4 = bcAt m i := by
    rw [load_eqN (r := 2) rfl ((hpre.bMap.shift (by omega)).of_kept hH.kept) (by decide), BitVec.add_zero, hR.bc]
  refine ((((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_
  · rw [Env.base_eq (b := trOf m) (n := 168) rfl]
    exact hH.rcx.trans (BitVec.add_zero _).symm
  · rw [Env.base_eq (b := gvOf m) (n := 24) rfl]
    exact hH.r10.trans (BitVec.add_zero _).symm
  · rw [Env.base_eq (b := baseOf m + BitVec.ofNat 64 (8 * i)) (n := 8) rfl]
    exact hH.r11.trans (BitVec.add_zero _).symm
  · show BinOp.apply .add .W64 ((EL m st.data i).load 1 152 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi)
      (BitVec.ofNat 64 4)) = _
    rw [load_eq (r := 1) rfl (hpre.tMap.of_kept hH.kept) (by decide), hR.tr152, hH.rsi,
      Env.base_eq (b := bcOf m + BitVec.ofNat 64 (4 * i)) (n := 4) rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
    omega
  · show BinOp.apply .add .W64 ((EL m st.data i).load 3 8 8) (BinOp.apply .mul .W64 ((EL m st.data i).load 2 0 4)
      (BitVec.ofNat 64 8)) = _
    rw [load_eq (r := 3) rfl (hpre.gMap.of_kept hH.kept) (by decide), hR.gv8, hl4,
      Env.base_eq (b := gpOf m + BitVec.ofNat 64 (8 * (bcAt m i).toNat)) (n := 8) rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
    omega

/-- **A slot**: `gpow` at count `i` into slot `i`; the head with `i + 1`, or the return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : NHead k m i st) : Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ NHead k m (i + 1) st') st := by
  have hge := hH.ge
  have hlt := hH.lt
  have hc := hpre.idx i hge hlt
  have eB := hpre.eB; have eL := hpre.eL
  have o0 := hpre.oNw; have k0 := hpre.kNw; have ko := hpre.ko
  unfold NoWrap at o0 k0
  unfold Apart at ko
  have hk := fk_nat hpre
  have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hR := rd_of hpre hge hlt hH.frame
  have hwf := wf_EL hpre hge hlt hH.kept
  have hm := match_EL hpre hH hR
  let E := EL m st.data i
  have hout : baseOf m + BitVec.ofNat 64 (8 * i) = outOf m + BitVec.ofNat 64 (8 * (i - sOf m)) := by
    unfold outOf
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * sOf m + 8 * (i - sOf m) = 8 * i by omega]
  have hnwW : NoWrap (baseOf m + BitVec.ofNat 64 (8 * i)) 8 := hout ▸ hpre.oNw.shift (by omega) (by omega)
  have hok := fL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax3, hcx3⟩, hdx3⟩, hsi3⟩, hdi3⟩, h83⟩, h93⟩, h103⟩, h113⟩, hsp3⟩, hcs3⟩, hw3⟩,
    hww3⟩, hr3⟩, hsp4⟩, hbx4⟩, h144⟩, hcs4⟩, hw4⟩, hww4⟩, hr4⟩ := hok
  have hgl : (Sym.load 3 16 8).eval E = gpLenOf m :=
    (load_eq (r := 3) rfl (hpre.gMap.of_kept hH.kept) (by decide)).trans hR.gv16
  have hbc : (Sym.load 2 0 4).eval E = bcAt m i := by
    show E.load 2 0 4 = _
    have b0 := hpre.bNw
    unfold NoWrap at b0
    rw [load_eqN (r := 2) rfl ((hpre.bMap.shift (by omega)).of_kept hH.kept) (by decide), BitVec.add_zero, hR.bc]
  -- What the slot's write leaves.
  have after : ∀ (S : SState) (st' : MachineState), Match E S st'.data → loadSym S.mem 5 0 8 = .load 4 0 8 →
      writesWithin S [(5, 0, 8)] = true → S.regions = [24, 168, 4, 24, 8, 8] →
      (∀ t, sOf m ≤ t → t < i + 1 → word st'.data.dmem (baseOf m + BitVec.ofNat 64 (8 * t)) = valAt m t) ∧
      SameOutside m.dmem st'.data.dmem
        (fun p => InRange (outOf m) (8 * (i + 1 - sOf m)) p ∨ InRange (Fk m) 16 p) ∧
      SameOutside st.data.dmem st'.data.dmem (InRange (baseOf m + BitVec.ofNat 64 (8 * i)) 8) ∧
      Kept m.dmem st'.data.dmem := by
    intro S st' hm' hw hww hr
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (baseOf m + BitVec.ofNat 64 (8 * i)) 8) := by
      have h := hm'.sameOutside_range hwf hww (r := 5) (sz := 8) (lo := 0) (hi := 8) rfl hnwW (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hnw' : NoWrap (outOf m) (8 * (i + 1 - sOf m)) := by
      unfold NoWrap
      omega
    refine ⟨fun t h1 h2 => ?_, (hH.frame.trans hf).mono fun q h => ?_, hf, hH.kept.trans (hm'.kept hwf)⟩
    · rcases Nat.lt_or_ge t i with h | h
      · have e : baseOf m + BitVec.ofNat 64 (8 * t) = outOf m + BitVec.ofNat 64 (8 * (t - sOf m)) := by
          unfold outOf
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * sOf m + 8 * (t - sOf m) = 8 * t by omega]
        rw [e, hf.word fun j hj => by rw [hout]; range_omega, ← e]
        exact hH.done t h1 h
      · obtain rfl : t = i := by omega
        rw [show baseOf m + BitVec.ofNat 64 (8 * t) = baseOf m + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 0 by
          rw [BitVec.add_zero], hm'.word hwf (r := 5) (sz := 8) (by rw [hr]; rfl) rfl (by decide), hw]
        show E.load 4 0 8 = _
        have q0 := hpre.qNw
        unfold NoWrap at q0
        rw [load_eq (r := 4) rfl ((hpre.qMap.shift (by omega)).of_kept hH.kept) (by decide), BitVec.add_zero, hR.gp]
    · rcases h with (h | h) | h
      · exact .inl (h.mono (by omega))
      · exact .inr h
      · rw [hout] at h
        exact .inl (h.widen (by omega) hnw' (by decide))
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.reg .rsi) (.lit 1)))).eval E =
      b → (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [← hb, show E.regs .rdx = _ from hH.rdx, show E.regs .rsi = _ from hH.rsi, ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    unfold eOf
    constructor
    · intro h h'
      exact h (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Width.bits]; omega)]; exact h'.symm))
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold eOf at hl hlt; simp only [Width.bits]; omega)] at this
      exact this.symm
  have hcs : ∀ (S : SState) (st' : MachineState), Match E S st'.data → kept4.all (fun q => S.reg q == some (.reg q)) →
      ∀ r ∈ kept4, st'.data.regs.get64 r = m.regs.get64 r := fun S st' hm' hk4 r hr =>
    (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk4 r hr))).trans (hH.cs r hr)
  refine walk_then hp fL hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_,
    fun _ ⟨_, hc2, _⟩ => ?_, fun st' ⟨hm', hc3, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc4, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- Past the counts: impossible.
    exfalso
    have h : CmpOp.apply .eq .W64 (st.data.regs.get64 .r8) (st.data.regs.get64 .rsi) = true := hc0.1
    simp only [CmpOp.apply, low_W64, beq_iff_eq, hH.r8, hH.rsi] at h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at h'
    omega
  · -- A count past `gpow`: impossible.
    exfalso
    have h : ((SBool.cmp .ult .W64 (.load 3 16 8) (.load 2 0 4)).or
      (SBool.cmp .eq .W64 (.load 3 16 8) (.load 2 0 4))).eval E = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hgl, hbc, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with h | h
    · omega
    · rw [h] at hc
      omega
  · -- An empty slot: impossible.
    exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (if (SBool.cmp .ult .W64 (.lit 1) (.reg .r9)).eval E then BitVec.ofNat 64 1 else st.data.regs.get64 .r9)
      (if (SBool.cmp .ult .W64 (.lit 1) (.reg .r9)).eval E then BitVec.ofNat 64 1 else st.data.regs.get64 .r9))
      (BitVec.ofNat 64 0) = true := hc2.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    split at h
    · exact absurd h (by decide)
    · rw [hH.r9] at h
      have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (lenOf m).isLt; omega)] at h'
      omega
  · -- The next slot.
    have hn := (hcond _ hc3.1).mp rfl
    obtain ⟨hdone, hframe, hf, hkept⟩ := after _ st' hm' hw3 hww3 hr3
    have hstk : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (Fk m + BitVec.ofNat 64 o) =
        word st.data.dmem (Fk m + BitVec.ofNat 64 o) := fun o ho => hf.word fun j hj => by rw [hout]; range_omega
    refine ⟨hpc', by omega, by omega, (hm'.regs .rax _ hax3).trans rfl, (hm'.regs .rdi _ hdi3).trans rfl,
      (hm'.regs .rcx _ hcx3).trans hH.rcx, (hm'.regs .rdx _ hdx3).trans hH.rdx, ?_, (hm'.regs .r8 _ h83).trans hH.r8,
      ?_, (hm'.regs .r10 _ h103).trans hH.r10, ?_,
      (hm'.regs .rsp _ hsp3).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      by rw [show Fk m = Fk m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hstk 0 (by decide),
        BitVec.add_zero]; exact hH.sbx, (hstk 8 (by decide)).trans hH.s14, hcs _ st' hm' hcs3,
      hm'.df.trans hH.df, hdone, hframe, hkept⟩
    · rw [hm'.regs .rsi _ hsi3]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rsi, ← BitVec.ofNat_add]
    · rw [hm'.regs .r9 _ h93]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.r9]
      apply BitVec.eq_of_toNat_eq
      have := (lenOf m).isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [hm'.regs .r11 _ h113]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .r11) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.r11, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * i + 8 = 8 * (i + 1) by omega]
  · -- The return.
    have hn : i + 1 = eOf m := by
      have := hcond _ hc4.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hdone, hframe, hf, hkept⟩ := after _ st' hm' hw4 hww4 hr4
    obtain ⟨hpcR, hspR⟩ := ret_at (m := m) hm' rfl (hpre.kMap.of_kept hH.kept) hR.ret hsp4 hpc'
    refine ⟨hpcR, hspR, fun t h1 h2 => hdone t h1 (by omega), by rw [← hn]; exact hframe, fun r hr => ?_, hkept,
      hm'.df.trans hH.df⟩
    have hcases : r = .rbx ∨ r = .r14 ∨ r ∈ kept4 := by cases r <;> simp_all [calleeSaved, kept4]
    rcases hcases with rfl | rfl | hmem
    · rw [hm'.regs .rbx _ hbx4]
      show E.load 0 0 8 = _
      rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hH.kept) (by decide), BitVec.add_zero]
      exact hH.sbx
    · rw [hm'.regs .r14 _ h144]
      show E.load 0 8 8 = _
      rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hH.kept) (by decide)]
      exact hH.s14
    · exact hcs _ st' hm' hcs4 r hmem

/-- **The contract**: placed anywhere, the task writes `gpow` at each count into its slot. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hk := fk_nat hpre
  let E := Env.ofMachine m [(Fk m, 24), (clOf m, 32), (capsOf m, 16), (trOf m, 168)] (fun _ => 0) 0
  have hwf : E.WF := fA_wf hpre
  have hl1 : ∀ o, o + 8 ≤ 32 → E.load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl hpre.cMap ho
  have hl2 : ∀ o, o + 8 ≤ 16 → E.load 2 o 8 = word m.dmem (capsOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 2) rfl hpre.pMap ho
  have hl3 : ∀ o, o + 8 ≤ 168 → E.load 3 o 8 = word m.dmem (trOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 3) rfl hpre.tMap ho
  have hm : Match E F0 m := by
    have h0 : Match E (init [24, 32, 16, 168] [(.rsp, .ptr 0 16), (.rdi, .ptr 1 0)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 16).trans (fk_add m)).symm,
        ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show E.load 1 0 8 = E.base 2 + BitVec.ofInt 64 0
      rw [hl1 0 (by decide), Env.base_eq (b := capsOf m) (n := 16) rfl, BitVec.add_zero]
      exact (BitVec.add_zero _).symm
    · show E.load 2 8 8 = E.base 3 + BitVec.ofInt 64 0
      rw [hl2 8 (by decide), Env.base_eq (b := trOf m) (n := 168) rfl]
      exact (BitVec.add_zero _).symm
  have hok := fA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hww0⟩, hr0⟩, hax⟩, hcx⟩, hdx⟩, hsi⟩, hdi⟩, h8⟩, h9⟩, h10⟩, h11⟩, hsp1⟩,
    hk4⟩, hwbx⟩, hw14⟩, hww1⟩, hr1⟩ := hok
  have hw : E.load 1 16 8 = BitVec.ofNat 64 1 := (hl1 16 (by decide)).trans hpre.w1
  have hstack : ∀ (S : SState) (st' : MachineState), Match E S st'.data → writesWithin S [(0, 0, 16)] = true →
      S.regions = [24, 32, 16, 168] → SameOutside m.dmem st'.data.dmem (InRange (Fk m) 16) := by
    intro S st' hm' hww hr
    have k0 := hpre.kNw
    unfold NoWrap at k0
    have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 24) (lo := 0) (hi := 16) rfl
      (by unfold NoWrap; omega) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp fA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- An empty range.
    have hes := (hcond _ hc.1).mp rfl
    have hf := hstack _ st' hm' hww0 hr0
    have hret : word m.dmem (Fk m + BitVec.ofNat 64 16) = word m.dmem (rspOf m) := by rw [fk_add]
    obtain ⟨hpcR, hspR⟩ := ret_at (m := m) hm' rfl hpre.kMap hret hsp0 hpc'
    exact ⟨hpcR, hspR, fun t h1 h2 => absurd h2 (by omega), hf.mono fun _ h => .inr h, hm'.calleeSaved hcs0,
      hm'.kept hwf, hm'.df⟩
  · -- The slots.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have eB := hpre.eB; have eL := hpre.eL
    have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    have hf := hstack _ st' hm' hww1 hr1
    have hsi' : m.regs.get64 .rsi = BitVec.ofNat 64 (sOf m) :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)
    have hwd : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (Fk m + BitVec.ofNat 64 o) =
        (loadSym fA.S1.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 24) (by rw [hr1]; rfl) rfl
          (by omega)
    have h0 : NHead k m (sOf m) st' := by
      refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rax _ hax).trans hw, ?_, (hm'.regs .rcx _ hcx).trans
        ((hl2 8 (by decide)).trans rfl), hm'.regs .rdx _ hdx, (hm'.regs .rsi _ hsi).trans hsi', ?_, ?_,
        (hm'.regs .r10 _ h10).trans ((hl2 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)), ?_,
        (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ?_, ?_,
        fun r hr => hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk4 r hr)), hm'.df,
        fun t h1 h2 => absurd h2 (by omega), hf.mono fun _ h => .inr h, hm'.kept hwf⟩
      · rw [hm'.regs .rdi _ hdi]
        show BinOp.apply .mul .W64 (E.load 1 16 8) (BitVec.ofNat 64 8) = _
        rw [hw]
        rfl
      · rw [hm'.regs .r8 _ h8]
        show (if ((SBool.cmp .ult .W64 (.load 3 160 8) (.reg .rsi)).or
          (SBool.cmp .eq .W64 (.load 3 160 8) (.reg .rsi))).eval E then m.regs.get64 .rsi else E.load 3 160 8) = _
        have h160 : E.load 3 160 8 = bcLenOf m := hl3 160 (by decide)
        simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, show (Sym.load 3 160 8).eval E = _ from h160,
          show (Sym.reg .rsi).eval E = m.regs.get64 .rsi from rfl, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        have hne : ¬((bcLenOf m).toNat < (m.regs.get64 .rsi).toNat ∨ bcLenOf m = m.regs.get64 .rsi) := by
          rintro (h | h)
          · unfold sOf at hlt; omega
          · rw [h] at eB; unfold sOf at hlt; omega
        simp only [hne, ↓reduceIte, h160]
      · rw [hm'.regs .r9 _ h9]
        show BinOp.apply .sub .W64 (E.load 1 24 8) (BinOp.apply .mul .W64 (E.load 1 16 8) (m.regs.get64 .rsi)) = _
        rw [hw, hl1 24 (by decide), hsi']
        simp only [BinOp.apply, low_W64, ext_W64]
        apply BitVec.eq_of_toNat_eq
        have := (lenOf m).isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
        unfold lenOf at eL this ⊢
        omega
      · rw [hm'.regs .r11 _ h11]
        show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (E.load 1 16 8)
          (m.regs.get64 .rsi)) (BitVec.ofNat 64 8)) = _
        rw [hw, hl1 8 (by decide), hsi']
        simp only [BinOp.apply, low_W64, ext_W64]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
        unfold baseOf
        omega
      · rw [show Fk m = Fk m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hwd 0 (by decide), hwbx]
        rfl
      · rw [hwd 8 (by decide), hw14]
        rfl
    exact Sym.loop (Q := Ret m) (fun n st => ∃ i, n = eOf m - i ∧ NHead k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (turn hp hpre st hH) fun st' h =>
        h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, h0⟩

end

end

end X86.Pilot.FillCounts
