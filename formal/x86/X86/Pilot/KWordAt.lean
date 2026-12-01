module

public import X86.Pilot.WordAt
public import X86.Pilot.GrowAmortized
public import X86.Code.F.Execute_k_word_at_8244f796
public meta import X86.Code.F.Execute_k_word_at_8244f796
public meta import X86.Sym

/-!
# Pilot: `cpu::execute::k_word_at`, a frame's word that must lie in `K`

`k_word_at(m, fp, offset, what) = in_k(what, word_at(m, fp, offset)?)` (`crates/stable_prover/lean_vm_core/src/cpu/
execute.rs`): `word_at`'s `Err` passed on; its word `lo + hi y` gives `Ok(lo)` when `hi = 0`, else
`Err(fault(Fault::NotInK { what, value }))`. The memory comes split (RDI, RSI), `fp` and `offset` in EDX and ECX,
`what` in R8 and R9; the `Result<F64, Box<Fault>>` returns in RAX (the tag) and RDX. A walk to `word_at`, a walk to
the returns or to `fault`, a walk back from `fault`.
-/

namespace X86.Pilot.KWordAt

open X86.Sym X86.Code.F.Execute_k_word_at_8244f796 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

/-- The frame from the callee's return address up (region 0): that slot, the result or the fault, the pushes, the
return address. -/
def SA : SState := init [104] [(.rsp, .ptr 0 96)]
/-- Back from `word_at`. -/
def SB : SState := init [104] [(.rsp, .ptr 0 8), (.r15, .ptr 0 16)]
/-- Back from `fault`. -/
def SC : SState := init [104] [(.rsp, .ptr 0 8)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 14 SB
sym_walk wC := run code jumps [] 30 SC

def kept3 : List Reg64 := [.rbp, .r12, .r13]
def t32 (q : Reg64) : Sym := .un .trunc .W32 (.reg q)
def waL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7execute7word_at"

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 0 16) && wA.S0.reg .rsp == some (.ptr 0 0) &&
    wA.S0.reg .rsi == some (.reg .rdi) && wA.S0.reg .rdx == some (.reg .rsi) && wA.S0.reg .rcx == some (t32 .rdx) &&
    wA.S0.reg .r8 == some (t32 .rcx) && wA.S0.reg .rbx == some (.reg .r9) && wA.S0.reg .r14 == some (.reg .r8) &&
    wA.S0.reg .r15 == some (.ptr 0 16) && kept3.all (fun q => wA.S0.reg q == some (.reg q)) &&
    loadSym wA.S0.mem 0 72 8 == .reg .rbx && loadSym wA.S0.mem 0 80 8 == .reg .r14 &&
    loadSym wA.S0.mem 0 88 8 == .reg .r15 && loadSym wA.S0.mem 0 96 8 == .load 0 96 8 &&
    writesWithin wA.S0 [(0, 0, 8), (0, 72, 96)] && wA.S0.regions == [104]) = true := by decide +kernel

theorem wB_ok0 : (wB.S0.reg .rsp == some (.ptr 0 104) && popsOk wB.S0 0 [(.rbx, 72), (.r14, 80), (.r15, 88)] &&
    wB.S0.reg .rax == some (.lit 0) && wB.S0.reg .rdx == some (.load 0 24 8) && writesWithin wB.S0 [] &&
    wB.S0.regions == [104]) = true := by decide +kernel

theorem wB_ok1 : (wB.S1.reg .rdi == some (.ptr 0 16) && wB.S1.reg .rsp == some (.ptr 0 0) &&
    kept3.all (fun q => wB.S1.reg q == some (.reg q)) && loadSym wB.S1.mem 0 16 4 == .lit 2 &&
    loadSym wB.S1.mem 0 24 8 == .load 0 24 8 && loadSym wB.S1.mem 0 32 8 == .load 0 32 8 &&
    loadSym wB.S1.mem 0 40 8 == .reg .r14 && loadSym wB.S1.mem 0 48 8 == .reg .rbx &&
    writesWithin wB.S1 [(0, 0, 56)] && wB.S1.regions == [104]) = true := by decide +kernel

theorem wB_ok2 : (wB.S2.reg .rsp == some (.ptr 0 104) && popsOk wB.S2 0 [(.rbx, 72), (.r14, 80), (.r15, 88)] &&
    wB.S2.reg .rax == some (.lit 1) && wB.S2.reg .rdx == some (.load 0 24 8) && writesWithin wB.S2 [] &&
    wB.S2.regions == [104]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 104) && popsOk wC.S0 0 [(.rbx, 72), (.r14, 80), (.r15, 88)] &&
    wC.S0.reg .rax == some (.lit 1) && wC.S0.reg .rdx == some (.reg .rax) && writesWithin wC.S0 [] &&
    wC.S0.regions == [104]) = true := by decide +kernel

theorem tag_eval [Labels] {E : Env} {v : Nat} (hv : v < 2) (h : (Sym.load 0 16 4).eval E = BitVec.ofNat 64 v) :
    (SBool.not (SBool.cmp .eq .W32 (Sym.load 0 16 4) (.lit 1))).eval E = decide (v ≠ 1) := by
  show (!(CmpOp.apply .eq .W32 ((Sym.load 0 16 4).eval E) (BitVec.ofNat 64 1))) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

theorem hi_true [Labels] {E : Env} {x : BitVec 64} (h : (Sym.load 0 32 8).eval E = x)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (Sym.load 0 32 8) (Sym.load 0 32 8)) (.lit 0)).eval E = true) :
    x = 0 := by
  have h' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 0 32 8).eval E) ((Sym.load 0 32 8).eval E))
    (BitVec.ofNat 64 0) = true := hc
  rw [h] at h'
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h'
  exact h'

theorem hi_false [Labels] {E : Env} {x : BitVec 64} (h : (Sym.load 0 32 8).eval E = x)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (Sym.load 0 32 8) (Sym.load 0 32 8)) (.lit 0)).eval E = false) :
    x ≠ 0 := by
  intro hx
  have h' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 0 32 8).eval E) ((Sym.load 0 32 8).eval E))
    (BitVec.ofNat 64 0) = false := hc
  rw [h, hx] at h'
  exact absurd h' (by decide)

section
variable [AllocModel]

/-- `fp + offset` as `u64`. -/
def cK (m : MachineData) : Nat := (reg m .rdx).toNat % 2 ^ 32 + (reg m .rcx).toNat % 2 ^ 32
def segK (m : MachineData) : Nat := cK m % 2 ^ 32 / 2 ^ 16
def offK (m : MachineData) : Nat := cK m % 2 ^ 16
def pageK (m : MachineData) : BitVec 64 := reg m .rdi + BitVec.ofNat 64 (24 * segK m)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(72, reg m .rbx), (80, reg m .r14), (88, reg m .r15), (96, word m.dmem (rspOf m))]

theorem nats {m : MachineData} (hs : Stk 192 m) :
    (R 96 m).toNat = (rspOf m).toNat - 96 ∧ (W 192 m).toNat = (rspOf m).toNat - (stack + 192) ∧
      stack + 192 ≤ (rspOf m).toNat ∧ (W 192 m).toNat + (stack + 200) ≤ 2 ^ 64 := by
  have := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  exact ⟨toNat_below (by omega), toNat_below (by omega), this, w⟩

theorem frame_ok {m : MachineData} (hs : Stk 192 m) : Mapped m.dmem (R 96 m) 104 ∧ NoWrap (R 96 m) 104 := by
  obtain ⟨hB, hW, h0, w⟩ := nats hs
  exact part_ok hs.wMap hs.wNw (Kept.refl _) (by omega) (by omega)

theorem nat16 {m : MachineData} (hs : Stk 192 m) : (R 96 m + BitVec.ofNat 64 16).toNat = (rspOf m).toNat - 80 := by
  obtain ⟨hB, hW, h0, w⟩ := nats hs
  rw [frame_nat (frame_ok hs).2 (o := 16) (by decide), hB]
  omega

/-- A byte of the frame is a byte of the stack below the return address. -/
theorem inW {m : MachineData} (hs : Stk 192 m) {o n : Nat} (h : o + n ≤ 96) {q : BitVec 64}
    (hq : InRange (R 96 m + BitVec.ofNat 64 o) n q) : InRange (W 192 m) (stack + 192) q := by
  obtain ⟨hB, hW, h0, w⟩ := nats hs
  have e := frame_nat (frame_ok hs).2 (o := o) (by omega)
  rw [inRange_iff (by omega)] at hq
  rw [inRange_iff (by omega)]
  omega

theorem inW0 {m : MachineData} (hs : Stk 192 m) {q : BitVec 64} (hq : InRange (R 96 m) 96 q) :
    InRange (W 192 m) (stack + 192) q :=
  inW hs (o := 0) (n := 96) (by decide) (by rwa [BitVec.add_zero])

/-- A caller's word, as a number. -/
theorem wnat {m : MachineData} (hs : Stk 192 m) {p : Nat × BitVec 64} (hp : p ∈ ws m) {j : Nat} (hj : j < 8) :
    (R 96 m + BitVec.ofNat 64 (p.1 + j)).toNat = (rspOf m).toNat - 96 + p.1 + j ∧ 72 ≤ p.1 ∧ p.1 ≤ 96 := by
  have ho : 72 ≤ p.1 ∧ p.1 ≤ 96 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨hR, -, h0, -⟩ := nats hs
  rw [frame_nat (frame_ok hs).2 (o := p.1 + j) (by omega), hR]
  exact ⟨by omega, ho⟩

/-- The registry misses the stack below the return address. -/
theorem base_out {m : MachineData} (hs : Stk 192 m) : ∀ i < size, ¬InRange (W 192 m) (stack + 192)
    (base + BitVec.ofNat 64 i) := fun _ hi =>
  not_inRange_of_apart (hs.wG.mono (by omega) (Nat.le_refl _)).symm base_nw (hs.wNw.mono (by omega)) hi

theorem w96 {m d : MachineData} (hs : Stk 192 m) (hsp : rspOf d = R 96 m) : W 96 d = W 192 m := by
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  unfold W
  rw [hsp]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_below (by omega), toNat_below (by omega), hR]
  omega

omit [AllocModel] in
theorem cOf_eq {m d : MachineData} (hcx : reg d .rcx = UnOp.apply .trunc .W32 (reg m .rdx))
    (h8 : reg d .r8 = UnOp.apply .trunc .W32 (reg m .rcx)) : WordAt.cOf d = cK m := by
  unfold WordAt.cOf cK
  rw [hcx, h8]
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

/-- A fresh block of 56 bytes at `b` whose tag is `t`, in the registry; every byte outside it, the registry and the
stack below the return address as at the entry. -/
def BoxAt (m d : MachineData) (b : BitVec 64) (t : Nat) : Prop :=
  b ≠ 0 ∧ b.toNat % 16 = 0 ∧ Fresh m.dmem d.dmem b 56 ∧ Adds m.dmem d.dmem b 56 ∧
    wordN d.dmem b 4 = BitVec.ofNat 64 t ∧
    SameOutside m.dmem d.dmem (fun q => InRange b 56 q ∨ InRange base size q ∨ InRange (W 192 m) (stack + 192) q)

theorem BoxAt.keep {m d d' : MachineData} {b : BitVec 64} {t : Nat} (h : BoxAt m d b t)
    (hf : SameOutside d.dmem d'.dmem (fun _ => False)) (hk : Kept d.dmem d'.dmem) : BoxAt m d' b t := by
  obtain ⟨h0, h16, hF, hA, h4, hfr⟩ := h
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf fun _ _ h => h
  refine ⟨h0, h16, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩,
    ⟨by rw [hl]; exact hA.1, fun q hq => (hl q).trans (hA.2 q hq), hA.3⟩, ?_, (hfr.trans hf).mono fun q h => ?_⟩
  · rw [hf.wordN fun _ _ h => h]
    exact h4
  · rcases h with h | h
    · exact h
    · exact h.elim

/-- Bytes the block took over were not data memory before. -/
theorem fresh_of {d0 d d' : DataMem} {b : BitVec 64} (hk : Kept d0 d) (hF : Fresh d d' b 56) : Fresh d0 d' b 56 := by
  refine ⟨hF.1, fun i hi => ?_, hF.2.2.1, hF.2.2.2⟩
  rcases hmq : d0.get? (b + BitVec.ofNat 64 i) with _ | x
  · rfl
  · have := hk _ (by rw [hmq]; rfl)
    rw [hF.2.1 i hi] at this
    exact absurd this (by decide)

omit [AllocModel] in
/-- Two words over a copy's bytes. -/
theorem word_copy {d1 d3 : DataMem} {b B : BitVec 64} {s o : Nat} (hm : Mapped d1 (B + BitVec.ofNat 64 (s + o)) 8)
    (h : ∀ i < 56, d3.get? (b + BitVec.ofNat 64 i) = d1.get? (B + BitVec.ofNat 64 (s + i))) (ho : o + 8 ≤ 56) :
    word d3 (b + BitVec.ofNat 64 o) = word d1 (B + BitVec.ofNat 64 (s + o)) := by
  unfold word
  rw [WordAt.loadInt_shift hm fun i hi => ?_]
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  exact h (o + i) (by omega)

omit [AllocModel] in
theorem wordN_copy {d1 d3 : DataMem} {b B : BitVec 64} {s : Nat} (hm : Mapped d1 (B + BitVec.ofNat 64 s) 4)
    (h : ∀ i < 56, d3.get? (b + BitVec.ofNat 64 i) = d1.get? (B + BitVec.ofNat 64 (s + i))) :
    wordN d3 b 4 = wordN d1 (B + BitVec.ofNat 64 s) 4 := by
  unfold wordN
  rw [WordAt.loadInt_shift hm fun i hi => ?_]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h i (by omega)

omit [AllocModel] in
/-- The exit's callee-saved registers: the popped from the frame, the others kept since the entry. -/
theorem exit_regs {m d : MachineData} {B : BitVec 64} (hcf : CallFrame m B (ws m) d)
    (hk : ∀ q ∈ kept3, reg d q = reg m q) :
    (∀ p ∈ [((.rbx : Reg64), 72), (.r14, 80), (.r15, 88)], p.2 + 8 ≤ 104 ∧
      word d.dmem (B + BitVec.ofNat 64 p.2) = reg m p.1) ∧
      ∀ q, calleeSaved q = true → q ∉ [((.rbx : Reg64), 72), (.r14, 80), (.r15, 88)].map Prod.fst →
        reg d q = reg m q := by
  refine ⟨fun p hp => ?_, fun q hq hn => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hn
    · exact hk _ (by simp [kept3])
    · exact hk _ (by simp [kept3])
    · exact hk _ (by simp [kept3])
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn

section
variable [XHostV]

/-- Cell `c`'s address: in its page, or the unwritten cell. -/
def srcK (m : MachineData) : BitVec 64 :=
  if segK m < (reg m .rsi).toNat then word m.dmem (pageK m + BitVec.ofNat 64 8) + BitVec.ofNat 64 (24 * offK m)
  else MemCell.lab

/-- The cell's word, `lo + hi y`. -/
def lo (m : MachineData) : BitVec 64 := word m.dmem (srcK m)
def hi (m : MachineData) : BitVec 64 := word m.dmem (srcK m + BitVec.ofNat 64 8)

/-- What `Mem::cell` needs of cell `c` (`WordAt.CellPre` at the call), apart from the stack. -/
structure CellK (m : MachineData) : Prop where
  lab32 : MemCell.lab.toNat + 24 ≤ 2 ^ 32
  page : segK m < (reg m .rsi).toNat → Mapped m.dmem (pageK m) 24 ∧ NoWrap (pageK m) 24 ∧
    Apart (pageK m) 24 (W 192 m) (stack + 200) ∧ offK m < (word m.dmem (pageK m + BitVec.ofNat 64 16)).toNat
  sMap : Mapped m.dmem (srcK m) 24
  sNw : NoWrap (srcK m) 24
  sW : Apart (srcK m) 24 (W 192 m) (stack + 200)

/-- The precondition: the stack the frame, `word_at`, `fault` and `malloc` use (`Stk 192`); for a cell in range,
what `Mem::cell` needs. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 192 m
  cell : cK m < 2 ^ 28 → CellK m

/-- The box, RDX. -/
def Boxed (m m' : MachineData) (t : Nat) : Prop := BoxAt m m' (reg m' .rdx) t

/-- The postcondition: for `c < 2^28` and `hi = 0`, `Ok(lo)` (RAX 0, RDX `lo`), the memory outside the stack below
the return address as it was; for `c < 2^28` and `hi ≠ 0`, `Err` (RAX 1) and a box (RDX) holding
`Fault::NotInK { what, value }` (tag 2, the value's words, `what`'s pointer and length); past `MAX_CELLS`, `Err` and
a box holding `Fault::OutOfMemory` (tag 6); the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (cK m < 2 ^ 28 → hi m = 0 → reg m' .rax = 0 ∧ reg m' .rdx = lo m ∧
    SameOutside m.dmem m'.dmem (InRange (W 192 m) (stack + 192))) ∧
  (cK m < 2 ^ 28 → hi m ≠ 0 → reg m' .rax = 1 ∧ Boxed m m' 2 ∧
    word m'.dmem (reg m' .rdx + BitVec.ofNat 64 8) = lo m ∧ word m'.dmem (reg m' .rdx + BitVec.ofNat 64 16) = hi m ∧
    word m'.dmem (reg m' .rdx + BitVec.ofNat 64 24) = reg m .r8 ∧
    word m'.dmem (reg m' .rdx + BitVec.ofNat 64 32) = reg m .r9) ∧
  (2 ^ 28 ≤ cK m → reg m' .rax = 1 ∧ Boxed m m' 6) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- Back from `word_at`: its result in the frame. -/
def Res (m d : MachineData) : Prop :=
  (cK m < 2 ^ 28 → word d.dmem (R 96 m + BitVec.ofNat 64 16) = 0 ∧
    word d.dmem (R 96 m + BitVec.ofNat 64 24) = lo m ∧ word d.dmem (R 96 m + BitVec.ofNat 64 32) = hi m ∧
    SameOutside m.dmem d.dmem (InRange (W 192 m) (stack + 192))) ∧
  (2 ^ 28 ≤ cK m → word d.dmem (R 96 m + BitVec.ofNat 64 16) = 1 ∧
    BoxAt m d (word d.dmem (R 96 m + BitVec.ofNat 64 24)) 6)

theorem cellPre_of {m d : MachineData} (hs : Stk 192 m) (cp : CellK m) (hsp : rspOf d = R 96 m)
    (hsi : reg d .rsi = reg m .rdi) (hdx : reg d .rdx = reg m .rsi) (hc : WordAt.cOf d = cK m)
    (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (InRange (W 192 m) (stack + 192))) :
    WordAt.CellPre d ∧ WordAt.srcC d = srcK m := by
  have W96 := w96 hs hsp
  have hseg : WordAt.segC d = segK m := by unfold WordAt.segC segK; rw [hc]
  have hoff : WordAt.offC d = offK m := by unfold WordAt.offC offK; rw [hc]
  have hpage : WordAt.pageC d = pageK m := by unfold WordAt.pageC pageK; rw [hseg, hsi]
  have hpw : ∀ o, o + 8 ≤ 24 → segK m < (reg m .rsi).toNat →
      word d.dmem (pageK m + BitVec.ofNat 64 o) = word m.dmem (pageK m + BitVec.ofNat 64 o) := by
    intro o ho hl
    obtain ⟨-, pn, pW, -⟩ := cp.page hl
    refine hf.word fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact not_inRange_of_apart (pW.mono (Nat.le_refl _) (by omega)) pn (hs.wNw.mono (by omega)) (by omega)
  have hsrc : WordAt.srcC d = srcK m := by
    unfold WordAt.srcC srcK
    rw [hseg, hpage, hoff, hdx]
    by_cases hl : segK m < (reg m .rsi).toNat
    · simp only [hl, ↓reduceIte]
      rw [hpw 8 (by decide) hl]
    · simp only [hl, ↓reduceIte]
  refine ⟨⟨cp.lab32, fun hl => ?_, ?_, ?_, ?_⟩, hsrc⟩
  · rw [hseg, hdx] at hl
    obtain ⟨pm, pn, pW, po⟩ := cp.page hl
    rw [hpage, hoff, W96, hpw 16 (by decide) hl]
    exact ⟨pm.of_kept hk, pn, pW.mono (Nat.le_refl _) (by omega), po⟩
  · rw [hsrc]; exact cp.sMap.of_kept hk
  · rw [hsrc]; exact cp.sNw
  · rw [hsrc, W96]; exact cp.sW.mono (Nat.le_refl _) (by omega)

/-- **After `word_at`**: its result in the frame, the caller's words kept. -/
theorem afterWordAt {m d d' : MachineData} (hpre : Pre m) (hsp : rspOf d = R 96 m)
    (hdi : reg d .rdi = R 96 m + BitVec.ofNat 64 16) (hsi : reg d .rsi = reg m .rdi) (hdx : reg d .rdx = reg m .rsi)
    (hcx : reg d .rcx = UnOp.apply .trunc .W32 (reg m .rdx)) (h8 : reg d .r8 = UnOp.apply .trunc .W32 (reg m .rcx))
    (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (InRange (R 96 m) 96))
    (hcf : CallFrame m (R 96 m) (ws m) d) (hq : WordAt.Post d d') : Res m d' ∧ CallFrame m (R 96 m) (ws m) d' := by
  have hs := hpre.stk
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm, hBn⟩ := frame_ok hs
  have e16 := nat16 hs
  have g := hs.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  unfold NoWrap at b0
  have hcO : WordAt.cOf d = cK m := cOf_eq hcx h8
  have W96 := w96 hs hsp
  obtain ⟨hok, herr, hsv⟩ := hq
  have hfW : SameOutside m.dmem d.dmem (InRange (W 192 m) (stack + 192)) := hf.mono fun q h => inW0 hs h
  have hBmd : Mapped d.dmem (R 96 m) 104 := hBm.of_kept hk
  by_cases hlt : cK m < 2 ^ 28
  · obtain ⟨-, hsrc⟩ := cellPre_of hs (hpre.cell hlt) hsp hsi hdx hcO hk hfW
    have cp := hpre.cell hlt
    obtain ⟨o0, o8, o16, ofr⟩ := hok (by rw [hcO]; exact hlt)
    unfold WordAt.outOf at o0 o8 o16 ofr
    rw [hdi] at o0 o8 o16 ofr
    rw [W96] at ofr
    rw [hsrc] at o8 o16
    have a24 : R 96 m + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = R 96 m + BitVec.ofNat 64 24 := by
      rw [BitVec.add_assoc]; rfl
    have a32 : R 96 m + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = R 96 m + BitVec.ofNat 64 32 := by
      rw [BitVec.add_assoc]; rfl
    rw [a24] at o8
    rw [a32] at o16
    have hsw : ∀ o, o + 8 ≤ 24 → word d.dmem (srcK m + BitVec.ofNat 64 o) = word m.dmem (srcK m + BitVec.ofNat 64 o) :=
      fun o ho => hfW.word fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact not_inRange_of_apart (cp.sW.mono (Nat.le_refl _) (by omega)) cp.sNw (hs.wNw.mono (by omega)) (by omega)
    have s0 := hsw 0 (by decide)
    rw [BitVec.add_zero] at s0
    refine ⟨⟨fun _ => ⟨?_, o8.trans s0, o16.trans (hsw 8 (by decide)), (hfW.trans ofr).mono fun q h => ?_⟩,
      fun h => absurd hlt (by omega)⟩, hcf.call hsv ofr fun p hp j hj hx => ?_⟩
    · exact o0
    · rcases h with h | h | h
      · exact h
      · exact inW hs (o := 16) (n := 24) (by decide) h
      · exact h.mono (by omega)
    · obtain ⟨e, h1, h2⟩ := wnat hs hp hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx
      · rw [inRange_iff (by omega), e, e16] at hx; omega
      · rw [inRange_iff (by omega), e, hW] at hx; omega
  · obtain ⟨e0, b0', b16, bF, bA, b4, bfr⟩ := herr (by rw [hcO]; omega)
    unfold WordAt.box WordAt.outOf at *
    rw [hdi] at e0 b0' b16 bF bA b4 bfr
    rw [W96] at bfr
    have a24 : R 96 m + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = R 96 m + BitVec.ofNat 64 24 := by
      rw [BitVec.add_assoc]; rfl
    rw [a24] at b0' b16 bF bA b4 bfr
    have hl : ∀ q, live d.dmem q = live m.dmem q := live_eq hfW (base_out hs)
    refine ⟨⟨fun h => absurd h hlt, fun _ => ⟨?_, b0', b16, fresh_of hk bF,
      ⟨bA.1, fun q hq => (bA.2 q hq).trans (hl q), (hl _).symm.trans bA.3⟩, b4, (hfW.trans bfr).mono fun q h => ?_⟩⟩,
      hcf.call hsv bfr fun p hp j hj hx => ?_⟩
    · exact e0
    · rcases h with h | h | h | h | h
      · exact .inr (.inr h)
      · exact .inr (.inr (inW hs (o := 16) (n := 24) (by decide) h))
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (h.mono (by omega)))
    · obtain ⟨e, h1, h2⟩ := wnat hs hp hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx | hx
      · rw [inRange_iff (by omega), e, e16] at hx; omega
      · exact RustAlloc.not_fresh bF (hBmd _ (by omega)) hx
      · rw [inRange_iff b0, e] at hx; omega
      · rw [inRange_iff (by omega), e, hW] at hx; omega

/-- **The `NotInK` fault**: from the call to `fault`, the box returned. -/
theorem faultPath {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (h14 : reg st.data .r14 = reg m .r8) (hbx : reg st.data .rbx = reg m .r9)
    (hkeep : ∀ q ∈ kept3, reg st.data q = reg m q) (hcf : CallFrame m (R 96 m) (ws m) st.data)
    (hlt : cK m < 2 ^ 28) (tlo : word st.data.dmem (R 96 m + BitVec.ofNat 64 24) = lo m)
    (thi : word st.data.dmem (R 96 m + BitVec.ofNat 64 32) = hi m)
    (tf : SameOutside m.dmem st.data.dmem (InRange (W 192 m) (stack + 192))) (hhi : hi m ≠ 0) (st1 : MachineState)
    (hm1 : Match (Env.ofMachine st.data [(R 96 m, 104)] (fun _ => 0) (Host.addrOf (k + 30)).toBitVec) wB.S1 st1.data)
    (hpc1 : Stop.Ok (Env.ofMachine st.data [(R 96 m, 104)] (fun _ => 0) (Host.addrOf (k + 30)).toBitVec) k st1
      (.call WordAt.faultL 30)) : Eventually (stepX) (Ret m) st1 := by
  have hs := hpre.stk
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have e16 := nat16 hs
  have g := hs.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  unfold NoWrap at b0
  let E := Env.ofMachine st.data [(R 96 m, 104)] (fun _ => 0) (Host.addrOf (k + 30)).toBitVec
  have hBm : Mapped st.data.dmem (R 96 m) 104 := hBm0.of_kept hcf.kept
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  ok_split wB_ok1 with hdi hsp hk htag hw24 hw32 hw40 hw48 hww hr
  have hsp1 : rspOf st1.data = R 96 m := (hm1.regs .rsp _ hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = R 96 m + BitVec.ofNat 64 16 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 16)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 96 m) 56) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 104) (lo := 0) (hi := 56) rfl (hBn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hcf.kept.trans (hm1.kept hwf)
  have hBm1 : Mapped st1.data.dmem (R 96 m) 104 := hBm0.of_kept hk1
  have hcf1 : CallFrame m (R 96 m) (ws m) st1.data :=
    hcf.walk hm1 hwf hww (r := 0) (sz := 104) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne
  have fr1 : SameOutside m.dmem st1.data.dmem (InRange (W 192 m) (stack + 192)) :=
    (tf.trans hf1).mono fun q h => h.elim id fun h => inW hs (o := 0) (n := 56) (by decide) (by rwa [BitVec.add_zero])
  have hW1 : ∀ o, o + 8 ≤ 104 → word st1.data.dmem (R 96 m + BitVec.ofNat 64 o) =
      (loadSym wB.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 104) (by rw [hr]; rfl) rfl ho
  have htag1 := (hm1.loadSym hwf (r := 0) (o := 16) (n := 4) rfl (by decide) (by decide)).1
  rw [htag] at htag1
  have eW : (W 16 st1.data).toNat = (rspOf m).toNat - 96 - (stack + 16) := by
    unfold W
    rw [hsp1, toNat_below (by omega), hR]
  have hWp : Mapped st1.data.dmem (W 16 st1.data) (stack + 24) ∧ NoWrap (W 16 st1.data) (stack + 24) :=
    part_ok hs.wMap hs.wNw hk1 (by omega) (by omega)
  have hP : ExecFault.Pre st1.data := by
    refine ⟨⟨by rw [hsp1, hR]; omega, hWp.1, hWp.2, ?_, hm1.df.trans (hcf.df.trans hs.df)⟩, ?_, ?_, ?_, ?_⟩
    · unfold Apart; omega
    · unfold ExecFault.fOf
      rw [hdi1]
      exact (frame_part hBm1 hBn (Kept.refl _) (o := 16) (n := 56) (by decide) (by decide)).1
    · unfold ExecFault.fOf
      rw [hdi1]
      exact (frame_part hBm1 hBn (Kept.refl _) (o := 16) (n := 56) (by decide) (by decide)).2
    · unfold ExecFault.fOf Apart
      rw [hdi1]
      omega
    · unfold ExecFault.fOf Apart
      rw [hdi1]
      omega
  refine call_leaf hpc1 hfault hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, h16, hF, hadd, hcp, hfr, hsv⟩ := hq
  have hcf2 : CallFrame m (R 96 m) (ws m) st2.data := hcf1.call hsv hfr fun p hp j hj hx => by
    obtain ⟨e, h1, h2⟩ := wnat hs hp hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hBm1 _ (by omega)) hx
    · rw [inRange_iff b0, e] at hx; omega
    · rw [inRange_iff (by omega), e, eW] at hx; omega
  have hsp2' : rspOf st2.data = R 96 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hBm2 : Mapped st2.data.dmem (R 96 m) 104 := hBm0.of_kept hcf2.kept
  let EC := Env.ofMachine st2.data [(R 96 m, 104)] (fun _ => 0) 0
  have hwfC : EC.WF := Env.wf_of ⟨⟨hBm2, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmC : Match EC SC st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wC_ok with hspC hpopC haxC hdxC hwwC hrC
  refine walk_then hp wC hwfC (by walk_ret) hpc2 hmC ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
    (hm3.sameOutside_within hwfC hwwC).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have hdx3 : reg st3.data .rdx = reg st2.data .rax := hm3.regs .rdx _ hdxC
  have hax3 : reg st3.data .rax = 1 := hm3.regs .rax _ haxC
  have hc3 : ∀ i < 56, st3.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) =
      st1.data.dmem.get? (R 96 m + BitVec.ofNat 64 (16 + i)) := fun i hi => by
    rw [hf3 _ fun h => h, hcp i hi]
    unfold ExecFault.fOf
    rw [hdi1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hlv1 : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq fr1 (base_out hs)
  have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun _ _ h => h
  have hcs : ∀ q ∈ kept3, reg st2.data q = reg m q := fun q hq => (hsv.1 q (by
    simp only [kept3, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl)).trans
      ((hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q hq))).trans (hkeep q hq))
  obtain ⟨hpops, hkeep2⟩ := exit_regs hcf2 hcs
  have hw : ∀ o, 16 + o + 8 ≤ 104 → o + 8 ≤ 56 → word st3.data.dmem (reg st2.data .rax + BitVec.ofNat 64 o) =
      (loadSym wB.S1.mem 0 (16 + o) 8).eval E := fun o h1 h2 =>
    (word_copy (frame_part hBm1 hBn (Kept.refl _) (o := 16 + o) (n := 8) h1 (by decide)).1 hc3 h2).trans (hW1 _ h1)
  refine ⟨exit_ret (r := 0) rfl hBm2 (o := 96) (by decide) (hcf2.word_at (by simp [ws])) hpc3,
    exit_rsp hm3 rfl hspC (k := 104) (by rw [← r_add 96 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
  unfold Post Boxed BoxAt
  rw [hdx3, hax3]
  refine ⟨fun _ h => absurd h hhi, fun _ _ => ⟨rfl, ⟨hp0, h16, fresh_of hk1 ⟨hF.1, hF.2.1,
    hF.2.2.1.of_kept (hm3.kept hwfC), hF.2.2.2⟩, ⟨by rw [hlv3]; exact hadd.1,
      fun q hq => (hlv3 q).trans ((hadd.2 q hq).trans (hlv1 q)), (hlv1 _).symm.trans hadd.3⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    fun h => absurd hlt (by omega), exit_saved hm3 rfl hBm2 hpopC hpops hkeep2, hcf2.kept.trans (hm3.kept hwfC),
    hm3.df.trans hcf2.df⟩
  · rw [wordN_copy (frame_part hBm1 hBn (Kept.refl _) (o := 16) (n := 4) (by decide) (by decide)).1 hc3]
    unfold wordN
    rw [htag1]
    rfl
  · refine ((fr1.trans hfr).trans hf3).mono fun q h => ?_
    rcases h with (h | h | h | h) | h
    · exact .inr (.inr h)
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ?_)
      rw [inRange_iff (by omega), eW] at h
      rw [inRange_iff (by omega)]
      omega
    · exact h.elim
  · rw [hw 8 (by decide) (by decide), hw24]
    show E.load 0 24 8 = _
    rw [load_eq (r := 0) rfl hBm (by decide), tlo]
  · rw [hw 16 (by decide) (by decide), hw32]
    show E.load 0 32 8 = _
    rw [load_eq (r := 0) rfl hBm (by decide), thi]
  · rw [hw 24 (by decide) (by decide), hw40]
    exact h14
  · rw [hw 32 (by decide) (by decide), hw48]
    exact hbx

/-- **Back from `word_at`**: `Err` passed on, `Ok(lo)`, or the `NotInK` fault. -/
theorem tail {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hpre : Pre m)
    (st : MachineState) (hpc : st.pc = Host.addrOf (k + 14)) (hsp : rspOf st.data = R 96 m + BitVec.ofNat 64 8)
    (h15 : reg st.data .r15 = R 96 m + BitVec.ofNat 64 16) (h14 : reg st.data .r14 = reg m .r8)
    (hbx : reg st.data .rbx = reg m .r9) (hkeep : ∀ q ∈ kept3, reg st.data q = reg m q)
    (hcf : CallFrame m (R 96 m) (ws m) st.data) (hres : Res m st.data) : Eventually (stepX) (Ret m) st := by
  have hs := hpre.stk
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  let E := Env.ofMachine st.data [(R 96 m, 104)] (fun _ => 0) (Host.addrOf (k + 30)).toBitVec
  have hBm : Mapped st.data.dmem (R 96 m) 104 := hBm0.of_kept hcf.kept
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hsp.trans (eval_ptr rfl 8).symm, h15.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hm8 := (frame_part hBm hBn (Kept.refl _) (o := 16) (n := 8) (by decide) (by decide)).1
  have htagv : ∀ v, v < 2 → word st.data.dmem (R 96 m + BitVec.ofNat 64 16) = BitVec.ofNat 64 v →
      (SBool.not (SBool.cmp .eq .W32 (Sym.load 0 16 4) (.lit 1))).eval E = decide (v ≠ 1) := fun v hv h =>
    tag_eval hv ((load_eqN (r := 0) rfl hBm (by decide)).trans (GrowAmortized.wordN4 hm8 hv h))
  have h32 : (Sym.load 0 32 8).eval E = word st.data.dmem (R 96 m + BitVec.ofNat 64 32) :=
    load_eq (r := 0) rfl hBm (by decide)
  have hrdx : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → S.reg .rdx = some (.load 0 24 8) →
      reg st1.data .rdx = word st.data.dmem (R 96 m + BitVec.ofNat 64 24) := fun S st1 hm1 h =>
    (hm1.regs .rdx _ h).trans (load_eq (r := 0) rfl hBm (by decide))
  obtain ⟨hpops, hkeep2⟩ := exit_regs hcf hkeep
  ok_split wB_ok0 with hsp0 hpop0 hax0 hdx0 hww0 hr0
  ok_split wB_ok2 with hsp2 hpop2 hax2 hdx2 hww2 hr2
  refine walk_then hp wB hwf (by walk_ret) hpc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => .done _ ?_, trivial⟩
  · have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf hww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    refine ⟨exit_ret (r := 0) rfl hBm (o := 96) (by decide) (hcf.word_at (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp0 (k := 104) (by rw [← r_add 96 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun hlt hz => ?_, fun hlt hz => ?_, fun hge => ?_, exit_saved hm1 rfl hBm hpop0 hpops hkeep2,
      hcf.kept.trans (hm1.kept hwf), hm1.df.trans hcf.df⟩
    · obtain ⟨-, tlo, -, tf⟩ := hres.1 hlt
      exact ⟨hm1.regs .rax _ hax0, (hrdx _ _ hm1 hdx0).trans tlo, (tf.trans hf1).mono fun q h => h.elim id False.elim⟩
    · obtain ⟨-, -, thi, -⟩ := hres.1 hlt
      exact absurd (thi.symm.trans (hi_true h32 hc.1)) hz
    · have h : (SBool.not (SBool.cmp .eq .W32 (Sym.load 0 16 4) (.lit 1))).eval E = true := hc.2.1
      rw [htagv 1 (by decide) (hres.2 hge).1] at h
      exact absurd h (by decide)
  · by_cases hlt : cK m < 2 ^ 28
    · obtain ⟨-, tlo, thi, tf⟩ := hres.1 hlt
      exact faultPath hp hfault hpre h14 hbx hkeep hcf hlt tlo thi tf
        (fun hz => hi_false h32 hc.1 (thi.trans hz)) st1 hm1 hpc1
    · have h : (SBool.not (SBool.cmp .eq .W32 (Sym.load 0 16 4) (.lit 1))).eval E = true := hc.2.1
      rw [htagv 1 (by decide) (hres.2 (by omega)).1] at h
      exact absurd h (by decide)
  · have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf hww2).mono fun q ⟨p, hp, _⟩ => by simp at hp
    refine ⟨exit_ret (r := 0) rfl hBm (o := 96) (by decide) (hcf.word_at (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp2 (k := 104) (by rw [← r_add 96 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun hlt _ => ?_, fun hlt _ => ?_, fun hge => ?_, exit_saved hm1 rfl hBm hpop2 hpops hkeep2,
      hcf.kept.trans (hm1.kept hwf), hm1.df.trans hcf.df⟩
    · have h : (SBool.not (SBool.cmp .eq .W32 (Sym.load 0 16 4) (.lit 1))).eval E = false := hc.1
      rw [htagv 0 (by decide) (hres.1 hlt).1] at h
      exact absurd h (by decide)
    · have h : (SBool.not (SBool.cmp .eq .W32 (Sym.load 0 16 4) (.lit 1))).eval E = false := hc.1
      rw [htagv 0 (by decide) (hres.1 hlt).1] at h
      exact absurd h (by decide)
    · refine ⟨hm1.regs .rax _ hax2, ?_⟩
      unfold Boxed
      rw [hrdx _ _ hm1 hdx2]
      exact (hres.2 hge).2.keep hf1 (hm1.kept hwf)

/-- **The contract**: placed anywhere, `k_word_at` gives `Ok` and the low word of cell `fp + offset` when its high
word is zero, else `Err` and a boxed `Fault::NotInK`, or `word_at`'s boxed `Fault::OutOfMemory` past `MAX_CELLS`. -/
theorem spec {k : Nat} (hp : Placed code k) (hwa : Spec (Labels.label waL) WordAt.Pre WordAt.Post)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hs := hpre.stk
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm, hBn⟩ := frame_ok hs
  have e16 := nat16 hs
  have g := hs.wG
  unfold Apart at g
  let EA := Env.ofMachine m [(R 96 m, 104)] (fun _ => 0) (Host.addrOf (k + 14)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 96).trans (r_add 96 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hdi hsp hsi hdx hcx hr8 hbx h14 h15 hk hw72 hw80 hw88 hw96 hww hr
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hsp1 : rspOf st1.data = R 96 m := (hm1.regs .rsp _ hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = R 96 m + BitVec.ofNat 64 16 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 16)
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hBm1 : Mapped st1.data.dmem (R 96 m) 104 := hBm.of_kept hk1
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 96 m) 96) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 104) (lo := 0) (hi := 96) rfl (hBn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hW1 : ∀ o, o + 8 ≤ 104 → word st1.data.dmem (R 96 m + BitVec.ofNat 64 o) =
      (loadSym wA.S0.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 104) (by rw [hr]; rfl) rfl ho
  have hcf1 : CallFrame m (R 96 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (hW1 72 (by decide)).trans (by rw [hw72]; rfl)
    · exact (hW1 80 (by decide)).trans (by rw [hw80]; rfl)
    · exact (hW1 88 (by decide)).trans (by rw [hw88]; rfl)
    · refine (hW1 96 (by decide)).trans ?_
      rw [hw96]
      show EA.load 0 96 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hBm (by decide), r_add]
  have hsi1 : reg st1.data .rsi = reg m .rdi := hm1.regs .rsi _ hsi
  have hdx1 : reg st1.data .rdx = reg m .rsi := hm1.regs .rdx _ hdx
  have hcx1 : reg st1.data .rcx = UnOp.apply .trunc .W32 (reg m .rdx) := hm1.regs .rcx _ hcx
  have hr81 : reg st1.data .r8 = UnOp.apply .trunc .W32 (reg m .rcx) := hm1.regs .r8 _ hr8
  have W96 := w96 hs hsp1
  have hP : WordAt.Pre st1.data := by
    refine ⟨⟨by rw [hsp1, hR]; omega, ?_, ?_, ?_, hm1.df.trans hs.df⟩, ?_, ?_, ?_, ?_, fun hc => ?_⟩
    · rw [W96]; exact (hs.wMap.mono (by omega)).of_kept hk1
    · rw [W96]; exact hs.wNw.mono (by omega)
    · rw [W96]; exact hs.wG.mono (by omega) (Nat.le_refl _)
    · unfold WordAt.outOf
      rw [hdi1]
      exact (frame_part hBm1 hBn (Kept.refl _) (o := 16) (n := 24) (by decide) (by decide)).1
    · unfold WordAt.outOf
      rw [hdi1]
      exact (frame_part hBm1 hBn (Kept.refl _) (o := 16) (n := 24) (by decide) (by decide)).2
    · unfold WordAt.outOf Apart
      rw [hdi1, W96]
      omega
    · unfold WordAt.outOf Apart
      rw [hdi1]
      omega
    · have hcO := cOf_eq hcx1 hr81
      rw [hcO] at hc
      exact (cellPre_of hs (hpre.cell hc) hsp1 hsi1 hdx1 hcO hk1 (hf1.mono fun q h => inW0 hs h)).1
  refine call_leaf hpc1 hwa hP fun st2 hpc2 hsp2 hq => ?_
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hq.2.2.1
  obtain ⟨hres, hcf2⟩ := afterWordAt hpre hsp1 hdi1 hsi1 hdx1 hcx1 hr81 hk1 hf1 hcf1 hq
  exact tail hp hfault hpre st2 hpc2 (hsp2.trans (by rw [hsp1])) ((hcs .r15 rfl).trans ((hm1.regs .r15 _ h15).trans
    (eval_ptr rfl 16))) ((hcs .r14 rfl).trans (hm1.regs .r14 _ h14)) ((hcs .rbx rfl).trans (hm1.regs .rbx _ hbx))
    (fun q hq => (hcs q (by
      simp only [kept3, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl)).trans (hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q hq))))
    hcf2 hres

end

end

end

end X86.Pilot.KWordAt
