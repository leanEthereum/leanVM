module

public import X86.Pilot.ExecErrorNewWalks
public import X86.Pilot.FromElemUsize

/-!
# `ExecError::new`: the model and the search for the function's name

`ExecError::new(program, pc, fault)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): `pc`, the name of the
function at `pc` (`isa::Program::fn_at`: the first `(name, entry, len)` of `fn_ranges` with `entry ≤ pc < entry + len`,
the sum `u32` and wrapping, else `"<unknown fn>"`) copied into a fresh `String`, the source line
(`src_lines.get(pc)`, else 0) and the 56-byte fault. This module: the model (`hit`, `Name`, `lineOf`), the contract,
the search's head `SHead` and its turn, and the points after it (`ACall` at `__rust_alloc`, `At41` past the copy).
-/

namespace X86.Pilot.ExecErrorNew

open X86.Sym X86.Code.F.New_d537d7ad X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

theorem ult32 (a b : BitVec 64) : CmpOp.apply .ult .W32 a b = decide (a.toNat % 2 ^ 32 < b.toNat % 2 ^ 32) := by
  simp only [CmpOp.apply, BitVec.ult, low, Width.bits, BitVec.toNat_setWidth]

theorem add32 (a b : BitVec 64) : (BinOp.apply .add .W32 a b).toNat % 2 ^ 32 = (a.toNat + b.toNat) % 2 ^ 32 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

theorem trunc32 (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

theorem msb64 (x : BitVec 64) : (low .W64 (BinOp.apply .and .W64 x x)).msb = decide (2 ^ 63 ≤ x.toNat) := by
  simp only [low_W64, BinOp.apply, ext_W64, BitVec.and_self, BitVec.msb_eq_decide]
  rfl

/-- **A narrow word of a region after a walk**: the symbolic value the walk leaves there. -/
theorem match_wordN [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {r o w sz sz' : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz) (hb : env.regions[r]? = some (b, sz'))
    (hle : o + w ≤ sz) (hw : w ≤ 8) : wordN m.dmem (b + BitVec.ofNat 64 o) w = (loadSym S.mem r o w).eval env := by
  have h := hm.read hwf hr hle hw
  rw [Env.base_eq hb] at h
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [AllocModel]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def progOf (m : MachineData) : BitVec 64 := reg m .rsi
def ctxOf (m : MachineData) : BitVec 64 := reg m .rcx
/-- `pc`, the low half of RDX. -/
def pcOf (m : MachineData) : Nat := (reg m .rdx).toNat % 2 ^ 32
def pcB (m : MachineData) : BitVec 64 := UnOp.apply .trunc .W32 (reg m .rdx)
/-- `fn_ranges`: its pointer and length, entry `j`. -/
def fpOf (m : MachineData) : BitVec 64 := word m.dmem (progOf m + BitVec.ofNat 64 56)
def cntOf (m : MachineData) : Nat := (word m.dmem (progOf m + BitVec.ofNat 64 64)).toNat
def entA (m : MachineData) (j : Nat) : BitVec 64 := fpOf m + BitVec.ofNat 64 (32 * j)
def startOf (m : MachineData) (j : Nat) : Nat :=
  (wordN m.dmem (entA m j + BitVec.ofNat 64 24) 4).toNat % 2 ^ 32
def lenOf (m : MachineData) (j : Nat) : Nat := (wordN m.dmem (entA m j + BitVec.ofNat 64 28) 4).toNat % 2 ^ 32
/-- Entry `j` holds `pc`, its end a wrapping `u32` sum. -/
def hit (m : MachineData) (j : Nat) : Prop := startOf m j ≤ pcOf m ∧ pcOf m < (lenOf m j + startOf m j) % 2 ^ 32
def nameP (m : MachineData) (j : Nat) : BitVec 64 := word m.dmem (entA m j + BitVec.ofNat 64 8)
def nameL (m : MachineData) (j : Nat) : BitVec 64 := word m.dmem (entA m j + BitVec.ofNat 64 16)
/-- `src_lines`: its pointer and length. -/
def spOf (m : MachineData) : BitVec 64 := word m.dmem (progOf m + BitVec.ofNat 64 80)
def slOf (m : MachineData) : Nat := (word m.dmem (progOf m + BitVec.ofNat 64 88)).toNat
/-- The line's address. -/
def lineA (m : MachineData) : BitVec 64 := spOf m + BitVec.ofNat 64 (4 * pcOf m)
/-- The source line, `0` past the table. -/
def lineOf (m : MachineData) : BitVec 64 :=
  if pcOf m < slOf m then BitVec.ofNat 64 ((wordN m.dmem (lineA m) 4).toNat % 2 ^ 32) else 0
/-- The caller's words: the fault's address, the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, ctxOf m), (16, reg m .rbx), (24, reg m .r12), (32, reg m .r13), (40, reg m .r14), (48, reg m .r15),
    (56, reg m .rbp), (64, word m.dmem (rspOf m))]
/-- `memcpy`'s red zone. -/
def Zc (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 104

variable [XHostV]

/-- The default name's address, as the binary loads it (a 32-bit immediate). -/
def anonB : BitVec 64 := UnOp.apply .trunc .W32 (Labels.label anonL).toBitVec

/-- The name copied: the first entry holding `pc`, or the default of 12 bytes. -/
def Name (m : MachineData) (src L : BitVec 64) : Prop :=
  (∃ J < cntOf m, hit m J ∧ (∀ j < J, ¬hit m j) ∧ src = nameP m J ∧ L = nameL m J) ∨
    ((∀ j < cntOf m, ¬hit m j) ∧ src = anonB ∧ L = BitVec.ofNat 64 12)

/-- Bytes a source of the copy must have: mapped, not wrapping, apart from the stack, the red zone and the registry. -/
structure SrcOk (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  w : Apart a n (WR 64 m) (stack + 104)
  z : Apart a n (Zc m) 48
  g : Apart a n base size

/-- The precondition: the stack `__rust_alloc` and the pushes use (`RStk 64`), aligned as at a call, and `memcpy`'s
red zone; `out` (88 bytes), the program (96), the fault (56), `fn_ranges`, each name (its length below `2 ^ 63`, a
`String`'s), the default name and the line `src_lines[pc]` when there is one, data memory, not wrapping, apart from the
stack, the red zone and the registry; `out` apart from the fault. -/
structure Pre (m : MachineData) : Prop where
  stk : RStk 64 m
  al : (rspOf m).toNat % 16 = 8
  zLo : 104 ≤ (rspOf m).toNat
  zMap : Mapped m.dmem (Zc m) 48
  zNw : NoWrap (Zc m) 48
  zG : Apart (Zc m) 48 base size
  out : SrcOk m (outOf m) 88
  prog : SrcOk m (progOf m) 96
  ctx : SrcOk m (ctxOf m) 56
  co : Apart (ctxOf m) 56 (outOf m) 88
  fns : SrcOk m (fpOf m) (32 * cntOf m)
  nLen : ∀ j < cntOf m, (nameL m j).toNat < 2 ^ 63
  names : ∀ j < cntOf m, SrcOk m (nameP m j) (nameL m j).toNat
  anon : SrcOk m anonB 12
  line : pcOf m < slOf m → SrcOk m (lineA m) 4 ∧ Apart (lineA m) 4 (progOf m) 96

/-- The postcondition: `out` is `ExecError { function, fault, pc, line }`: `function` a `String` of length `L` holding
the name's bytes (dangling, 1, when empty, else a fresh block in the registry), the fault's seven words, `pc` and
the line as `u32`s; every byte outside `out`, the block, the registry, the stack below the return address and the red
zone as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∃ src L, Name m src L ∧ word m'.dmem (outOf m) = L ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = L ∧
    (L = 0 → word m'.dmem (outOf m + BitVec.ofNat 64 8) = 1 ∧ Same m.dmem m'.dmem) ∧
    (L ≠ 0 → Fresh m.dmem m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) L.toNat ∧
      bytesOf m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) L.toNat = bytesOf m.dmem src L.toNat ∧
      Adds m.dmem m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) L.toNat) ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (outOf m) 88 a ∨
      InRange (word m'.dmem (outOf m + BitVec.ofNat 64 8)) L.toNat a ∨ InRange base size a ∨
      InRange (WR 64 m) (stack + 96) a ∨ InRange (Zc m) 40 a)) ∧
    (∀ j < 7, word m'.dmem (outOf m + BitVec.ofNat 64 (24 + 8 * j)) = word m.dmem (ctxOf m + BitVec.ofNat 64 (8 * j))) ∧
    wordN m'.dmem (outOf m + BitVec.ofNat 64 80) 4 = BitVec.ofNat 64 (pcOf m) ∧
    wordN m'.dmem (outOf m + BitVec.ofNat 64 84) 4 = lineOf m ∧ Saved m m'

/-- The frame's place: mapped, not wrapping, apart from the registry, the program, `out` and the fault. -/
theorem Pre.geo {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (R 64 m) 72 ∧ NoWrap (R 64 m) 72 ∧ Apart (R 64 m) 72 base size ∧
      Apart (R 64 m) 72 (progOf m) 96 ∧ Apart (R 64 m) 72 (outOf m) 88 ∧ Apart (R 64 m) 72 (ctxOf m) 56 := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG⟩ := hs.frame
  have hs0 := hs.sp
  have w0 := hs.wNw
  have pW := hpre.prog.w
  have oW := hpre.out.w
  have cW := hpre.ctx.w
  unfold NoWrap at w0
  unfold Apart at pW oW cW
  exact ⟨hRm, hRn, hRG, by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega⟩

/-- A source's bytes are apart from the frame. -/
theorem SrcOk.frame {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : SrcOk m a n) :
    Apart a n (R 64 m) 72 := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  have hs0 := hs.sp
  have w0 := hs.wNw
  have aW := h.w
  unfold NoWrap at w0
  unfold Apart at aW ⊢
  omega

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- At the search's head, entries `0..t` missed. -/
structure SHead (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 19)
  lt : t < cntOf m
  rax : reg st.data .rax = entA m t
  rcx : reg st.data .rcx = BitVec.ofNat 64 (32 * (cntOf m - t))
  rbp : reg st.data .rbp = pcB m
  r12 : reg st.data .r12 = progOf m
  r13 : reg st.data .r13 = anonB
  r14 : reg st.data .r14 = outOf m
  r15 : reg st.data .r15 = BitVec.ofNat 64 12
  rbx : reg st.data .rbx = reg m .rbx
  rsp : rspOf st.data = R 64 m + BitVec.ofNat 64 8
  cf : CallFrame m (R 64 m) (ws m) st.data
  frame : SameOutside m.dmem st.data.dmem (InRange (R 64 m) 64)
  miss : ∀ j < t, ¬hit m j

/-- At `__rust_alloc(L, 1)`, the name at `src`. -/
structure ACall (m d : MachineData) (src L : BitVec 64) : Prop where
  name : Name m src L
  l0 : L ≠ 0
  rsp : rspOf d = R 64 m
  rdi : reg d .rdi = L
  rsi : reg d .rsi = BitVec.ofNat 64 1
  r13 : reg d .r13 = src
  r15 : reg d .r15 = L
  rbp : reg d .rbp = pcB m
  r12 : reg d .r12 = progOf m
  r14 : reg d .r14 = outOf m
  rbx : reg d .rbx = reg m .rbx
  cf : CallFrame m (R 64 m) (ws m) d
  frame : SameOutside m.dmem d.dmem (InRange (R 64 m) 64)

def CallPt (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = Labels.label raL ∧ retOf st.data = Host.addrOf (k + 34) ∧ ∃ src L, ACall m st.data src L

/-- Past the copy (directive 41): the name's `L` bytes at `buf`. -/
structure At41 (k : Nat) (m : MachineData) (src L buf : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 41)
  rsp : rspOf st.data = R 64 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = buf
  r15 : reg st.data .r15 = L
  rbp : reg st.data .rbp = pcB m
  r12 : reg st.data .r12 = progOf m
  r14 : reg st.data .r14 = outOf m
  cf : CallFrame m (R 64 m) (ws m) st.data
  name : Name m src L
  e0 : L = 0 → buf = 1 ∧ Same m.dmem st.data.dmem
  e1 : L ≠ 0 → Fresh m.dmem st.data.dmem buf L.toNat ∧ bytesOf st.data.dmem buf L.toNat = bytesOf m.dmem src L.toNat ∧
    Adds m.dmem st.data.dmem buf L.toNat
  frame : SameOutside m.dmem st.data.dmem (fun a => InRange buf L.toNat a ∨ InRange base size a ∨
    InRange (WR 64 m) (stack + 96) a ∨ InRange (Zc m) 40 a)

def Mid (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  CallPt k m st ∨ ∃ src L buf, At41 k m src L buf st

end

end

end X86.Pilot.ExecErrorNew
