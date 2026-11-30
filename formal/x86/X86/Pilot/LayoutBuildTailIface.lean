module

public import X86.Pilot.LayoutBuildMidIface

/-!
# `cpu::layout::build`: `TailOk`'s interface

Directive 216 (the windows final) to the tables' loop at table 0, one part per call, joined by `tailOk_of`:

- `InAllocOk` (216 to 249): the KECCAK rows' count `nrows = rows.len() / 29` (a `mulhi`), the inputs' size check,
  `__rust_alloc(200 nrows, 8)` (or the dangling 8);
- `InFillOk` (249 to 262): `dispatch(nrows, New_call_19, &(rows, nrows, prog, exec, I))`, the inputs' lanes;
- `OutAllocOk` (262 to 274): the outputs' `__rust_alloc(200 nrows, 8)` (or 8);
- `CopyOk` (274 to 281): `memcpy(O, I, 200 nrows)` when there are rows;
- `PermOk` (281 to 293): `dispatch(ceil(nrows / 64), New_call_9, &(O, 64, nrows, n))`, Keccak-f of each state;
- `CtxOk` (293 to the loop): `FillCtx`, the table order's bytes, the loop's registers.

Every cut keeps `TK`: the frame's words, the windows final, `virt`'s capacity and zeros, `MK` over the buffers.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-- The frame's words at the windows' end. -/
def LV (m : MachineData) (G Q Wp P : BitVec 64) (cap : Nat) : List (Nat × BitVec 64) :=
  L14w m G ++ LOw m ++ LSw m Q Wp ++ LPw m P cap

section
variable [AllocModel] [XHost]

/-- **What every cut of the tail keeps**: the words `LV ++ L`, the windows final, `virt`'s capacity and its words
zero, `MK` over `g_powers`', `q`, the windows, `virt` and `bs`. -/
structure TK (D : Nat) (m : MachineData) (G Q Wp P : BitVec 64) (cap : Nat) (L : List (Nat × BitVec 64))
    (bs : List (BitVec 64 × Nat)) (d : MachineData) : Prop where
  fw : WordsAt d.dmem (F m) (LV m G Q Wp P cap ++ L)
  win : WinsW d.dmem Wp (winV m Q P lanes true (nSpare (nv m) (steps m))) (ncol m)
  capB : lanes * steps m ≤ cap ∧ cap * 8 < 2 ^ 63
  pZ : ∀ t < lanes * steps m, word d.dmem (P + BitVec.ofNat 64 (8 * t)) = 0
  kk : MK D m G Q (bs3 m G Q Wp ++ [(P, 8 * cap)] ++ bs) d

/-- **The inputs allocated** (directive 249): R12 the KECCAK rows, R14 the inputs' size, R15 `nrows`, RBX the rows'
length, RCX the inputs `I`; the outputs' dangling 8 at 40, `nrows` at 192. -/
structure At249 (D k : Nat) (m : MachineData) (G Q Wp P : BitVec 64) (cap : Nat) (I : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 249)
  rsp : rspOf st.data = F m
  r12 : reg st.data .r12 = rowsP m 5
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (200 * nrows m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nrows m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (rowsL m 5)
  rcx : reg st.data .rcx = I
  tk : TK D m G Q Wp P cap [(40, 8#64), (192, BitVec.ofNat 64 (nrows m))] [(I, 200 * nrows m)] st.data

/-- **The inputs' lanes** (directive 262): R12 the program; the inputs at 88. -/
structure At262 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (G Q Wp P : BitVec 64) (cap : Nat) (I : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 262)
  rsp : rspOf st.data = F m
  r12 : reg st.data .r12 = progP m
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (200 * nrows m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nrows m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (rowsL m 5)
  tk : TK D m G Q Wp P cap [(40, 8#64), (192, BitVec.ofNat 64 (nrows m)), (88, I)] [(I, 200 * nrows m)] st.data
  inp : InAt V m st.data.dmem I

/-- The frame's words from the outputs' allocation on. -/
def LO (m : MachineData) (I O : BitVec 64) : List (Nat × BitVec 64) :=
  [(40, O), (192, BitVec.ofNat 64 (nrows m)), (88, I), (184, BitVec.ofNat 64 (nrows m))]

/-- **The outputs allocated** (directive 274): `O` at 40, `nrows` at 184. -/
structure At274 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (G Q Wp P : BitVec 64) (cap : Nat) (I O : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 274)
  rsp : rspOf st.data = F m
  r12 : reg st.data .r12 = progP m
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (200 * nrows m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nrows m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (rowsL m 5)
  tk : TK D m G Q Wp P cap (LO m I O) [(I, 200 * nrows m), (O, 200 * nrows m)] st.data
  inp : InAt V m st.data.dmem I

/-- **The inputs copied to the outputs** (directive 281). -/
structure At281 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (G Q Wp P : BitVec 64) (cap : Nat) (I O : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 281)
  rsp : rspOf st.data = F m
  r12 : reg st.data .r12 = progP m
  r13 : reg st.data .r13 = layP m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nrows m)
  tk : TK D m G Q Wp P cap (LO m I O) [(I, 200 * nrows m), (O, 200 * nrows m)] st.data
  inp : InAt V m st.data.dmem I
  cp : InAt V m st.data.dmem O

/-- **The outputs permuted** (directive 293): RBX the table order's bytes. -/
structure At293 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (G Q Wp P : BitVec 64) (cap : Nat) (I O : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 293)
  rsp : rspOf st.data = F m
  r12 : reg st.data .r12 = progP m
  r13 : reg st.data .r13 = layP m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nrows m)
  rbx : reg st.data .rbx = 5514788471040#64
  tk : TK D m G Q Wp P cap (LO m I O) [(I, 200 * nrows m), (O, 200 * nrows m)] st.data
  inp : InAt V m st.data.dmem I
  out : OutAt V m st.data.dmem O

/-! ## The parts -/

variable (D : Nat) (TP : MachineData → Prop) (V : Vals) (k : Nat)

/-- **The inputs' allocation** (216 to 249). -/
def InAllocOk : Prop :=
  ∀ m G Q Wp P cap st, Pre D TP m → AtV D k m G Q Wp P cap st →
    Eventually stepX (fun st' => ∃ I, At249 D k m G Q Wp P cap I st') st

/-- **The inputs' dispatch** (249 to 262). -/
def InFillOk : Prop :=
  ∀ m G Q Wp P cap I st, Pre D TP m → At249 D k m G Q Wp P cap I st →
    Eventually stepX (At262 D V k m G Q Wp P cap I) st

/-- **The outputs' allocation** (262 to 274). -/
def OutAllocOk : Prop :=
  ∀ m G Q Wp P cap I st, Pre D TP m → At262 D V k m G Q Wp P cap I st →
    Eventually stepX (fun st' => ∃ O, At274 D V k m G Q Wp P cap I O st') st

/-- **The copy** (274 to 281). -/
def CopyOk : Prop :=
  ∀ m G Q Wp P cap I O st, Pre D TP m → At274 D V k m G Q Wp P cap I O st →
    Eventually stepX (At281 D V k m G Q Wp P cap I O) st

/-- **The outputs' dispatch** (281 to 293). -/
def PermOk : Prop :=
  ∀ m G Q Wp P cap I O st, Pre D TP m → At281 D V k m G Q Wp P cap I O st →
    Eventually stepX (At293 D V k m G Q Wp P cap I O) st

/-- **`FillCtx`** (293 to the tables' loop). -/
def CtxOk : Prop :=
  ∀ m G Q Wp P cap I O st, Pre D TP m → At293 D V k m G Q Wp P cap I O st →
    Eventually stepX (fun st' => ∃ B : Bufs, B.G = G ∧ B.Q = Q ∧ AtL D V k m B 0 st') st

variable {D TP V k}

/-- **`TailOk`** from its parts. -/
theorem tailOk_of (h1 : InAllocOk D TP k) (h2 : InFillOk D TP V k) (h3 : OutAllocOk D TP V k) (h4 : CopyOk D TP V k)
    (h5 : PermOk D TP V k) (h6 : CtxOk D TP V k) : TailOk D TP V k := fun m G Q Wp P cap st hpre h =>
  (h1 m G Q Wp P cap st hpre h).bind fun st ⟨_, h⟩ => (h2 m G Q Wp P cap _ st hpre h).bind fun st h =>
    (h3 m G Q Wp P cap _ st hpre h).bind fun st ⟨_, h⟩ => (h4 m G Q Wp P cap _ _ st hpre h).bind fun st h =>
      (h5 m G Q Wp P cap _ _ st hpre h).bind fun st h => h6 m G Q Wp P cap _ _ st hpre h

end

end

end X86.Pilot.LayoutBuild
