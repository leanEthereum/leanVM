module

public import X86.Pilot.NC10RowModel

/-!
# `New_call_10`'s row: its cuts and steps

One turn of the rows loop (directives 116 to 403), row `R = 4096 t + 64 j + i` into `staged`'s row `i` at
`vP m p i`. Past `n_rows` the padding (two `memcpy`s, `Pad116`); else the row's head to the operands loop (`Row116`),
the operands loop (170, `At170`), the counts loop (208, `At208`), the dispatch on the table (217, `At217`): `SET` done,
`KECCAK` (`Kec217`: its free limb and a `memcpy` of its outputs), the others' reads loop (335, `At335`, the last read of
`JUMP` with `F64::inv`, `Jmp335`); then the row's tail (393, `At393`) to the next row's head or the rows' end. Frame
offsets as in `NC10Model` (`n(%rsp)` is offset `n + 8`): the row writes 256 (`staged`'s words left), 264 (`i`), 40
(the rows left), 232 (`R`) and from 276 the offset operands' copies.
-/

namespace X86.Pilot.NC10RowCuts

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10RowModel

@[expose] public section

/-- Row `i` of stage `j` of task `t`, and its values in `staged`. -/
abbrev rowOf (t j i : Nat) : Nat := 4096 * t + 64 * j + i
abbrev vP (m : MachineData) (p : BitVec 64) (i : Nat) : BitVec 64 := p + BitVec.ofNat 64 (8 * (widthOf m * i))

/-- The words of a row: the rows loop's, `staged`'s words left and `i`. -/
def wsW (m : MachineData) (t : Nat) (c p : BitVec 64) (j i : Nat) : List (Nat × BitVec 64) :=
  wsJ m t c p j ++ wsR m t j ++ wsI t j i ++
    [(256, BitVec.ofNat 64 (64 * widthOf m - widthOf m * i)), (264, BitVec.ofNat 64 i)]

/-- With the rows left and the row, on a trace row's path. -/
def wsP (m : MachineData) (t : Nat) (c p : BitVec 64) (j i : Nat) : List (Nat × BitVec 64) :=
  wsW m t c p j i ++ [(40, BitVec.ofNat 64 (sl m t j - i)), (232, BitVec.ofNat 64 (rowOf t j i))]

/-- Row `R`'s slots `k` below the width with `D k` hold `cv m R k`. -/
def SlotsW (cv : Cv) (m : MachineData) (R : Nat) (v : BitVec 64) (D : Nat → Prop) (d : DataMem) : Prop :=
  ∀ k < widthOf m, D k → word d (v + BitVec.ofNat 64 (8 * k)) = cv m R k

/-- The reads before `e` written. -/
def ReadsW (tab e k : Nat) : Prop :=
  ∃ e' < e, ∃ o col both, (readsT tab)[e']? = some (o, col, both) ∧ (k = col ∨ (both = true ∧ k = col + 1))

/-- The reads table's label. -/
def rdL (tab : Nat) : Label :=
  if tab = 3 then ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.37"
  else if tab = 4 then ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.38" else ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.39"

section
variable [AllocModel] [XHost]

/-- What every point of a row keeps: `Base` but RBP, row `i` in the stage, the rows before it staged. -/
structure Fix (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  lo : sOf m ≤ t
  hi : t < eOf m
  jlt : j < nst m t
  ilt : i < sl m t j
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  stg : Stg m st.data.dmem c p
  frame : SameOutside m.dmem st.data.dmem (XT m (t + 1))
  done : ∀ t', sOf m ≤ t' → t' < t → DoneR cv m t' (lenOf m t') st.data.dmem
  cur : DoneR cv m t (64 * j) st.data.dmem
  stgd : Staged cv m t j p i st.data.dmem

/-- **The operands loop** (170), operand `n`: RDX `4 + n`, R15 eight times the operands left, R10 `program`, RDI
`pc`, RAX `fp`, RCX the table, RSI and RBP `row_len`, R8 and R9 `gpow`'s length and pointer, R11 the rows, R13 the
row's values, R14 the width; slots before `2 + n` written. -/
structure At170 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i n : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 170)
  fix : Fix cv m t j c p i st
  lt : rowOf t j i < nRows m
  nlt : n < tget opEndT (tabOf m) - 2
  rdx : reg st.data .rdx = BitVec.ofNat 64 (4 + n)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (8 * (tget opEndT (tabOf m) - 2 - n))
  r10 : reg st.data .r10 = fw m 32
  rdi : reg st.data .rdi = BitVec.ofNat 64 (pcOf m (rowOf t j i))
  rax : reg st.data .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i))
  rcx : reg st.data .rcx = BitVec.ofNat 64 (tabOf m)
  rsi : reg st.data .rsi = BitVec.ofNat 64 (rl m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (rl m)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (gpowN m)
  r9 : reg st.data .r9 = gpowP m
  r11 : reg st.data .r11 = rowsP m
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  cf : CallFrame m (G m) (wsP m t c p j i) st.data
  vals : SlotsW cv m (rowOf t j i) (vP m p i) (· < 2 + n) st.data.dmem

/-- **The counts loop** (208), count `q`: R11 `q`, RBP the counts, RSI `&r[2]`, RDX the counts' first slot; the
operands and the counts before `q` written. -/
structure At208 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i q : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 208)
  fix : Fix cv m t j c p i st
  lt : rowOf t j i < nRows m
  qlt : q < cntN (tabOf m)
  r11 : reg st.data .r11 = BitVec.ofNat 64 q
  rbp : reg st.data .rbp = BitVec.ofNat 64 (cntN (tabOf m))
  rsi : reg st.data .rsi = rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + 2))
  rdx : reg st.data .rdx = vP m p i + BitVec.ofNat 64 (8 * csOf (tabOf m))
  r8 : reg st.data .r8 = BitVec.ofNat 64 (gpowN m)
  r9 : reg st.data .r9 = gpowP m
  r10 : reg st.data .r10 = fw m 32
  rdi : reg st.data .rdi = BitVec.ofNat 64 (pcOf m (rowOf t j i))
  rax : reg st.data .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i))
  rcx : reg st.data .rcx = BitVec.ofNat 64 (tabOf m)
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  cf : CallFrame m (G m) (wsP m t c p j i) st.data
  vals : SlotsW cv m (rowOf t j i) (vP m p i)
    (fun k => k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + q)) st.data.dmem

/-- **The dispatch on the table** (217): the operands and counts written. -/
structure At217 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 217)
  fix : Fix cv m t j c p i st
  lt : rowOf t j i < nRows m
  r10 : reg st.data .r10 = fw m 32
  rdi : reg st.data .rdi = BitVec.ofNat 64 (pcOf m (rowOf t j i))
  rax : reg st.data .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i))
  rcx : reg st.data .rcx = BitVec.ofNat 64 (tabOf m)
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  cf : CallFrame m (G m) (wsP m t c p j i) st.data
  vals : SlotsW cv m (rowOf t j i) (vP m p i)
    (fun k => k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m))) st.data.dmem

/-- **The reads loop** (335), read `e` of a table but `SET` and `KECCAK`: RDI the read's entry, RDX the entries' end,
RSI `mem`; the offset operands copied to the frame; the reads before `e` written. -/
structure At335 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i e : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 335)
  fix : Fix cv m t j c p i st
  lt : rowOf t j i < nRows m
  tab : tabOf m < 5 ∧ tabOf m ≠ 2
  elt : e < (readsT (tabOf m)).length
  rdi : reg st.data .rdi = (Labels.label (rdL (tabOf m))).toBitVec + BitVec.ofNat 64 (24 * e)
  rdx : reg st.data .rdx = (Labels.label (rdL (tabOf m))).toBitVec + BitVec.ofNat 64 (24 * (readsT (tabOf m)).length)
  rsi : reg st.data .rsi = fw m 8
  rax : reg st.data .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i))
  rcx : reg st.data .rcx = BitVec.ofNat 64 (tabOf m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (widthOf m)
  rbp : reg st.data .rbp = chE m t
  r12 : reg st.data .r12 = BitVec.ofNat 64 (sl m t j - i)
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  cf : CallFrame m (G m) (wsP m t c p j i) st.data
  ofs : ∀ q < 3, wordN st.data.dmem (G m + BitVec.ofNat 64 (276 + 4 * q)) 4 = BitVec.ofNat 64 (offs m (rowOf t j i) q)
  vals : SlotsW cv m (rowOf t j i) (vP m p i)
    (fun k => k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m)) ∨
      ReadsW (tabOf m) e k) st.data.dmem

/-- **The row's tail** (393): R12 the rows left, R13 the row's values, R14 and RBX the width, RBP the chunks' end;
rows to `i` staged. -/
structure At393 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 393)
  fix : Fix cv m t j c p i st
  r12 : reg st.data .r12 = BitVec.ofNat 64 (sl m t j - i)
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (widthOf m)
  rbp : reg st.data .rbp = chE m t
  cf : CallFrame m (G m) (wsW m t c p j i) st.data
  next : Staged cv m t j p (i + 1) st.data.dmem

/-! ## The steps -/

/-- A trace row's head to the operands loop. -/
def Row116 (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At116 k cv m t j c p i st → rowOf t j i < nRows m →
    Eventually (stepX) (At170 k cv m t j c p i 0) st

/-- A padding row, to the row's tail. -/
def Pad116 (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At116 k cv m t j c p i st → nRows m ≤ rowOf t j i →
    Eventually (stepX) (At393 k cv m t j c p i) st

/-- One operand. -/
def Op170 (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i n st, At170 k cv m t j c p i n st →
    Eventually (stepX) (fun st' => At170 k cv m t j c p i (n + 1) st' ∨ At208 k cv m t j c p i 0 st') st

/-- One count. -/
def Cnt208 (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i q st, At208 k cv m t j c p i q st →
    Eventually (stepX) (fun st' => At208 k cv m t j c p i (q + 1) st' ∨ At217 k cv m t j c p i st') st

/-- The dispatch but `KECCAK`: `SET` to the tail, the others to their reads. -/
def Disp217 (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At217 k cv m t j c p i st → tabOf m ≠ 5 →
    Eventually (stepX) (fun st' => At393 k cv m t j c p i st' ∨ At335 k cv m t j c p i 0 st') st

/-- `KECCAK`: its free limb and outputs, to the tail. -/
def Kec217 (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At217 k cv m t j c p i st → tabOf m = 5 →
    Eventually (stepX) (At393 k cv m t j c p i) st

/-- One read, but `JUMP`'s last. -/
def Rd335 (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i e st, At335 k cv m t j c p i e st → ¬(tabOf m = 4 ∧ e = 2) →
    Eventually (stepX) (fun st' => At335 k cv m t j c p i (e + 1) st' ∨ At393 k cv m t j c p i st') st

/-- `JUMP`'s last read, `w = c⁻¹` and `b = [c ≠ 0]`, to the tail. -/
def Jmp335 (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At335 k cv m t j c p i 2 st → tabOf m = 4 →
    Eventually (stepX) (At393 k cv m t j c p i) st

/-- The row's tail to the next row's head or the rows' end. -/
def Tail393 (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At393 k cv m t j c p i st →
    Eventually (stepX) (fun st' => At116 k cv m t j c p (i + 1) st' ∨ At404 k cv m t j c p st') st

end

end

end X86.Pilot.NC10RowCuts
