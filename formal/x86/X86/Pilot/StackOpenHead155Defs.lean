module

public import X86.Pilot.StackOpenHeadDefs

/-!
# `stack_open::open`'s head, directives 155 to 281: `coordinate_weights` (interface)

The asm (`.LStack_open_open_f2283302_23` to `_27`): for each turn `w < 128` (RCX, saved at frame 48) the basis element
`1 << w` (R15 low, R12 high); two stage descriptors at frame 3336 (`[ptr, len, sq]`, 24 bytes each: the challenges
8 to 15 at frame 432 squared once, then 0 to 7 at frame 304 squared eight times); for each stage (RAX, the flag "last"
in RSI's low bit, saved at frame 72) the fold over its eight coefficients (R9, the end at frame 56): the product
`field::mul(c, base)` (at frames 80 and 40), the base squared `sq` times (EBP; `vpclmulqdq` per limb, `try_map(reduce)`
into frame 192), the accumulator (R8 low, RDI high) xored with the product; the stage's result the next stage's base;
the last stage's stored at frame `1264 + 16 w`. After the 128 turns the 2048 bytes are copied to frame 3320 (cut 281).

Cuts: `At159 w`, `At179 w s`, `At195 w s j` (coefficient `j` next), `At209 w s j k` (`k` squarings done), sharing
`Fix155` (the body, the config, the claims' `Vec`, the vectors apart, the challenges at frame 304, the outputs so far,
the rest of the program). Steps `H155a` (to 159), `H159`, `H179`, `H195` (the product, to 209), `H209` (a squaring;
then the next coefficient, stage, turn, or the copy). `h155` composes them by one `loop_up` over a position index
(`Pos.idx`), each step moving to a later position.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec

@[expose] public section

/-! ## The stages in the model -/

/-- One coefficient of a stage: the product added, the base squared `sq` times. -/
def stepF (sq : Nat) (p : V × V) (c : V) : V × V := (p.1 ^^^ mulE c p.2, Nat.repeat sqE sq p.2)

/-- A stage after its first `j` coefficients: the accumulator and the base. -/
def stSt (sq : Nat) (cs : List V) (base : V) (j : Nat) : V × V := (cs.take j).foldl (stepF sq) (0, base)

theorem stSt_succ (sq : Nat) (cs : List V) (base : V) {j : Nat} (hj : j < cs.length) :
    stSt sq cs base (j + 1) = stepF sq (stSt sq cs base j) (cs.getD j 0) := by
  unfold stSt
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some]

theorem stage_stSt (sq : Nat) (cs : List V) (base : V) : stage sq cs base = (stSt sq cs base cs.length).1 := by
  unfold stage stSt
  rw [List.take_length]
  rfl

/-- Stage `s`'s squarings, coefficients, frame offset; its base for the turn `w`. -/
def sqOf (s : Nat) : Nat := if s = 0 then 1 else 8
def csOf (ch : List V) (s : Nat) : List V := if s = 0 then ch.drop 8 else ch.take 8
def cOff (s : Nat) : Nat := if s = 0 then 432 else 304
def baseOf (ch : List V) (w s : Nat) : V :=
  if s = 0 then BitVec.ofNat 128 (2 ^ w) else stage 1 (ch.drop 8) (BitVec.ofNat 128 (2 ^ w))

theorem applyMap_stages (ch : List V) (w : Nat) :
    applyMap ch (BitVec.ofNat 128 (2 ^ w)) = stage (sqOf 1) (csOf ch 1) (baseOf ch w 1) := rfl

theorem baseOf_one (ch : List V) (w : Nat) : baseOf ch w 1 = stage (sqOf 0) (csOf ch 0) (baseOf ch w 0) := rfl

/-! ## The cuts -/

section
variable [XHostV] [AllocModel]

/-- The stage descriptors at frame 3336. -/
structure DescAt (m : MachineData) (d : DataMem) : Prop where
  p0 : word d (at' (B m) 3336) = at' (B m) 432
  l0 : word d (at' (B m) 3344) = BitVec.ofNat 64 8
  q0 : wordN d (at' (B m) 3352) 4 = BitVec.ofNat 64 1
  p1 : word d (at' (B m) 3360) = at' (B m) 304
  l1 : word d (at' (B m) 3368) = BitVec.ofNat 64 8
  q1 : wordN d (at' (B m) 3376) 4 = BitVec.ofNat 64 8

/-- What every cut of `coordinate_weights` keeps, the challenges `ch`: the body, the config, the claims' `Vec`, the
vectors apart, the challenges at frame 304, RBX frame 688 and R14 frame 192, the rest of the program. -/
structure Fix155 (C : Callees) (K : Nat) (m : MachineData) (ch : List V) (st : MachineState) : Prop where
  bd : Body K m st
  cfg : CfgF m st.data.dmem
  clv : ClV m st.data.dmem
  sep : ∃ dg, PsSep K m dg st.data.dmem
  chAt : esAt st.data.dmem (at' (B m) 304) 16 = ch
  rbx : reg st.data .rbx = at' (B m) 688
  r14 : reg st.data .r14 = at' (B m) 192
  cont : Cont (whole C m) (psOf m.dmem (psP m))
    (restBasis C (cfgOf m) (oracleAt m.dmem (comP m)) (logN m) (stackOf m) (claimsOf m) (ringOf m) (coordWeights ch))
    (psOf st.data.dmem (psP m))
  fw : WordsAt st.data.dmem (B m) (frameWs m)

/-- **Cut 159**, turn `w < 128`: RCX `w`, RDX frame 3336, the first `w` outputs at frame 1264. -/
structure At159 (C : Callees) (K k : Nat) (m : MachineData) (ch : List V) (w : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 159)
  fx : Fix155 C K m ch st
  lt : w < 128
  rcx : reg st.data .rcx = BitVec.ofNat 64 w
  rdx : reg st.data .rdx = at' (B m) 3336
  out : esAt st.data.dmem (at' (B m) 1264) w = (coordWeights ch).take w

/-- **Cut 179**, stage `s < 2` of turn `w`: RAX `s`, RSI's low bit "last", RDX frame 3336, the descriptors, `w` at
frame 48, the stage's base in R12:R15. -/
structure At179 (C : Callees) (K k : Nat) (m : MachineData) (ch : List V) (w s : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 179)
  fx : Fix155 C K m ch st
  lt : w < 128
  ls : s < 2
  rax : reg st.data .rax = BitVec.ofNat 64 s
  rsi : (reg st.data .rsi).toNat % 2 = s
  rdx : reg st.data .rdx = at' (B m) 3336
  desc : DescAt m st.data.dmem
  w48 : word st.data.dmem (at' (B m) 48) = BitVec.ofNat 64 w
  base : pair (reg st.data .r12) (reg st.data .r15) = baseOf ch w s
  out : esAt st.data.dmem (at' (B m) 1264) w = (coordWeights ch).take w

/-- What cuts 195 and 209 keep of stage `s` of turn `w`: the descriptors, `w` at 48, the stage's end at 56, the flag
at 72, R13 the squarings. -/
structure St155 (m : MachineData) (w s : Nat) (st : MachineState) : Prop where
  lt : w < 128
  ls : s < 2
  desc : DescAt m st.data.dmem
  w48 : word st.data.dmem (at' (B m) 48) = BitVec.ofNat 64 w
  w56 : word st.data.dmem (at' (B m) 56) = at' (B m) (cOff s + 128)
  w72 : (word st.data.dmem (at' (B m) 72)).toNat % 2 = s
  r13 : reg st.data .r13 = BitVec.ofNat 64 (sqOf s)

/-- **Cut 195**, coefficient `j < 8` of stage `s` next: R9 its address, the accumulator in RDI:R8 and the base in
R12:R15 those of the stage's first `j` coefficients. -/
structure At195 (C : Callees) (K k : Nat) (m : MachineData) (ch : List V) (w s j : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 195)
  fx : Fix155 C K m ch st
  sg : St155 m w s st
  lj : j < 8
  r9 : reg st.data .r9 = at' (B m) (cOff s + 16 * j)
  acc : pair (reg st.data .rdi) (reg st.data .r8) = (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).1
  base : pair (reg st.data .r12) (reg st.data .r15) = (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).2
  out : esAt st.data.dmem (at' (B m) 1264) w = (coordWeights ch).take w

/-- **Cut 209**, `k` of coefficient `j`'s squarings done: EBP `k`; the coefficient's address at frame 16, the
accumulator at frames 8 (high) and 24 (low), the product at 40 (high) and 80 (low); the base squared `k` times in
R12:R15. -/
structure At209 (C : Callees) (K k : Nat) (m : MachineData) (ch : List V) (w s j i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 209)
  fx : Fix155 C K m ch st
  sg : St155 m w s st
  lj : j < 8
  li : i < sqOf s
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  w16 : word st.data.dmem (at' (B m) 16) = at' (B m) (cOff s + 16 * j)
  acc : pair (word st.data.dmem (at' (B m) 8)) (word st.data.dmem (at' (B m) 24)) =
    (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).1
  prod : pair (word st.data.dmem (at' (B m) 40)) (word st.data.dmem (at' (B m) 80)) =
    mulE ((csOf ch s).getD j 0) (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).2
  base : pair (reg st.data .r12) (reg st.data .r15) =
    Nat.repeat sqE i (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).2
  out : esAt st.data.dmem (at' (B m) 1264) w = (coordWeights ch).take w

/-! ## The steps -/

/-- **To the turns' loop.** -/
def H155a (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ st, At155 C K k m st →
    Eventually stepX (At159 C K k m (esAt st.data.dmem (at' (B m) 304) 16) 0) st

/-- **A turn's head**: the basis element, the descriptors, to the first stage. -/
def H159 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ ch w st, At159 C K k m ch w st → Eventually stepX (At179 C K k m ch w 0) st

/-- **A stage's head**: to its first coefficient. -/
def H179 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ ch w s st, At179 C K k m ch w s st → Eventually stepX (At195 C K k m ch w s 0) st

/-- **A coefficient's product**, to its first squaring. -/
def H195 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ ch w s j st, At195 C K k m ch w s j st → Eventually stepX (At209 C K k m ch w s j 0) st

/-- Where a squaring leads: the next squaring, the next coefficient, the next stage, the next turn, or the copy. -/
def Next209 (C : Callees) (K k : Nat) (m : MachineData) (ch : List V) (w s j i : Nat) (st : MachineState) : Prop :=
  At209 C K k m ch w s j (i + 1) st ∨ At195 C K k m ch w s (j + 1) st ∨ (s = 0 ∧ At179 C K k m ch w 1 st) ∨
    At159 C K k m ch (w + 1) st ∨ ∃ phi, At281 C K k m phi st

/-- **A squaring** (`try_map(reduce)`), then on. -/
def H209 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ ch w s j i st, At209 C K k m ch w s j i st →
    Eventually stepX (Next209 C K k m ch w s j i) st

end

/-! ## The composition -/

theorem sqOf_le (s : Nat) : sqOf s ≤ 8 := by unfold sqOf; split <;> omega

/-- A cut's position in the execution order. -/
def pos159 (w : Nat) : Nat := 400 * w
def pos179 (w s : Nat) : Nat := 400 * w + 1 + 200 * s
def pos195 (w s j : Nat) : Nat := 400 * w + 2 + 200 * s + 20 * j
def pos209 (w s j i : Nat) : Nat := 400 * w + 3 + 200 * s + 20 * j + i

section
variable [XHostV] [AllocModel]

/-- A cut at a position at least `n`. -/
def Cut155 (C : Callees) (K k : Nat) (m : MachineData) (ch : List V) (n : Nat) (st : MachineState) : Prop :=
  (∃ w, n ≤ pos159 w ∧ At159 C K k m ch w st) ∨ (∃ w s, n ≤ pos179 w s ∧ At179 C K k m ch w s st) ∨
    (∃ w s j, n ≤ pos195 w s j ∧ At195 C K k m ch w s j st) ∨
    (∃ w s j i, n ≤ pos209 w s j i ∧ At209 C K k m ch w s j i st)

/-- **`H155` from its steps.** -/
theorem h155 {C : Callees} {K k : Nat} (ha : H155a C K k) (h159 : H159 C K k) (h179 : H179 C K k)
    (h195 : H195 C K k) (h209 : H209 C K k) : H155 C K k := by
  intro m hpre st a
  let ch := esAt st.data.dmem (at' (B m) 304) 16
  have bound : ∀ n st, Cut155 C K k m ch n st → n < 400 * 128 := fun n st h => by
    rcases h with ⟨w, hn, h⟩ | ⟨w, s, hn, h⟩ | ⟨w, s, j, hn, h⟩ | ⟨w, s, j, i, hn, h⟩
    · have := h.lt; unfold pos159 at hn; omega
    · have := h.lt; have := h.ls; unfold pos179 at hn; omega
    · have := h.sg.lt; have := h.sg.ls; have := h.lj; unfold pos195 at hn; omega
    · have := h.sg.lt; have := h.sg.ls; have := h.lj; have := h.li; have := sqOf_le s; unfold pos209 at hn
      omega
  have step : ∀ n st, Cut155 C K k m ch n st →
      Eventually stepX (fun st' => Cut155 C K k m ch (n + 1) st' ∨ ∃ phi, At281 C K k m phi st') st := by
    intro n st h
    rcases h with ⟨w, hn, h⟩ | ⟨w, s, hn, h⟩ | ⟨w, s, j, hn, h⟩ | ⟨w, s, j, i, hn, h⟩
    · rcases Nat.lt_or_ge n (pos159 w) with hl | hl
      · exact .done _ (.inl (.inl ⟨w, hl, h⟩))
      refine Eventually.mono (h159 m hpre ch w st h) fun st' h' => .inl (.inr (.inl ⟨w, 0, ?_, h'⟩))
      unfold pos159 at hn hl; unfold pos179; omega
    · rcases Nat.lt_or_ge n (pos179 w s) with hl | hl
      · exact .done _ (.inl (.inr (.inl ⟨w, s, hl, h⟩)))
      refine Eventually.mono (h179 m hpre ch w s st h) fun st' h' => .inl (.inr (.inr (.inl ⟨w, s, 0, ?_, h'⟩)))
      unfold pos179 at hn hl; unfold pos195; omega
    · rcases Nat.lt_or_ge n (pos195 w s j) with hl | hl
      · exact .done _ (.inl (.inr (.inr (.inl ⟨w, s, j, hl, h⟩))))
      refine Eventually.mono (h195 m hpre ch w s j st h) fun st' h' =>
        .inl (.inr (.inr (.inr ⟨w, s, j, 0, ?_, h'⟩)))
      unfold pos195 at hn hl; unfold pos209; omega
    · rcases Nat.lt_or_ge n (pos209 w s j i) with hl | hl
      · exact .done _ (.inl (.inr (.inr (.inr ⟨w, s, j, i, hl, h⟩))))
      have hs := h.sg.ls
      have hj := h.lj
      have hi := h.li
      have hq := sqOf_le s
      refine Eventually.mono (h209 m hpre ch w s j i st h) fun st' h' => ?_
      unfold pos209 at hn hl
      rcases h' with h' | h' | ⟨rfl, h'⟩ | h' | h'
      · exact .inl (.inr (.inr (.inr ⟨w, s, j, i + 1, by unfold pos209; omega, h'⟩)))
      · exact .inl (.inr (.inr (.inl ⟨w, s, j + 1, by unfold pos195; omega, h'⟩)))
      · exact .inl (.inr (.inl ⟨w, 1, by unfold pos179; omega, h'⟩))
      · exact .inl (.inl ⟨w + 1, by unfold pos159; omega, h'⟩)
      · exact .inr h'
  exact Eventually.bind (ha m hpre st a) fun st1 h1 =>
    loop_up (I := Cut155 C K k m ch) (Q := fun st' => ∃ phi, At281 C K k m phi st') (N := 400 * 128) bound step 0
      st1 (.inl ⟨0, Nat.zero_le _, h1⟩)

end

end

end X86.Pilot.StackOpenHead
