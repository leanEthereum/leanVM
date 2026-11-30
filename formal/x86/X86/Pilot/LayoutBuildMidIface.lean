module

public import X86.Pilot.LayoutBuildIface

/-!
# `cpu::layout::build`: `MidOk`'s interface

Block 14 to the tables' loop, in parts joined by `midOk_of`:

- `WinOk` (block 14 to the split's outer head, directive 124): the windows' vector (`__rust_alloc(16 ncol, 8)`),
  every entry `(8, 0)` (loop 106);
- `OuterOk` (124 to the inner head 130) and `InnerOk` (130 to 130, 124, or past `from_elem` to 159): `split_stack`,
  sizes `d` from `MAX_STACKED_LOG` down, each size's columns in order (`pS`: the words carved before column `c` at
  size `d`), then `virt = vec![0; 25 steps]`;
- `LanesOk` (159 to 216): the output lanes' windows in `virt` (loop 173), `q_keccak`'s window cut to the committed
  states, the spare runs (loop 200);
- `TailOk` (216 to the tables' loop at table 0): the inputs, the outputs, `FillCtx`.

Every cut keeps `MK`: the frame, the buffers owned and apart, `g_powers`' words, `q` zero, `Keep`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-! ## The split's progress -/

/-- Column `c'` is carved at progress `(d, c)`: a carved size above `d`, or size `d` and before `c`. -/
def cvb (nv : Nat → Nat) (d c c' : Nat) : Bool :=
  decide (nv c' ≤ maxStackedLog) && (decide (d < nv c') || (decide (nv c' = d) && decide (c' < c)))

/-- The words carved at progress `(d, c)`, over the first `n` columns. -/
def pS (nv : Nat → Nat) (d c : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pS nv d c n + if cvb nv d c n then 2 ^ nv n else 0

/-- A KECCAK column riding a spare run, and its run's index (`spare_local`'s inverse). -/
def spareIdx (c : Nat) : Nat := if c < kBase + 15 then c - kBase else c - kBase - 50
def isSpare (j c : Nat) : Prop := kBase ≤ c ∧ (c < kBase + 15 ∨ kBase + 65 ≤ c) ∧ spareIdx c < j

instance (j c : Nat) : Decidable (isSpare j c) := by unfold isSpare; infer_instance

section
variable [XHost]

/-- **The windows at the split's progress `(d, c)`**: `(pointer, length)`; `(8, 0)` for a column not carved yet. -/
def winS (m : MachineData) (Q : BitVec 64) (d c c' : Nat) : BitVec 64 × BitVec 64 :=
  if cvb (nv m) d c c' then (Q + BitVec.ofNat 64 (8 * wpos0 (nv m) (ncol m) c'), BitVec.ofNat 64 (2 ^ nv m c'))
  else (8#64, 0#64)

/-- **The windows after the split**, `i` output lanes in `virt`, `q_keccak`'s window cut (`k4`), `j` spare runs. -/
def winV (m : MachineData) (Q P : BitVec 64) (i : Nat) (k4 : Bool) (j c : Nat) : BitVec 64 × BitVec 64 :=
  if outCol ≤ c ∧ c < outCol + i then
    (P + BitVec.ofNat 64 (8 * ((c - outCol) * steps m)), BitVec.ofNat 64 (steps m))
  else if isSpare j c then
    (Q + BitVec.ofNat 64 (8 * (wpos0 (nv m) (ncol m) 4 + slots * steps m + spareIdx c * steps m)),
      BitVec.ofNat 64 (steps m))
  else if k4 ∧ c = 4 then (Q + BitVec.ofNat 64 (8 * wpos0 (nv m) (ncol m) 4), BitVec.ofNat 64 (slots * steps m))
  else winS m Q 0 (ncol m) c

end

/-- The windows' vector at `Wp`, its first `n` entries `f`'s. -/
def WinsW (d : DataMem) (Wp : BitVec 64) (f : Nat → BitVec 64 × BitVec 64) (n : Nat) : Prop :=
  ∀ c < n, word d (Wp + BitVec.ofNat 64 (16 * c)) = (f c).1 ∧ word d (Wp + BitVec.ofNat 64 (16 * c + 8)) = (f c).2

/-! ## The frame's words -/

/-- Block 14's, the split's (24, 208), the call to `from_elem`'s (552 to 576, 56), `virt`'s vector (600). -/
def L14w (m : MachineData) (G : BitVec 64) : List (Nat × BitVec 64) :=
  [(16, progP m), (64, execP m), (232, BitVec.ofNat 64 (qn m)), (368, BitVec.ofNat 64 (gpn m)), (376, G),
    (384, BitVec.ofNat 64 (gpn m)), (592, BitVec.ofNat 64 (cells m))]
def LOw (m : MachineData) : List (Nat × BitVec 64) := [(24, BitVec.ofNat 64 (ncol m)), (208, execP m + 56#64)]
def LSw (m : MachineData) (Q Wp : BitVec 64) : List (Nat × BitVec 64) :=
  [(552, BitVec.ofNat 64 (ncol m)), (560, Q), (568, BitVec.ofNat 64 (qn m)), (576, outOf m), (56, Wp)]
def LPw (m : MachineData) (P : BitVec 64) (cap : Nat) : List (Nat × BitVec 64) :=
  [(600, BitVec.ofNat 64 cap), (608, P), (616, BitVec.ofNat 64 (lanes * steps m))]

section
variable [AllocModel] [XHost]

/-- **What every cut of `MidOk` keeps**, over the buffers `bs` (`g_powers`' first, `q`'s second). -/
structure MK (D : Nat) (m : MachineData) (G Q : BitVec 64) (bs : List (BitVec 64 × Nat)) (d : MachineData) :
    Prop where
  cf : CallFrame m (F m) (ws m) d
  own : ∀ b ∈ bs, Own m d.dmem b.1 b.2
  dj : Disj bs
  gV : GpAt m d.dmem G
  qZ : ∀ j < qn m, word d.dmem (Q + BitVec.ofNat 64 (8 * j)) = 0
  kp : Keep D m d.dmem

/-- The buffers through the split: `g_powers`', `q`, the windows. -/
def bs3 (m : MachineData) (G Q Wp : BitVec 64) : List (BitVec 64 × Nat) :=
  [(G, 8 * gpn m), (Q, 8 * qn m), (Wp, 16 * ncol m)]

/-! ## The cuts -/

/-- **The split's outer head** (directive 124) at size `d`, the larger sizes carved: RAX `d`, RCX 1, RSI and RDX the
next word of `q` and the words left, RBX the placements, R10 the windows, R11 and R14 their count. -/
structure AtO (D k : Nat) (m : MachineData) (G Q Wp : BitVec 64) (d : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 124)
  d30 : d ≤ maxStackedLog
  rsp : rspOf st.data = F m
  rax : reg st.data .rax = BitVec.ofNat 64 d
  rcx : reg st.data .rcx = 1#64
  rsi : reg st.data .rsi = Q + BitVec.ofNat 64 (8 * pS (nv m) d 0 (ncol m))
  rdx : reg st.data .rdx = BitVec.ofNat 64 (qn m - pS (nv m) d 0 (ncol m))
  rbx : reg st.data .rbx = plP m
  rbp : reg st.data .rbp = Q
  r10 : reg st.data .r10 = Wp
  r11 : reg st.data .r11 = BitVec.ofNat 64 (ncol m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (qn m)
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (ncol m)
  r15 : reg st.data .r15 = outOf m
  fw : WordsAt st.data.dmem (F m) (L14w m G ++ LOw m)
  win : WinsW st.data.dmem Wp (winS m Q d 0) (ncol m)
  kk : MK D m G Q (bs3 m G Q Wp) st.data

/-- **The split's inner head** (directive 130) at size `d`, column `c`: RDI `2^d`, R8 the columns left, R9 `16 c`. -/
structure AtI (D k : Nat) (m : MachineData) (G Q Wp : BitVec 64) (d c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 130)
  d30 : d ≤ maxStackedLog
  c_lt : c < ncol m
  rsp : rspOf st.data = F m
  rax : reg st.data .rax = BitVec.ofNat 64 d
  rcx : reg st.data .rcx = 1#64
  rsi : reg st.data .rsi = Q + BitVec.ofNat 64 (8 * pS (nv m) d c (ncol m))
  rdx : reg st.data .rdx = BitVec.ofNat 64 (qn m - pS (nv m) d c (ncol m))
  rdi : reg st.data .rdi = BitVec.ofNat 64 (2 ^ d)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (ncol m - c)
  r9 : reg st.data .r9 = BitVec.ofNat 64 (16 * c)
  rbx : reg st.data .rbx = plP m
  rbp : reg st.data .rbp = Q
  r10 : reg st.data .r10 = Wp
  r11 : reg st.data .r11 = BitVec.ofNat 64 (ncol m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (qn m)
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (ncol m)
  r15 : reg st.data .r15 = outOf m
  fw : WordsAt st.data.dmem (F m) (L14w m G ++ LOw m)
  win : WinsW st.data.dmem Wp (winS m Q d c) (ncol m)
  kk : MK D m G Q (bs3 m G Q Wp) st.data

/-- **`virt` allocated** (directive 159): `from_elem`'s vector at 600 (capacity `cap`, buffer `P`, its words zero),
RBX its address, RBP `steps`, R12 `taus[KECCAK] mod 64`. -/
structure At159 (D k : Nat) (m : MachineData) (G Q Wp P : BitVec 64) (cap : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 159)
  rsp : rspOf st.data = F m
  rbx : reg st.data .rbx = F m + 600#64
  rbp : reg st.data .rbp = BitVec.ofNat 64 (steps m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tau m 5 % 64)
  r13 : reg st.data .r13 = layP m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (ncol m)
  r15 : reg st.data .r15 = outOf m
  fw : WordsAt st.data.dmem (F m) (L14w m G ++ LOw m ++ LSw m Q Wp ++ LPw m P cap)
  win : WinsW st.data.dmem Wp (winS m Q 0 (ncol m)) (ncol m)
  capB : lanes * steps m ≤ cap ∧ cap * 8 < 2 ^ 63
  pZ : ∀ t < lanes * steps m, word st.data.dmem (P + BitVec.ofNat 64 (8 * t)) = 0
  kk : MK D m G Q (bs3 m G Q Wp ++ [(P, 8 * cap)]) st.data

/-- **The windows final** (directive 216): R8 the execution, R13 the layout. -/
structure AtV (D k : Nat) (m : MachineData) (G Q Wp P : BitVec 64) (cap : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 216)
  rsp : rspOf st.data = F m
  r8 : reg st.data .r8 = execP m
  r13 : reg st.data .r13 = layP m
  fw : WordsAt st.data.dmem (F m) (L14w m G ++ LOw m ++ LSw m Q Wp ++ LPw m P cap)
  win : WinsW st.data.dmem Wp (winV m Q P lanes true (nSpare (nv m) (steps m))) (ncol m)
  capB : lanes * steps m ≤ cap ∧ cap * 8 < 2 ^ 63
  pZ : ∀ t < lanes * steps m, word st.data.dmem (P + BitVec.ofNat 64 (8 * t)) = 0
  kk : MK D m G Q (bs3 m G Q Wp ++ [(P, 8 * cap)]) st.data

/-! ## The parts -/

variable (D : Nat) (TP : MachineData → Prop) (V : Vals) (k : Nat)

/-- **The windows' vector** (block 14 to the split). -/
def WinOk : Prop :=
  ∀ m G Q st, Pre D TP m → At14 D k m G Q st →
    Eventually stepX (fun st' => ∃ Wp, AtO D k m G Q Wp maxStackedLog st') st

/-- **The outer head** to the inner one. -/
def OuterOk : Prop :=
  ∀ m G Q Wp d st, Pre D TP m → AtO D k m G Q Wp d st → Eventually stepX (AtI D k m G Q Wp d 0) st

/-- **One column of the split**: the next column, the next size, or past the last one `virt` allocated. -/
def InnerOk : Prop :=
  ∀ m G Q Wp d c st, Pre D TP m → AtI D k m G Q Wp d c st →
    Eventually stepX (fun st' => (c + 1 < ncol m ∧ AtI D k m G Q Wp d (c + 1) st') ∨
      (c + 1 = ncol m ∧ 0 < d ∧ AtO D k m G Q Wp (d - 1) st') ∨
      (c + 1 = ncol m ∧ d = 0 ∧ ∃ P cap, At159 D k m G Q Wp P cap st')) st

/-- **The output lanes' and spare runs' windows** (159 to 216). -/
def LanesOk : Prop :=
  ∀ m G Q Wp P cap st, Pre D TP m → At159 D k m G Q Wp P cap st → Eventually stepX (AtV D k m G Q Wp P cap) st

/-- **The inputs, the outputs, `FillCtx`** (216 to the tables' loop). -/
def TailOk : Prop :=
  ∀ m G Q Wp P cap st, Pre D TP m → AtV D k m G Q Wp P cap st →
    Eventually stepX (fun st' => ∃ B : Bufs, B.G = G ∧ B.Q = Q ∧ AtL D V k m B 0 st') st

variable {D TP V k}

/-- The inner loop at size `d`, from column `c`. -/
theorem innerLoop (hi : InnerOk D TP k) {m : MachineData} (hpre : Pre D TP m) {G Q Wp : BitVec 64} {d : Nat} :
    ∀ c st, AtI D k m G Q Wp d c st → Eventually stepX (fun st' => (0 < d ∧ AtO D k m G Q Wp (d - 1) st') ∨
      (d = 0 ∧ ∃ P cap, At159 D k m G Q Wp P cap st')) st := fun c st h =>
  Sym.loop
    (Q := fun st' => (0 < d ∧ AtO D k m G Q Wp (d - 1) st') ∨ (d = 0 ∧ ∃ P cap, At159 D k m G Q Wp P cap st'))
    (fun r st => ∃ c, r = ncol m - c ∧ AtI D k m G Q Wp d c st)
    (fun _ st ⟨c, hr, hc⟩ => (hi m G Q Wp d c st hpre hc).mono fun st' h' => by
      rcases h' with ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · exact .inr ⟨_, by have := hc.c_lt; omega, c + 1, rfl, h2⟩
      · exact .inl (.inl ⟨h1, h2⟩)
      · exact .inl (.inr ⟨h1, h2⟩))
    ⟨c, rfl, h⟩

/-- The split, from size `d`. -/
theorem outerLoop (ho : OuterOk D TP k) (hi : InnerOk D TP k) {m : MachineData} (hpre : Pre D TP m)
    {G Q Wp : BitVec 64} : ∀ d st, AtO D k m G Q Wp d st →
      Eventually stepX (fun st' => ∃ P cap, At159 D k m G Q Wp P cap st') st := fun d st h =>
  Sym.loop (Q := fun st' => ∃ P cap, At159 D k m G Q Wp P cap st') (fun r st => ∃ d, r = d ∧ AtO D k m G Q Wp d st)
    (fun _ st ⟨d, hr, hd⟩ => ((ho m G Q Wp d st hpre hd).bind fun st1 h1 => innerLoop hi hpre 0 st1 h1).mono
      fun st' h' => by
        rcases h' with ⟨h1, h2⟩ | ⟨-, h2⟩
        · exact .inr ⟨d - 1, by omega, d - 1, rfl, h2⟩
        · exact .inl h2)
    ⟨d, rfl, h⟩

/-- **`MidOk`** from its parts. -/
theorem midOk_of (h1 : WinOk D TP k) (h2 : OuterOk D TP k) (h3 : InnerOk D TP k) (h4 : LanesOk D TP k)
    (h5 : TailOk D TP V k) : MidOk D TP V k := fun m G Q st hpre h =>
  (h1 m G Q st hpre h).bind fun st ⟨_, h⟩ => (outerLoop h2 h3 hpre _ st h).bind fun st ⟨_, _, h⟩ =>
    (h4 m G Q _ _ _ st hpre h).bind fun st h => h5 m G Q _ _ _ st hpre h

end

end

end X86.Pilot.LayoutBuild
