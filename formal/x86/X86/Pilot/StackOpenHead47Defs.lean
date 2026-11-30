module

public import X86.Pilot.StackOpenHeadDefs
public import X86.Pilot.Reg0Inv

/-!
# `stack_open::open`'s head, directives 47 to 142: the collect, the assertions' loops, the grind (interface)

From `At47` (the block of `n + 1` slots at RAX, `n` the point claims): the collect (loop 56, slot `j` the address of
point claim `j`, then slot `n` the OOD claim's, frame 1056), the ring's assertions (alignment and inside the stack,
directives 65 to 86), the points' lengths (loop 95, each `qkeccak_vars`), the claims' ranges (loop 118, through the
block's pointers), the claims' count (at most 512), then `grind(13)` (back at 142). Every assertion's panic (`ud2` at
1385) is refuted by `Pre.ck`.

The cuts keep the block (`Blk` and its slots) and the registers the rest reads; the steps `H47a` (47 to 56 or 62),
`H56` (a collect turn), `H62` (the OOD claim's slot, the ring's assertions), `H95` (a point), `H118` (a claim, or after
the last the grind) give `H47` (`h47`) by `loop_up`.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The ring's points: their count, their headers' block. -/
def nPts (m : MachineData) : Nat := lenAt m.dmem (rgP m)
def ptsP (m : MachineData) : BitVec 64 := ptrAt m.dmem (rgP m)

/-- **The claims' block** at `p` (`n + 1` slots, fresh since the entry), its first `j` slots the point claims'
addresses. -/
structure ClBlk (m : MachineData) (d : DataMem) (p : BitVec 64) (j : Nat) : Prop where
  blk : WdcModel.Blk m d p (clN m + 1)
  el : ∀ i < j, word d (at' p (8 * i)) = at' (clP m) (32 * i)
  cm : CfgMiss m d p ((clN m + 1) * 8)

/-- **Cut 56**, the collect's head, slot `j < n` next: RDI `j`, R15 point claim `j`'s address, R14 `n`, RBX `&ring`,
R12 frame 1264 (the capacity `n + 1` there). -/
structure At56 (C : Callees) (K k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 56)
  bd : Body K m st
  cfg : CfgF m st.data.dmem
  lt : j < clN m
  rdi : reg st.data .rdi = BitVec.ofNat 64 j
  r15 : reg st.data .r15 = at' (clP m) (32 * j)
  r14 : reg st.data .r14 = reg m .r8
  rbx : reg st.data .rbx = reg m .r9
  r12 : reg st.data .r12 = at' (B m) 1264
  cb : ClBlk m st.data.dmem (reg st.data .rax) j
  w1264 : word st.data.dmem (at' (B m) 1264) = BitVec.ofNat 64 (clN m + 1)
  ws : WordsAt st.data.dmem (B m) (headWs m)
  psb : ∀ q, PsBytes m.dmem (psP m) q → st.data.dmem.get? q = m.dmem.get? q
  kp : Kept m.dmem st.data.dmem
  ri : Alloc.RegInv st.data.dmem
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (whole C m) (psOf st.data.dmem (psP m))

/-- **Cut 62**, the collect done: slots `0..n` the point claims' addresses, RDI `n`, R14 `n`, RBX `&ring`. -/
structure At62 (C : Callees) (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 62)
  bd : Body K m st
  cfg : CfgF m st.data.dmem
  rdi : reg st.data .rdi = BitVec.ofNat 64 (clN m)
  r14 : reg st.data .r14 = reg m .r8
  rbx : reg st.data .rbx = reg m .r9
  cb : ClBlk m st.data.dmem (reg st.data .rax) (clN m)
  w1264 : word st.data.dmem (at' (B m) 1264) = BitVec.ofNat 64 (clN m + 1)
  ws : WordsAt st.data.dmem (B m) (headWs m)
  psb : ∀ q, PsBytes m.dmem (psP m) q → st.data.dmem.get? q = m.dmem.get? q
  kp : Kept m.dmem st.data.dmem
  ri : Alloc.RegInv st.data.dmem
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (whole C m) (psOf st.data.dmem (psP m))

/-- What cuts 95 and 118 keep: the block full (the OOD claim's address in slot `n`) at RAX; R10 and R12 `n + 1`, R11
the stack's length, R15 the points' count, R14 `ps`; frame 96 `n`, 144 the points' block. -/
structure At95Fix (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  bd : Body K m st
  cfg : CfgF m st.data.dmem
  cb : ClBlk m st.data.dmem (reg st.data .rax) (clN m)
  ood : word st.data.dmem (at' (reg st.data .rax) (8 * clN m)) = at' (B m) 1056
  r10 : reg st.data .r10 = BitVec.ofNat 64 (clN m + 1)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (clN m + 1)
  r11 : reg st.data .r11 = BitVec.ofNat 64 (lenAt m.dmem (stkV m))
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nPts m)
  r14 : reg st.data .r14 = psP m
  w96 : word st.data.dmem (at' (B m) 96) = BitVec.ofNat 64 (clN m)
  w144 : word st.data.dmem (at' (B m) 144) = ptsP m
  ws : WordsAt st.data.dmem (B m) (headWs m)
  psb : ∀ q, PsBytes m.dmem (psP m) q → st.data.dmem.get? q = m.dmem.get? q
  kp : Kept m.dmem st.data.dmem
  ri : Alloc.RegInv st.data.dmem

/-- **Cut 95**, the points' loop head, `t` points checked: RCX point `t`'s header, RSI `24` per point left. -/
structure At95 (C : Callees) (K k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 95)
  fx : At95Fix K m st
  le : t ≤ nPts m
  rcx : reg st.data .rcx = at' (ptsP m) (24 * t)
  rsi : reg st.data .rsi = BitVec.ofNat 64 (24 * (nPts m - t))
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (whole C m) (psOf st.data.dmem (psP m))

/-- **Cut 118**, the claims' loop head, `t` slots checked: RSI `8 t`, RDX `8 (n + 1)`, RCX `2 ^ log_n`, R9 one. -/
structure At118 (C : Callees) (K k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 118)
  fx : At95Fix K m st
  le : t ≤ clN m + 1
  rsi : reg st.data .rsi = BitVec.ofNat 64 (8 * t)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (8 * (clN m + 1))
  rcx : reg st.data .rcx = BitVec.ofNat 64 (2 ^ logN m)
  r9 : reg st.data .r9 = 1
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (whole C m) (psOf st.data.dmem (psP m))

/-! ## The steps -/

/-- **From the allocation** to the collect's head, or with no point claims to cut 62. -/
def H47a (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ st, At47 C K k m st → Eventually stepX (fun st' => At56 C K k m 0 st' ∨ At62 C K k m st') st

/-- **A collect turn**: the next slot, or after the last cut 62. -/
def H56 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ j st, At56 C K k m j st →
    Eventually stepX (fun st' => At56 C K k m (j + 1) st' ∨ At62 C K k m st') st

/-- **The OOD claim's slot and the ring's assertions**, to the points' loop. -/
def H62 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ st, At62 C K k m st → Eventually stepX (At95 C K k m 0) st

/-- **A point's length checked**, or after the last to the claims' loop. -/
def H95 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ t st, At95 C K k m t st →
    Eventually stepX (fun st' => At95 C K k m (t + 1) st' ∨ At118 C K k m 0 st') st

/-- **A claim's range checked**, or after the last the count's check and the grind. -/
def H118 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ t st, At118 C K k m t st →
    Eventually stepX (fun st' => At118 C K k m (t + 1) st' ∨ At142 C K k m st') st

/-- **`H47` from its steps**, the three loops by `loop_up`. -/
theorem h47 {C : Callees} {K k : Nat} (ha : H47a C K k) (h56 : H56 C K k) (h62 : H62 C K k) (h95 : H95 C K k)
    (h118 : H118 C K k) : H47 C K k := by
  intro m hpre st a
  have l118 := loop_up (I := fun t st => At118 C K k m t st) (Q := At142 C K k m) (N := clN m + 2)
    (fun _ _ h => by have := h.le; omega) (fun t st h => h118 m hpre t st h)
  have l95 := loop_up (I := fun t st => At95 C K k m t st) (Q := At118 C K k m 0) (N := nPts m + 1)
    (fun _ _ h => by have := h.le; omega) (fun t st h => h95 m hpre t st h)
  have l56 := loop_up (I := fun j st => At56 C K k m j st) (Q := At62 C K k m) (N := clN m)
    (fun _ _ h => h.lt) (fun j st h => h56 m hpre j st h)
  have to142 : ∀ st, At62 C K k m st → Eventually stepX (At142 C K k m) st := fun st h =>
    Eventually.bind (h62 m hpre st h) fun st1 h1 => Eventually.bind (l95 0 st1 h1) fun st' h' => l118 0 st' h'
  refine Eventually.bind (ha m hpre st a) fun st1 h1 => ?_
  rcases h1 with h | h
  · exact Eventually.bind (l56 0 st1 h) fun st2 h2 => to142 st2 h2
  · exact to142 st1 h

end

end

end X86.Pilot.StackOpenHead
