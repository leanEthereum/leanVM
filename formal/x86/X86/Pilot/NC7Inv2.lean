module

public import X86.Pilot.NC7Inv1

/-!
# `New_call_7`'s round loop invariants

At the round head (314) with R10 `r`, the state is `stateAt (r - 1)` and the output holds what the rounds before `r`
wrote: with `keep` each round's `u` (`12800 (r - 1)` words), else a segment per round `r' < r` that `depth` divides
(R14 its words, `atOf`). Round `r ≥ 1` (`RB`): θ's `C` by `x` (327) and `z` (333) at frame offset 704, `D` by `x`
(366) and `z` (383) at 21184, ρ and π into `u` by source lane (406) and position (424), χ into the state by lane
(446) and word (469); ι's walk per round (484). Then the state is `stateAt r`: `keep` copies `u` out, else when
`depth` divides `r` the segment's lanes are transposed out by lane (551) and block (556).
-/

namespace X86.Pilot.NC7Inv2

open X86.Sym X86.Alloc X86.AllocModel X86.Model.Keccak X86.Pilot.NC7Model X86.Pilot.NC7Inv1

@[expose] public section

variable [XHostV] [AllocModel]

/-- The magic multiplier of a division by 5. -/
def mag5 : Nat := 14757395258967641293

/-- The last round the loop runs. -/
def lastOf (m : MachineData) : Nat := if keepOf m then 24 else 24 - depthOf m

/-- R14 at round `r`'s head: the segments' words before it (zero with `keep`). -/
def atOf (m : MachineData) (r : Nat) : Nat :=
  if keepOf m then 0 else 12800 * ((r + depthOf m - 1) / depthOf m)

/-- The output's words written before round `r`'s head. -/
def wrOf (m : MachineData) (r : Nat) : Nat := if keepOf m then 12800 * (r - 1) else atOf m r

/-- The output block's first `n` words written, the rest zero. -/
def OutAt (m : MachineData) (g : Nat) (oP : BitVec 64) (n : Nat) (d : DataMem) : Prop :=
  ∀ j < lenOf m, word d (oP + BitVec.ofNat 64 (8 * j)) = if j < n then outW m g j else 0

/-- The state after `r` rounds. -/
def SAt (m : MachineData) (g : Nat) (sP : BitVec 64) (r : Nat) (d : DataMem) : Prop :=
  ∀ k < 12800, word d (sP + BitVec.ofNat 64 (8 * k)) = stateAt (inpOf m) g r k

/-- What every point past the output's `calloc` keeps: the output block apart from the others. -/
structure RF (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (d : MachineData) : Prop where
  tf : TF m g sP uP (wsR m g sP uP oP) d
  oB : Blk m d.dmem oP (8 * lenOf m)
  os : Apart oP (8 * lenOf m) sP 102400
  ou : Apart oP (8 * lenOf m) uP 102400
  oD : ∀ g', sOf m ≤ g' → g' < g →
    Apart oP (8 * lenOf m) (word d.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)

/-- **The round head** (314): round `r` next, the state after `r - 1` rounds. -/
structure H314 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 314)
  rf : RF m g sP uP oP st.data
  rl : r ≤ lastOf m
  r10 : reg st.data .r10 = BitVec.ofNat 64 r
  r14 : reg st.data .r14 = BitVec.ofNat 64 (atOf m r)
  r12 : reg st.data .r12 = sP
  rbx : reg st.data .rbx = 0
  r15 : reg st.data .r15 = BitVec.ofNat 64 mag5
  rbp : reg st.data .rbp = G m + BitVec.ofNat 64 21216
  sat : SAt m g sP (r - 1) st.data.dmem
  out : OutAt m g oP (wrOf m r) st.data.dmem

/-- What every point of round `r ≥ 1`'s body keeps: the round at frame words 80 and 96, R14, the output. -/
structure RB (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r : Nat) (d : MachineData) : Prop where
  rf : RF m g sP uP oP d
  r1 : 1 ≤ r
  rl : r ≤ lastOf m
  w80 : word d.dmem (G m + BitVec.ofNat 64 80) = BitVec.ofNat 64 r
  w96 : word d.dmem (G m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (r + 1)
  r14 : reg d .r14 = BitVec.ofNat 64 (atOf m r)
  out : OutAt m g oP (wrOf m r) d.dmem

/-- The registers θ keeps: the state in R12, RBX zero, R15 the magic, RBP `D` plus 32. -/
structure TK (m : MachineData) (sP : BitVec 64) (d : MachineData) : Prop where
  r12 : reg d .r12 = sP
  rbx : reg d .rbx = 0
  r15 : reg d .r15 = BitVec.ofNat 64 mag5
  rbp : reg d .rbp = G m + BitVec.ofNat 64 21216

/-- `C` (frame offset 704, 64 bytes a position `64 x + z`): positions before `(x, z)` hold θ's parities. -/
def CAt (m : MachineData) (s : Buf) (x z : Nat) (d : DataMem) : Prop :=
  ∀ x' < 5, ∀ z' < 64, ∀ w < 8, word d (G m + BitVec.ofNat 64 (704 + 4096 * x' + 64 * z' + 8 * w)) =
    if x' < x ∨ (x' = x ∧ z' < z) then cOf s x' z' w else 0

/-- `D` (frame offset 21184): positions before `(x, z)` hold θ's `D`. -/
def DAt (m : MachineData) (s : Buf) (x z : Nat) (d : DataMem) : Prop :=
  ∀ x' < 5, ∀ z' < 64, ∀ w < 8, word d (G m + BitVec.ofNat 64 (21184 + 4096 * x' + 64 * z' + 8 * w)) =
    if x' < x ∨ (x' = x ∧ z' < z) then dOf s x' z' w else 0

/-- **θ's `C`, by `x`** (327). -/
structure C327 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r x : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 327)
  rb : RB m g sP uP oP r st.data
  tk : TK m sP st.data
  x5 : x < 5
  rcx : reg st.data .rcx = BitVec.ofNat 64 x
  rax : reg st.data .rax = sP + BitVec.ofNat 64 (20512 + 4096 * x)
  sat : SAt m g sP (r - 1) st.data.dmem
  c : CAt m (stateAt (inpOf m) g (r - 1)) x 0 st.data.dmem

/-- **θ's `C`, by `z`** (333). -/
structure C333 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r x z : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 333)
  rb : RB m g sP uP oP r st.data
  tk : TK m sP st.data
  x5 : x < 5
  z64 : z < 64
  rcx : reg st.data .rcx = BitVec.ofNat 64 x
  rax : reg st.data .rax = sP + BitVec.ofNat 64 (20512 + 4096 * x)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (64 * x)
  rdi : reg st.data .rdi = BitVec.ofNat 64 z
  rsi : reg st.data .rsi = sP + BitVec.ofNat 64 (20512 + 4096 * x + 64 * z)
  sat : SAt m g sP (r - 1) st.data.dmem
  c : CAt m (stateAt (inpOf m) g (r - 1)) x z st.data.dmem

/-- **θ's `D`, by `x`** (366): `C` done. -/
structure D366 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r x : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 366)
  rb : RB m g sP uP oP r st.data
  tk : TK m sP st.data
  x5 : x < 5
  rsi : reg st.data .rsi = BitVec.ofNat 64 x
  rdx : reg st.data .rdx = BitVec.ofNat 64 (x + 4)
  rax : reg st.data .rax = G m + BitVec.ofNat 64 (17088 + 4096 * x)
  rcx : reg st.data .rcx = G m + BitVec.ofNat 64 (21216 + 4096 * x)
  sat : SAt m g sP (r - 1) st.data.dmem
  c : CAt m (stateAt (inpOf m) g (r - 1)) 5 0 st.data.dmem
  dd : DAt m (stateAt (inpOf m) g (r - 1)) x 0 st.data.dmem

/-- **θ's `D`, by `z`** (383): RDI `C[x - 1]`, R8 `C[x + 1]`, R9 `63 + z`, R10 `64 z`. -/
structure D383 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r x z : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 383)
  rb : RB m g sP uP oP r st.data
  tk : TK m sP st.data
  x5 : x < 5
  z64 : z < 64
  rsi : reg st.data .rsi = BitVec.ofNat 64 (x + 1)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (x + 4)
  rax : reg st.data .rax = G m + BitVec.ofNat 64 (17088 + 4096 * x)
  rcx : reg st.data .rcx = G m + BitVec.ofNat 64 (21216 + 4096 * x)
  rdi : reg st.data .rdi = G m + BitVec.ofNat 64 (704 + 4096 * ((x + 4) % 5))
  r8 : reg st.data .r8 = G m + BitVec.ofNat 64 (704 + 4096 * ((x + 1) % 5))
  r9 : reg st.data .r9 = BitVec.ofNat 64 (63 + z)
  r10 : reg st.data .r10 = BitVec.ofNat 64 (64 * z)
  sat : SAt m g sP (r - 1) st.data.dmem
  c : CAt m (stateAt (inpOf m) g (r - 1)) 5 0 st.data.dmem
  dd : DAt m (stateAt (inpOf m) g (r - 1)) x z st.data.dmem

/-- `u`'s words that ρ and π wrote by source lane `l` and position `z`: the target lanes of the lanes before `l`,
and lane `π l`'s positions whose source is before `z`. -/
def UAt (s : Buf) (uP : BitVec 64) (l z : Nat) (d : DataMem) : Prop :=
  ∀ k < 12800, ((∃ l' < l, keccakPi l' = k / 512) ∨
      (keccakPi l = k / 512 ∧ (k / 8 % 64 + 64 - keccakRho.getD l 0 % 64) % 64 < z)) →
    word d (uP + BitVec.ofNat 64 (8 * k)) = linear s k

/-- **ρ and π, by source lane** (406): `C` and `D` done. -/
structure P406 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r l : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 406)
  rb : RB m g sP uP oP r st.data
  r12 : reg st.data .r12 = sP
  r15 : reg st.data .r15 = BitVec.ofNat 64 mag5
  l25 : l < 25
  rdx : reg st.data .rdx = BitVec.ofNat 64 l
  rax : reg st.data .rax = G m + BitVec.ofNat 64 (21216 + 4096 * l)
  rcx : reg st.data .rcx = sP + BitVec.ofNat 64 (32 + 4096 * l)
  sat : SAt m g sP (r - 1) st.data.dmem
  dd : DAt m (stateAt (inpOf m) g (r - 1)) 5 0 st.data.dmem
  u : UAt (stateAt (inpOf m) g (r - 1)) uP l 0 st.data.dmem

/-- **ρ and π, by position** (424): RCX the source lane plus 32, RDI `D[l % 5]` plus 32, RSI `u`'s lane `π l`, R8
`ρ l + z`, R9 `64 z`. -/
structure P424 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r l z : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 424)
  rb : RB m g sP uP oP r st.data
  r12 : reg st.data .r12 = sP
  r15 : reg st.data .r15 = BitVec.ofNat 64 mag5
  l25 : l < 25
  z64 : z < 64
  rdx : reg st.data .rdx = BitVec.ofNat 64 (l + 1)
  rax : reg st.data .rax = G m + BitVec.ofNat 64 (21216 + 4096 * l)
  rcx : reg st.data .rcx = sP + BitVec.ofNat 64 (32 + 4096 * l)
  rdi : reg st.data .rdi = G m + BitVec.ofNat 64 (21216 + 4096 * (l % 5))
  rsi : reg st.data .rsi = uP + BitVec.ofNat 64 (4096 * keccakPi l)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (keccakRho.getD l 0 + z)
  r9 : reg st.data .r9 = BitVec.ofNat 64 (64 * z)
  sat : SAt m g sP (r - 1) st.data.dmem
  dd : DAt m (stateAt (inpOf m) g (r - 1)) 5 0 st.data.dmem
  u : UAt (stateAt (inpOf m) g (r - 1)) uP l z st.data.dmem

/-- The state's lanes before `l`, and lane `l`'s words before `j`, χ of `u`. -/
def ChiAt (m : MachineData) (g : Nat) (sP : BitVec 64) (r l j : Nat) (d : DataMem) : Prop :=
  ∀ k < 12800, k / 512 < l ∨ (k / 512 = l ∧ k % 512 < j) →
    word d (sP + BitVec.ofNat 64 (8 * k)) = chi (linear (stateAt (inpOf m) g (r - 1))) k

/-- `u` complete: `linear` of the round's state. -/
def UDone (m : MachineData) (g : Nat) (uP : BitVec 64) (r : Nat) (d : DataMem) : Prop :=
  ∀ k < 12800, word d (uP + BitVec.ofNat 64 (8 * k)) = linear (stateAt (inpOf m) g (r - 1)) k

/-- **χ, by lane** (446): RBX `u`'s lane, RBP the state's, R15 the lane. -/
structure Q446 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r l : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 446)
  rb : RB m g sP uP oP r st.data
  l25 : l < 25
  r15 : reg st.data .r15 = BitVec.ofNat 64 l
  rbx : reg st.data .rbx = uP + BitVec.ofNat 64 (4096 * l)
  rbp : reg st.data .rbp = sP + BitVec.ofNat 64 (4096 * l)
  u : UDone m g uP r st.data.dmem
  chi : ChiAt m g sP r l 0 st.data.dmem

/-- **χ, by word** (469): RCX `8 j`, R13 and RAX `u`'s neighbour lanes at `along`. -/
structure Q469 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r l j : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 469)
  rb : RB m g sP uP oP r st.data
  l25 : l < 25
  j512 : j < 512
  r15 : reg st.data .r15 = BitVec.ofNat 64 (l + 1)
  rbx : reg st.data .rbx = uP + BitVec.ofNat 64 (4096 * l)
  rbp : reg st.data .rbp = sP + BitVec.ofNat 64 (4096 * l)
  r13 : reg st.data .r13 = uP + BitVec.ofNat 64 (64 * Along.along (64 * l) 1)
  rax : reg st.data .rax = uP + BitVec.ofNat 64 (64 * Along.along (64 * l) 2)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (8 * j)
  u : UDone m g uP r st.data.dmem
  chi : ChiAt m g sP r l j st.data.dmem

/-- What the output loop keeps (round `r`, `depth` dividing it, not `keep`): the state after `r` rounds, the
segment's first `n` words written. -/
structure UF (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r n : Nat) (d : MachineData) : Prop where
  rf : RF m g sP uP oP d
  rl : r ≤ lastOf m
  nk : keepOf m = false
  dv : r % depthOf m = 0
  w80 : word d.dmem (G m + BitVec.ofNat 64 80) = BitVec.ofNat 64 r
  w96 : word d.dmem (G m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (r + 1)
  rbp : reg d .rbp = G m + BitVec.ofNat 64 21216
  sat : SAt m g sP r d.dmem
  out : OutAt m g oP (12800 * (r / depthOf m) + n) d.dmem

/-- **The output, by lane** (551): lane `l` next. -/
structure U551 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r l : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 551)
  uf : UF m g sP uP oP r (512 * l) st.data
  l25 : l < 25
  r13 : reg st.data .r13 = BitVec.ofNat 64 l
  r12 : reg st.data .r12 = sP + BitVec.ofNat 64 (4096 * l)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (12800 * (r / depthOf m) + 512 * l)

/-- **The output, by block** (556): lane `l`'s block `w` next. -/
structure U556 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r l w : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 556)
  uf : UF m g sP uP oP r (512 * l + 64 * w) st.data
  l25 : l < 25
  w8 : w < 8
  r13 : reg st.data .r13 = BitVec.ofNat 64 (l + 1)
  r15 : reg st.data .r15 = BitVec.ofNat 64 w
  r12 : reg st.data .r12 = sP + BitVec.ofNat 64 (4096 * l)
  rbx : reg st.data .rbx = sP + BitVec.ofNat 64 (4096 * l + 8 * w)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (12800 * (r / depthOf m) + 512 * l + 64 * w)

end

end X86.Pilot.NC7Inv2
