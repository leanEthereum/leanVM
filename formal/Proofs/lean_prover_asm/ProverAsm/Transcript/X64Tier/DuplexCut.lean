module

public import ProverAsm.Keccak.X64.ScalarCut
public import ProverAsm.Transcript.X64Tier.Common
public import NativeRustcProverX64.Transcript.Proof.SampleInv
public import NativeProver.Transcript.Model

/-!
# The cuts of `FiatShamirState::duplex` of the x86v3clmul tier

`duplex(out, fs)` (RDI, RSI) has `keccak_f` inlined: a prologue loads the 25 lanes of the state's
next input (bytes `32..232` of the `FiatShamirState` at RSI) and their column parities, a loop runs
two rounds a turn (`.LFiatShamirStateDuplex_1`, directive 78, the turn's second round from
directive 258), and an epilogue writes the capacity's lanes back, the challenge's three words at
RDI, zeroes the rate (`vxorps`, then four `vmovups`) and the count.

Its cuts (`Sym.Cfg`), as the scalar `keccak_f`'s (`ProverAsm.Keccak.X64.ScalarCut`, whose round
model and lemmas they reuse): the entry (`entry`: the frame, the 296 bytes of `duplexStack` below
RSP and the return address, the state at RSI, the 24 bytes at RDI), the loop's head in turn `k`
(`head k`, the counter `8 + 16 k` in R9) and the second round's start (`mid k`, the counter in the
frame at 152). At a head or a mid each lane is a ghost (`20 + i`) and each column parity one
(`45 + x`); the regions are the frame, the state, the round constants (region 2, at their label by
`rcAlias`) and the 24 bytes at RDI (region 3).

`Fact lanes j` is the invariant after `j` rounds: the lanes the first `j` rounds of Keccak-f[1600]
on the state's lanes (`duplexInput sponge` for a state of `sponge`). The epilogue reads `xmm0`, which no cut knows: its walk starts from
`mid 11` with the vector register's lanes its own atoms (`exitS`, `Match.withVReg`).
-/

namespace ProverAsm.Transcript.X64Tier.Duplex

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Keccak ProverAsm.Keccak.X64
open ProverAsm.Keccak.X64.Scalar (SLoc locSym sigmaOf lanesNF parNF modelR NfOk lanesG parG afterRounds
  afterRounds_succ afterRounds_24 lane_of_nf lanes_round rel_modelR rcAt rcAlias)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash ProverAsm.Runtime
open NativeRustc (length_wordBytes)
open NativeRustcProverX64.Transcript (wordBytes_toBitVec)

@[expose] public section

/-! ## The cuts -/

/-- Where the lanes are at the loop's head. -/
def headLoc : List (SLoc × Nat) :=
  [(.reg .rax, 12), (.reg .rbx, 18), (.reg .rsi, 24), (.reg .r10, 10), (.reg .r11, 16),
    (.reg .r12, 3), (.reg .r13, 22), (.reg .r15, 0), (.slot 0, 19), (.slot 8, 6), (.slot 16, 23),
    (.slot 24, 9), (.slot 32, 13), (.slot 40, 20), (.slot 48, 17), (.slot 56, 21), (.slot 72, 11),
    (.slot 88, 1), (.slot 96, 2), (.slot 104, 7), (.slot 112, 14), (.slot 120, 15), (.slot 128, 4),
    (.slot 136, 5), (.slot 144, 8)]

/-- The registers of the column parities at the loop's head. -/
def headPar : List Reg64 := [.rdx, .rcx, .rbp, .r8, .rdi]

/-- Where the lanes are at the second round's start (lanes 0 and 21 in two places). -/
def midLoc : List (SLoc × Nat) :=
  [(.reg .rax, 24), (.reg .rdx, 22), (.reg .rbx, 12), (.reg .rbp, 23), (.reg .rdi, 21),
    (.reg .r9, 18), (.reg .r10, 20), (.reg .r12, 16), (.reg .r15, 0), (.slot 0, 10), (.slot 8, 3),
    (.slot 16, 15), (.slot 24, 9), (.slot 32, 13), (.slot 40, 14), (.slot 48, 17), (.slot 56, 21),
    (.slot 72, 19), (.slot 80, 1), (.slot 160, 7), (.slot 168, 8), (.slot 176, 5), (.slot 184, 4),
    (.slot 192, 2), (.slot 224, 6), (.slot 232, 0), (.slot 240, 11)]

/-- The registers of the column parities at the second round's start. -/
def midPar : List Reg64 := [.rsi, .r13, .r11, .rcx, .r8]

/-- The frame's words a head or a mid knows: the return address, the six pushed registers, the
pointers to the state's lanes, to RDI's bytes and to the state. -/
def frameWords : List Write :=
  [⟨0, 296, 8, .var 16⟩, ⟨0, 288, 8, .var 7⟩, ⟨0, 280, 8, .var 15⟩, ⟨0, 272, 8, .var 14⟩,
    ⟨0, 264, 8, .var 13⟩, ⟨0, 256, 8, .var 12⟩, ⟨0, 248, 8, .var 1⟩, ⟨0, 200, 8, .ptr 1 32⟩,
    ⟨0, 208, 8, .ptr 3 0⟩, ⟨0, 216, 8, .ptr 1 0⟩]

/-- The regions of a head or a mid: the frame, the state, the round constants, RDI's bytes. -/
def cutRs : List (Nat × Nat) := [(17, 304), (Reg64.rsi.idx, 240), (18, 192), (Reg64.rdi.idx, 24)]

/-- A head or a mid at directive `i`: RSP 128 into the frame, the lanes at `L`, the parities in
`P`, the counter in `ctr` (a register) or `ctrW` (a word of the frame). -/
def mkCut (i : Nat) (L : List (SLoc × Nat)) (P : List Reg64) (ctr : List (Reg64 × Sym))
    (ctrW : List Write) : Cut where
  i := i
  rs := cutRs
  regs := (.rsp, .ptr 0 128) :: ctr ++ (L.filterMap fun p => match p.1 with
      | .reg r => some (r, .var (20 + p.2))
      | .slot _ => none) ++ P.zipIdx.map fun p => (p.1, .var (45 + p.2))
  words := frameWords ++ ctrW ++ L.filterMap fun p => match p.1 with
      | .slot o => some ⟨0, o, 8, .var (20 + p.2)⟩
      | .reg _ => none
  aliases := rcAlias

/-- The loop's head in turn `k`. -/
def head (k : Nat) : Cut := mkCut 78 headLoc headPar [(.r9, .lit (8 + 16 * k))] []

/-- The second round's start in turn `k`. -/
def mid (k : Nat) : Cut := mkCut 258 midLoc midPar [] [⟨0, 152, 8, .lit (8 + 16 * k)⟩]

/-- The cut after `j` rounds. -/
def node (j : Nat) : Cut := if j % 2 = 0 then head (j / 2) else mid (j / 2)

/-- The entry: the frame, the state at RSI, the 24 bytes at RDI. -/
def entry : Cut := Cut.entry 296 [(Reg64.rsi.idx, 240), (Reg64.rdi.idx, 24)]

/-- Where the walks stop. -/
def cuts : List Nat := [78, 258]

/-- The writes of a turn: the frame's first 296 bytes. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, 296)]

/-- The writes of the last walk: the frame, the state's lanes and count, RDI's bytes. -/
def limX : List (Nat × Nat × Nat) := [(0, 0, 296), (1, 32, 240), (3, 0, 24)]

/-- The last walk's start: the last mid, `xmm0`'s lanes its own. -/
def exitS : SState := vin .mm0 (mid 11).S

/-! ## The checks -/

/-- The state's input lanes, in the normal form. -/
def inNF : Vector NF 25 := Vector.ofFn fun i => .atom (.load 1 (32 + 8 * i.val) 8)

/-- **An edge between rounds**: the leaf `S` of a walk from `A` is at `B` under `σ`, which keeps
ghost 18, and is a round further, the round constant at offset `o`. -/
def EdgeChk (σ : List (Nat × Sym)) (A B : Cut) (S : SState) (o : Nat) : Prop :=
  edgeOk σ A B 4 S lim0 = true ∧ σ.lookup 18 = none ∧ NfOk σ o

instance (σ : List (Nat × Sym)) (A B : Cut) (S : SState) (o : Nat) :
    Decidable (EdgeChk σ A B S o) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **The loop's entry**: the prologue's leaf is at `head 0` under `σ`, which places the round
constants' region at the label, takes each lane from the state and each parity from them. -/
def EntryChk (σ : List (Nat × Sym)) (S : SState) : Prop :=
  edgeOk σ entry (head 0) 2 S lim0 = true ∧
    σ.lookup 18 = some (.label Statement.Keccak.rcLabel) ∧
    (∀ i (h : i < 25), sv σ (20 + i) = .load 1 (32 + 8 * i) 8) ∧
    ∀ x (h : x < 5), NF.beq (toNF (sv σ (45 + x))) (parities (nfOps .zero) inNF)[x] = true

instance (σ : List (Nat × Sym)) (S : SState) : Decidable (EntryChk σ S) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The value the leaf's newest write at offset `o` of region `r` wrote. -/
def wordV (S : SState) (r o : Nat) : Sym := ((findWrite r o S.mem).map (·.1)).getD (.lit 0)

/-- The 8 bytes at offset `o` of region `r` are one write's. -/
def WholeAt (S : SState) (r o : Nat) : Prop := ∀ t < 8, findWrite r (o + t) S.mem = some (wordV S r o, t)

instance (S : SState) (r o : Nat) : Decidable (WholeAt S r o) :=
  inferInstanceAs (Decidable (∀ t < 8, _))

/-- The challenge's words of the model's last round: lanes 0 and 1 XORed with lane 3, lane 2. -/
def outNF (l : Nat) : NF :=
  match l with
  | 0 => mkXor (modelR 184).1[0] (modelR 184).1[3]
  | 1 => mkXor (modelR 184).1[1] (modelR 184).1[3]
  | _ => (modelR 184).1[2]

/-- **The return**: the last walk's leaf returns; the state's rate is zeroed, its capacity the
model's last round, its count zero; RDI's bytes the challenge's words. -/
def ExitChk (S : SState) : Prop :=
  exitOk 296 (mid 11) S (.var 16) limX = true ∧
    (∀ j (h : j < 25), WholeAt S 1 (32 + 8 * j) ∧ (j < 16 → wordV S 1 (32 + 8 * j) = .lit 0) ∧
      (16 ≤ j → NF.beq (toNF (wordV S 1 (32 + 8 * j))) (modelR 184).1[j] = true)) ∧
    WholeAt S 1 232 ∧ wordV S 1 232 = .lit 0 ∧
    ∀ l < 3, WholeAt S 3 (8 * l) ∧ NF.beq (toNF (wordV S 3 (8 * l))) (outNF l) = true

instance (S : SState) : Decidable (ExitChk S) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-! ## The invariant -/

/-- The state's address, RSI at the entry. -/
abbrev fsG (g : Nat → BitVec 64) : BitVec 64 := g Reg64.rsi.idx

/-- The 24 bytes' address, RDI at the entry. -/
abbrev outG (g : Nat → BitVec 64) : BitVec 64 := g Reg64.rdi.idx

/-- What `duplex` may write: the frame's first 296 bytes, the state's lanes and count, RDI's
bytes. -/
def Xd (g : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  InRange (g 17) 296 a ∨ InRange (fsG g + BitVec.ofNat 64 32) 208 a ∨ InRange (outG g) 24 a

/-- **The invariant after `j` rounds**: ghost 18 the round constants' label, the lanes the first
`j` rounds of the state's input, the parities theirs. -/
def Fact [Kraken.Labels] (lanes : KeccakState) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  j < 24 ∧ g 18 = rcAt ∧ lanesG g = afterRounds lanes j ∧
    parG g = parities u64Ops (lanesG g) ∧ d.df = false

end

/-! ## Bytes -/

public section

/-- The first bytes of two lists. -/
theorem BytesAt.left {d : DataMem} {a : BitVec 64} {xs ys : List UInt8}
    (h : BytesAt d a (xs ++ ys)) : BytesAt d a xs := fun i hi => by
  have := h i (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at this

/-- `duplexed`, its fields. -/
theorem duplexed_eq (s : Sponge) :
    duplexed s = ⟨keccakF1600 (duplexInput s), [], s.ground⟩ := rfl

/-- A state of `sponge` is a raw state of its ground, its input's lanes and its count. -/
theorem FsAt.raw {d : DataMem} {a : BitVec 64} {s : Sponge} (h : FsAt d a s) :
    RawFsAt d a s.ground (duplexInput s) s.pending.length := by
  obtain ⟨B, ⟨-, spare, hsp, rfl⟩, hat⟩ := h
  exact ⟨spare, hsp, hat⟩

/-- The lanes of a raw state, at byte 32. -/
theorem RawFsAt.lanes {d : DataMem} {a : BitVec 64} {ground : Option E} {lanes : KeccakState}
    {n : Nat} (h : RawFsAt d a ground lanes n) :
    BytesAt d (a + BitVec.ofNat 64 32) (lanesBytes lanes) := by
  obtain ⟨spare, hsp, hat⟩ := h
  have hd := BytesAt.drop hat 32
  rw [List.append_assoc, List.drop_left' (NativeProver.Transcript.length_groundBytes _ hsp)] at hd
  exact BytesAt.left hd

/-- The 240 bytes of a raw state are mapped. -/
theorem RawFsAt.mapped {d : DataMem} {a : BitVec 64} {ground : Option E} {lanes : KeccakState}
    {n : Nat} (h : RawFsAt d a ground lanes n) : Mapped d a stateSize := by
  obtain ⟨spare, hsp, hat⟩ := h
  have := BytesAt.mapped hat
  rwa [List.length_append, List.length_append, NativeProver.Transcript.length_groundBytes _ hsp,
    NativeProver.Transcript.length_lanesBytes, length_wordBytes] at this

/-- The bytes of a write whose value is `w`. -/
theorem get?_of_write [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n))
    {o t : Nat} (hw : WholeAt S r o) (ht : t < 8) (hn : o + t < n) :
    m.dmem.get? (b + BitVec.ofNat 64 (o + t)) = some (byteOf ((wordV S r o).eval env) t) := by
  rw [hm.mem r b n hb (o + t) hn, memByte, hw t ht]

end

/-! ## The machine -/

public section

theorem cut_regions {c : Cut} (hc : c.rs = cutRs) (g : Nat → BitVec 64) (d : MachineData)
    (ret : BitVec 64) : (c.env g d ret).regions =
      [(g 17, 304), (fsG g, 240), (g 18, 192), (outG g, 24)] := by
  show c.regions g = _
  rw [Cut.regions, hc]
  rfl

theorem cut_base2 {c : Cut} (hc : c.rs = cutRs) (g : Nat → BitVec 64) (d : MachineData)
    (ret : BitVec 64) : (c.env g d ret).base 2 = g 18 := by
  simp [Env.base, cut_regions hc]

/-- A head's or a mid's alias holds when ghost 18 is the round constants' address. -/
theorem alias_ok [Kraken.Labels] {c : Cut} (hc : c.rs = cutRs) (ha : c.aliases = rcAlias)
    {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64} (h : g 18 = rcAt) :
    ∀ q ∈ c.aliases, q.1.eval (c.env g d ret) = (c.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [ha, rcAlias, List.mem_singleton] at hq
  subst hq
  show rcAt = _ + BitVec.ofInt 64 0
  rw [cut_base2 hc, h, BitVec.ofInt_ofNat, BitVec.add_zero]

theorem head_rs (k : Nat) : (head k).rs = cutRs := rfl
theorem mid_rs (k : Nat) : (mid k).rs = cutRs := rfl

section
variable [Kraken.Labels] {ground : Option E} {lanes : KeccakState} {n : Nat} {m0 : MachineData}

/-- The regions of the precondition: the stack, the round constants, the state, RDI's bytes,
apart, none wrapping. -/
theorem pre_geo (hpre : DuplexRawPre ground lanes n m0) :
    (NoWrap (rspOf m0 - BitVec.ofNat 64 296) 304 ∧ NoWrap rcAt 192 ∧ NoWrap (reg m0 .rsi) 240 ∧
      NoWrap (reg m0 .rdi) 24) ∧
    Apart (rspOf m0 - BitVec.ofNat 64 296) 304 rcAt 192 ∧
    Apart (rspOf m0 - BitVec.ofNat 64 296) 304 (reg m0 .rsi) 240 ∧
    Apart (rspOf m0 - BitVec.ofNat 64 296) 304 (reg m0 .rdi) 24 ∧
    Apart rcAt 192 (reg m0 .rsi) 240 ∧ Apart rcAt 192 (reg m0 .rdi) 24 ∧
    Apart (reg m0 .rsi) 240 (reg m0 .rdi) 24 :=
  disjoint4_iff.mp hpre.2.2.2.2.2

/-- The stack's base. -/
theorem pre_base (hpre : DuplexRawPre ground lanes n m0) :
    (rspOf m0 - BitVec.ofNat 64 296).toNat = (rspOf m0).toNat - 296 := by
  have h1 := hpre.2.1.1
  have h2 := hpre.2.1.2.1
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [duplexStack] at h1
  omega

omit [Kraken.Labels] in
theorem fs_eq {g : Nat → BitVec 64} (hf : Fixed m0 296 g) : fsG g = reg m0 .rsi := hf.regs .rsi

omit [Kraken.Labels] in
theorem out_eq {g : Nat → BitVec 64} (hf : Fixed m0 296 g) : outG g = reg m0 .rdi := hf.regs .rdi

omit [Kraken.Labels] in
theorem frame_eq {g : Nat → BitVec 64} (hf : Fixed m0 296 g) :
    g 17 = rspOf m0 - BitVec.ofNat 64 296 :=
  hf.base_eq

/-- A byte apart from the stack, the state and RDI's bytes is outside `Xd`. -/
theorem not_xd (hpre : DuplexRawPre ground lanes n m0) {g : Nat → BitVec 64} (hf : Fixed m0 296 g)
    {a : BitVec 64} {n i : Nat} (hnw : NoWrap a n) (hi : i < n)
    (h0 : Apart a n (rspOf m0 - BitVec.ofNat 64 296) 304)
    (h1 : Apart a n (reg m0 .rsi) 240) (h3 : Apart a n (reg m0 .rdi) 24) :
    ¬Xd g (a + BitVec.ofNat 64 i) := by
  obtain ⟨⟨nS, -, nF, nO⟩, -⟩ := pre_geo hpre
  rintro (h | h | h)
  · rw [frame_eq hf] at h
    exact not_inRange_of_apart h0 hnw nS hi (InRange.mono h (by decide))
  · rw [fs_eq hf] at h
    exact not_inRange_of_apart h1 hnw nF hi (InRange.of_off h (by decide) nF)
  · rw [out_eq hf] at h
    exact not_inRange_of_apart h3 hnw nO hi h

/-- The round constants stay at their label: `duplex` writes only `Xd`. -/
theorem table_kept (hpre : DuplexRawPre ground lanes n m0) {d : DataMem} {g : Nat → BitVec 64}
    (hf : Fixed m0 296 g) (hfr : SameOutside m0.dmem d (Xd g)) :
    BytesAt d rcAt Statement.Keccak.rcBytes := by
  obtain ⟨⟨-, nR, -, -⟩, aSR, -, -, aRF, aRO, -⟩ := pre_geo hpre
  intro i hi
  have hi' : i < 192 := by rwa [Scalar.rcBytes_length] at hi
  rw [hfr _ (not_xd hpre hf nR hi' aSR.symm aRF aRO), hpre.2.2.1 i hi]

omit [Kraken.Labels] in
/-- A write of a walk within the frame's first 296 bytes is in `Xd`. -/
theorem xd_of_lim {c : Cut} (hc0 : (c.rs[0]?) = some (17, 304)) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} (hwf : (c.env g d ret).WFRo) {g' : Nat → BitVec 64}
    (h17 : g' 17 = g 17) (h4 : fsG g' = fsG g) (h5 : outG g' = outG g) {a : BitVec 64}
    (ha : Xd g a ∨ InLim (c.env g d ret) lim0 a) : Xd g' a := by
  have hr : (c.env g d ret).regions[0]? = some (g 17, 304) := by
    show (c.regions g)[0]? = _
    rw [Cut.regions_get, hc0]
    rfl
  unfold Xd
  rw [h17, h4, h5]
  rcases ha with ha | ha
  · exact ha
  · have := hwf.noWrap 0 _ _ hr
    exact .inl (inLim_single hr (by unfold NoWrap at *; omega) ha)

end

section
variable [Host] {k : Nat} {ground : Option E} {lanes : KeccakState} {n : Nat} {m0 : MachineData}

/-- **An edge between rounds**: from a cut after `j` rounds, a leaf `EdgeChk` passes is at `B`
after `j + 1`. -/
theorem round_edge {A B : Cut} {j : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {S : SState} {σ : List (Nat × Sym)} (hAr : A.rs = cutRs) (hBr : B.rs = cutRs)
    (hBa : B.aliases = rcAlias) (hBb : B.bounds = []) (hpre : DuplexRawPre ground lanes n m0)
    (hA : At k m0 296 A Xd (Fact lanes j) g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hc : EdgeChk σ A B S (8 * j)) (hj : j + 1 < 24) :
    At k m0 296 B Xd (Fact lanes (j + 1)) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hok, h18, hnf⟩ := hc
  obtain ⟨-, hg18, hlanes, hpar, hdf⟩ := hA.p
  have hfx : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1
  have hb2 : (A.envAt k g st.data).base 2 = rcAt := (cut_base2 hAr _ _ _).trans hg18
  have hrc : (A.envAt k g st.data).load 2 (8 * j) 8 = (keccakRC.getD j 0).toBitVec :=
    NativeRustcX64.KeccakF.load_rc (by rw [hb2]; exact table_kept hpre hA.fixed hA.frame) (by omega)
  have hv : (A.envAt k g st.data).vars = g := rfl
  obtain ⟨hl', hp'⟩ := lanes_round hrc (by rw [hv]; exact hpar) hnf
  rw [hv] at hl'
  have hg : ∀ i < 18, gOf σ (A.envAt k g st.data) i = g i := fun i hi => by
    simp only [gOf, fixed_sv hfx hi]
    rfl
  have hg18' : gOf σ (A.envAt k g st.data) 18 = g 18 := by
    simp only [gOf, sv, h18, Option.getD_none]
    rfl
  exact hA.next hm hpc hok (fresh_none (by rw [hBr]; decide))
    (alias_ok hBr hBa (hg18'.trans hg18)) (fun q hq => by rw [hBb] at hq; cases hq)
    (fun a ha => xd_of_lim (by rw [hAr]; rfl) hA.wf (hg 17 (by decide)) (hg _ (by decide))
      (hg _ (by decide)) ha)
    ⟨by omega, hg18'.trans hg18, by rw [hl', hlanes, afterRounds_succ _ (by omega)], hp',
      hm.df.trans hdf⟩

omit [Host] in
/-- The entry's regions: the frame, the state and RDI's bytes. -/
theorem entry_regions (g : Nat → BitVec 64) (d : MachineData) (ret : BitVec 64) :
    (entry.env g d ret).regions = [(g 17, 304), (fsG g, 240), (outG g, 24)] := rfl

/-- **The entry's environment is well formed**: the frame, the state and RDI's bytes are mapped,
do not wrap and are apart. -/
theorem wf_entry (hpre : DuplexRawPre ground lanes n m0) : (entry.envAt k (fixedG m0 296) m0).WF := by
  obtain ⟨⟨nS, -, nF, nO⟩, -, aSF, aSO, -, -, aFO⟩ := pre_geo hpre
  have hfs := RawFsAt.mapped hpre.2.2.2.1
  have hout := hpre.2.2.2.2.1
  have hsmap := hpre.2.1.2.2
  have h17 : fixedG m0 296 17 = rspOf m0 - BitVec.ofNat 64 296 := rfl
  have h4 : fsG (fixedG m0 296) = reg m0 .rsi := fixedG_reg m0 296 .rsi
  have h5 : outG (fixedG m0 296) = reg m0 .rdi := fixedG_reg m0 296 .rdi
  have hr : (entry.envAt k (fixedG m0 296) m0).regions =
      [(rspOf m0 - BitVec.ofNat 64 296, 304), (reg m0 .rsi, 240), (reg m0 .rdi, 24)] := by
    rw [Cut.envAt, entry_regions, h17, h4, h5]
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hne hb hb' => ?_⟩ <;>
    rw [hr] at hb <;> try rw [hr] at hb'
  · match r, hb with
    | 0, hb => cases hb; exact nS
    | 1, hb => cases hb; exact nF
    | 2, hb => cases hb; exact nO
  · match r, hb with
    | 0, hb => cases hb; exact hsmap
    | 1, hb => cases hb; exact hfs
    | 2, hb => cases hb; exact hout
  · unfold Apart at aSF aSO aFO
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; omega
    | 2, 0, hb, hb' => cases hb; cases hb'; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 2, 1, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ => exact absurd rfl hne

/-- **The loop's entry**: the prologue's leaf, by `EntryChk`, is at the head before the first
round. -/
theorem entry_edge {st' : MachineState} {S : SState} {σ : List (Nat × Sym)}
    (hpre : DuplexRawPre ground lanes n m0)
    (hA : At k m0 296 entry Xd (fun _ _ => True) (fixedG m0 296) ⟨m0, Host.addrOf k⟩)
    (hm : Match (entry.envAt k (fixedG m0 296) m0) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (head 0).i)) (hc : EntryChk σ S) :
    At k m0 296 (head 0) Xd (Fact lanes 0) (gOf σ (entry.envAt k (fixedG m0 296) m0)) st' := by
  obtain ⟨hok, h18, hld, hpar⟩ := hc
  obtain ⟨⟨nS, nR, nF, nO⟩, aSR, aSF, aSO, aRF, aRO, aFO⟩ := pre_geo hpre
  have hrmap : Mapped m0.dmem rcAt 192 := by
    have := BytesAt.mapped hpre.2.2.1
    rwa [Scalar.rcBytes_length] at this
  set E := entry.envAt k (fixedG m0 296) m0
  have hfx : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1
  have hg : ∀ i < 18, gOf σ E i = fixedG m0 296 i := fun i hi => by
    simp only [gOf, fixed_sv hfx hi]
    rfl
  have hg18 : gOf σ E 18 = rcAt := by
    simp only [gOf, sv, h18, Option.getD_some]
    rfl
  have h4 : fsG (gOf σ E) = reg m0 .rsi := (hg _ (by decide)).trans (fixedG_reg m0 296 .rsi)
  have h5 : outG (gOf σ E) = reg m0 .rdi := (hg _ (by decide)).trans (fixedG_reg m0 296 .rdi)
  have h17 : gOf σ E 17 = rspOf m0 - BitVec.ofNat 64 296 := hg 17 (by decide)
  have hE1 : E.base 1 = reg m0 .rsi := fixedG_reg m0 296 .rsi
  have hfl : BytesAt E.mem0 (E.base 1 + BitVec.ofNat 64 32) (lanesBytes lanes) := by
    rw [hE1]
    exact RawFsAt.lanes hpre.2.2.2.1
  have hlane : ∀ i (h : i < 25), Rel E inNF[i] lanes[i] := fun i h => by
    simp only [Rel, inNF, Vector.getElem_ofFn, NF.eval, Sym.eval]
    rw [NativeRustcProverX64.Transcript.Sample.load_lane hfl h, lane_eq _ _ h]
  have hl : lanesG (gOf σ E) = lanes := by
    apply Vector.ext
    intro i h
    have := hlane i h
    simp only [Rel, inNF, Vector.getElem_ofFn, NF.eval] at this
    simp only [lanesG, Vector.getElem_ofFn, gOf, hld i h, this]
  have hr : ∀ g' : Nat → BitVec 64, ((head 0).regions g') =
      [(g' 17, 304), (fsG g', 240), (g' 18, 192), (outG g', 24)] := fun g' => rfl
  refine hA.next hm hpc hok (fun r hr2 b n hb => ?_) (alias_ok rfl rfl hg18) (fun q hq => by cases hq)
    (fun a ha => xd_of_lim rfl hA.wf (hg 17 (by decide)) (hg _ (by decide)) (hg _ (by decide)) ha)
    ⟨by decide, hg18, hl, ?_, hm.df.trans hpre.1⟩
  · rw [hr] at hb
    match r, hr2, hb with
    | 2, _, hb =>
      cases hb
      rw [hg18]
      refine ⟨hrmap, nR, fun r2 b2 n2 hne hb2 _ => ?_⟩
      rw [hr] at hb2
      match r2, hne, hb2 with
      | 0, _, hb2 => cases hb2; rw [h17]; exact aSR.symm
      | 1, _, hb2 => cases hb2; rw [h4]; exact aRF
      | 2, hne, _ => exact absurd rfl hne
      | 3, _, hb2 => cases hb2; rw [h5]; exact aRO
      | r2 + 4, _, hb2 => simp at hb2
    | 3, _, hb =>
      cases hb
      rw [h5]
      refine ⟨hpre.2.2.2.2.1, nO, fun r2 b2 n2 hne hb2 _ => ?_⟩
      rw [hr] at hb2
      match r2, hne, hb2 with
      | 0, _, hb2 => cases hb2; rw [h17]; exact aSO.symm
      | 1, _, hb2 => cases hb2; rw [h4]; exact aFO.symm
      | 2, _, hb2 => cases hb2; rw [hg18]; exact aRO.symm
      | 3, hne, _ => exact absurd rfl hne
      | r2 + 4, _, hb2 => simp at hb2
    | r + 4, _, hb => simp at hb
  · rw [hl]
    apply Vector.ext
    intro x h
    simp only [parG, Vector.getElem_ofFn, gOf]
    rw [← eval_toNF, NF.eq_of_beq (hpar x h), rel_parities E hlane .zero x h]

/-- The last walk's start matches the last mid's state. -/
theorem match_exitS {g : Nat → BitVec 64} {st : MachineState}
    (hm : Match ((mid 11).envAt k g st.data) (mid 11).S st.data) :
    Match ((mid 11).envAt k g st.data) exitS st.data := by
  refine hm.withVReg .mm0 fun j hj => ?_
  have hj8 : j < 8 := by
    have : AvxWidth.W512.bits = 512 := rfl
    omega
  simp only [vlaneAt, mkLanes, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj8, Option.map_some, Option.getD_some]
  rfl

/-- `duplex`'s return. -/
abbrev Done (ground : Option E) (lanes : KeccakState) (m0 : MachineData) (st : MachineState) :
    Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ DuplexRawPost ground lanes m0 st.data

/-- **The return**: from the cut after 23 rounds, a `ret` leaf `ExitChk` passes returns with the
state `duplexed` and the challenge at RDI, having written only them and the scratch stack. -/
theorem exit_post {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hpre : DuplexRawPre ground lanes n m0) (hA : At k m0 296 (mid 11) Xd (Fact lanes 23) g st)
    (hm : Match ((mid 11).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((mid 11).envAt k g st.data)))
    (hc : ExitChk S) : Done ground lanes m0 st' := by
  obtain ⟨hx, hlanes, hcw, hc0, hout⟩ := hc
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hx
  obtain ⟨-, hg18, hl, hpar, hdf⟩ := hA.p
  obtain ⟨⟨nS, -, nF, nO⟩, -, aSF, aSO, -, -, aFO⟩ := pre_geo hpre
  set E := (mid 11).envAt k g st.data
  have hreg : E.regions = [(g 17, 304), (fsG g, 240), (g 18, 192), (outG g, 24)] :=
    cut_regions rfl _ _ _
  have hb2 : E.base 2 = rcAt := (cut_base2 rfl _ _ _).trans hg18
  have hrc : E.load 2 184 8 = (keccakRC.getD 23 0).toBitVec :=
    NativeRustcX64.KeccakF.load_rc (i := 23) (by rw [hb2]; exact table_kept hpre hA.fixed hA.frame)
      (by decide)
  have hv : E.vars = g := rfl
  set F := keccakF1600 lanes
  have hF : roundLanes (lanesG E.vars) (keccakRC.getD 23 0) = F := by
    rw [hv, hl, ← afterRounds_succ _ (by decide), afterRounds_24]
  have hpar' : parG E.vars = parities u64Ops (lanesG E.vars) := by rw [hv]; exact hpar
  have hm3 : ∀ i (h : i < 25), ((modelR 184).1[i]).eval E = (Keccak.lane F i).toBitVec :=
    fun i h => by rw [rel_modelR hrc hpar' i h, hF, lane_eq _ _ h]
  have hfs : fsG g = reg m0 .rsi := fs_eq hA.fixed
  have hou : outG g = reg m0 .rdi := out_eq hA.fixed
  have hr1 : E.regions[1]? = some (fsG g, 240) := by rw [hreg]; rfl
  have hr3 : E.regions[3]? = some (outG g, 24) := by rw [hreg]; rfl
  -- What the run changed.
  have hso : SameOutside m0.dmem st'.data.dmem (Xd g) := by
    refine h4.mono fun q hq => hq.elim id fun ⟨p, hp, b, sz, hb, hlo, hhi⟩ => ?_
    simp only [limX, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hreg] at hb
      cases hb
      refine .inl (?_ : InRange (g 17) 296 q)
      unfold InRange
      rw [BitVec.toNat_sub]
      simp only at hlo hhi
      have := (g 17).isLt
      omega
    · rw [hreg] at hb
      cases hb
      refine .inr (.inl ?_)
      unfold InRange
      have hnw : NoWrap (fsG g) 240 := hfs ▸ nF
      unfold NoWrap at hnw
      rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega)]
      simp only at hlo hhi
      omega
    · rw [hreg] at hb
      cases hb
      refine .inr (.inr ?_)
      unfold InRange
      rw [BitVec.toNat_sub]
      simp only at hlo hhi
      have := (outG g).isLt
      omega
  -- The state.
  obtain ⟨spare, hsp, hat⟩ := hpre.2.2.2.1
  have hgl : (groundBytes ground spare).length = 32 :=
    NativeProver.Transcript.length_groundBytes ground hsp
  have hat0 : BytesAt m0.dmem (reg m0 .rsi) (groundBytes ground spare) :=
    BytesAt.left (ys := lanesBytes lanes) (BytesAt.left (ys := wordBytes n.toUInt64) hat)
  have hground : BytesAt st'.data.dmem (reg m0 .rsi) (groundBytes ground spare) := by
    intro i hi
    have hi' : i < 32 := by rwa [hgl] at hi
    rw [hso _ (fun h => ?_), hat0 i hi]
    rcases h with h | h | h
    · rw [frame_eq hA.fixed] at h
      exact not_inRange_of_apart aSF.symm nF nS (by omega : i < 240) (InRange.mono h (by decide))
    · rw [hfs] at h
      have nF' := nF
      unfold InRange at h
      unfold NoWrap at nF'
      rw [BitVec.toNat_sub, toNat_add_ofNat (reg m0 .rsi) i (by omega),
        toNat_add_ofNat (reg m0 .rsi) 32 (by omega)] at h
      omega
    · rw [hou] at h
      exact not_inRange_of_apart aFO nF nO (by omega : i < 240) h
  have hwrite : ∀ {o t : Nat}, WholeAt S 1 o → t < 8 → o + t < 240 →
      st'.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (o + t)) =
        some (byteOf ((wordV S 1 o).eval E) t) := fun hw ht hn => by
    rw [← hfs]
    exact get?_of_write hm hr1 hw ht hn
  have hZ : BytesAt st'.data.dmem (reg m0 .rsi + BitVec.ofNat 64 32)
      (lanesBytes (NativeProver.Transcript.zeroRate F)) := by
    refine NativeRustcX64.KeccakF.bytesAt_stateBytes fun j hj t ht => ?_
    simp only [List.length_map, List.length_range] at ht
    obtain ⟨hw, hz, hn⟩ := hlanes j hj
    rw [List.getElem_map, List.getElem_range, addr_add, addr_add, ← Nat.add_assoc,
      hwrite hw ht (by omega), NativeProver.Transcript.lane_zeroRate _ hj]
    by_cases hj16 : j < 16
    · rw [hz hj16, ite_eq_left hj16]
      rfl
    · rw [ite_eq_right hj16, ← eval_toNF, NF.eq_of_beq (hn (by omega)), hm3 j hj]
  have hcount : BytesAt st'.data.dmem (reg m0 .rsi + BitVec.ofNat 64 232)
      (wordBytes ((0 : Nat).toUInt64)) := by
    intro t ht
    rw [length_wordBytes] at ht
    rw [addr_add, hwrite hcw ht (by omega), hc0]
    simp only [wordBytes_toBitVec, List.getElem_map, List.getElem_range]
    rfl
  have hfs' : FsAt st'.data.dmem (reg m0 .rsi) { state := F, pending := [], ground := ground } := by
    refine ⟨_, ⟨by simp [rateScalars], spare, hsp, rfl⟩, ?_⟩
    rw [NativeProver.Transcript.duplexInput_nil]
    refine BytesAt.append (BytesAt.append hground ?_) ?_
    · rw [hgl]
      exact hZ
    · rw [List.length_append, hgl, NativeProver.Transcript.length_lanesBytes]
      exact hcount
  -- The challenge.
  have hwo : ∀ {l t : Nat}, l < 3 → t < 8 →
      st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (8 * l + t)) =
        some (byteOf ((outNF l).eval E) t) := fun hl ht => by
    rw [← hou, get?_of_write hm hr3 (hout _ hl).1 ht (by omega), ← eval_toNF,
      NF.eq_of_beq (hout _ hl).2]
  have hword : ∀ {l : Nat} {w : UInt64}, l < 3 → (outNF l).eval E = w.toBitVec →
      BytesAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 (8 * l)) (wordBytes w) :=
    fun hl he t ht => by
      rw [length_wordBytes] at ht
      rw [addr_add, hwo hl ht, he]
      simp only [wordBytes_toBitVec, List.getElem_map, List.getElem_range]
  have hc' : BytesAt st'.data.dmem (reg m0 .rdi) (challengeOf F).toBytes := by
    rw [NativeProver.Transcript.toBytes_challengeOf]
    have w0 := hword (l := 0) (by decide) (w := Keccak.lane F 0 ^^^ Keccak.lane F 3) (by
      simp only [outNF, eval_mkXor, hm3 0 (by decide), hm3 3 (by decide), UInt64.toBitVec_xor])
    have w1 := hword (l := 1) (by decide) (w := Keccak.lane F 1 ^^^ Keccak.lane F 3) (by
      simp only [outNF, eval_mkXor, hm3 1 (by decide), hm3 3 (by decide), UInt64.toBitVec_xor])
    have w2 := hword (l := 2) (by decide) (w := Keccak.lane F 2) (by
      simp only [outNF, hm3 2 (by decide)])
    rw [show 8 * 0 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    refine BytesAt.append (BytesAt.append w0 ?_) ?_
    · rw [length_wordBytes]
      exact w1
    · rw [List.length_append, length_wordBytes, length_wordBytes]
      exact w2
  refine ⟨h1, h2, hc', hfs', hso.mono fun q hq => ?_, h3, hm.df.trans hdf⟩
  rcases hq with h | h | h
  · refine .inr (.inr ?_)
    unfold scratch
    rw [← frame_eq hA.fixed]
    exact h
  · exact .inl (hfs ▸ InRange.of_off h (by decide) (hfs ▸ nF))
  · exact .inr (.inl (hou ▸ h))

end

end

end ProverAsm.Transcript.X64Tier.Duplex
