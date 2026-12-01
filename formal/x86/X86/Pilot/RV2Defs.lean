module

public import X86.Pilot.RV2Model
public import X86.Pilot.RVSkipS
public import X86.Pilot.ReplayScMem
public import X86.Pilot.PushLoopKit
public import X86.Spec.CallFrame

/-!
# `whir::replay_whir`: the contract

The transcript at RDI (the sponge at 0, the proof record's pointer at 328, the stream offset at 336, the opening offset
at 344, `checked` at 352), `log_n` in RSI, `log_inv_rate` in RDX. The frame `B m` is 280 bytes from 272 below the return
address up to its end: the callees' return slot at 0, the locals at 8..224 (RSP at 8; the callees' results at 64..128),
the pushes at 224..272. `Stk 1400` is the stack below the return address: the frame and `replay_sumcheck`'s 1128 bytes
below its entry.

`Fr`: what the function may write, the sponge, the offsets, the stack, the registry and bytes that were not data
memory (the configuration's and the queries' blocks, freed before the return). `XT`: what a transcript callee (or a
walk) writes, all of it data memory at the entry and apart from the registry, so the blocks and the registry survive it.
`Mem m x d`: the transcript's state `x` in memory at a point, every byte outside `Fr` the entry's, every data byte and
every registry entry at a data byte kept (`Lv`). `CfgB m c d`: the configuration's two blocks (`c`), owned, holding
`derive_config`'s values. `QB m q qs d`: the queries' block.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)
open X86.Pilot.SkipScalars (absN elemAt)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)

@[expose] public section

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def nOf (m : MachineData) : Nat := (reg m .rsi).toNat
def rOf (m : MachineData) : Nat := (reg m .rdx).toNat
def prOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 328)
def offN (m : MachineData) : Nat := (word m.dmem (selfOf m + BitVec.ofNat 64 336)).toNat
def ooN (m : MachineData) : Nat := (word m.dmem (selfOf m + BitVec.ofNat 64 344)).toNat
def lenN (m : MachineData) : Nat := (word m.dmem (prOf m + BitVec.ofNat 64 16)).toNat
def baseOf (m : MachineData) : BitVec 64 := word m.dmem (prOf m + BitVec.ofNat 64 8)
def chkOf (m : MachineData) : Bool := ((m.dmem.get? (selfOf m + BitVec.ofNat 64 352)).getD 0).toNat == 1

/-- The shapes `derive_config` admits. -/
def Shp (m : MachineData) : Prop := 1 ≤ rOf m ∧ rOf m ≤ 4 ∧ 16 ≤ nOf m ∧ nOf m ≤ 30
/-- The levels. -/
def LOf (m : MachineData) : Nat := WdcModel.rounds (nOf m) + 1

section
variable [XHostV]

/-- `derive_config`'s table entry: the query counts' slice. -/
def entOf (m : MachineData) : BitVec 64 :=
  WdcModel.T + BitVec.ofNat 64 (240 * (rOf m - 1) + 16 * (nOf m - 16))
def qpOf (m : MachineData) : BitVec 64 := word m.dmem (entOf m)
def qlW (m : MachineData) : BitVec 64 := word m.dmem (entOf m + BitVec.ofNat 64 8)
def qlOf (m : MachineData) : Nat := (qlW m).toNat

/-- The stream at the entry. -/
def zOf (m : MachineData) : RVKc.Strm := ⟨m.dmem, baseOf m, lenN m, chkOf m⟩
/-- What the proof fixes. -/
def wpOf (m : MachineData) : WP := ⟨zOf m, prOf m, nOf m, rOf m, qpOf m, qlOf m⟩
/-- The transcript's state at the entry. -/
def x0 (m : MachineData) : WS := (spongeOf m.dmem (selfOf m), offN m, ooN m)
/-- The run of the model from the entry. -/
def runOf (m : MachineData) : Res := replayWhir (wpOf m) (x0 m)

end

section
variable [AllocModel]

def B (m : MachineData) : BitVec 64 := R 272 m
def W (m : MachineData) : BitVec 64 := MallocKit.W 1400 m

/-- Every registry entry at a byte that was data memory at the entry, as at the entry. -/
def Lv (m : MachineData) (d : DataMem) : Prop := ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q

/-- A range the replay only reads: data memory, not wrapping, apart from the transcript, the registry, the stack. -/
structure RO (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  M : Mapped m.dmem a n
  N : NoWrap a n
  S : Apart a n (selfOf m) 360
  G : Apart a n base size
  W : Apart a n (W m) (stack + 1408)

variable [XHostV]

/-- The precondition: the stack below the return address (`Stk 1400`), aligned as at a call; no challenge held, at
most four scalars pending; the transcript's 360 bytes data memory, not wrapping, apart from the registry and the stack;
read only: the proof record (48 bytes), every stream scalar, every Merkle opening's header and paths (an empty paths
vector dangling at 8, its alignment, or at a data byte), `keccak_f`'s tables, `derive_config`'s table (nonnull)
and, at an admitted shape, the query counts' slice, each count from 1 to `2 ^ 20` (the binary's table;
`sample_queries` needs `8 count` below `isize::MAX`). -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 1400 m
  al : (rspOf m).toNat % 16 = 8
  ground : word m.dmem (selfOf m) = 0
  n4 : (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  sM : Mapped m.dmem (selfOf m) 360
  sN : NoWrap (selfOf m) 360
  sW : Apart (selfOf m) 360 (W m) (stack + 1408)
  sG : Apart (selfOf m) 360 base size
  pr : RO m (prOf m) 48
  el : ∀ i < lenN m, RO m (elemAt (baseOf m) i) 16
  elP : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (prOf m) 48
  hd : ∀ o < (wpOf m).oc, RO m ((wpOf m).hd o) 24
  hdP : ∀ o < (wpOf m).oc, Apart ((wpOf m).hd o) 24 (prOf m) 48
  pp : ∀ o < (wpOf m).oc, RO m ((wpOf m).pp o) (56 * (wpOf m).pl o)
  ppE : ∀ o < (wpOf m).oc, (wpOf m).pl o = 0 → (wpOf m).pp o = 8 ∨ Mapped m.dmem ((wpOf m).pp o) 1
  rc : RO m (tbl rcL) 192
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rho : RO m (tbl rhoL) 100
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  pi : RO m (tbl piL) 200
  piAt : BytesAt m.dmem (tbl piL) piBytes
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  tab : RO m WdcModel.T 960
  t0 : WdcModel.T ≠ 0
  qs : Shp m → RO m (qpOf m) (8 * qlOf m)
  qv : Shp m → ∀ j < qlOf m, 1 ≤ (word m.dmem (qpOf m + BitVec.ofNat 64 (8 * j))).toNat ∧
    (word m.dmem (qpOf m + BitVec.ofNat 64 (8 * j))).toNat ≤ 2 ^ 20

/-- What the function may write: the sponge, the offsets, the stack below the return address, the registry, bytes
that were not data memory. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 328 q ∨ InRange (selfOf m + BitVec.ofNat 64 336) 16 q ∨ InRange (W m) (stack + 1400) q ∨
    InRange base size q ∨ m.dmem.get? q = none

/-- **The postcondition**: RAX the model's result word; on `Ok`, the sponge and the offsets the model's, no challenge
held; every byte outside `Fr` as it was; every registry entry at a data byte kept; the callee-saved registers and
every data byte kept. -/
def Post (m m' : MachineData) : Prop :=
  reg m' .rax = resWord (runOf m) ∧
    (∀ x, runOf m = .ok x → spongeOf m'.dmem (selfOf m) = x.1 ∧
      word m'.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 x.2.1 ∧
      word m'.dmem (selfOf m + BitVec.ofNat 64 344) = BitVec.ofNat 64 x.2.2 ∧ word m'.dmem (selfOf m) = 0) ∧
    SameOutside m.dmem m'.dmem (Fr m) ∧ Lv m m'.dmem ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What a transcript callee or a walk may write: the sponge, the offsets, the stack below the frame, the results'
slots; the call slot. -/
def XT (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 328 q ∨ InRange (selfOf m + BitVec.ofNat 64 336) 16 q ∨ InRange (W m) (stack + 1136) q ∨
    InRange (B m + BitVec.ofNat 64 64) 64 q

omit [AllocModel] [XHostV] in
theorem B_ret' (m : MachineData) : R 272 m + BitVec.ofNat 64 272 = rspOf m := r_add 272 m

omit [AllocModel] [XHostV] in
theorem B_ret (m : MachineData) : B m + BitVec.ofNat 64 272 = rspOf m := r_add 272 m

omit [AllocModel] [XHostV] in
theorem B_ret8 (m : MachineData) : B m + BitVec.ofNat 64 280 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 280 = BitVec.ofNat 64 272 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, B_ret]

omit [XHostV] in
theorem wNw {m : MachineData} (h : Stk 1400 m) : NoWrap (W m) (stack + 1408) := h.wNw
omit [XHostV] in
theorem wMap {m : MachineData} (h : Stk 1400 m) : Mapped m.dmem (W m) (stack + 1408) := h.wMap
omit [XHostV] in
theorem wG {m : MachineData} (h : Stk 1400 m) : Apart (W m) (stack + 1408) base size := h.wG

theorem geo {m : MachineData} (hpre : Pre m) : (B m).toNat = (rspOf m).toNat - 272 ∧
    (W m).toNat = (rspOf m).toNat - (stack + 1400) ∧ stack + 1400 ≤ (rspOf m).toNat ∧
    (W m).toNat + (stack + 1408) ≤ 2 ^ 64 := by
  have h0 := hpre.stk.sp
  have w0 := wNw hpre.stk
  unfold NoWrap at w0
  exact ⟨toNat_below (by omega_only [h0]), toNat_below h0, h0, w0⟩

/-- The frame: data memory at every point, not wrapping. -/
theorem B_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 280 ∧ NoWrap (B m) 280 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  exact part_ok (wMap hpre.stk) (wNw hpre.stk) hk (by omega_only [hB, hW, h0, w0]) (by omega_only [hB, hW, h0, w0])

/-! ## What a transcript callee writes -/

/-- A byte of `XT` lies in the transcript's first 360 bytes or the stack. -/
theorem xt_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : XT m q) :
    InRange (selfOf m) 360 q ∨ InRange (W m) (stack + 1408) q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have s0 := hpre.sN
  unfold NoWrap at s0
  have hq := q.isLt
  have hs := (selfOf m).isLt
  rcases h with h | h | h | h
  · left; unfold InRange at h ⊢; omega_only [h]
  · left
    unfold InRange at h ⊢
    rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega_only [s0])] at h
    rw [BitVec.toNat_sub]
    omega_only [h, s0, hq, hs]
  · right; unfold InRange at h ⊢; omega_only [h]
  · right
    have e : (B m + BitVec.ofNat 64 64).toNat = (rspOf m).toNat - 208 := by
      rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hW]), hB]; omega_only [h0]
    unfold InRange at h ⊢
    rw [BitVec.toNat_sub, e] at h
    rw [BitVec.toNat_sub]
    omega_only [h, hW, h0, w0, hq]

/-- `XT` is data memory at the entry and misses the registry. -/
theorem xt_data {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : XT m q) :
    (m.dmem.get? q).isSome ∧ ¬InRange base size q := by
  rcases xt_in hpre h with h | h
  · obtain ⟨j, hj, rfl⟩ := in_split h
    exact ⟨hpre.sM j hj, nin0 hpre.sN base_nw hpre.sG (Nat.le_refl _) hj⟩
  · obtain ⟨j, hj, rfl⟩ := in_split h
    exact ⟨wMap hpre.stk j hj, nin0 (wNw hpre.stk) base_nw (wG hpre.stk) (Nat.le_refl _) hj⟩

theorem xt_fr {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : XT m q) : Fr m q := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (by unfold InRange at *; omega)))
  · refine .inr (.inr (.inl ?_))
    obtain ⟨hB, hW, h0, w0⟩ := geo hpre
    have hq := q.isLt
    have e : (B m + BitVec.ofNat 64 64).toNat = (rspOf m).toNat - 208 := by
      rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hW]), hB]; omega_only [h0]
    unfold InRange at h ⊢
    rw [BitVec.toNat_sub, e] at h
    rw [BitVec.toNat_sub]
    omega_only [h, hW, h0, w0, hq]

omit [XHostV] in
/-- A registry byte. -/
theorem in_base (i : Nat) (hi : i < size) : InRange base size (base + BitVec.ofNat 64 i) := by
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  rw [inRange_iff base_nw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **Through a write in `XT`**: the bytes that were not data memory and the registry stay. -/
theorem xt_keep {m : MachineData} (hpre : Pre m) {d1 d2 : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside d1 d2 X) (hX : ∀ q, X q → XT m q) :
    (∀ q, m.dmem.get? q = none → d2.get? q = d1.get? q) ∧ (∀ p, live d2 p = live d1 p) := by
  refine ⟨fun q hq => hf q fun h => ?_, fun p => congrFun (live_congr fun i hi =>
    hf _ fun h => (xt_data hpre (hX _ h)).2 (in_base i hi)) p⟩
  have := (xt_data hpre (hX q h)).1
  rw [hq] at this
  exact absurd this (by decide)

/-- What keeps the blocks: every byte that was not data memory and misses the registry, and every registry entry. -/
def KeepH (m : MachineData) (d1 d2 : DataMem) : Prop :=
  (∀ q, m.dmem.get? q = none → ¬InRange base size q → d2.get? q = d1.get? q) ∧ (∀ p, live d2 p = live d1 p)

theorem xt_keepH {m : MachineData} (hpre : Pre m) {d1 d2 : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside d1 d2 X) (hX : ∀ q, X q → XT m q) : KeepH m d1 d2 :=
  ⟨fun q hq _ => (xt_keep hpre hf hX).1 q hq, (xt_keep hpre hf hX).2⟩

omit [XHostV] in
theorem KeepH.trans {m : MachineData} {d1 d2 d3 : DataMem} (h1 : KeepH m d1 d2) (h2 : KeepH m d2 d3) :
    KeepH m d1 d3 :=
  ⟨fun q hq hb => (h2.1 q hq hb).trans (h1.1 q hq hb), fun p => (h2.2 p).trans (h1.2 p)⟩

/-! ## Reading -/

theorem RO.notFr {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) :
    ∀ i < n, ¬Fr m (a + BitVec.ofNat 64 i) := by
  intro i hi hy
  rcases hy with hy | hy | hy | hy | hy
  · exact nin0 h.N hpre.sN h.S (by decide) hi hy
  · exact nin_sub h.N hpre.sN h.S (by decide) (by decide) hi hy
  · exact nin0 h.N (wNw hpre.stk) h.W (by omega) hi hy
  · exact nin0 h.N base_nw h.G (Nat.le_refl _) hi hy
  · have := h.M i hi
    rw [hy] at this
    exact absurd this (by decide)

theorem RO.get {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) {d : DataMem}
    (hf : SameOutside m.dmem d (Fr m)) : ∀ i < n,
        d.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) :=
  fun i hi => hf _ (h.notFr hpre i hi)

theorem RO.word {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) {d : DataMem}
    (hf : SameOutside m.dmem d (Fr m)) {o : Nat} (ho : o + 8 ≤ n) :
    X86.word d (a + BitVec.ofNat 64 o) = X86.word m.dmem (a + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.get hpre hf (o + i) (by omega)

omit [XHostV] in
theorem RO.mapped {m : MachineData} {a : BitVec 64} {n : Nat} (h : RO m a n) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d a n :=
  h.M.of_kept hk

theorem RO.bytes {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) {d : DataMem}
    (hf : SameOutside m.dmem d (Fr m)) {bs : List UInt8} (hb : BytesAt m.dmem a bs) (hl : bs.length = n) :
    BytesAt d a bs := fun i hi => by
  rw [h.get hpre hf i (by omega)]
  exact hb i hi

/-- The transcript's bytes 328..336 and 352..360 miss `Fr`. -/
theorem pk_notFr {m : MachineData} (hpre : Pre m) {i : Nat} (hi : 328 ≤ i ∧ i < 336 ∨ 352 ≤ i ∧ i < 360) :
    ¬Fr m (selfOf m + BitVec.ofNat 64 i) := by
  have s0 := hpre.sN
  unfold NoWrap at s0
  rintro (h | h | h | h | h)
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at h
    omega
  · exact nin0 (n := 360) hpre.sN (wNw hpre.stk) hpre.sW (by omega) (by omega) h
  · exact nin0 (n := 360) hpre.sN base_nw hpre.sG (Nat.le_refl _) (by omega) h
  · have := hpre.sM i (by omega)
    rw [h] at this
    exact absurd this (by decide)

theorem pk_get {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) {i : Nat}
    (hi : 328 ≤ i ∧ i < 336 ∨ 352 ≤ i ∧ i < 360) :
    d.get? (selfOf m + BitVec.ofNat 64 i) = m.dmem.get? (selfOf m + BitVec.ofNat 64 i) :=
  hf _ (pk_notFr hpre hi)

/-- The proof record's pointer at a point. -/
theorem pr_at {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) :
    X86.word d (selfOf m + BitVec.ofNat 64 328) = prOf m :=
  word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact pk_get hpre hf (.inl ⟨by omega, by omega⟩)

/-- `checked` at a point. -/
theorem chk_at {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) :
    d.get? (selfOf m + BitVec.ofNat 64 352) = m.dmem.get? (selfOf m + BitVec.ofNat 64 352) :=
  pk_get hpre hf (.inr ⟨by omega, by omega⟩)

/-! ## The replay's memory -/

/-- **The replay's memory at a point**: the state `x` (at most four scalars pending); every byte outside `Fr` the
entry's, every data byte and every registry entry at a data byte kept. -/
structure Mem (m : MachineData) (s : Sponge) (o oo : Nat) (d : DataMem) : Prop where
  sp : spongeOf d (selfOf m) = s
  pend : s.pending.length ≤ 4
  off : X86.word d (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 o
  olt : o < 2 ^ 64
  oow : X86.word d (selfOf m + BitVec.ofNat 64 344) = BitVec.ofNat 64 oo
  oolt : oo < 2 ^ 64
  fr : SameOutside m.dmem d (Fr m)
  ko : Kept m.dmem d
  lv : Lv m d

omit [AllocModel] [XHostV] in
theorem word_ofNat_toNat (w : BitVec 64) : w = BitVec.ofNat 64 w.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The entry's memory. -/
theorem mem0 {m : MachineData} (hpre : Pre m) : Mem m (spongeOf m.dmem (selfOf m)) (offN m) (ooN m) m.dmem :=
  ⟨rfl, by rw [len_pending]; exact hpre.n4, word_ofNat_toNat _, (word m.dmem _).isLt, word_ofNat_toNat _,
    (word m.dmem _).isLt, SameOutside.refl _ _, Kept.refl _, fun _ _ => rfl⟩

omit [XHostV] in
/-- **The memory through a write in `Fr`** keeping the registry. -/
theorem Mem.through' {m : MachineData} {s : Sponge} {o oo : Nat} {d1 d2 : DataMem} (hM : Mem m s o oo d1)
    {X : BitVec 64 → Prop} (hf : SameOutside d1 d2 X) (hX : ∀ q, X q → Fr m q) (hl : ∀ p, live d2 p = live d1 p)
    (hk : Kept d1 d2) {s' : Sponge} {o' oo' : Nat}
    (hsp : spongeOf d2 (selfOf m) = s') (hpend : s'.pending.length ≤ 4)
    (hoff : X86.word d2 (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 o') (holt : o' < 2 ^ 64)
    (hoo : X86.word d2 (selfOf m + BitVec.ofNat 64 344) = BitVec.ofNat 64 oo') (hoolt : oo' < 2 ^ 64) :
    Mem m s' o' oo' d2 :=
  ⟨hsp, hpend, hoff, holt, hoo, hoolt, (hM.fr.trans hf).mono fun q h => h.elim id fun h => hX q h,
    hM.ko.trans hk, fun q hq => (hl q).trans (hM.lv q hq)⟩

/-- **The memory through a write in `XT`**. -/
theorem Mem.through {m : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} {d1 d2 : DataMem}
    (hM : Mem m s o oo d1) {X : BitVec 64 → Prop} (hf : SameOutside d1 d2 X) (hX : ∀ q, X q → XT m q)
    (hk : Kept d1 d2) {s' : Sponge} {o' oo' : Nat}
    (hsp : spongeOf d2 (selfOf m) = s') (hpend : s'.pending.length ≤ 4)
    (hoff : X86.word d2 (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 o') (holt : o' < 2 ^ 64)
    (hoo : X86.word d2 (selfOf m + BitVec.ofNat 64 344) = BitVec.ofNat 64 oo') (hoolt : oo' < 2 ^ 64) :
    Mem m s' o' oo' d2 :=
  ⟨hsp, hpend, hoff, holt, hoo, hoolt, (hM.fr.trans hf).mono fun q h => h.elim id fun h => xt_fr hpre (hX q h),
    hM.ko.trans hk, fun q hq => ((xt_keep hpre hf hX).2 q).trans (hM.lv q hq)⟩

/-! ## The configuration's and the queries' blocks -/

/-- The configuration's blocks: `log_inv_rates` at `pL` (capacity `cL`), `folds` at `pF` (capacity `cF`). -/
structure Cfg where
  pL : BitVec 64
  pF : BitVec 64
  cL : Nat
  cF : Nat

/-- **The configuration** at `d`: both blocks owned, fresh since the entry, apart, holding the levels' rates and
folds. -/
structure CfgB (m : MachineData) (c : Cfg) (d : DataMem) : Prop where
  bL : WdcModel.Blk m d c.pL c.cL
  bF : WdcModel.Blk m d c.pF c.cF
  ap : Apart c.pL (c.cL * 8) c.pF (c.cF * 8)
  hL : LOf m ≤ c.cL
  hF : LOf m ≤ c.cF
  clt : c.cL < 2 ^ 64 ∧ c.cF < 2 ^ 64
  vL : ∀ i < LOf m, X86.word d (c.pL + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (WdcModel.rateAt (rOf m) i)
  vF : ∀ i < LOf m, X86.word d (c.pF + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (WdcModel.foldAt i)

omit [XHostV] in
theorem blk_keep {m : MachineData} {d1 d2 : DataMem} {p : BitVec 64} {c : Nat} (hb : WdcModel.Blk m d1 p c)
    (hl : ∀ p, live d2 p = live d1 p)
    (hk : Kept d1 d2) : WdcModel.Blk m d2 p c :=
  ⟨hb.nz, (hl p).trans hb.live, hb.map.of_kept hk, hb.nw, hb.ag, hb.fr⟩

omit [XHostV] in
/-- A block's word, kept. -/
theorem blk_word {m : MachineData} {d1 d2 : DataMem} {p : BitVec 64} {c : Nat} (hb : WdcModel.Blk m d1 p c)
    (hK : KeepH m d1 d2) {i : Nat} (hi : i < c) :
    X86.word d2 (p + BitVec.ofNat 64 (8 * i)) = X86.word d1 (p + BitVec.ofNat 64 (8 * i)) :=
  word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hK.1 _ (hb.fr _ (by omega)) (nin0 hb.nw base_nw hb.ag (Nat.le_refl _) (by omega))

omit [XHostV] in
/-- **The configuration through a change** that keeps the bytes that were not data memory and the registry. -/
theorem CfgB.keep {m : MachineData} {c : Cfg} {d1 d2 : DataMem} (h : CfgB m c d1) (hK : KeepH m d1 d2)
    (hk : Kept d1 d2) : CfgB m c d2 :=
  ⟨blk_keep h.bL hK.2 hk, blk_keep h.bF hK.2 hk, h.ap, h.hL, h.hF, h.clt,
    fun i hi => (blk_word h.bL hK (by have := h.hL; omega)).trans (h.vL i hi),
    fun i hi => (blk_word h.bF hK (by have := h.hF; omega)).trans (h.vF i hi)⟩

theorem CfgB.xt {m : MachineData} (hpre : Pre m) {c : Cfg} {d1 d2 : DataMem} (h : CfgB m c d1)
    {X : BitVec 64 → Prop} (hf : SameOutside d1 d2 X) (hX : ∀ q, X q → XT m q) (hk : Kept d1 d2) : CfgB m c d2 :=
  h.keep (xt_keepH hpre hf hX) hk

/-- **The queries' block** at `d`: `qs`, owned, fresh since the entry. -/
structure QB (m : MachineData) (q : BitVec 64) (qs : List (BitVec 64)) (d : DataMem) : Prop where
  nz : q ≠ 0
  live : live d q = some (8 * qs.length)
  map : Mapped d q (8 * qs.length)
  nw : NoWrap q (8 * qs.length)
  ag : Apart q (8 * qs.length) base size
  fr : ∀ i < 8 * qs.length, m.dmem.get? (q + BitVec.ofNat 64 i) = none
  vals : ∀ t < qs.length, X86.word d (q + BitVec.ofNat 64 (8 * t)) = qs.getD t 0
  al : q.toNat % 8 = 0

omit [XHostV] in
theorem QB.keep {m : MachineData} {q : BitVec 64} {qs : List (BitVec 64)} {d1 d2 : DataMem} (h : QB m q qs d1)
    (hK : KeepH m d1 d2) (hk : Kept d1 d2) : QB m q qs d2 :=
  ⟨h.nz, (hK.2 q).trans h.live, h.map.of_kept hk, h.nw, h.ag, h.fr, fun t ht => (word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hK.1 _ (h.fr _ (by omega)) (nin0 h.nw base_nw h.ag (Nat.le_refl _) (by omega))).trans (h.vals t ht),
    h.al⟩

theorem QB.xt {m : MachineData} (hpre : Pre m) {q : BitVec 64} {qs : List (BitVec 64)} {d1 d2 : DataMem}
    (h : QB m q qs d1) {X : BitVec 64 → Prop} (hf : SameOutside d1 d2 X) (hX : ∀ q, X q → XT m q)
    (hk : Kept d1 d2) : QB m q qs d2 :=
  h.keep (xt_keepH hpre hf hX) hk

end

end

end X86.Pilot.RV2
