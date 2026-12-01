module

public import X86.Pilot.RVKcModel
public import X86.Pilot.RVSkipS
public import X86.Pilot.ReplayScMem
public import X86.Pilot.PushLoopKit
public import X86.Spec.CallFrame

/-!
# `keccak::replay_keccak`: the contract

The transcript at RDI (the sponge at 0, the proof record's pointer at 328, the stream offset at 336, `checked` at 352),
the shape's `log_steps` in RSI and `depth` in RDX, `log_steps` in RCX. The frame `B m` is 88 bytes from 80 below the
return address up to its end: the callees' return slot at 0, `next_scalar`'s result at 8, the pushes at 32..80.
`Stk 1208` is the stack below the return address: the frame and `replay_sumcheck`'s 1128 bytes below its entry.

`Mem m s o d`: the replay's memory at a point, the sponge `s` and the offset `o`, every byte outside `Fr` the entry's.
`RO`: a range the replay only reads (the proof record, a stream scalar, a table), which keeps its bytes.
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)
open X86.Pilot.SkipScalars (absN elemAt)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)

@[expose] public section

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def lsOf (m : MachineData) : Nat := (reg m .rsi).toNat
def depOf (m : MachineData) : Nat := (reg m .rdx).toNat
def laOf (m : MachineData) : Nat := (reg m .rcx).toNat
def prOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 328)
def offN (m : MachineData) : Nat := (word m.dmem (selfOf m + BitVec.ofNat 64 336)).toNat
def lenN (m : MachineData) : Nat := (word m.dmem (prOf m + BitVec.ofNat 64 16)).toNat
def baseOf (m : MachineData) : BitVec 64 := word m.dmem (prOf m + BitVec.ofNat 64 8)
def chkOf (m : MachineData) : Bool := ((m.dmem.get? (selfOf m + BitVec.ofNat 64 352)).getD 0).toNat == 1

/-- The stream at the entry. -/
def zOf (m : MachineData) : Strm := ⟨m.dmem, baseOf m, lenN m, chkOf m⟩
/-- The shape's parameters at the entry. -/
def pOf (m : MachineData) : KP := kpOf (zOf m) (lsOf m) (depOf m)
/-- The run of the model from the entry. -/
def runOf (m : MachineData) : Res :=
  replayKeccak (zOf m) (lsOf m) (depOf m) (laOf m) (spongeOf m.dmem (selfOf m), offN m)

section
variable [AllocModel]

def B (m : MachineData) : BitVec 64 := R 80 m
def W (m : MachineData) : BitVec 64 := MallocKit.W 1208 m

variable [XHostV]

/-- The precondition: the stack below the return address (`Stk 1208`), aligned as at a call; the depth nonzero (the
Rust divides by it); no challenge held, at most four scalars pending; the transcript's 360 bytes, the proof record
and every stream scalar data memory, not wrapping, apart from each other, the registry and the stack; `keccak_f`'s
tables, apart from the transcript, the registry and the stack. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 1208 m
  al : (rspOf m).toNat % 16 = 8
  dep : depOf m ≠ 0
  ground : word m.dmem (selfOf m) = 0
  n4 : (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  sM : Mapped m.dmem (selfOf m) 360
  sN : NoWrap (selfOf m) 360
  sW : Apart (selfOf m) 360 (W m) (stack + 1216)
  sG : Apart (selfOf m) 360 base size
  pM : Mapped m.dmem (prOf m) 24
  pN : NoWrap (prOf m) 24
  pS : Apart (prOf m) 24 (selfOf m) 360
  pW : Apart (prOf m) 24 (W m) (stack + 1216)
  pG : Apart (prOf m) 24 base size
  eM : ∀ i < lenN m, Mapped m.dmem (elemAt (baseOf m) i) 16
  eN : ∀ i < lenN m, NoWrap (elemAt (baseOf m) i) 16
  eS : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (selfOf m) 360
  eW : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (W m) (stack + 1216)
  eP : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (prOf m) 24
  eG : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 base size
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcW : Apart (tbl rcL) 192 (W m) (stack + 1216)
  rcS : Apart (tbl rcL) 192 (selfOf m) 360
  rcG : Apart (tbl rcL) 192 base size
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rhoW : Apart (tbl rhoL) 100 (W m) (stack + 1216)
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 360
  rhoG : Apart (tbl rhoL) 100 base size
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  piW : Apart (tbl piL) 200 (W m) (stack + 1216)
  piS : Apart (tbl piL) 200 (selfOf m) 360
  piG : Apart (tbl piL) 200 base size
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200

/-- What the function may write: the sponge, the offset, the stack below the return address, the registry. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 328 q ∨ InRange (selfOf m + BitVec.ofNat 64 336) 8 q ∨ InRange (W m) (stack + 1208) q ∨
    InRange base size q

/-- **The postcondition**: RAX the model's result word; on `Ok`, the sponge and the offset the model's, no challenge
held; every byte outside `Fr` as it was; the callee-saved registers and every data byte kept. -/
def Post (m m' : MachineData) : Prop :=
  reg m' .rax = resWord (runOf m) ∧
    (∀ x, runOf m = .ok x → spongeOf m'.dmem (selfOf m) = x.1 ∧
      word m'.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 x.2 ∧ word m'.dmem (selfOf m) = 0) ∧
    SameOutside m.dmem m'.dmem (Fr m) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What a callee may write: the transcript, the stack below the frame's words, the registry. -/
def XC (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 328 q ∨ InRange (selfOf m + BitVec.ofNat 64 336) 8 q ∨ InRange (W m) (stack + 1160) q ∨
    InRange base size q

omit [XHostV] in
theorem xc_fr {m : MachineData} {q : BitVec 64} (h : XC m q) : Fr m q := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (by unfold InRange at *; omega)))
  · exact .inr (.inr (.inr h))

omit [AllocModel] [XHostV] in
theorem B_ret (m : MachineData) : B m + BitVec.ofNat 64 80 = rspOf m := r_add 80 m

omit [AllocModel] [XHostV] in
theorem B_ret8 (m : MachineData) : B m + BitVec.ofNat 64 88 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 88 = BitVec.ofNat 64 80 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, B_ret]

omit [XHostV] in
theorem wNw {m : MachineData} (h : Stk 1208 m) : NoWrap (W m) (stack + 1216) := h.wNw
omit [XHostV] in
theorem wMap {m : MachineData} (h : Stk 1208 m) : Mapped m.dmem (W m) (stack + 1216) := h.wMap
omit [XHostV] in
theorem wG {m : MachineData} (h : Stk 1208 m) : Apart (W m) (stack + 1216) base size := h.wG

theorem geo {m : MachineData} (hpre : Pre m) : (B m).toNat = (rspOf m).toNat - 80 ∧
    (W m).toNat = (rspOf m).toNat - (stack + 1208) ∧ stack + 1208 ≤ (rspOf m).toNat ∧
    (W m).toNat + (stack + 1216) ≤ 2 ^ 64 := by
  have h0 := hpre.stk.sp
  have w0 := wNw hpre.stk
  unfold NoWrap at w0
  exact ⟨toNat_below (by omega), toNat_below h0, h0, w0⟩

/-- **A range the replay only reads.** -/
structure RO (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  M : Mapped m.dmem a n
  N : NoWrap a n
  S : Apart a n (selfOf m) 360
  G : Apart a n base size
  W : Apart a n (W m) (stack + 1216)

theorem RO.notFr {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) :
    ∀ i < n, ¬Fr m (a + BitVec.ofNat 64 i) := by
  intro i hi hy
  rcases hy with hy | hy | hy | hy
  · exact nin0 h.N hpre.sN h.S (by decide) hi hy
  · exact nin_sub h.N hpre.sN h.S (by decide) (by decide) hi hy
  · exact nin0 h.N (wNw hpre.stk) h.W (by omega) hi hy
  · exact nin0 h.N base_nw h.G (Nat.le_refl _) hi hy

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

theorem ro_pr {m : MachineData} (hpre : Pre m) : RO m (prOf m) 24 :=
  ⟨hpre.pM, hpre.pN, hpre.pS, hpre.pG, hpre.pW⟩

theorem ro_el {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < lenN m) : RO m (elemAt (baseOf m) i) 16 :=
  ⟨hpre.eM i hi, hpre.eN i hi, hpre.eS i hi, hpre.eG i hi, hpre.eW i hi⟩

theorem ro_rc {m : MachineData} (hpre : Pre m) : RO m (tbl rcL) 192 :=
  ⟨fun i hi => by rw [hpre.rcAt i (by rw [KeccakF.rcBytes_length]; exact hi)]; rfl, hpre.rcNw, hpre.rcS, hpre.rcG,
    hpre.rcW⟩

theorem ro_rho {m : MachineData} (hpre : Pre m) : RO m (tbl rhoL) 100 :=
  ⟨fun i hi => by rw [hpre.rhoAt i (by rw [KeccakF.rhoBytes_length]; exact hi)]; rfl, hpre.rhoNw, hpre.rhoS,
    hpre.rhoG, hpre.rhoW⟩

theorem ro_pi {m : MachineData} (hpre : Pre m) : RO m (tbl piL) 200 :=
  ⟨fun i hi => by rw [hpre.piAt i (by rw [KeccakF.piBytes_length]; exact hi)]; rfl, hpre.piNw, hpre.piS, hpre.piG,
    hpre.piW⟩

/-- The transcript's bytes 328..336 and 344..360 miss `Fr`. -/
theorem pk_notFr {m : MachineData} (hpre : Pre m) {i : Nat} (hi : 328 ≤ i ∧ i < 336 ∨ 344 ≤ i ∧ i < 360) :
    ¬Fr m (selfOf m + BitVec.ofNat 64 i) := by
  have s0 := hpre.sN
  unfold NoWrap at s0
  rintro (h | h | h | h)
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at h
    omega
  · exact nin0 (n := 360) hpre.sN (wNw hpre.stk) hpre.sW (by omega) (by omega) h
  · exact nin0 (n := 360) hpre.sN base_nw hpre.sG (Nat.le_refl _) (by omega) h

theorem pk_get {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) {i : Nat}
    (hi : 328 ≤ i ∧ i < 336 ∨ 344 ≤ i ∧ i < 360) :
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

/-- **The replay's memory at a point**: the sponge `s` (at most four pending), the offset `o`; every byte outside `Fr`
the entry's, every data byte kept. -/
structure Mem (m : MachineData) (s : Sponge) (o : Nat) (d : DataMem) : Prop where
  sp : spongeOf d (selfOf m) = s
  pend : s.pending.length ≤ 4
  off : X86.word d (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 o
  olt : o < 2 ^ 64
  fr : SameOutside m.dmem d (Fr m)
  ko : Kept m.dmem d

/-- The entry's memory. -/
theorem mem0 {m : MachineData} (hpre : Pre m) : Mem m (spongeOf m.dmem (selfOf m)) (offN m) m.dmem := by
  refine ⟨rfl, by rw [len_pending]; exact hpre.n4, ?_, (word m.dmem (selfOf m + BitVec.ofNat 64 336)).isLt,
    SameOutside.refl _ _, Kept.refl _⟩
  unfold offN
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [XHostV] in
/-- **The memory through a callee** writing in `XC`. -/
theorem Mem.through {m : MachineData} {s : Sponge} {o : Nat} {d1 d2 : DataMem} (hM : Mem m s o d1)
    {X : BitVec 64 → Prop} (hf : SameOutside d1 d2 X) (hX : ∀ q, X q → XC m q) (hk : Kept d1 d2) {s' : Sponge}
    {o' : Nat} (hsp : spongeOf d2 (selfOf m) = s') (hpend : s'.pending.length ≤ 4)
    (hoff : X86.word d2 (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 o') (holt : o' < 2 ^ 64) :
    Mem m s' o' d2 :=
  ⟨hsp, hpend, hoff, holt, (hM.fr.trans hf).mono fun q h => h.elim id fun h => xc_fr (hX q h), hM.ko.trans hk⟩

/-- The frame: data memory at every point, not wrapping. -/
theorem B_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 88 ∧ NoWrap (B m) 88 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  exact part_ok (wMap hpre.stk) (wNw hpre.stk) hk (by omega) (by omega)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m .rbx), (40, reg m .r12), (48, reg m .r13), (56, reg m .r14), (64, reg m .r15), (72, reg m .rbp),
    (80, word m.dmem (rspOf m))]

omit [AllocModel] [XHostV] in
theorem ws_le {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : 32 ≤ p.1 ∧ p.1 ≤ 80 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Callees miss the caller's words. -/
theorem words_XC {m : MachineData} (hpre : Pre m) : ∀ p ∈ ws m, ∀ i < 8, ¬XC m (B m + BitVec.ofNat 64 p.1 +
    BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have s0 := hpre.sN
  have sW := hpre.sW
  have sG := hpre.sG
  have b0 := base_nw (self := ‹AllocModel›)
  have wG' := wG hpre.stk
  unfold NoWrap at s0 b0
  unfold Apart at sW sG wG'
  intro p hp i hi
  have ho := ws_le hp
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 80 + p.1 + i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho, hi]), hB,
      Nat.add_assoc]
  rintro (h | h | h | h)
  · rw [inRange_iff (by omega_only [s0]), e] at h
    omega_only [h, sW, hW, h0, w0, ho, hi, s0]
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [s0])]; omega_only [s0]),
      toNat_add_ofNat _ _ (by omega_only [s0]), e] at h
    omega_only [h, sW, hW, h0, w0, ho, hi, s0]
  · rw [inRange_iff (by omega_only [w0]), e] at h
    omega_only [h, hW, h0, ho, hi]
  · rw [inRange_iff b0, e] at h
    omega_only [h, wG', hW, h0, w0, ho, hi, b0]

/-- The caller's words through a callee writing in `XC`. -/
theorem words_call {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hw : WordsAt d (B m) (ws m))
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → XC m q) : WordsAt d' (B m) (ws m) :=
  hw.keep hf fun p hp i hi h => words_XC hpre p hp i hi (hX _ h)

/-- The call slot lies in the stack below the frame's words. -/
theorem slot_XC {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 32 q) : XC m q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  refine .inr (.inr (.inl ?_))
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [h, hB, hW, h0, w0, this]

/-- The call slot lies in the stack below the frame's words. -/
theorem slot_W {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 8 q) :
    InRange (W m) (stack + 1160) q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [h, hB, hW, h0, w0, this]

/-- **A walk writing only the call slot** keeps the memory. -/
theorem Mem.slot {m : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {d d' : DataMem} (hM : Mem m s o d)
    (hf : SameOutside d d' (InRange (B m) 8)) (hk : Kept d d') : Mem m s o d' := by
  have hs : ∀ i < 360, d'.get? (selfOf m + BitVec.ofNat 64 i) = d.get? (selfOf m + BitVec.ofNat 64 i) :=
    fun i hi => hf _ fun h => nin0 hpre.sN (wNw hpre.stk) hpre.sW (by omega) hi (slot_W hpre h)
  have hn : (X86.word d (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by rw [← len_pending, hM.sp]; exact hM.pend
  refine hM.through hf (fun q h => .inr (.inr (.inl (slot_W hpre h)))) hk ?_ hM.pend ?_ hM.olt
  · rw [spongeOf_congr hn fun i hi => hs i (by omega)]; exact hM.sp
  · have hw : X86.word d' (selfOf m + BitVec.ofNat 64 336) = X86.word d (selfOf m + BitVec.ofNat 64 336) :=
      word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs (336 + i) (by omega)
    rw [hw]
    exact hM.off

/-- The caller's words through a walk writing only the call slot. -/
theorem words_slot {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hw : WordsAt d (B m) (ws m))
    (hf : SameOutside d d' (InRange (B m) 8)) : WordsAt d' (B m) (ws m) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hr := (rspOf m).isLt
  refine hw.keep hf fun p hp i hi h => ?_
  have hle := ws_le hp
  rw [inRange_iff (by omega_only [hB, h0, hr]), BitVec.add_assoc, ← BitVec.ofNat_add,
    toNat_add_ofNat _ _ (by omega_only [hB, hW, w0, h0, hr, hle, hi])] at h
  omega_only [h, hle]

end

end

end X86.Pilot.RVKc
