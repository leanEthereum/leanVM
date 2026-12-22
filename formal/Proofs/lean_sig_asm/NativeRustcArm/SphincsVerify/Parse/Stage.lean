module

public import NativeRustcArm.SphincsVerify.Parse.Facts
public import NativeRustcArm.SphincsVerify.Parse.Prologue
public import NativeRustcArm.SphincsVerify.Rev

/-!
# The layer stages: the machinery

A stage block runs in `stageS kn sd`: region 0 the frame, region 1 the raw signature, the registers
`kn` known (`Kind`: a frame pointer, a signature pointer, a number, or a register kept as it is),
the pointer words `sd` the parse spilled to the frame's low bytes written (`seed`), so the block's
stores through loaded pointers resolve. `Parse.matchStage`: a state of the frame whose registers
and spilled words are as described is what `stageS` describes. `Parse.PS`: the frame, the spilled
words, the facts and the registers.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

namespace Parse

@[expose] public section

/-- A slice of the raw signature, as the fact at the frame's offset `o`. -/
def sf (r : Run) (o s n : Nat) (h : s + n ≤ 6772) : Fact :=
  ⟨o, n, slice r.sigBytes s n, by simp [slice, r.hsig]; omega⟩

/-- What a register holds in the parse's layer stages. -/
inductive Kind
  /-- A frame address. -/
  | f (o : Nat)
  /-- An address in the raw signature. -/
  | s (o : Nat)
  /-- A number. -/
  | n (v : Nat)

/-- The register's value. -/
def Kind.val (r : Run) : Kind → BitVec 64
  | .f o => r.off o
  | .s o => r.sigPtr + BitVec.ofNat 64 o
  | .n v => BitVec.ofNat 64 v

/-- The value a known register's kind gives the executor. -/
def Kind.symOf : Kind → Sym
  | .f o => .ptr 0 o
  | .s o => .ptr 1 o
  | .n v => .lit v

/-- The symbolic known value, if the executor should know it. -/
def Kind.known (y : XReg) : Kind → Option (XReg × Sym)
  | .f o => some (y, .ptr 0 o)
  | .s o => some (y, .ptr 1 o)
  | .n v => some (y, .lit v)

/-- The registers `kn` hold their values. -/
def KR (r : Run) (m : MachineData) (kn : List (XReg × Kind)) : Prop :=
  ∀ p ∈ kn, Run.RegIs m p.1 (p.2.val r)

/-- The spilled pointer words: word `q.1` holds the frame address `q.2`. -/
def spillFacts (r : Run) (sd : List (Nat × Nat)) : List Fact :=
  sd.map fun q ↦ ⟨q.1, 8, wordBytes (UInt64.ofBitVec (r.off q.2)), length_wordBytes _⟩

/-- The symbolic state of a stage block. -/
def stageS (kn : List (XReg × Kind)) (sd : List (Nat × Nat)) : SState :=
  { init [(16960, true), (6772, false)] (.ptr 0 0)
      ((.X29, .ptr 0 16864) :: kn.filterMap fun p ↦ p.2.known p.1) with
    mem := sd.map fun q ↦ ⟨0, q.1, 8, .ptr 0 q.2⟩ }

/-- The registers `cr` hold the four bytes (a counter) in their low bytes. -/
def CR (m : MachineData) (cr : List (XReg × List UInt8)) : Prop :=
  ∀ p ∈ cr, (List.range 4).map (byteOf (m.regs.getXReg p.1).toBitVec) = p.2

/-- A stage's state: the frame, the spilled words, the facts, the registers, the counters. -/
def PS (r : Run) (sd : List (Nat × Nat)) (L : List Fact) (kn : List (XReg × Kind))
    (cr : List (XReg × List UInt8)) (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (spillFacts r sd) ∧ Facts r m L ∧ KR r m kn ∧ CR m cr

/-- The key at `72`. -/
def pk0 (r : Run) : Fact := ⟨72, 40, r.pkBytes, r.hpk⟩
/-- The message pointer's word at `64`. -/
def msg0 (r : Run) : Fact := ⟨64, 8, wordBytes (UInt64.ofBitVec r.msgPtr), length_wordBytes _⟩
/-- The randomizer's copy at `6888`. -/
def rand0 (r : Run) : Fact := ⟨6888, 20, r.sig.randomizer, r.length_randomizer⟩
/-- The openings at `7512`. -/
def fors0 (r : Run) : Fact := ⟨7512, 3740, r.openPre 17, length_openPre r (by native_decide)⟩

/-- The key, the message pointer's word, the randomizer's copy, the openings. -/
def B0 (r : Run) : List Fact := [pk0 r, msg0 r, rand0 r, fors0 r]

/-- Layer 0's chain values at `o`. -/
def ch0 (r : Run) (o : Nat) : Fact := sf r o 3764 800 (by native_decide)
/-- Layer 1's chain values at `o`. -/
def ch1 (r : Run) (o : Nat) : Fact := sf r o 4668 800 (by native_decide)
/-- Layer 2's chain values at `o`. -/
def ch2 (r : Run) (o : Nat) : Fact := sf r o 5572 800 (by native_decide)
/-- Layer 0's raw counter. -/
def ctr0 (r : Run) : Fact := sf r 56 3760 4 (by native_decide)
/-- Layer 1's raw counter. -/
def ctr1 (r : Run) : Fact := sf r 40 4664 4 (by native_decide)
/-- Layer 2's raw counter. -/
def ctr2 (r : Run) : Fact := sf r 36 5568 4 (by native_decide)
/-- Layer 0's path nodes. -/
def pa0 (r : Run) : Fact := sf r 6912 4564 100 (by native_decide)
/-- Layer 1's path nodes. -/
def pa1 (r : Run) : Fact := sf r 7012 5468 100 (by native_decide)
/-- Layer 2's path nodes. -/
def pa2 (r : Run) : Fact := sf r 7112 6372 400 (by native_decide)

/-- A counter's four bytes reversed (little-endian), at `o`. -/
def cf (r : Run) (o s : Nat) (h : s + 4 ≤ 6772) : Fact :=
  ⟨o, 4, (slice r.sigBytes s 4).reverse, by simp [slice, r.hsig]; omega⟩
/-- The openings in the signature's frame. -/
def fors2 (r : Run) : Fact := ⟨732, 3740, r.openPre 17, length_openPre r (by native_decide)⟩
/-- The randomizer in the signature's frame. -/
def rand2 (r : Run) : Fact := ⟨712, 20, r.sig.randomizer, r.length_randomizer⟩

/-- Decides a fact-range side condition on the literal lists the definitions unfold to. -/
macro "fdec" "[" ids:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [InFrame, Apart', rng, List.map_cons, List.map_nil, List.map_append,
    List.all_cons, List.all_nil, List.all_append, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, B0, pk0, msg0, rand0, fors0, spillFacts, sf, ch0, ch1, ch2, ctr0, ctr1, ctr2, pa0, pa1, pa2, cf, fors2, rand2, $ids,*]; native_decide))

end

public section

variable (r : Run) [Labels]

/-- A known register's symbolic value evaluates to its value. -/
theorem Kind.eval_sym (m : MachineData) (y : XReg) (k : Kind) {e : Sym}
    (h : k.known y = some (y, e)) : e.eval (r.envSig m) = k.val r := by
  cases k with
  | f o => cases h; exact Run.eval_ptr0G r o
  | s o => cases h; exact Run.eval_ptr1G r o
  | n v => cases h; rfl

theorem allOf_known {m : MachineData} {kn : List (XReg × Kind)} (hK : KR r m kn) :
    AllOf (fun q ↦ (m.regs.getXReg q.1).toBitVec = q.2.eval (r.envSig m))
      (kn.filterMap fun p ↦ p.2.known p.1) := by
  induction kn with
  | nil => trivial
  | cons p kn ih =>
    obtain ⟨y, k⟩ := p
    have hy := hK (y, k) List.mem_cons_self
    have ih' := ih fun q hq ↦ hK q (List.mem_cons_of_mem _ hq)
    cases k with
    | f o => exact ⟨hy.trans (Kind.eval_sym r m y (.f o) rfl).symm, ih'⟩
    | s o => exact ⟨hy.trans (Kind.eval_sym r m y (.s o) rfl).symm, ih'⟩
    | n v => exact ⟨hy.trans (Kind.eval_sym r m y (.n v) rfl).symm, ih'⟩

omit [Labels] in
/-- A write found in a list of writes is one of them. -/
theorem findWrite_mem {j : Nat} {rr : Nat} :
    ∀ {W : List Write} {v : Sym} {t : Nat}, findWrite rr j W = some (v, t) →
      ∃ w ∈ W, w.r = rr ∧ w.off ≤ j ∧ j < w.off + w.n ∧ w.v = v ∧ t = j - w.off
  | [], _, _, h => by simp [findWrite] at h
  | w :: W, v, t, h => by
    unfold findWrite at h
    split at h
    · rename_i hc
      cases h
      exact ⟨w, List.mem_cons_self, hc.1, hc.2.1, hc.2.2, rfl, rfl⟩
    · obtain ⟨w', hw', h'⟩ := findWrite_mem h
      exact ⟨w', List.mem_cons_of_mem _ hw', h'⟩

/-- **Seeding a state with writes** that memory already holds. -/
theorem Match.seed {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hS : S.mem = []) (W : List Write)
    (hW : ∀ (rr : Nat) (b : BitVec 64) (n : Nat), env.regions[rr]? = some (b, n) → ∀ j < n,
      ∀ v t, findWrite rr j W = some (v, t) →
        m.dmem.get? (b + BitVec.ofNat 64 j) = some (byteOf (v.eval env) t)) :
    Match env { S with mem := W } m where
  regs := hm.regs
  sp := hm.sp
  flags := hm.flags
  regions := hm.regions
  mem rr b n hr j hj := by
    have h := hm.mem rr b n hr j hj
    rw [hS] at h
    unfold memByte at h ⊢
    cases hf : findWrite rr j W with
    | some vt => exact hW rr b n hr j hj vt.1 vt.2 hf
    | none =>
      rw [h]
      simp [findWrite]
  labels := hm.labels
  bounds := hm.bounds
  aliases := hm.aliases
  outside := hm.outside

/-- **A state of the frame is what its stage's symbolic state describes.** -/
theorem matchStage (hpre : r.Pre) {m : MachineData} {sd : List (Nat × Nat)}
    {kn : List (XReg × Kind)} (hF : r.Frame m) (hK : KR r m kn)
    (hSp : Facts r m (spillFacts r sd)) :
    Match (r.envSig m) (stageS kn sd) m := by
  obtain ⟨hmap, hnw⟩ := r.sig_mapped hpre hF
  have h0 := r.match_frameG hpre hF (known := (.X29, .ptr 0 16864) :: kn.filterMap fun p ↦ p.2.known p.1)
    (labels := []) (bounds := []) (aliases := []) (p := r.sigPtr) (n := 6772)
    ⟨hF.2.1.trans (Run.eval_ptr0G r 16864).symm, allOf_known r hK⟩ trivial trivial trivial
  refine Match.seed h0 rfl _ ?_
  intro rr b n hr j hj v t hf
  obtain ⟨w, hw, hwr, hwo, hwj, hwv, ht⟩ := findWrite_mem hf
  simp only [List.mem_map] at hw
  obtain ⟨q, hq, rfl⟩ := hw
  simp only at hwr hwo hwj hwv ht
  subst hwr hwv
  have hb : b = r.base := by
    have : (r.envSig m).regions[0]? = some (r.base, 16960) := rfl
    rw [hr] at this
    cases this; rfl
  subst hb
  have hfact : BytesAt m.dmem (r.off q.1) (wordBytes (UInt64.ofBitVec (r.off q.2))) :=
    hSp ⟨q.1, 8, wordBytes (UInt64.ofBitVec (r.off q.2)), length_wordBytes _⟩
      (List.mem_map.mpr ⟨q, hq, rfl⟩)
  have ht8 : t < (wordBytes (UInt64.ofBitVec (r.off q.2))).length := by
    rw [length_wordBytes]; omega
  have hg := hfact t ht8
  have e : r.base + BitVec.ofNat 64 j = r.off q.1 + BitVec.ofNat 64 t := by
    rw [Run.off_add]
    simp only [Run.off]
    rw [ht, show q.1 + (j - q.1) = j by omega]
  show _ = some (byteOf (Sym.eval (r.envSig m) (.ptr 0 q.2)) t)
  rw [Run.eval_ptr0G r q.2, e, hg, getElem_wordBytes]

omit [Labels] in
theorem frameWrites_all0 {S : SState} (h : Run.frameWrites S = true) :
    S.mem.all (·.r == 0) = true := by
  simp only [Run.frameWrites, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h ⊢
  intro w hw
  exact (h w hw).1

theorem Kind.eval_symOf (m : MachineData) (k : Kind) : k.symOf.eval (r.envSig m) = k.val r := by
  cases k with
  | f o => exact Run.eval_ptr0G r o
  | s o => exact Run.eval_ptr1G r o
  | n v => rfl

/-- **Facts kept through a block and the call after it**: the block writes none of their bytes,
the call changes another range. -/
theorem Facts.thru (hpre : r.Pre) {L : List Fact} {m m₁ m₂ : MachineData} {S : SState} {a n : Nat}
    (hm : Match (r.envSig m) S m₁) (hwf : (r.envSig m).WF) (hfw : S.mem.all (·.r == 0) = true)
    (hF : InFrame L = true) (hn : (rng L).all (fun p ↦ Run.noWriteIn S p.1 p.2) = true)
    (ha : a + n ≤ 16960) (hd : Apart' L a n = true)
    (hout : SameOutside m₁.dmem m₂.dmem (InRange (r.off a) n)) (h : Facts r m L) : Facts r m₂ L :=
  Facts.of_range r hpre hF ha hd hout (Facts.of_block r hpre hm hwf hfw hF hn h)

/-- **Registers after a block and a call**: the callee-saved registers `kn'` the block set to
their kinds' values. -/
theorem KR.after {m₁ m₂ : MachineData} {S : SState} {m : MachineData} {kn' : List (XReg × Kind)}
    (hm : Match (r.envSig m) S m₁) (hS : Saved m₁ m₂)
    (h : ∀ p ∈ kn', calleeSaved p.1 = true ∧ S.reg p.1 = some p.2.symOf) : KR r m₂ kn' := by
  intro p hp
  obtain ⟨h1, h2⟩ := h p hp
  unfold Run.RegIs
  rw [hS.1 p.1 h1, hm.regs p.1 _ h2, Kind.eval_symOf]

/-- **Counters after a block and a call**: registers the block keeps. -/
theorem CR.after {m₁ m₂ : MachineData} {S : SState} {m : MachineData} {cr : List (XReg × List UInt8)}
    (hm : Match (r.envSig m) S m₁) (hS : Saved m₁ m₂)
    (h : ∀ p ∈ cr, calleeSaved p.1 = true ∧ S.reg p.1 = some (.reg p.1)) (hC : CR m cr) :
    CR m₂ cr := by
  intro p hp
  obtain ⟨h1, h2⟩ := h p hp
  have := hm.regs p.1 _ h2
  rw [hS.1 p.1 h1, this]
  exact hC p hp

/-- **Counters after a block and a call**, by their registers. -/
theorem CR.after' {m₁ m₂ : MachineData} {S : SState} {m : MachineData} {cr : List (XReg × List UInt8)}
    (hm : Match (r.envSig m) S m₁) (hS : Saved m₁ m₂)
    (h : ∀ y ∈ cr.map Prod.fst, calleeSaved y = true ∧ S.reg y = some (.reg y)) (hC : CR m cr) :
    CR m₂ cr :=
  CR.after r hm hS (fun p hp ↦ h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)) hC

/-- The bytes of `n` bytes at `o` of region 0 are the value `v`'s low bytes, stored whole. -/
@[expose] def holdsW (ws : List Write) (o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun i ↦ findWrite 0 (o + i) ws == some (v, i)

theorem bytesAt_holds {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {B : BitVec 64} {sz o n : Nat} (hb : env.regions[0]? = some (B, sz)) (hle : o + n ≤ sz)
    {v : Sym} (hc : holdsW S.mem o n v = true) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env))) := by
  intro i hi
  have hi' : i < n := by simpa using hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi')
  simp only [beq_iff_eq] at hc
  rw [addr_add, hm.mem 0 B sz hb (o + i) (by omega)]
  unfold memByte
  rw [hc]
  simp

/-- **The spilled words after a block**: the block's state holds each as a pointer word. -/
theorem spillOfHolds {m m₁ : MachineData} {S : SState} {sd : List (Nat × Nat)}
    (hm : Match (r.envSig m) S m₁) (hc : sd.all (fun q ↦ holdsW S.mem q.1 8 (.ptr 0 q.2)) = true)
    (hle : sd.all (fun q ↦ decide (q.1 + 8 ≤ 16960)) = true) :
    Facts r m₁ (spillFacts r sd) := by
  intro f hf
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
  have h1 := List.all_eq_true.mp hc q hq
  have h2 := List.all_eq_true.mp hle q hq
  simp only [decide_eq_true_eq] at h2
  have := bytesAt_holds hm (B := r.base) (sz := 16960) (o := q.1) (n := 8) rfl h2 h1
  rw [Run.eval_ptr0G r q.2, bytes_word] at this
  show BytesAt _ (r.off q.1) _
  exact this

/-- **A fresh slice of the raw signature, stored by a block**: the bytes it stored from loads. -/
theorem sigCopy (hpre : r.Pre) {m m₁ : MachineData} {S : SState} (hF : r.Frame m)
    (hm : Match (r.envSig m) S m₁) {o s n : Nat} (hle : o + n ≤ 16960) (hs : s + n ≤ 6772)
    (hc : copies S.mem 0 o 1 s n = true) :
    BytesAt m₁.dmem (r.off o) (slice r.sigBytes s n) := by
  have := copy hm (r := 0) (o := o) (r' := 1) (o' := s) (n := n) (B := r.base) (sz := 16960) rfl hle hc
    (bs := slice r.sigBytes s n) (by simp [slice, r.hsig]; omega)
    (wire_bytes r hpre hF hs)
  exact this

/-- **Facts of both kinds after a block and the call after it.** -/
theorem Facts.thru2 (hpre : r.Pre) {Lo Ln : List Fact} {m m₁ m₂ : MachineData} {S : SState}
    {a n : Nat} (hm : Match (r.envSig m) S m₁) (hwf : (r.envSig m).WF)
    (hfw : S.mem.all (·.r == 0) = true) (hF : InFrame (Ln ++ Lo) = true)
    (hn : (rng Lo).all (fun p ↦ Run.noWriteIn S p.1 p.2) = true) (ha : a + n ≤ 16960)
    (hd : Apart' (Ln ++ Lo) a n = true)
    (hout : SameOutside m₁.dmem m₂.dmem (InRange (r.off a) n)) (hnew : Facts r m₁ Ln)
    (hold : Facts r m Lo) : Facts r m₂ (Ln ++ Lo) :=
  Facts.of_range r hpre hF ha hd hout
    (Facts.append r hnew (Facts.of_block r hpre hm hwf hfw (by
      simp only [InFrame, rng, List.map_append, List.all_append, Bool.and_eq_true] at hF ⊢
      exact hF.2) hn hold))

end

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **A stage block and its `memcpy(a, b, n)`**, frame to frame. -/
theorem scall (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre) (hc : Callees)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') {kn : List (XReg × Kind)} {sd : List (Nat × Nat)} {S' : SState}
    (hx : exec ds (stageS kn sd) = some (S', .call NativeRustcArm.Common.Memcpy.entryLabel))
    (hsp : S'.sp = .ptr 0 0) (hx29 : S'.reg .X29 = some (.ptr 0 16864))
    (hfw : Run.frameWrites S' = true) {a b n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.ptr 0 b))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : a + n ≤ 16864) (hbn : b + n ≤ 16960)
    (hab : a + n ≤ b ∨ b + n ≤ a) {L : List Fact} {cr : List (XReg × List UInt8)}
    {m : MachineData} (hP : PS r sd L kn cr m) {R : MachineState → Prop}
    (h : ∀ m₁ m₂, Match (r.envSig m) S' m₁ → r.Frame m₁ → r.Frame m₂ → Saved m₁ m₂ →
      BytesAt m₂.dmem (r.off a) (bytesOf m₁.dmem (r.off b) n) →
      SameOutside m₁.dmem m₂.dmem (InRange (r.off a) n) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  obtain ⟨hF, hSp, hL, hK, hC⟩ := hP
  obtain ⟨hmap, hnw⟩ := r.sig_mapped hpre hF
  have hwf := r.envG_wf hpre hF hmap hnw (r.pre_sig hpre).2.2
  have hm := matchStage r hpre hF hK hSp
  exact r.pmemcpy hp hpre hc (rs := [(r.sigPtr, 6772)]) hb hj hx hF hwf hm hsp hx29 hfw (a := a)
    (b := b) (n := n)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ h0).trans (Run.eval_ptr0G r (m := m) (rs := [(r.sigPtr, 6772)]) a))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ h1).trans (Run.eval_ptr0G r (m := m) (rs := [(r.sigPtr, 6772)]) b))
    (fun m₁ hm₁ ↦ x2_lit hm₁ h2 (by omega)) ha hbn hab h

/-- **A stage block and its `memset(a, 0, n)`.** -/
theorem sset (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre) (hc : Callees)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') {kn : List (XReg × Kind)} {sd : List (Nat × Nat)} {S' : SState}
    (hx : exec ds (stageS kn sd) = some (S', .call NativeRustcArm.Common.Memset.entryLabel))
    (hsp : S'.sp = .ptr 0 0) (hx29 : S'.reg .X29 = some (.ptr 0 16864))
    (hfw : Run.frameWrites S' = true) {a n : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.lit 0))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : a + n ≤ 16864) {L : List Fact}
    {cr : List (XReg × List UInt8)} {m : MachineData} (hP : PS r sd L kn cr m)
    {R : MachineState → Prop}
    (h : ∀ m₁ m₂, Match (r.envSig m) S' m₁ → r.Frame m₁ → r.Frame m₂ → Saved m₁ m₂ →
      BytesAt m₂.dmem (r.off a) (List.replicate n 0) →
      SameOutside m₁.dmem m₂.dmem (InRange (r.off a) n) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  obtain ⟨hF, hSp, hL, hK, hC⟩ := hP
  obtain ⟨hmap, hnw⟩ := r.sig_mapped hpre hF
  have hwf := r.envG_wf hpre hF hmap hnw (r.pre_sig hpre).2.2
  have hm := matchStage r hpre hF hK hSp
  exact r.pmemset hp hpre hc (rs := [(r.sigPtr, 6772)]) hb hj hx hF hwf hm hsp hx29 hfw (a := a)
    (n := n)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ h0).trans (Run.eval_ptr0G r (m := m) (rs := [(r.sigPtr, 6772)]) a))
    (fun m₁ hm₁ ↦ by
      have := regIs_lit hm₁ (y := .X1) (c := 0) h1
      unfold Run.RegIs at this
      rw [← getXReg_X1, UInt64.toUInt8, UInt64.toNat, this]
      rfl)
    (fun m₁ hm₁ ↦ x2_lit hm₁ h2 (by omega)) ha h

/-- **A slice of the raw signature kept through a block** that writes none of its bytes. -/
theorem keptSlice (hpre : r.Pre) {m m₁ : MachineData} {S : SState} {o s n : Nat}
    (hm : Match (r.envSig m) S m₁) (hwf : (r.envSig m).WF) (hfw : S.mem.all (·.r == 0) = true)
    (hle : o + n ≤ 16960) (hs : s + n ≤ 6772) (hn : Run.noWriteIn S o n = true)
    (h : BytesAt m.dmem (r.off o) (slice r.sigBytes s n)) :
    BytesAt m₁.dmem (r.off o) (slice r.sigBytes s n) := by
  have hl : (slice r.sigBytes s n).length = n := by simp [slice, r.hsig]; omega
  exact r.bytesAt_keptG hpre hm hwf (by omega) h hfw (by rw [hl]; exact hn)

/-- **A `memcpy` hop of a chain's bytes**: the chain's fact moves from `b` to `a`, the block may
write the facts `Ln`, the other facts, the spilled words, the registers and the counters stay. -/
theorem shop (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre) (hc : Callees)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') {kn : List (XReg × Kind)} {sd : List (Nat × Nat)} {S' : SState}
    (hx : exec ds (stageS kn sd) = some (S', .call NativeRustcArm.Common.Memcpy.entryLabel))
    (hsp : S'.sp = .ptr 0 0) (hx29 : S'.reg .X29 = some (.ptr 0 16864))
    (hfw : Run.frameWrites S' = true) {a b s n : Nat} (hs : s + n ≤ 6772)
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.ptr 0 b))
    (h2 : S'.reg .X2 = some (.lit n)) (ha : a + n ≤ 16864) (hbn : b + n ≤ 16960)
    (hab : a + n ≤ b ∨ b + n ≤ a) {Lr Ln : List Fact} {cr cr' : List (XReg × List UInt8)}
    {m : MachineData} (hP : PS r sd (sf r b s n hs :: Lr) kn cr m)
    (hsd : sd.all (fun q ↦ holdsW S'.mem q.1 8 (.ptr 0 q.2)) = true)
    (hsdle : sd.all (fun q ↦ decide (q.1 + 8 ≤ 16960)) = true)
    (hspF : InFrame (spillFacts r sd) = true) (hsdA : Apart' (spillFacts r sd) a n = true)
    (hnew : ∀ m₁, Match (r.envSig m) S' m₁ → Facts r m₁ Ln)
    (hFr : InFrame (Ln ++ Lr) = true) (hnw : (rng Lr).all (fun p ↦ Run.noWriteIn S' p.1 p.2) = true)
    (hsn : Run.noWriteIn S' b n = true) (hAr : Apart' (Ln ++ Lr) a n = true)
    {kn' : List (XReg × Kind)}
    (hkn : ∀ p ∈ kn', calleeSaved p.1 = true ∧ S'.reg p.1 = some p.2.symOf)
    (hcr : ∀ m₁ m₂, Match (r.envSig m) S' m₁ → Saved m₁ m₂ → CR m₂ cr') {R : MachineState → Prop}
    (h : ∀ m₂, PS r sd (sf r a s n hs :: (Ln ++ Lr)) kn' cr' m₂ →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hP' := hP
  obtain ⟨hF, hSp, hL, hK, hC⟩ := hP'
  refine scall r hp hpre hc hb hj hx hsp hx29 hfw h0 h1 h2 ha hbn hab hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hsrc := keptSlice r hpre hm₁ hwf (frameWrites_all0 hfw) (o := b) (by omega) hs hsn
    (Facts.head r hL)
  have hB' : BytesAt m₂.dmem (r.off a) (slice r.sigBytes s n) := by
    have hl : (slice r.sigBytes s n).length = n := by simp [slice, r.hsig]; omega
    rwa [bytesOf_eq hsrc hl] at hB
  have hLr : Facts r m₂ (Ln ++ Lr) :=
    Facts.thru2 r hpre hm₁ hwf (frameWrites_all0 hfw) hFr hnw (a := a) (n := n) (by omega) hAr hout
      (hnew m₁ hm₁) (Facts.tail r hL)
  have hSp₂ : Facts r m₂ (spillFacts r sd) :=
    Facts.of_range r hpre hspF (a := a) (n := n) (by omega) hsdA hout
      (spillOfHolds r hm₁ hsd hsdle)
  exact h m₂ ⟨hF₂, hSp₂, Facts.cons r hB' hLr, KR.after r hm₁ hS hkn, hcr m₁ m₂ hm₁ hS⟩

omit [NativeRustcArm.Host] in
/-- Facts that are among others. -/
theorem Facts.mono {m : MachineData} {L L' : List Fact} (hsub : ∀ f ∈ L', f ∈ L)
    (h : Facts r m L) : Facts r m L' := fun f hf ↦ h f (hsub f hf)

omit [NativeRustcArm.Host] in
/-- **The bytes of a frame load** of known bytes, in the frame and the raw signature. -/
theorem bytes_load0G [Labels] {m : MachineData} {o n : Nat}
    {bs : List UInt8} (h : BytesAt m.dmem (r.off o) bs) (hl : bs.length = n) (hn : n ≤ 8) :
    (List.range n).map (byteOf ((r.envSig m).load 0 o n)) = bs := by
  subst hl
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range, byteOf_load h2 hn]
  show (m.dmem.get? (r.base + BitVec.ofNat 64 (o + t))).getD 0 = _
  rw [show r.base + BitVec.ofNat 64 (o + t) = r.off o + BitVec.ofNat 64 t by
    rw [Run.off_add]; rfl, h t h2]
  rfl

omit [NativeRustcArm.Host] in
/-- A stored `REV` (32-bit) reverses the low bytes. -/
theorem bytes_rev32_rev (x : BitVec 64) :
    (List.range 4).map (byteOf (UnOp.apply .rev .W32 x)) = ((List.range 4).map (byteOf x)).reverse := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.reverse_cons, List.reverse_nil,
    byteOf_rev32 x (show 0 < 4 by native_decide), byteOf_rev32 x (show 1 < 4 by native_decide),
    byteOf_rev32 x (show 2 < 4 by native_decide), byteOf_rev32 x (show 3 < 4 by native_decide)]

end

end Parse

end NativeRustcArm.SphincsVerifyProof
