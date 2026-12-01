module

public import X86.Pilot.PSumKit
public import X86.Pilot.StackOpenHeadPs2

/-!
# `sumcheck::product_sumcheck`: what a cut keeps through writes inside the stack

A change of data memory inside the stack range (`Stack`) that misses the frame's words (offsets below 96 and from
152 on) keeps every header, block and prover-state byte `Rd` reads, the registry, and so `Rd` and `Tr` (`Rd.keep`).
`Scr` (below the body's RSP, and the frame's scratch 96 to 152) is such a change: the callees' windows and the walks'
writes before the push.
-/

namespace X86.Pilot.PSumKeep

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.StackOpenHead (MkBytes)
open X86.Pilot.ADCallees (Sep InAny blkR)

@[expose] public section

section
variable [AllocModel]

/-- The ranges `wrL` holds after the stack. -/
def wrT (m : MachineData) : List (BitVec 64 × Nat) :=
  [(outP m, 72), (psP m, 256), (aV m, 24), (bV m, 24), (base, size)]

/-- Below the body's RSP, and the frame's scratch (96 to 152). -/
def Scr (m : MachineData) (q : BitVec 64) : Prop := InRange (W KS m) (stack + 656) q ∨ InRange (fa m 96) 56 q

theorem wrL_eq (m : MachineData) : wrL m = Stack m :: wrT m := rfl

omit [AllocModel] in
theorem inAny_append {l l' : List (BitVec 64 × Nat)} {q : BitVec 64} :
    InAny (l ++ l') q ↔ InAny l q ∨ InAny l' q := by
  unfold InAny
  constructor
  · rintro ⟨r, hr, h⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact .inl ⟨r, hr, h⟩
    · exact .inr ⟨r, hr, h⟩
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · exact ⟨r, List.mem_append_left _ hr, h⟩
    · exact ⟨r, List.mem_append_right _ hr, h⟩

variable [XHostV]

/-- The stack range as an interval. -/
theorem stack_iff {m : MachineData} (hpre : Pre m) {q : BitVec 64} :
    InRange (Stack m).1 (Stack m).2 q ↔
      (rspOf m).toNat - (stack + KS) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 16 := by
  obtain ⟨hsp, hhi, -, -, hs, hsz, -⟩ := geo hpre
  rw [inRange_iff (by rw [hs, hsz]; omega), hs, hsz]
  omega

/-- `Scr` as intervals. -/
theorem scr_iff {m : MachineData} (hpre : Pre m) {q : BitVec 64} :
    Scr m q ↔ ((rspOf m).toNat - (stack + KS) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 200) ∨
      ((rspOf m).toNat - 104 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 48) := by
  obtain ⟨hsp, hhi, hb, -, hs, -, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  have hw : (W KS m).toNat = (rspOf m).toNat - (stack + KS) := hs
  have hf : (fa m 96).toNat = (rspOf m).toNat - 104 := by
    unfold fa; rw [toNat_add_ofNat _ _ (by omega), hb]; omega
  unfold Scr
  rw [inRange_iff (by rw [hw]; omega), inRange_iff (by rw [hf]; omega), hw, hf]
  omega

/-- `Scr` inside the stack. -/
theorem scr_stack {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : Scr m q) :
    InRange (Stack m).1 (Stack m).2 q := by
  rw [scr_iff hpre] at h
  rw [stack_iff hpre]
  obtain ⟨hsp, -, -, -, -, -, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  omega

/-- A frame byte `B + o` as a number. -/
theorem fa_nat {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 216) :
    (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 200 + o := by
  obtain ⟨hsp, hhi, hb, -, -, -, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  rw [toNat_add_ofNat _ _ (by omega), hb]

/-- The frame's words miss `Scr`. -/
theorem scr_fr {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 96 ∨ 152 ≤ o ∧ o < 216) :
    ¬Scr m (B m + BitVec.ofNat 64 o) := by
  rw [scr_iff hpre, fa_nat hpre (by omega)]
  obtain ⟨hsp, -, -, -, -, -, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  omega

/-- **A range `wrL` holds after the stack, or a block apart from it, misses the stack.** -/
theorem notStack {m : MachineData} (hpre : Pre m) {L : List (BitVec 64 × Nat)}
    (hs : X86.Pilot.ADCallees.Sep (wrL m ++ L))
    {r : BitVec 64 × Nat} (hr : r ∈ wrT m ++ L) (hnw : NoWrap r.1 r.2) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬InRange (Stack m).1 (Stack m).2 q := by
  unfold X86.Pilot.ADCallees.Sep at hs
  rw [wrL_eq, List.cons_append, List.pairwise_cons] at hs
  exact notIn_of_apart (fun a b => (hs.1 r hr b a).symm) hnw hpre.sN hq

/-- The bytes of a range of `wrT` miss the stack. -/
theorem wrT_out {m : MachineData} (hpre : Pre m) {r : BitVec 64 × Nat} (hr : r ∈ wrT m) {i : Nat} (hi : i < r.2) :
    ¬InRange (Stack m).1 (Stack m).2 (r.1 + BitVec.ofNat 64 i) := by
  have hs : X86.Pilot.ADCallees.Sep (wrL m ++ []) := by rw [List.append_nil]; exact (List.pairwise_append.mp hpre.sep).1
  have hnw : NoWrap r.1 r.2 := wr_nw hpre r (by rw [wrL_eq]; exact List.mem_cons_of_mem _ hr)
  exact notStack hpre hs (List.mem_append_left _ hr) hnw (inRange_add hnw hi)

/-- The prover state's first 256 bytes miss the stack. -/
theorem ps_out {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 256) :
    ¬InRange (Stack m).1 (Stack m).2 (psP m + BitVec.ofNat 64 i) :=
  wrT_out hpre (r := (psP m, 256)) (by simp [wrT]) hi

/-- The hints' bytes miss the stack. -/
theorem mk_out {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : MkBytes m.dmem (psP m) q) :
    ¬InRange (Stack m).1 (Stack m).2 q := fun h =>
  (hpre.hk q hq).2 (inAny_append.mpr (.inl ⟨Stack m, by simp [wrL], h⟩))

omit [AllocModel] [XHostV] in
/-- An offset of an offset. -/
theorem at_add (a : BitVec 64) (o i : Nat) : at' a o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  simp only [at', BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Headers and elements -/

omit [AllocModel] [XHostV] in
/-- **A header through writes that miss it.** -/
theorem hdr_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {v : BitVec 64}
    (hh : ∀ i < 24, ¬X (v + BitVec.ofNat 64 i)) :
    word d' v = word d v ∧ ptrAt d' v = ptrAt d v ∧ lenAt d' v = lenAt d v := by
  have h : ∀ o, o + 8 ≤ 24 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hh _ (by omega)
  refine ⟨?_, h 8 (by decide), by unfold lenAt; rw [h 16 (by decide)]⟩
  have := h 0 (by decide)
  rwa [BitVec.add_zero] at this

omit [AllocModel] [XHostV] in
theorem blkR_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {v : BitVec 64}
    (hh : ∀ i < 24, ¬X (v + BitVec.ofNat 64 i)) (e : Nat) : blkR d' v e = blkR d v e := by
  obtain ⟨h0, h8, -⟩ := hdr_keep hf hh
  unfold blkR blkAt capAt
  rw [h0, h8]

omit [XHostV] in
/-- An element's byte lies in its vector's block. -/
theorem inBlk {d : DataMem} {v : BitVec 64} (hv : VecAt d v 16) {i j : Nat} (hi : i < lenAt d v) (hj : j < 16) :
    InRange (blkR d v 16).1 (blkR d v 16).2 (ptrAt d v + BitVec.ofNat 64 (16 * i + j)) := by
  have hnw := blk_nw hv
  have hc : capAt d v ≠ 0 := by have := hv.le; omega
  simp only [blkR, blkAt, hc, ↓reduceIte] at hnw ⊢
  have := hv.le
  exact inRange_add hnw (by
    have : 16 * i + 16 ≤ capAt d v * 16 := by omega
    omega)

omit [XHostV] in
/-- **A vector's elements through writes that miss its header and block.** -/
theorem vecP_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {v : BitVec 64}
    (hv : VecAt d v 16) (hh : ∀ i < 24, ¬X (v + BitVec.ofNat 64 i))
    (hb : ∀ q, InRange (blkR d v 16).1 (blkR d v 16).2 q → ¬X q) : vecP d' v = vecP d v := by
  obtain ⟨-, h8, h16⟩ := hdr_keep hf hh
  unfold vecP elP
  rw [h8, h16]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have hw : ∀ o, o + 8 ≤ 16 → word d' (ptrAt d v + BitVec.ofNat 64 (16 * i + o)) =
      word d (ptrAt d v + BitVec.ofNat 64 (16 * i + o)) := fun o ho => hf.word fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb _ (by rw [Nat.add_assoc]; exact inBlk hv hi (by omega))
  have h0 := hw 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, hw 8 (by decide)]

omit [XHostV] in
/-- The stream's elements through writes that miss its header and block. -/
theorem stream_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {p : BitVec 64}
    (hv : VecAt d (at' p 232) 16) (hh : ∀ i < 24, ¬X (at' p 232 + BitVec.ofNat 64 i))
    (hb : ∀ q, InRange (blkR d (at' p 232) 16).1 (blkR d (at' p 232) 16).2 q → ¬X q) :
    (psOf d' p).stream = (psOf d p).stream := by
  obtain ⟨-, h8, h16⟩ := hdr_keep hf hh
  show elems d' (ptrAt d' (at' p 232)) 2 (lenAt d' (at' p 232)) = elems d (ptrAt d (at' p 232)) 2 (lenAt d (at' p 232))
  rw [h8, h16]
  refine elems_keep hf fun i hi => hb _ ?_
  have hc : lenAt d (at' p 232) ≠ 0 := by omega
  have hnw := blk_nw hv
  have hc' : capAt d (at' p 232) ≠ 0 := by have := hv.le; omega
  have := hv.le
  simp only [blkR, blkAt, hc', ↓reduceIte] at hnw ⊢
  exact inRange_add hnw (by omega)

/-! ## The prover state -/

/-- The hints as at the entry, from the frame. -/
theorem mk_fr {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Wr m)) :
    (psOf d (psP m)).merkle = (psOf m.dmem (psP m)).merkle :=
  StackOpenHead.merkle_congr fun q hq => hf q fun hw => by
    obtain ⟨hs, hn⟩ := hpre.hk q hq
    rcases hw with hw | hw | hw
    · exact hn (inAny_append.mpr (.inl hw))
    · exact hn (inAny_append.mpr (.inr hw))
    · rw [hw] at hs; exact absurd hs (by simp)

/-- The hints as at the entry, at every cut. -/
theorem mk_body {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) :
    (psOf st.data.dmem (psP m)).merkle = (psOf m.dmem (psP m)).merkle :=
  mk_fr hpre bd.fr

omit [XHostV] in
/-- **A range `wrL` holds after the prover state, or a block apart from it, misses the prover state.** -/
theorem notPs {m : MachineData} {L : List (BitVec 64 × Nat)} (hs : X86.Pilot.ADCallees.Sep (wrL m ++ L))
    {r : BitVec 64 × Nat} (hr : r ∈ [(aV m, 24), (bV m, 24), (base, size)] ++ L) (hnw : NoWrap r.1 r.2)
    (hp : NoWrap (psP m) 256) {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬InRange (psP m) 256 q := by
  unfold X86.Pilot.ADCallees.Sep at hs
  rw [wrL_eq, wrT, List.cons_append, List.pairwise_cons, List.cons_append, List.pairwise_cons, List.cons_append,
    List.pairwise_cons] at hs
  exact notIn_of_apart (fun a b => (hs.2.2.1 r (by simpa using hr) b a).symm) hnw hp hq

omit [AllocModel] [XHostV] in
/-- Past the first `n` bytes of a range. -/
theorem notIn_past {p : BitVec 64} {n j : Nat} (hj : n ≤ j) (hj' : j < 2 ^ 64) :
    ¬InRange p n (p + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj']
  omega

omit [AllocModel] [XHostV] in
theorem notIn_mono {p q : BitVec 64} {n n' : Nat} (hn : n ≤ n') (h : ¬InRange p n' q) : ¬InRange p n q :=
  fun h' => h (by unfold InRange at h' ⊢; omega)

/-! ## Through writes inside the stack and the prover state's first bytes -/

/-- What a change keeps: inside the stack or the prover state's first `n` bytes (`n ≤ 232`), missing the frame's
words and the point's header. -/
structure InStk (m : MachineData) (X : BitVec 64 → Prop) (n : Nat) : Prop where
  stk : ∀ q, X q → InRange (Stack m).1 (Stack m).2 q ∨ InRange (psP m) n q
  n232 : n ≤ 232
  fr : ∀ o, o < 96 ∨ 152 ≤ o ∧ o < 216 → ¬X (B m + BitVec.ofNat 64 o)

theorem inStk_scr {m : MachineData} (hpre : Pre m) : InStk m (Scr m) 0 :=
  ⟨fun _ h => .inl (scr_stack hpre h), Nat.zero_le _, fun _ ho => scr_fr hpre ho⟩

omit [XHostV] in
/-- A byte outside the stack and the prover state's first `n` bytes is outside `X`. -/
theorem InStk.out' {m : MachineData} {X : BitVec 64 → Prop} {n : Nat} (hX : InStk m X n) {q : BitVec 64}
    (h : ¬InRange (Stack m).1 (Stack m).2 q) (h' : ¬InRange (psP m) n q) : ¬X q := fun hx =>
  (hX.stk q hx).elim h h'

omit [XHostV] in
/-- A byte outside the stack and the prover state is outside `X`. -/
theorem InStk.out {m : MachineData} {X : BitVec 64 → Prop} {n : Nat} (hX : InStk m X n) {q : BitVec 64}
    (h : ¬InRange (Stack m).1 (Stack m).2 q) (h' : ¬InRange (psP m) 256 q) : ¬X q :=
  hX.out' h (notIn_mono (by have := hX.n232; omega) h')

theorem ps_nw {m : MachineData} (hpre : Pre m) : NoWrap (psP m) 256 := wr_nw hpre (psP m, 256) (by simp [wrL])

theorem wr_sep {m : MachineData} (hpre : Pre m) : X86.Pilot.ADCallees.Sep (wrL m ++ []) := by
  rw [List.append_nil]; exact (List.pairwise_append.mp hpre.sep).1

/-- A byte of a range of `wrT` after the prover state misses `X`. -/
theorem InStk.wr3 {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} {n : Nat} (hX : InStk m X n)
    {r : BitVec 64 × Nat} (hr : r ∈ [(aV m, 24), (bV m, 24), (base, size)]) {i : Nat} (hi : i < r.2) :
    ¬X (r.1 + BitVec.ofNat 64 i) := by
  have hr' : r ∈ wrT m := by simp only [wrT, List.mem_cons] at hr ⊢; rcases hr with h | h | h | h <;> simp_all
  have hnw : NoWrap r.1 r.2 := wr_nw hpre r (by rw [wrL_eq]; exact List.mem_cons_of_mem _ hr')
  exact hX.out (wrT_out hpre hr' hi) (notPs (wr_sep hpre) (List.mem_append_left _ hr) hnw (ps_nw hpre)
    (inRange_add hnw hi))

/-- The registry misses `X`. -/
theorem InStk.live {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} {n : Nat} (hX : InStk m X n)
    {d d' : DataMem} (hf : SameOutside d d' X) : ∀ q, live d' q = live d q :=
  live_eq hf fun _ hi => hX.wr3 hpre (r := (base, size)) (by simp) hi

/-- The prover state's bytes from 232 miss `X`. -/
theorem InStk.ps {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} {n : Nat} (hX : InStk m X n) {j : Nat}
    (h1 : 232 ≤ j) (h2 : j < 256) : ¬X (psP m + BitVec.ofNat 64 j) :=
  hX.out' (ps_out hpre h2) (notIn_past (by have := hX.n232; omega) (by omega))

/-- The live vectors' headers miss `X`. -/
theorem InStk.hdr {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} {n : Nat} (hX : InStk m X n) :
    ∀ v ∈ vs0 m, ∀ i < 24, ¬X (v + BitVec.ofNat 64 i) := by
  intro v hv i hi
  simp only [vs0, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact hX.wr3 hpre (r := (aV m, 24)) (by simp) hi
  · exact hX.wr3 hpre (r := (bV m, 24)) (by simp) hi
  · rw [sV, at_add]; exact hX.ps hpre (by omega) (by omega)
  · rw [pV, fa, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hX.fr _ (by omega)

/-- The live vectors' blocks miss `X`. -/
theorem InStk.blk {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} {n : Nat} (hX : InStk m X n)
    {d : DataMem} {vs : List (BitVec 64)} (hm : Mem m d vs) {v : BitVec 64} (hv : v ∈ vs) :
    ∀ q, InRange (blkR d v 16).1 (blkR d v 16).2 q → ¬X q := fun _ hq =>
  hX.out (notStack hpre hm.sep (List.mem_append_right _ (List.mem_map_of_mem hv)) (blk_nw (hm.vec v hv)) hq)
    (notPs hm.sep (List.mem_append_right _ (List.mem_map_of_mem hv)) (blk_nw (hm.vec v hv)) (ps_nw hpre) hq)

/-- **`Mem` through a change inside the stack and the prover state's first bytes** that misses the headers, the
first word and the count as given. -/
theorem _root_.X86.Pilot.PSumCuts.Mem.keep {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} {n : Nat}
    (hX : InStk m X n) {d d' : DataMem} {vs : List (BitVec 64)} (hm : Mem m d vs) (hf : SameOutside d d' X)
    (hk : Kept d d') (hh : ∀ v ∈ vs, ∀ i < 24, ¬X (v + BitVec.ofNat 64 i)) (hg : word d' (psP m) = 0)
    (hn4 : (ProverTr.tOf d' (psP m)).n ≤ 4) : Mem m d' vs := by
  have hl := hX.live hpre hf
  have hbl : vs.map (fun v => blkR d' v 16) = vs.map (fun v => blkR d v 16) :=
    List.map_congr_left fun v hv => blkR_keep hf (hh v hv) 16
  have vk : ∀ v e, VecAt d v e → (∀ i < 24, ¬X (v + BitVec.ofNat 64 i)) → VecAt d' v e := fun v _ h hv =>
    let e := hdr_keep hf hv
    h.keep e.1 e.2.1 e.2.2 hl hk
  have hp280 : NoWrap (psP m) 280 := (hpre.wMap (psP m, 280) (by simp)).2
  unfold NoWrap at hp280
  refine ⟨fun v hv => vk v _ (hm.vec v hv) (hh v hv), ⟨vk _ _ hm.ps.stream fun i hi => ?_,
    vk _ _ hm.ps.merkle fun i hi => ?_⟩,
    by rw [hbl]; exact hm.sep, fun v hv => by rw [blkR_keep hf (hh v hv)]; exact hm.nb v hv, hg, hn4⟩
  · rw [at_add]; exact hX.ps hpre (by omega) (by omega)
  · refine hX.out (mk_out hpre (.inl (inRange_add (by
      unfold NoWrap; simp only [at']; rw [toNat_add_ofNat _ _ (by omega)]; omega) hi))) ?_
    rw [at_add]
    exact notIn_past (by omega) (by omega)

/-- `Mem` through a change inside the stack. -/
theorem _root_.X86.Pilot.PSumCuts.Mem.keep0 {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop}
    (hX : InStk m X 0) {d d' : DataMem} {vs : List (BitVec 64)} (hm : Mem m d vs) (hf : SameOutside d d' X)
    (hk : Kept d d') (hh : ∀ v ∈ vs, ∀ i < 24, ¬X (v + BitVec.ofNat 64 i)) : Mem m d' vs := by
  have hps : ∀ o, o + 8 ≤ 256 → word d' (psP m + BitVec.ofNat 64 o) = word d (psP m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hX.out' (ps_out hpre (by omega)) fun h => by unfold InRange at h; omega
  refine hm.keep hpre hX hf hk hh ?_ ?_
  · have := hps 0 (by decide); rw [BitVec.add_zero] at this; rw [this]; exact hm.ground
  · show (word d' (psP m + BitVec.ofNat 64 224)).toNat ≤ 4
    rw [hps 224 (by decide)]; exact hm.n4

/-- **`Body` through a change inside the stack and the prover state's first bytes.** -/
theorem _root_.X86.Pilot.PSumCuts.Body.keep {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} {n : Nat}
    (hX : InStk m X n) {st st' : MachineState}
    (hb : Body m st) (hf : SameOutside st.data.dmem st'.data.dmem X) (hk : Kept st.data.dmem st'.data.dmem)
    (hsp : rspOf st'.data = B m) (hdf : st'.data.df = m.df) : Body m st' := by
  have hl := hX.live hpre hf
  refine ⟨hsp, hb.ws.keep hf fun p hp i hi => ?_, hdf, (hb.fr.trans hf).mono fun q h => ?_, hb.ko.trans hk,
    fun q h1 h2 => (hl q).trans (hb.lv q h1 h2)⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hX.fr _ ?_
    simp only [svWs, rWs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only <;> omega
  · rcases h with h | h
    · exact h
    · rcases hX.stk q h with h' | h'
      · exact .inl ⟨Stack m, by simp [wrL], h'⟩
      · exact .inl ⟨(psP m, 256), by simp [wrL],
          show InRange (psP m) 256 q by unfold InRange at h' ⊢; have := hX.n232; omega⟩

/-- **The transcript as before** through a change inside the stack that keeps `Body`. -/
theorem psAt_keep {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} (hX : InStk m X 0)
    {st st' : MachineState}
    (hb : Body m st) (hb' : Body m st') {vs : List (BitVec 64)} (hm : Mem m st.data.dmem vs) (hs : sV m ∈ vs)
    (hf : SameOutside st.data.dmem st'.data.dmem X) : psAt m st'.data.dmem = psAt m st.data.dmem := by
  refine StackOpenHead.psOf_eq (fun q hq => hf q (hX.out' ?_ fun h => by unfold InRange at h; omega)) ?_
    ((mk_body hpre hb').trans (mk_body hpre hb).symm)
  · have hnw : NoWrap (psP m) 256 := wr_nw hpre (psP m, 256) (by simp [wrL])
    unfold NoWrap at hnw
    have hq' := hq
    unfold InRange at hq'
    have := ps_out hpre (m := m) (i := (q - psP m).toNat) (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · exact stream_keep hf hm.ps.stream (fun i hi => by rw [at_add]; exact hX.ps hpre (by omega) (by omega))
      (hX.blk hpre hm hs)

/-- **`Rd` and `Tr` through a change inside the stack.** -/
theorem _root_.X86.Pilot.PSumCuts.Rd.keep {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} (hX : InStk m X 0)
    {g : G}
    {st st' : MachineState} (h : Rd m g st) {rest : Mv (List P × List P × List P)} {sl : Nat}
    (ht : Tr m st.data.dmem rest sl) (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hk : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = B m) (hdf : st'.data.df = m.df)
    (h14 : reg st'.data .r14 = BitVec.ofNat 64 (16 * wOf m)) : Rd m g st' ∧ Tr m st'.data.dmem rest sl := by
  have hh := hX.hdr hpre
  have hb' := h.bd.keep hpre hX hf hk hsp hdf
  have vk : ∀ v ∈ vs0 m, vecP st'.data.dmem v = vecP st.data.dmem v := fun v hv =>
    vecP_keep hf (h.mem.vec v hv) (hh v hv) (hX.blk hpre h.mem hv)
  have h0 : word st'.data.dmem (B m) = word st.data.dmem (B m) := hf.word fun i hi => hX.fr _ (by omega)
  have hpv := hdr_keep hf (hh (pV m) (by simp [vs0]))
  have hsv := hdr_keep hf (hh (sV m) (by simp [vs0]))
  have hps := psAt_keep hpre hX h.bd hb' h.mem (by simp [vs0]) hf
  refine ⟨⟨hb', h.mem.keep0 hpre hX hf hk hh, h.gk, (vk _ (by simp [vs0])).trans h.ea,
    (vk _ (by simp [vs0])).trans h.eb,
    (vk _ (by simp [vs0])).trans h.ep, h0.trans h.lp, ?_, h14⟩, ?_, ?_⟩
  · unfold capAt; rw [hpv.1]; exact h.pcap
  · rw [hsv.2.2]; exact ht.slen
  · intro r s' hr; rw [hps] at hr; exact ht.cont r s' hr

end

end

end X86.Pilot.PSumKeep
