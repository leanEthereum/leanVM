module

public import X86.Pilot.GFrPred
public import X86.Pilot.GFrWalks
public import X86.Pilot.FoldReduceDefs
public import X86.Pilot.FsAbsorb
public import X86.Pilot.Permute
public import X86.Pilot.Memcpy
public import X86.Cfg.Tac2
public import X86.Pilot.Amb

/-!
# `grind_from` for nonzero bits: the contract and what every point keeps

`FiatShamirState::grind_from(bits, from)` (`crates/fiat_shamir_prover/src/lib.rs`), `0 < bits < 64`: the state copied
to the frame (`memcpy`, the challenge's tag and the count) and `(0, 0)` absorbed there with tag four (`absorb`), its
lanes copied again (`memcpy`); then the search for the least passing nonce at least `from`: batch after batch of 64
(`first_nonce`) below ten bits, else windows of batches through the pool (`fold_reduce` for `find_first`, then the
window's first batch with a hit searched again); then the nonce absorbed into `self` (`absorb`), the permutation
(`keccak_f`), the rate zeroed and the challenge held.

The contract (`Pre`): `GrindN.GFPre` and the stack the callees take (`dispatch`'s `D` bytes included), a passing nonce
at least `from` below `2 ^ 64 - 1` (the batches' saturating end excludes `2 ^ 64 - 1`), no registry entry at an address
that is not data memory (`fold_reduce` frees its buffer), `first_nonce`'s mask tables. The postcondition is
`GrindN.GFPost`. `fold_reduce`'s contract is taken with an exact frame (`FRPost`).

Region 0 of every walk is the frame from `G m`, 624 below the entry RSP (the calls' return slot at 0): `self + 24` at
104, `from` at 112, `bits` at 36, the captures at 40 to 64 (`&base`, `&lane`, `&from`, `&bits`), the lane at 136, the
absorbed copy at 144 (its lanes at 168, its count at 368), the lanes' copy at 376, the pushes from 576, the return
address at 624. After the setup `Fix` holds.
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.AddScalar (selfOf)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **`fold_reduce`'s contract with an exact frame**: its result; each registry entry kept or gone at an address that
was not data memory (its buffer); every byte outside its stack and the registry as it was; `Saved`. -/
def FRPost (D : Nat) (m m' : MachineData) : Prop :=
  FoldReduce.Enc (FoldReduce.resE m) (reg m' .rax) (reg m' .rdx) ∧
    (∀ q, live m'.dmem q = live m.dmem q ∨ (live m'.dmem q = none ∧ m.dmem.get? q = none)) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (FoldReduce.K D m) (FoldReduce.Z D) q ∨ InRange base size q) ∧
    Saved m m'

/-- **`grind_from`'s precondition**, `0 < bits < 64`: `GFPre`; `K` covers the callees' stacks, `dispatch`'s `D`
bytes included; a nonce at least `from` and below `2 ^ 64 - 1` passes; the registry holds no address that is not
data memory; the round constants apart from the registry; `first_nonce`'s mask tables, aligned, apart from the stack
window, the registry and each other; the single-thread ambient state over the window (`Amb`). -/
structure Pre (K D : Nat) (m : MachineData) : Prop where
  gf : GFPre K m
  kG : D + 3696 ≤ K
  ex : ∃ n, (reg m .rdx).toNat ≤ n ∧ n + 1 < 2 ^ 64 ∧ passes (tIn m) (bitsOf m) n
  reg0 : ∀ q, m.dmem.get? q = none → live m.dmem q = none
  rcG : Apart (tbl rcL) 192 base size
  m0At : BytesAt m.dmem (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt m.dmem (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  m0W : Apart (tbl m0L) 32 (W K m) (stack + K + 8)
  m1W : Apart (tbl m1L) 32 (W K m) (stack + K + 8)
  m0G : Apart (tbl m0L) 32 base size
  m1G : Apart (tbl m1L) 32 base size
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32
  amb : Amb (stack + K) m

/-- The frame's base: the calls' return slot, 624 below the entry RSP. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 624

/-- What the precondition gives as numbers. -/
structure Geo (K : Nat) (m : MachineData) : Prop where
  hG : (G m).toNat = (rspOf m).toNat - 624
  hW : (W K m).toNat = (rspOf m).toNat - (stack + K)
  h0 : stack + K ≤ (rspOf m).toNat
  k6 : 3696 ≤ K
  w0 : (W K m).toNat + (stack + K + 8) ≤ 2 ^ 64
  sN : (selfOf m).toNat + 232 ≤ 2 ^ 64
  sW : (selfOf m).toNat + 232 ≤ (W K m).toNat ∨ (W K m).toNat + (stack + K + 8) ≤ (selfOf m).toNat
  wG : (W K m).toNat + (stack + K + 8) ≤ base.toNat ∨ base.toNat + size ≤ (W K m).toNat
  sG : (selfOf m).toNat + 232 ≤ base.toNat ∨ base.toNat + size ≤ (selfOf m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64

theorem geo {K D : Nat} {m : MachineData} (h : Pre K D m) : Geo K m := by
  have hpre := h.gf
  have h0 := hpre.stk.sp
  have kG := h.kG
  have w0 := hpre.stk.wNw
  have s0 := hpre.sN
  have sW := hpre.sW
  have wG := hpre.stk.wG
  have sG := hpre.sG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 s0 b0
  unfold Apart at sW wG sG
  exact ⟨toNat_below (by omega), toNat_below (by omega), h0, by omega, w0, s0, sW, wG, sG, b0⟩

/-- `bits` is below 64. -/
theorem bits64 {K D : Nat} {m : MachineData} (h : Pre K D m) : bitsOf m < 64 := h.gf.bits

/-! ## What every point after the setup keeps -/

/-- The template: the state with `(0, 0)` absorbed, tag four. -/
def L (m : MachineData) : KeccakState := stT (tA (tIn m))

/-- The frame's words: the captures, `self + 24`, `from`, the lane, the pushes, the return address. -/
def wsF (m : MachineData) : List (Nat × BitVec 64) :=
  [(40, G m + BitVec.ofNat 64 376), (48, G m + BitVec.ofNat 64 136), (56, G m + BitVec.ofNat 64 112),
    (64, G m + BitVec.ofNat 64 36), (104, selfOf m + BitVec.ofNat 64 24), (112, reg m .rdx),
    (136, BitVec.ofNat 64 (laneN (tIn m))), (576, reg m .rbx), (584, reg m .r12), (592, reg m .r13),
    (600, reg m .r14), (608, reg m .r15), (616, reg m .rbp), (624, word m.dmem (rspOf m))]

/-- `wsF`'s offsets. -/
def offsF : List Nat := [40, 48, 56, 64, 104, 112, 136, 576, 584, 592, 600, 608, 616, 624]

omit [AllocModel] [XHostV] in
theorem offsF_eq (m : MachineData) : (wsF m).map Prod.fst = offsF := rfl

/-- **What every point after the setup keeps**: the frame's words, `bits`' byte, the template and its copy; every
byte outside the stack window and the registry as at the entry, the registry's entries, memory's domain, DF. -/
structure Fix (K : Nat) (m d : MachineData) : Prop where
  ws : WordsAt d.dmem (G m) (wsF m)
  bt : wordN d.dmem (G m + BitVec.ofNat 64 36) 1 = BitVec.ofNat 64 (bitsOf m)
  tpl : lanesAt d.dmem (G m + BitVec.ofNat 64 168) = L m
  cpy : lanesAt d.dmem (G m + BitVec.ofNat 64 376) = L m
  fr : SameOutside m.dmem d.dmem (fun q => InRange (W K m) (stack + K) q ∨ InRange base size q)
  lv : ∀ q, live d.dmem q = live m.dmem q
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

omit [AllocModel] [XHostV] in
theorem lanesAt_congr {d d' : DataMem} {p : BitVec 64}
    (h : ∀ j < 25, word d' (p + BitVec.ofNat 64 (8 * j)) = word d (p + BitVec.ofNat 64 (8 * j))) :
    lanesAt d' p = lanesAt d p :=
  congrArg Vector.ofFn (funext fun j => by rw [h j.val j.isLt])

/-- The bytes `[lo, hi)` of the frame lie in the stack window. -/
theorem frame_in {K D : Nat} {m : MachineData} (h : Pre K D m) {lo hi : Nat} (hlo : lo ≤ hi) (hhi : hi ≤ 624)
    {q : BitVec 64}
    (hq : InRange (G m + BitVec.ofNat 64 lo) (hi - lo) q) : InRange (W K m) (stack + K) q := by
  obtain ⟨hG, hW, h0, k6, w0, -, -, -, -, -⟩ := geo h
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
  rw [inRange_iff (by omega)]
  omega

/-- The bytes below the frame's words (`[W, G + 8)`) lie in the stack window. -/
def Lo (K : Nat) (m : MachineData) (q : BitVec 64) : Prop := InRange (W K m) (stack + K - 616) q

theorem lo_in {K D : Nat} {m : MachineData} (h : Pre K D m) {q : BitVec 64} (hq : Lo K m q) :
    InRange (W K m) (stack + K) q := by
  obtain ⟨-, -, h0, k6, w0, -, -, -, -, -⟩ := geo h
  unfold Lo at hq
  rw [inRange_iff (by omega)] at hq ⊢
  omega

/-- A byte from offset 8 of the frame misses `Lo`. -/
theorem not_lo {K D : Nat} {m : MachineData} (h : Pre K D m) {o : Nat} (ho : 8 ≤ o) (ho' : o < 632) :
    ¬Lo K m (G m + BitVec.ofNat 64 o) := by
  obtain ⟨hG, hW, h0, k6, w0, -, -, -, -, -⟩ := geo h
  unfold Lo
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of the frame misses the registry. -/
theorem not_base {K D : Nat} {m : MachineData} (h : Pre K D m) {o : Nat} (ho' : o < 632) :
    ¬InRange base size (G m + BitVec.ofNat 64 o) := by
  obtain ⟨hG, hW, h0, k6, w0, -, -, wG, -, b0⟩ := geo h
  rw [inRange_iff b0, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **`Fix` through a callee** writing below the frame's words and the registry, the registry's entries kept. -/
theorem Fix.call {K D : Nat} {m d d' : MachineData} (h : Pre K D m) (hF : Fix K m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → Lo K m q ∨ InRange base size q)
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) (hl : ∀ q, live d'.dmem q = live d.dmem q) : Fix K m d' := by
  have hout : ∀ o, 8 ≤ o → o < 632 → ¬X (G m + BitVec.ofNat 64 o) := fun o h1 h2 hx =>
    (hX _ hx).elim (not_lo h h1 h2) (not_base h h2)
  have hw : ∀ o, 8 ≤ o → o + 8 ≤ 632 →
      word d'.dmem (G m + BitVec.ofNat 64 o) = word d.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf.word fun i hi => by rw [← add_ofNat_add]; exact hout _ (by omega) (by omega)
  refine ⟨fun p hp => ?_, ?_, ?_, ?_, hF.fr.trans hf |>.mono fun q hq => ?_, fun q => (hl q).trans (hF.lv q),
    hF.kept.trans hk, hdf.trans hF.df⟩
  · have ho : 8 ≤ p.1 ∧ p.1 + 8 ≤ 632 := by
      simp only [wsF, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact (hw p.1 ho.1 ho.2).trans (hF.ws p hp)
  · rw [hf.wordN fun i hi => by rw [← add_ofNat_add]; exact hout _ (by omega) (by omega)]
    exact hF.bt
  · rw [lanesAt_congr (d := d.dmem) (d' := d'.dmem) (p := G m + BitVec.ofNat 64 168) fun j hj => by
      rw [← add_ofNat_add]; exact hw _ (by omega) (by omega)]
    exact hF.tpl
  · rw [lanesAt_congr (d := d.dmem) (d' := d'.dmem) (p := G m + BitVec.ofNat 64 376) fun j hj => by
      rw [← add_ofNat_add]; exact hw _ (by omega) (by omega)]
    exact hF.cpy
  · rcases hq with hq | hq
    · exact hq
    · rcases hX q hq with hq | hq
      · exact .inl (lo_in h hq)
      · exact .inr hq

/-- The ranges `lim` of the frame miss `wsF`'s words, `bits`' byte, the template and its copy. -/
def limOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => p.1 == 0 && decide (p.2.1 ≤ p.2.2) && decide (p.2.2 ≤ 168) &&
    (decide (p.2.2 ≤ 36) || decide (37 ≤ p.2.1)) &&
    offsF.all fun o => decide (o + 8 ≤ p.2.1) || decide (p.2.2 ≤ o)

/-- **`Fix` through a walk** writing the ranges `lim` of the frame. -/
theorem Fix.frame {K D : Nat} {m d d' : MachineData} (h : Pre K D m) (hF : Fix K m d) {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d.dmem d'.dmem (fun a => ∃ p ∈ lim, InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) a))
    (hok : limOk lim = true) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) : Fix K m d' := by
  obtain ⟨hG, hW, h0, k6, w0, -, -, wG, -, b0⟩ := geo h
  have hp : ∀ p ∈ lim, p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ 168 ∧ (p.2.2 ≤ 36 ∨ 37 ≤ p.2.1) ∧
      ∀ o ∈ offsF, o + 8 ≤ p.2.1 ∨ p.2.2 ≤ o := fun p hp => by
    have := List.all_eq_true.mp hok p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at this
    exact ⟨this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  have hin : ∀ p ∈ lim, ∀ o, o < 632 → InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1)
      (G m + BitVec.ofNat 64 o) → p.2.1 ≤ o ∧ o < p.2.2 := fun p hq o ho hr => by
    obtain ⟨a1, a2, -, -⟩ := hp p hq
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at hr
    omega
  have hws : WordsAt d'.dmem (G m) (wsF m) := hF.ws.keep hf fun q hq i hi ⟨p, hpl, hr⟩ => by
    rw [← add_ofNat_add] at hr
    have ho : q.1 ∈ offsF := by rw [← offsF_eq m]; exact List.mem_map_of_mem hq
    have ho' : q.1 + 8 ≤ 632 := by
      simp only [offsF, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    obtain ⟨a1, a2, -, a4⟩ := hp p hpl
    have := hin p hpl _ (by omega) hr
    rcases a4 q.1 ho with h1 | h1 <;> omega
  have hw : ∀ o, 168 ≤ o → o + 8 ≤ 632 →
      word d'.dmem (G m + BitVec.ofNat 64 o) = word d.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf.word fun i hi ⟨p, hpl, hr⟩ => by
      rw [← add_ofNat_add] at hr
      have := hin p hpl _ (by omega) hr
      have := (hp p hpl).2.1
      omega
  refine ⟨hws, ?_, ?_, ?_, hF.fr.trans hf |>.mono fun q hq => ?_, fun q => ?_, hF.kept.trans hk, hdf.trans hF.df⟩
  · rw [hf.wordN fun i hi ⟨p, hpl, hr⟩ => by
      rw [← add_ofNat_add] at hr
      have := hin p hpl _ (by omega) hr
      have := (hp p hpl).2.2.1
      omega]
    exact hF.bt
  · rw [lanesAt_congr (d := d.dmem) (d' := d'.dmem) (p := G m + BitVec.ofNat 64 168) fun j hj => by
      rw [← add_ofNat_add]; exact hw _ (by omega) (by omega)]
    exact hF.tpl
  · rw [lanesAt_congr (d := d.dmem) (d' := d'.dmem) (p := G m + BitVec.ofNat 64 376) fun j hj => by
      rw [← add_ofNat_add]; exact hw _ (by omega) (by omega)]
    exact hF.cpy
  · rcases hq with hq | ⟨p, hpl, hr⟩
    · exact hq
    · exact .inl (frame_in h (lo := p.2.1) (hi := p.2.2) (hp p hpl).1 (by have := (hp p hpl).2.1; omega) hr)
  · rw [live_eq hf fun i hi ⟨p, hpl, hr⟩ => ?_]
    · exact hF.lv q
    · have hr' := (frame_in h (lo := p.2.1) (hi := p.2.2) (hp p hpl).1 (by have := (hp p hpl).2.1; omega) hr)
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr'
      omega

end

end

end X86.Pilot.GFr
