module

public import X86.Pilot.NodeAggKit3
public import X86.Pilot.NodeAggFacts
public import X86.Pilot.CovCmpKit

/-!
# `Node::__aggregate_with`: the sort check's points

`is_sorted` over child `j`'s two claim lists (at `lvA L j s`, `s` 0 or 24, in the lists' block `L`): the points 180
(list `s` next), 187 (pair `t` next), 198 (pair `t`, half `h`, byte `b`). None writes memory: each holds the machine
at 174 (`d0`, with `ISort`) and the memory as there (`SBase`). The order comes from the precondition's success
(`pair_lt`); `cmp_at` gives the first differing byte's order, which refutes the error exits.
-/

namespace X86.Pilot.NodeAggSort

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit

@[expose] public section

/-! ## The order -/

/-- **The first differing byte** of two strictly ordered byte strings of one length, agreeing below `p`. -/
theorem ltB_at : ∀ (a b : List UInt8) (p : Nat), a.length = b.length → p ≤ a.length →
    (∀ i < p, a.getD i 0 = b.getD i 0) → ltB a b = true →
    p < a.length ∧ (a.getD p 0 ≠ b.getD p 0 → a.getD p 0 < b.getD p 0)
  | [], [], _, _, _, _, h => by simp [ltB] at h
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | x :: xs, y :: ys, p, hl, hp, he, h => by
    cases p with
    | zero =>
      refine ⟨by simp, fun hne => ?_⟩
      simp only [List.getD_cons_zero] at hne ⊢
      refine Classical.byContradiction fun hxy => ?_
      have hyx : ¬y < x := fun hyx => by simp [ltB, hxy, hyx] at h
      apply hne
      apply UInt8.toNat_inj.mp
      have a : ¬x.toNat < y.toNat := fun h' => hxy (UInt8.lt_iff_toNat_lt.mpr h')
      have b : ¬y.toNat < x.toNat := fun h' => hyx (UInt8.lt_iff_toNat_lt.mpr h')
      omega
    | succ p =>
      have h0 : x = y := by simpa using he 0 (by omega)
      subst h0
      have hx : ¬x < x := fun h' => by have := UInt8.lt_iff_toNat_lt.mp h'; omega
      simp only [ltB, hx, ite_false] at h
      have := ltB_at xs ys p (by simpa using hl) (by simp at hp; omega)
        (fun i hi => by simpa using he (i + 1) (by omega)) h
      simpa using this

/-- Consecutive elements of a sorted list are strictly ordered. -/
theorem sorted_get {l : List Claim} (h : sorted l = true) {u : Nat} (hu : u + 1 < l.length) :
    ltB (l.getD u []) (l.getD (u + 1) []) = true := by
  unfold sorted at h
  have hz : (l.zip l.tail)[u]'(by simp; omega) ∈ l.zip l.tail := List.getElem_mem _
  have := List.all_eq_true.mp h _ hz
  simp only [List.getElem_zip, List.getElem_tail] at this
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : u < l.length),
    List.getElem?_eq_getElem hu, Option.getD_some]
  exact this

theorem bytesAt_getD (d : DataMem) (p : BitVec 64) {n i : Nat} (hi : i < n) :
    (bytesAt d p n).getD i 0 = (d.get? (p + BitVec.ofNat 64 i)).getD 0 := by
  simp [bytesAt, hi]

theorem bytesAt_length (d : DataMem) (p : BitVec 64) (n : Nat) : (bytesAt d p n).length = n := by
  simp [bytesAt]

theorem claimsB_getD (d : DataMem) (p : BitVec 64) {n u : Nat} (hu : u < n) :
    (claimsB d p n).getD u [] = bytesAt d (p + BitVec.ofNat 64 (64 * u)) 64 := by
  simp [claimsB, hu]

/-! ## The byte compare, both operands in a register's low byte -/

theorem beq8m (u v : UInt8) (r r' : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 r (UnOp.apply .trunc .W8 (BitVec.ofNat 64 u.toNat)))
      (BinOp.apply .merge .W8 r' (UnOp.apply .trunc .W8 (BitVec.ofNat 64 v.toNat))) = decide (u = v) := by
  simp only [CmpOp.apply, CovPass.low8_merge, CovPass.low8_byte]
  by_cases h : u = v
  · subst h
    simp
  · have : BitVec.ofNat 8 u.toNat ≠ BitVec.ofNat 8 v.toNat := fun he => h (CovPass.ofNat8_inj.mp he)
    rw [beq_eq_false_iff_ne.mpr this, decide_eq_false h]

theorem bult8m (u v : UInt8) (r r' : BitVec 64) :
    CmpOp.apply .ult .W8 (BinOp.apply .merge .W8 r (UnOp.apply .trunc .W8 (BitVec.ofNat 64 u.toNat)))
      (BinOp.apply .merge .W8 r' (UnOp.apply .trunc .W8 (BitVec.ofNat 64 v.toNat))) = decide (u < v) := by
  have hu := u.toNat_lt
  have hv := v.toNat_lt
  simp only [CmpOp.apply, CovPass.low8_merge, CovPass.low8_byte, BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by simpa using hu), Nat.mod_eq_of_lt (by simpa using hv)]
  rfl

section
variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-! ## The points -/

/-- The lists' block at 174. -/
def Lp (m d0 : MachineData) : BitVec 64 := word d0.dmem (fa m 312)

/-- List `s` of child `j`: its claims' pointer and count. -/
def cP (m d0 : MachineData) (j s : Nat) : BitVec 64 := ptrAt d0.dmem (lvA (Lp m d0) j s)
def cN (m d0 : MachineData) (j s : Nat) : Nat := lenAt d0.dmem (lvA (Lp m d0) j s)

/-- Byte `i` of claim `t` of list `s`. -/
def cB (m d0 : MachineData) (j s t i : Nat) : UInt8 :=
  (d0.dmem.get? (cP m d0 j s + BitVec.ofNat 64 (64 * t) + BitVec.ofNat 64 i)).getD 0

/-- **What every point of child `j`'s check holds**: `Body`, the memory as at 174 (`d0`, with `ISort`), the end and
the callee-saved registers as there, the element's address in RCX, the next one's in RDX. -/
structure SBase (K : Nat) (m : MachineData) (j : Nat) (d0 : MachineData) (st : MachineState) : Prop where
  bd : Body K m st
  mem : st.data.dmem = d0.dmem
  inv : ISort m j d0
  lt : j < nCh m
  rax : st.data.regs.get64 .rax = d0.regs.get64 .rax
  r12 : st.data.regs.get64 .r12 = d0.regs.get64 .r12
  r13 : st.data.regs.get64 .r13 = d0.regs.get64 .r13
  r14 : st.data.regs.get64 .r14 = d0.regs.get64 .r14
  r15 : st.data.regs.get64 .r15 = d0.regs.get64 .r15
  rcx : st.data.regs.get64 .rcx = lvA (Lp m d0) j 0
  rdx : st.data.regs.get64 .rdx = lvA (Lp m d0) (j + 1) 0

/-- **At 180**: list `s` next (`s = 48`: both done). -/
structure A180 (k K : Nat) (m : MachineData) (j : Nat) (d0 : MachineData) (s : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 180)
  bs : SBase K m j d0 st
  s3 : s = 0 ∨ s = 24 ∨ s = 48
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 s

/-- **At 187**: list `s`, pair `t` next (claims `t` and `t + 1`). -/
structure A187 (k K : Nat) (m : MachineData) (j : Nat) (d0 : MachineData) (s t : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 187)
  bs : SBase K m j d0 st
  s2 : s = 0 ∨ s = 24
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (s + 24)
  rdi : st.data.regs.get64 .rdi = cP m d0 j s + BitVec.ofNat 64 (64 * (t + 1))
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (cN m d0 j s - t)
  tl : t < cN m d0 j s ∨ t = 0

/-- **At 198**: list `s`, pair `t`, half `h`, byte `b`; the bytes below `32 h + b` agree. -/
structure A198 (k K : Nat) (m : MachineData) (j : Nat) (d0 : MachineData) (s t h b : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 198)
  bs : SBase K m j d0 st
  s2 : s = 0 ∨ s = 24
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (s + 24)
  tl : t + 1 < cN m d0 j s
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (cN m d0 j s - t - 1)
  rdi : st.data.regs.get64 .rdi = cP m d0 j s + BitVec.ofNat 64 (64 * (t + 1))
  hl : h ≤ 1
  bl : b ≤ 32
  r9 : st.data.regs.get64 .r9 = cP m d0 j s + BitVec.ofNat 64 (64 * (t + 1) + 32 * h)
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (h + 1)
  r11 : st.data.regs.get64 .r11 = BitVec.ofNat 64 b
  eq : ∀ i < 32 * h + b, cB m d0 j s t i = cB m d0 j s (t + 1) i

omit [XHostV] in
/-- `Body` through a step that keeps the memory, RSP and DF. -/
theorem body_same {st st' : MachineState} (h : Body K m st) (hm : st'.data.dmem = st.data.dmem)
    (hsp : rspOf st'.data = rspOf st.data) (hdf : st'.data.df = st.data.df) : Body K m st' := by
  obtain ⟨a, b, c, d, e, f, g, i⟩ := h
  refine ⟨hsp.trans a, ?_, ?_, hdf.trans d, ?_, ?_, ?_, ?_⟩ <;> rw [hm] <;> assumption

/-- **The lists are sorted**: consecutive claims of child `j`'s list `s` are strictly ordered. -/
theorem pair_lt (hpre : Pre K Kc F m) {j : Nat} {d0 : MachineData} (hI : ISort m j d0) (hj : j < nCh m) {s : Nat}
    (hs : s = 0 ∨ s = 24) {u : Nat} (hu : u + 1 < cN m d0 j s) :
    ltB (bytesAt d0.dmem (cP m d0 j s + BitVec.ofNat 64 (64 * u)) 64)
      (bytesAt d0.dmem (cP m d0 j s + BitVec.ofNat 64 (64 * (u + 1))) 64) = true := by
  have hc : childOf m j ∈ (inOf m).children := by
    simp only [inOf, List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩
  have hso := ok_sorted hpre.ok _ hc
  have hv := hI.2.2.ls.val j hj
  have key : ∀ l, claimsV d0.dmem (lvA (Lp m d0) j s) = l → sorted l = true →
      ltB (bytesAt d0.dmem (cP m d0 j s + BitVec.ofNat 64 (64 * u)) 64)
        (bytesAt d0.dmem (cP m d0 j s + BitVec.ofNat 64 (64 * (u + 1))) 64) = true := by
    intro l hl hsl
    have hlen : l.length = cN m d0 j s := by rw [← hl]; simp [claimsV, claimsB, cN]
    have := sorted_get hsl (u := u) (by omega)
    rw [← hl] at this
    unfold claimsV at this
    rwa [claimsB_getD _ _ (by unfold cN at hu; omega), claimsB_getD _ _ (by unfold cN at hu; omega)] at this
  rcases hs with rfl | rfl
  · exact key _ hv.1 hso.1
  · exact key _ hv.2 hso.2

/-- **The comparison's outcome**: claims `t` and `t + 1` agreeing below `p` differ below 64, the first difference
in order. -/
theorem cmp_at (hpre : Pre K Kc F m) {j : Nat} {d0 : MachineData} (hI : ISort m j d0) (hj : j < nCh m) {s : Nat}
    (hs : s = 0 ∨ s = 24) {t : Nat} (ht : t + 1 < cN m d0 j s) {p : Nat} (hp : p ≤ 64)
    (he : ∀ i < p, cB m d0 j s t i = cB m d0 j s (t + 1) i) :
    p < 64 ∧ (cB m d0 j s t p ≠ cB m d0 j s (t + 1) p → cB m d0 j s t p < cB m d0 j s (t + 1) p) := by
  have h := ltB_at _ _ p (by rw [bytesAt_length, bytesAt_length]) (by rw [bytesAt_length]; exact hp)
    (fun i hi => by
      rw [bytesAt_getD _ _ (by omega), bytesAt_getD _ _ (by omega)]
      exact he i hi) (pair_lt hpre hI hj hs ht)
  rw [bytesAt_length] at h
  refine ⟨h.1, ?_⟩
  have := h.2
  rwa [bytesAt_getD _ _ h.1, bytesAt_getD _ _ h.1] at this

end

end

end X86.Pilot.NodeAggSort
