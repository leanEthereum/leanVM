module

public import ProverAsm.Keccak.X64.FirstNonce.Inv
public import NativeRustcX64.Hasher.Bytes
public import Elf.X64.Sym.Cfg.Acc

/-!
# An edge between `first_nonce`'s cuts after the prologue

Every cut after the prologue has the same regions (`rsM`), ranges written (`dirtyM`) and bounds
(`boundsM`), and every edge writes the frame alone (`limF`). `mainEdge` is `At2.next` for an edge
into such a cut from one with the same regions and fewer ranges written (the prologue's end has
written only the pushes): no region is new, the written ranges carry over, the bounds hold by
`Base`; what is left is the target's facts and aliases. `stackFrame_step`: memory stays the entry's
outside the stack, the frame inside it (`alignedBase_bounds`).

`Rd` and `Wr` are the bytes that a run of `first_nonce` reads and writes; the regions of each of its cuts lie in them
(`cut_in`). So its steps hold under any step relation that takes the steps within them.
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak

@[expose] public section

/-- No outer memory: `first_nonce` calls nothing. -/
def Out0 : BitVec 64 → Prop := fun _ => False

/-- No extra frame. -/
def H0 : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- What `first_nonce` writes, entered at `m0`: its stack, the return address with it. -/
def Wr (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 firstNonceStack) (firstNonceStack + 8) q

/-- What it reads: its stack, the template and its tables. -/
def Rd [Kraken.Labels] (m0 : MachineData) (q : BitVec 64) : Prop :=
  Wr m0 q ∨ InRange (reg m0 .rdi) 200 q ∨
    ∃ t ∈ firstNonceTables, InRange (Kraken.label! t.1).toBitVec t.2.length q

end

public section

theorem and31 (x : BitVec 64) : (x &&& BitVec.ofNat 64 31).toNat = x.toNat % 32 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Aligning down to 32: at most 31 less, a multiple of 32. -/
theorem mask_bounds (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 18446744073709551584).toNat ≤ x.toNat ∧
    x.toNat ≤ (x &&& BitVec.ofNat 64 18446744073709551584).toNat + 31 ∧
    (x &&& BitVec.ofNat 64 18446744073709551584).toNat % 32 = 0 := by
  have hsplit : x = (x &&& BitVec.ofNat 64 18446744073709551584) ||| (x &&& BitVec.ofNat 64 31) := by
    rw [← BitVec.and_or_distrib_left,
      show BitVec.ofNat 64 18446744073709551584 ||| BitVec.ofNat 64 31 = BitVec.allOnes 64 by decide,
      BitVec.and_allOnes]
  have hz : (x &&& BitVec.ofNat 64 18446744073709551584) &&& BitVec.ofNat 64 31 = 0#64 := by
    rw [BitVec.and_assoc,
      show BitVec.ofNat 64 18446744073709551584 &&& BitVec.ofNat 64 31 = 0#64 by decide,
      BitVec.and_zero]
  have h1 := and31 (x &&& BitVec.ofNat 64 18446744073709551584)
  rw [hz] at h1
  refine ⟨?_, ?_, by simpa using h1.symm⟩
  · rw [BitVec.toNat_and]; exact Nat.and_le_left
  · have := congrArg BitVec.toNat hsplit
    rw [BitVec.toNat_or] at this
    have h2 : (x &&& BitVec.ofNat 64 18446744073709551584).toNat |||
        (x &&& BitVec.ofNat 64 31).toNat ≤ _ := Nat.or_le_add
    have h3 := and31 x
    omega

set_option maxRecDepth 20000 in
theorem rsM_eq : rsM = [(17, 32), (5, 200), (18, 192), (19, 32), (20, 32), (21, 32), (22, 8), (23, 2624)] := by
  rfl

theorem firstNonceStack_eq : firstNonceStack = 2680 := rfl

/-- **Where the aligned frame is**: above the stack's end, below the pushes, 32-aligned. -/
theorem alignedBase_bounds {m0 : MachineData} (hst : StackOk m0 firstNonceStack) :
    (rspOf m0).toNat - 2680 ≤ (alignedBase m0).toNat ∧
      (alignedBase m0).toNat + 2624 ≤ (rspOf m0).toNat - 24 ∧ (alignedBase m0).toNat % 32 = 0 := by
  obtain ⟨hn, -, -⟩ := hst
  rw [firstNonceStack_eq] at hn
  unfold alignedBase
  obtain ⟨h1, h2, h3⟩ := mask_bounds (rspOf m0 - BitVec.ofNat 64 24)
  generalize (rspOf m0 - BitVec.ofNat 64 24) &&& BitVec.ofNat 64 18446744073709551584 = z at *
  have : (rspOf m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 24 := by bv_omega
  have hz : (z - BitVec.ofNat 64 2624).toNat = z.toNat - 2624 := by bv_omega
  refine ⟨by omega, by omega, ?_⟩
  omega

theorem and31_lt {x : BitVec 64} (h : x.toNat % 32 = 0) :
    (BinOp.apply .and .W64 (x + BitVec.ofInt 64 0) (BitVec.ofNat 64 (32 - 1))).toNat < 1 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    show (32 - 1 : Nat) = 31 from rfl, and31]
  omega

theorem regions_main {c : Cut2} (hc : c.rs = rsM) (g : Nat → BitVec 64) (d : MachineData)
    (ret : BitVec 64) :
    (c.env g d ret).regions = [(g 17, 32), (g 5, 200), (g 18, 192), (g 19, 32), (g 20, 32),
      (g 21, 32), (g 22, 8), (g 23, 2624)] := by
  show c.regions g = _
  rw [Cut.regions, hc, rsM_eq]
  rfl

/-- **Memory stays the entry's outside the stack** across a walk that writes the frame. -/
theorem stackFrame_step {m0 st st' : MachineData} {E : Env} (hF : StackFrame m0 st)
    (hS : SameOutside st.dmem st'.dmem (InLim E limF))
    (hreg : E.regions[7]? = some (alignedBase m0, 2624)) (hst : StackOk m0 firstNonceStack) :
    StackFrame m0 st' := by
  obtain ⟨h1, h2, -⟩ := alignedBase_bounds hst
  obtain ⟨hn, hR8, -⟩ := hst
  rw [firstNonceStack_eq] at hn
  refine (hF.trans hS).mono fun a h => ?_
  rcases h with h | h
  · exact h
  · have h' := inLim_single hreg (by unfold NoWrap; omega) h
    have hs : (stackOf m0 firstNonceStack).toNat = (rspOf m0).toNat - 2680 := by
      unfold stackOf
      rw [firstNonceStack_eq]
      bv_omega
    rw [inRange_iff (by omega)] at h'
    rw [inRange_iff (by rw [hs, firstNonceStack_eq]; omega), hs, firstNonceStack_eq]
    omega

section
variable [Kraken.Labels]

theorem gOf_none {σ : List (Nat × Sym)} {E : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ E j = E.vars j := by
  simp [gOf, sv, h, Sym.eval]

end

section
variable [Host] {k : Nat} {m0 : MachineData} {A B : Cut2} {g : Nat → BitVec 64}
  {st st' : MachineState} {S : SState} {σ : List (Nat × Sym)}
  {P : (Nat → BitVec 64) → MachineData → Prop}

omit [Host] in
/-- Table `r` is region `r + 2` of the entry, by its label and by its size. -/
theorem table_label : ∀ r : Fin 5, entry.labels.lookup firstNonceTables[r.val].1 = some (r.val + 2) := by decide +kernel

omit [Host] in
theorem table_size : ∀ r : Fin 5, (rsM[r.val + 2]?).map (·.2) = some firstNonceTables[r.val].2.length := by decide +kernel

/-- **The regions of a cut are bytes that the run may touch**: those of a cut after the prologue, or of the entry, whose
regions are the first seven (`hrs`). -/
theorem cut_in {c : Cut2} (hrs : ∀ (r : Nat) (p : Nat × Nat), c.rs[r]? = some p → rsM[r]? = some p) (hro : c.ro = roR)
    (hl : c.labels = entry.labels) (hst : StackOk m0 firstNonceStack) (hA : At2 k m0 24 Out0 H0 c P g st)
    (h23 : ∀ p, c.rs[7]? = some p → g 23 = alignedBase m0) : c.In (Rd m0) (Wr m0) g := by
  obtain ⟨hb1, hb2, -⟩ := alignedBase_bounds hst
  obtain ⟨hn, hR8, -⟩ := hst
  rw [firstNonceStack_eq] at hn
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 24 := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  intro r b n hb i hi
  have hb0 := hb
  rw [Cut.regions_get] at hb0
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hb0
  have hpM := hrs r p hp
  have hp' := hpM
  rw [rsM_eq] at hp'
  rcases r with _ | _ | r
  · -- The pushes and the return address.
    obtain rfl : (17, 32) = p := Option.some.inj hp'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hs : Wr m0 (g 17 + BitVec.ofNat 64 i) := by
      rw [h17]
      unfold Wr InRange
      rw [firstNonceStack_eq]
      bv_omega
    exact ⟨.inl hs, fun _ => hs⟩
  · -- The template.
    obtain rfl : (5, 200) = p := Option.some.inj hp'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨.inr (.inl (h5 ▸ inRange_base_add hi)), fun h => absurd (by rw [hro]; decide) h⟩
  · rcases Nat.lt_or_ge r 5 with hr | hr
    · -- A table.
      have hlen : firstNonceTables.length = 5 := rfl
      have hlab : entry.labels.lookup (firstNonceTables[r]'(by omega)).1 = some (r + 2) := table_label ⟨r, hr⟩
      have hsz : p.2 = (firstNonceTables[r]'(by omega)).2.length := by
        have h : (rsM[r + 2]?).map (·.2) = _ := table_size ⟨r, hr⟩
        rw [show rsM[r + 2]? = some p from hpM] at h
        exact Option.some.inj h
      have hbase : b = (Kraken.label! (firstNonceTables[r]'(by omega)).1).toBitVec :=
        (Env.base_eq (env := c.envAt k g st.data) hb).symm.trans
          (hA.m.labels _ (r + 2) (by show c.labels.lookup _ = _; rw [hl]; exact hlab))
      have hn' : n = (firstNonceTables[r]'(by omega)).2.length := (Prod.mk.inj he).2.symm.trans hsz
      refine ⟨.inr (.inr ⟨firstNonceTables[r]'(by omega), List.getElem_mem _, ?_⟩), fun h => absurd ?_ h⟩
      · rw [← hbase, ← hn']
        exact inRange_base_add hi
      · rw [hro]
        simp only [roR, List.mem_cons, List.not_mem_nil, or_false]
        omega
    · -- The aligned frame.
      obtain rfl : r = 5 := by
        have := (List.getElem?_eq_some_iff.mp hp').1
        simp only [List.length_cons, List.length_nil] at this
        omega
      obtain rfl : (23, 2624) = p := Option.some.inj hp'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hs : Wr m0 (g 23 + BitVec.ofNat 64 i) := by
        rw [h23 _ hp]
        unfold Wr InRange
        rw [firstNonceStack_eq]
        generalize alignedBase m0 = z at *
        bv_omega
      exact ⟨.inl hs, fun _ => hs⟩

/-- The regions of a cut after the prologue. -/
theorem main_in {c : Cut2} (hrs : c.rs = rsM) (hro : c.ro = roR) (hl : c.labels = entry.labels)
    (hst : StackOk m0 firstNonceStack) (hA : At2 k m0 24 Out0 H0 c P g st) (h23 : g 23 = alignedBase m0) :
    c.In (Rd m0) (Wr m0) g :=
  cut_in (fun _ _ h => hrs ▸ h) hro hl hst hA fun _ _ => h23

/-- The regions' ghosts an edge after the prologue leaves alone. -/
@[expose] def KeepsRegions (σ : List (Nat × Sym)) : Prop := ∀ r ∈ [5, 17, 18, 19, 20, 21, 22, 23], σ.lookup r = none

/-- **An edge after the prologue**: `At2.next` with no new region, the written ranges and bounds
of the main layout. -/
theorem mainEdge (hA : At2 k m0 24 Out0 H0 A P g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ A B 8 S limF = true) (hAr : A.rs = rsM) (hAd : ∀ q ∈ A.dirty, q ∈ dirtyM)
    (hBr : B.rs = rsM) (hBd : B.dirty = dirtyM) (hBb : B.bounds = boundsM) (hσ : KeepsRegions σ)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data)
    (hal32 : ∀ r ∈ [19, 20, 21, 23], (g r).toNat % 32 = 0) :
    At2 k m0 24 Out0 H0 B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hg : ∀ r ∈ [5, 17, 18, 19, 20, 21, 22, 23], gOf σ (A.envAt k g st.data) r = g r :=
    fun r hr => gOf_none (hσ r hr)
  have hreg : (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions =
      (A.envAt k g st.data).regions := by
    show B.regions _ = A.regions _
    rw [Cut.regions, Cut.regions, hBr, hAr, rsM_eq]
    simp only [List.map_cons, List.map_nil, hg 5 (by simp), hg 17 (by simp), hg 18 (by simp),
      hg 19 (by simp), hg 20 (by simp), hg 21 (by simp), hg 22 (by simp), hg 23 (by simp)]
  refine At2.next hA hm hpc hok (fresh2_none (by rw [hBr, rsM_eq]; decide)) hal (fun q hq => ?_)
    (fun a h => ?_) hP
  · rw [hBb] at hq
    have hb : ∀ r ∈ [3, 4, 5, 7], ((B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base r).toNat % 32 = 0 := by
      intro r hr
      have hA' : (A.envAt k g st.data).regions = _ := regions_main hAr _ _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        · rw [Env.base, hreg, hA']
          exact hal32 _ (by simp)
    simp only [boundsM, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> exact and31_lt (hb _ (by simp))
  · rcases h with h | h
    · left
      rw [hBd]
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      refine ⟨q, ?_, b, sz, by rw [hreg]; exact hb, h1, h2⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact hAd q hq
      · simp only [limF, List.mem_singleton] at hq
        simp [hq, dirtyM]
    · exact h.elim

end

end

end ProverAsm.Keccak.X64.FirstNonce
