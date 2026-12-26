module

public import ProverAsm.Keccak.X64.FirstNonce.Test
public import NativeRustcX64.KeccakF.Bytes

/-!
# `first_nonce`'s prologue on the machine

From the entry (`entry`: the pushes, the template, the tables at their labels, `At2.entry2`) the
machine reaches the prologue's end (`frameC`) with the aligned frame where `alignedBase` says
(`entry_step`). The entry's environment is well formed by `FirstNoncePre` (`entry_wf`), and the
tables' words `lw` are their bytes (`lw_ok`, one `decide +kernel`). From the prologue's end
(`frame_step`) the empty range returns none, `at > 24` cannot be, and otherwise the machine reaches
the first batch with the template's lanes and the range's start.
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement
open ProverAsm.Statement.Keccak ProverAsm.Model.Keccak
open ProverX64V3Clmul.Keccak.LanesFirstNonce

@[expose] public section

/-- A word of `lw` holds its table's bytes at its offset. -/
def wordMatches (w : Write) : Bool :=
  match firstNonceTables[w.r - 2]?, w.v with
  | some t, .lit n => decide (2 ≤ w.r) &&
      (List.range w.n).all fun i => t.2[w.off + i]? == some (byteOf (BitVec.ofNat 64 n) i)
  | _, _ => false

/-- At the prologue's end: memory the entry's outside the stack, the direction flag clear, the
aligned frame where `alignedBase` says, the frame and the tables read with an aligned move
32-aligned. -/
def FrameF (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  StackFrame m0 d ∧ d.df = false ∧ g 23 = alignedBase m0 ∧
    ∀ r ∈ [19, 20, 21, 23], (g r).toNat % 32 = 0

end

/-- **The tables' words are their bytes.** -/
public theorem lw_ok : lw.all wordMatches = true := by decide +kernel

public section

/-! ## The entry's regions -/

theorem entry_rs : entry.rs = (17, 32) :: (5, 200) :: labs.mapIdx fun j q => (18 + j, q.2) := rfl

set_option maxRecDepth 20000 in
theorem entry_rs_eq : entry.rs = [(17, 32), (5, 200), (18, 192), (19, 32), (20, 32), (21, 32), (22, 8)] :=
  rfl

theorem entry_regions_eq (g : Nat → BitVec 64) : entry.regions g =
    [(g 17, 32), (g 5, 200), (g 18, 192), (g 19, 32), (g 20, 32), (g 21, 32), (g 22, 8)] := by
  rw [Cut.regions, entry_rs_eq]
  rfl

theorem labs_getElem? {j : Nat} {t : Label × List UInt8} (ht : firstNonceTables[j]? = some t) :
    labs[j]? = some (t.1, t.2.length) := by
  simp [labs, ht]

/-- Table `j`'s region. -/
theorem entry_region_tab {g : Nat → BitVec 64} {j : Nat} {t : Label × List UInt8}
    (ht : firstNonceTables[j]? = some t) :
    (entry.regions g)[2 + j]? = some (g (18 + j), t.2.length) := by
  rw [Cut.regions_get, entry_rs, Nat.add_comm, List.getElem?_cons_succ, List.getElem?_cons_succ,
    List.getElem?_mapIdx, labs_getElem? ht]
  rfl

/-- The entry's regions: the pushes, the template, the tables. -/
theorem entry_region {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 32) ∨ (r = 1 ∧ b = g 5 ∧ n = 200) ∨
      ∃ j t, r = 2 + j ∧ firstNonceTables[j]? = some t ∧ b = g (18 + j) ∧ n = t.2.length := by
  match r, h with
  | 0, h =>
    rw [Cut.regions_get, entry_rs] at h
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h =>
    rw [Cut.regions_get, entry_rs] at h
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | j + 2, h =>
    cases ht : firstNonceTables[j]? with
    | none =>
      rw [Cut.regions_get, entry_rs] at h
      simp [List.getElem?_mapIdx, labs, ht] at h
    | some t =>
      rw [Nat.add_comm, entry_region_tab ht, Option.some.injEq, Prod.mk.injEq] at h
      exact .inr (.inr ⟨j, t, by omega, ht, h.1.symm, h.2.symm⟩)

theorem stackOf_toNat {m0 : MachineData} (hst : StackOk m0 firstNonceStack) :
    (stackOf m0 firstNonceStack).toNat = (rspOf m0).toNat - 2680 := by
  obtain ⟨hn, -, -⟩ := hst
  rw [firstNonceStack_eq] at hn ⊢
  unfold stackOf
  bv_omega

/-- The stack's bytes from the entry's RSP less `24 + 32 - o`: mapped. -/
theorem stack_mapped {m0 : MachineData} (hst : StackOk m0 firstNonceStack) {o i : Nat}
    (hi : o + i < 2688) : (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 2680 + BitVec.ofNat 64 (o + i))).isSome :=
  hst.2.2 (o + i) (by rw [firstNonceStack_eq]; omega)

section
variable [Host] {m0 : MachineData}

/-- Table `j`'s ghost at the entry: its label. -/
theorem entryG_tab {j : Nat} {t : Label × List UInt8} (ht : firstNonceTables[j]? = some t) :
    entryG m0 24 labs (18 + j) = (Kraken.label! t.1).toBitVec := by
  have hl := labs_getElem? ht
  obtain ⟨hj, hlj⟩ := List.getElem?_eq_some_iff.mp hl
  unfold entryG
  rw [dite_eq_left ⟨by omega, by omega⟩]
  simp only [Nat.add_sub_cancel_left, hlj]

theorem entryG_17 : entryG m0 24 labs 17 = rspOf m0 - BitVec.ofNat 64 24 := by
  rw [entryG_low (by decide)]
  rfl

theorem entryG_5 : entryG m0 24 labs 5 = reg m0 .rdi := by
  rw [entryG_low (by decide)]
  exact fixedG_reg m0 24 .rdi

/-- A region of the entry but the pushes is a buffer `FirstNoncePre` describes. -/
theorem entry_buf (hpre : FirstNoncePre m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.regions (entryG m0 24 labs))[r]? = some (b, n)) (hr : r ≠ 0) :
    BufAt m0 firstNonceStack b n := by
  rcases entry_region h with ⟨rfl, -, -⟩ | ⟨-, rfl, rfl⟩ | ⟨j, t, -, ht, rfl, rfl⟩
  · exact absurd rfl hr
  · rw [entryG_5]
    exact hpre.2.2.2.1
  · rw [entryG_tab ht]
    exact (hpre.2.2.1 t (List.mem_of_getElem? ht)).2

/-- **The entry's environment is well formed**: each region mapped and not wrapping, the pushes
apart from the template and the tables. -/
theorem entry_wf {k : Nat} (hpre : FirstNoncePre m0) :
    (entry.envAt k (entryG m0 24 labs) m0).WFRo := by
  have hst := hpre.2.1
  have hs := stackOf_toNat hst
  obtain ⟨hn, hR8, -⟩ := hpre.2.1
  rw [firstNonceStack_eq] at hn hs
  have hR24 : (rspOf m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 24 := by bv_omega
  refine ⟨fun r b n h => ?_, fun r b n h i hi => ?_, fun r r' b b' n n' hro hne h h' => ?_⟩
  · by_cases hr : r = 0
    · subst hr
      rcases entry_region h with ⟨-, rfl, rfl⟩ | ⟨h1, -⟩ | ⟨j, -, h1, -⟩ <;> try omega
      rw [entryG_17]
      omega
    · exact (entry_buf hpre h hr).2.1
  · by_cases hr : r = 0
    · subst hr
      rcases entry_region h with ⟨-, rfl, rfl⟩ | ⟨h1, -⟩ | ⟨j, -, h1, -⟩ <;> try omega
      rw [entryG_17]
      have := stack_mapped hst (o := 2656) (i := i) (by omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 2680 + BitVec.ofNat 64 (2656 + i) =
        rspOf m0 - BitVec.ofNat 64 24 + BitVec.ofNat 64 i by bv_omega] at this
    · exact (entry_buf hpre h hr).1 i hi
  · have hro' : r ∉ roR := hro
    simp only [roR, List.mem_cons, List.not_mem_nil, or_false, not_or] at hro'
    have hr : r = 0 := by
      rcases entry_region h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨j, t, h1, ht, -⟩
      · exact h1
      · omega
      · have : j < 5 := (List.getElem?_eq_some_iff.mp ht).1
        omega
    subst hr
    rcases entry_region h with ⟨-, rfl, rfl⟩ | ⟨h1, -⟩ | ⟨j, -, h1, -⟩ <;> try omega
    have hap := (entry_buf hpre h' (Ne.symm hne)).2.2
    rw [firstNonceStack_eq] at hap
    rw [entryG_17]
    unfold Apart at hap
    omega

/-- **The tables' words at the entry**: their labels hold their bytes. -/
theorem entry_words {k : Nat} (hpre : FirstNoncePre m0) : ∀ w ∈ lw, ∀ i < w.n,
    m0.dmem.get? ((entry.envAt k (entryG m0 24 labs) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (entry.envAt k (entryG m0 24 labs) m0)) i) := by
  intro w hw i hi
  have hm := List.all_eq_true.mp lw_ok w hw
  unfold wordMatches at hm
  split at hm
  · rename_i t n ht hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hm
    obtain ⟨h2, hall⟩ := hm
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (hall i hi)
    obtain ⟨j, hj⟩ : ∃ j, w.r = 2 + j := ⟨w.r - 2, by omega⟩
    rw [hj, Nat.add_sub_cancel_left] at ht
    have hbase : (entry.envAt k (entryG m0 24 labs) m0).base w.r = (Kraken.label! t.1).toBitVec := by
      rw [Env.base_eq (show (entry.envAt k (entryG m0 24 labs) m0).regions[w.r]? = _ by
        rw [hj]; exact entry_region_tab ht), entryG_tab ht]
    rw [hbase, hv, (hpre.2.2.1 t (List.mem_of_getElem? ht)).1.1 _ hlt, heq]
    rfl
  · simp at hm

/-- Tables 1 to 3 (`.LCPI202_0` to `.LCPI202_2`, read with an aligned move) are 32-aligned. -/
theorem entryG_al (hpre : FirstNoncePre m0) : ∀ r ∈ [19, 20, 21],
    (entryG m0 24 labs r).toNat % 32 = 0 := by
  have h : ∀ j t, firstNonceTables[j]? = some t → tableAlign t.1 = 32 →
      (entryG m0 24 labs (18 + j)).toNat % 32 = 0 := fun j t ht ha => by
    rw [entryG_tab ht, ← ha]
    exact (hpre.2.2.1 t (List.mem_of_getElem? ht)).1.2
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact h 1 _ rfl (by decide)
  · exact h 2 _ rfl (by decide)
  · exact h 3 _ rfl (by decide)

end

/-! ## The steps -/

section
variable [Host] {k : Nat} {m0 : MachineData}

omit [Host] in
/-- The pushes' range: in the stack. -/
theorem pushes_inRange (hst : StackOk m0 firstNonceStack) {E : Env}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 24, 32)) {a : BitVec 64}
    (h : InLim E [(0, 0, 24)] a) : InRange (stackOf m0 firstNonceStack) firstNonceStack a := by
  have hs := stackOf_toNat hst
  obtain ⟨hn, hR8, -⟩ := hst
  rw [firstNonceStack_eq] at hn hs ⊢
  have hR24 : (rspOf m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 24 := by bv_omega
  have h' := inLim_single h0 (by unfold NoWrap; omega) h
  rw [inRange_iff (by omega)] at h'
  rw [inRange_iff (by omega), hs]
  omega

/-- **The prologue**: from the entry, with `FirstNoncePre`, the machine reaches the prologue's
end, the aligned frame its region 7. -/
theorem entry_step {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    (hp : Placed code k) (hpre : FirstNoncePre m0) :
    Eventually tr (fun st => ∃ g, At2 k m0 24 Out0 H0 frameC (FrameF m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hst := hpre.2.1
  have hA : At2 k m0 24 Out0 H0 entry (fun _ _ => True) (entryG m0 24 labs) ⟨m0, Host.addrOf k⟩ :=
    At2.entry2 (rest := [(5, 200)]) (labs := labs) (lw := lw) (ret := 0) (ro := roR)
      (entry_wf hpre) (entry_words hpre) (fun _ _ _ _ _ _ h => h) trivial
  have hin : entry.In (Rd m0) (Wr m0) (entryG m0 24 labs) :=
    cut_in (fun r p h => by rw [rsM, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h) rfl rfl hst hA
      fun p h => by cases h
  refine At2.walkR hlift hp hA hin wE (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σf (entry.envAt k (entryG m0 24 labs) m0), ?_⟩, trivial⟩
  replace hm : Match (entry.envAt k (entryG m0 24 labs) m0) wE.S0 st'.data := hm
  replace hpc : st'.pc = Host.addrOf (k + frameC.i) := hpc
  obtain ⟨hb1, hb2, hb3⟩ := alignedBase_bounds hst
  have hs := stackOf_toNat hst
  obtain ⟨hn, hR8, -⟩ := hpre.2.1
  rw [firstNonceStack_eq] at hn hs
  have hR24 : (rspOf m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 24 := by bv_omega
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hg : ∀ j, j ≠ 23 → gOf σf (entry.envAt k (entryG m0 24 labs) m0) j = entryG m0 24 labs j :=
    fun j hj => gOf_none (lookup_none fun q hq => by
      simp only [σf, List.mem_singleton] at hq
      subst hq
      exact Ne.symm hj)
  have hval : gOf σf (entry.envAt k (entryG m0 24 labs) m0) 23 = alignedBase m0 := by
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (entryG m0 24 labs 17 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 2624) = _
    rw [entryG_17]
    simp [BinOp.apply, ext, low, alignedBase]
  have hreg : ∀ d ret, (frameC.env (gOf σf (entry.envAt k (entryG m0 24 labs) m0)) d ret).regions =
      [(entryG m0 24 labs 17, 32), (entryG m0 24 labs 5, 200), (entryG m0 24 labs 18, 192),
        (entryG m0 24 labs 19, 32), (entryG m0 24 labs 20, 32), (entryG m0 24 labs 21, 32),
        (entryG m0 24 labs 22, 8), (alignedBase m0, 2624)] := fun d ret => by
    rw [regions_main rfl, hg 17 (by decide), hg 5 (by decide), hg 18 (by decide),
      hg 19 (by decide), hg 20 (by decide), hg 21 (by decide), hg 22 (by decide), hval]
  have hal := entryG_al hpre
  refine hA.next hm hpc chkE (fun r hr b n h => ?_) (fun q hq => by cases hq) (fun q hq => ?_)
    (fun a h => ?_) ⟨?_, hm.df.trans hpre.1, hval, fun r hr => ?_⟩
  -- The aligned frame, new.
  · rw [Cut.regions_get, show frameC.rs = rsM from rfl, rsM_eq] at h
    match r, hr, h with
    | 7, _, h =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hval]
      refine ⟨fun i hi => hk _ ?_, by unfold NoWrap; omega, fun r2 b2 n2 hne h2 _ => ?_,
        fun _ _ _ h => h, fun h => by simp [frameC] at h⟩
      · have := stack_mapped hst (o := (alignedBase m0).toNat - ((rspOf m0).toNat - 2680)) (i := i)
          (by omega)
        rwa [show rspOf m0 - BitVec.ofNat 64 2680 + BitVec.ofNat 64 ((alignedBase m0).toNat -
          ((rspOf m0).toNat - 2680) + i) = alignedBase m0 + BitVec.ofNat 64 i by bv_omega] at this
      · have h2' : (frameC.env (gOf σf (entry.envAt k (entryG m0 24 labs) m0)) st'.data
            (Host.addrOf (k + frameC.ret)).toBitVec).regions[r2]? = some (b2, n2) := h2
        rw [hreg] at h2'
        have hr8 : r2 < 8 := by
          by_contra hc
          rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)] at h2'
          cases h2'
        have he : (entry.regions (entryG m0 24 labs))[r2]? = some (b2, n2) := by
          rw [← h2', entry_regions_eq]
          match r2, hr8, hne with
          | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ => rfl
          | 7, _, hne => exact absurd rfl hne
        by_cases h0 : r2 = 0
        · subst h0
          rcases entry_region he with ⟨-, rfl, rfl⟩ | ⟨h1, -⟩ | ⟨j, -, h1, -⟩ <;> try omega
          rw [entryG_17]
          unfold Apart
          omega
        · have hap := (entry_buf hpre he h0).2.2
          rw [firstNonceStack_eq] at hap
          unfold Apart at hap ⊢
          omega
    | 0, hr, _ | 1, hr, _ | 2, hr, _ | 3, hr, _ | 4, hr, _ | 5, hr, _ | 6, hr, _ => omega
    | r + 8, _, h => simp at h
  -- The bounds: the frame and the tables read with an aligned move are 32-aligned.
  · have hb : ∀ r ∈ [3, 4, 5, 7], ((frameC.envAt k (gOf σf (entry.envAt k (entryG m0 24 labs) m0))
        st'.data).base r).toNat % 32 = 0 := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> rw [Env.base, Cut.envAt, hreg]
      · exact hal 19 (by simp)
      · exact hal 20 (by simp)
      · exact hal 21 (by simp)
      · exact hb3
    simp only [frameC, boundsM, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> exact and31_lt (hb _ (by simp))
  -- The written range: the pushes.
  · left
    rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
    · simp only [entry, Cut2.entry, List.nil_append, List.mem_singleton] at hq
      subst hq
      refine ⟨(0, 0, 24), List.mem_singleton_self _, b, sz, ?_, h1, h2⟩
      rw [Cut.envAt, hreg]
      rw [← hb]
      show _ = (entry.regions (entryG m0 24 labs))[0]?
      rw [Cut.regions_get, entry_rs]
      rfl
    · exact h.elim
  -- Memory the entry's outside the stack.
  · refine (hm.sameOutside_within hA.wf (writes_of_edge chkE)).mono fun a h => ?_
    refine pushes_inRange hpre.2.1 ?_ h
    rw [← entryG_17]
    show (entry.regions (entryG m0 24 labs))[0]? = _
    rw [Cut.regions_get, entry_rs]
    rfl
  -- The alignments.
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hg 19 (by decide)]; exact hal 19 (by simp)
    · rw [hg 20 (by decide)]; exact hal 20 (by simp)
    · rw [hg 21 (by decide)]; exact hal 21 (by simp)
    · rw [hval]; exact hb3

omit [Host] in
/-- The lookup of a lane of the template in `σB`. -/
theorem lookup_append_some {l1 l2 : List (Nat × Sym)} {a : Nat} {v : Sym} (h : l1.lookup a = some v) :
    (l1 ++ l2).lookup a = some v := by
  induction l1 with
  | nil => cases h
  | cons q l ih =>
    rw [List.cons_append, List.lookup_cons]
    rw [List.lookup_cons] at h
    split at h
    · simp_all
    · simp_all

omit [Host] in
theorem lookup_σB_tG (S : SState) {i : Nat} (hi : i < 25) :
    (σB S).lookup (tG i) = some (.load 1 (8 * i) 8) := by
  have h : ∀ i < 25, ((List.range 25).map fun i => (tG i, Sym.load 1 (8 * i) 8)).lookup (tG i) =
      some (.load 1 (8 * i) 8) := by decide
  exact lookup_append_some (h i hi)

omit [Host] in
theorem lookup_σB_lt (S : SState) {a : Nat} (ha : a < 30) : (σB S).lookup a = none := by
  refine lookup_none fun q hq => ?_
  simp only [σB, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with ⟨i, -, rfl⟩ | rfl | rfl <;> simp only [tG, firstG, r9G] <;> omega

/-- The template's bytes at the prologue's end: the entry's. -/
theorem tpl_bytes (hpre : FirstNoncePre m0) {d : MachineData} (hF : StackFrame m0 d) :
    bytesOf d.dmem (reg m0 .rdi) 200 = bytesOf m0.dmem (reg m0 .rdi) 200 := by
  obtain ⟨-, hnw, hap⟩ := hpre.2.2.2.1
  have hs := stackOf_toNat hpre.2.1
  obtain ⟨hn, hR8, -⟩ := hpre.2.1
  rw [firstNonceStack_eq] at hn hs hap
  unfold NativeRustcX64.bytesOf
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [hF _ fun h => ?_]
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [firstNonceStack_eq, inRange_iff (by omega), hs] at h
  have : (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  omega

/-- **From the prologue's end**: the empty range returns none; else the first batch, from the
range's start. -/
theorem frame_step {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    (hp : Placed code k) (hpre : FirstNoncePre m0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 24 Out0 H0 frameC (FrameF m0) g st) :
    Eventually tr (fun st' => Done m0 st' ∨
      ∃ g', At2 k m0 24 Out0 H0 (batch (posOf m0)) (fact m0 0) g' st') st := by
  obtain ⟨hF, hdf, h23, hal⟩ := hA.p
  have hst := hpre.2.1
  have hpos : posOf m0 < 25 := hpre.2.2.2.2
  have hs : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hcmp : (SBool.cmp .ult .W64 (.var 3) (.var 2)).eval (frameC.envAt k g st.data) =
      decide (startOf m0 < stopOf m0) := by
    have h3' : (frameC.envAt k g st.data).vars 3 = reg m0 .rdx := h3
    have hs' : (frameC.envAt k g st.data).vars 2 = reg m0 .rcx := hs
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, h3', hs']
    simp [BitVec.ult, UInt64.lt_iff_toNat_lt, startOf, stopOf]
  refine At2.walkR hlift hp hA (main_in rfl rfl rfl hst hA h23) wF (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  -- The empty range: none.
  · have hge : ¬startOf m0 < stopOf m0 := by
      have h : (!(SBool.cmp .ult .W64 (.var 3) (.var 2)).eval (frameC.envAt k g st.data)) = true :=
        hc.1
      rw [hcmp] at h
      simpa using h
    refine .done _ (.inl (ret_done hst rfl hA hF hdf h23 hm hpc chkFret.1
      (fun _ h => (not_inLim_nil h).elim) ?_))
    unfold Answer
    rw [firstPassing_eq hpos, res_stop hge]
    rw [NativeRustcX64.reg, hm.regs .rax _ chkFret.2]
    rfl
  -- `at > 24`: not under `FirstNoncePre`.
  · exfalso
    have h : ((SBool.cmp .ult .W64 (.var 4) (.lit 24)).not.and
        (SBool.cmp .eq .W64 (.var 4) (.lit 24)).not).eval (frameC.envAt k g st.data) = true := hc.1
    have h4' : (frameC.envAt k g st.data).vars 4 = reg m0 .rsi := h4
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, h4'] at h
    simp [BitVec.ult] at h
    have h24 : (reg m0 .rsi).toNat = 24 := by have := h.1; unfold posOf at hpos; omega
    exact h.2 (BitVec.eq_of_toNat_eq (by simpa using h24))
  -- The first batch.
  · have hlt : startOf m0 < stopOf m0 := by
      have h : (!(SBool.cmp .ult .W64 (.var 3) (.var 2)).eval (frameC.envAt k g st.data)) = false :=
        hc.2.1
      rw [hcmp] at h
      simpa using h
    replace hm : Match (frameC.envAt k g st.data) wF.S2 st'.data := hm
    replace hpc : st'.pc = Host.addrOf (k + (batch (posOf m0)).i) := hpc
    have hok := chkFB (posOf m0) hpos
    have hkeep : ∀ a < 30, gOf (σB wF.S2) (frameC.envAt k g st.data) a = g a :=
      fun a ha => gOf_keep (lookup_σB_lt _ ha)
    have hreg : (frameC.envAt k g st.data).regions[7]? = some (alignedBase m0, 2624) := by
      rw [Cut.envAt, regions_main rfl, ← h23]
      rfl
    have hfirst : gOf (σB wF.S2) (frameC.envAt k g st.data) firstG = reg m0 .rdx := h3
    have hr9 : gOf (σB wF.S2) (frameC.envAt k g st.data) r9G =
        g 23 + BitVec.ofNat 64 (896 + 32 * posOf m0) := by
      rw [gOf, sv, show (σB wF.S2).lookup r9G = some ((wF.S2.reg .r9).getD (.lit 0)) from rfl,
        Option.getD_some, chkFr9, Option.getD_some]
      have hb7 : (frameC.envAt k g st.data).base 7 = g 23 := by
        rw [Env.base_eq hreg, h23]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb7]
      rw [show (frameC.envAt k g st.data).vars 4 = reg m0 .rsi from h4]
      have hp : (reg m0 .rsi).toNat = posOf m0 := rfl
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, shiftCount]
      have hsh : (BitVec.toNat (low Width.W8 5#64) &&& shiftMask Width.W64) = 5 := by decide
      have hM : Width.W64.bits = 64 := rfl
      have h0 : (BitVec.ofInt 64 0).toNat = 0 := rfl
      have hlt := (g 23).isLt
      rw [hsh, h0, Nat.shiftLeft_eq, hp, show (2 : Nat) ^ 5 = 32 from rfl]
      simp only [hM]
      omega
    have hbase : Base m0 (gOf (σB wF.S2) (frameC.envAt k g st.data)) st'.data := by
      refine ⟨stackFrame_step hF (hm.sameOutside_within hA.wf (writes_of_edge hok)) hreg hst,
        hm.df.trans hdf, by rw [hkeep 23 (by decide)]; exact h23, fun r hr => ?_, fun i hi => ?_,
        ?_, ?_, ?_, hpos⟩
      · rw [hkeep r (by simp at hr; omega)]
        exact hal r hr
      · rw [gOf, sv, lookup_σB_tG _ hi, Option.getD_some]
        show (frameC.envAt k g st.data).load 1 (8 * i) 8 = _
        rw [NativeRustcX64.KeccakF.load_lane hi]
        have hb1 : (frameC.envAt k g st.data).base 1 = reg m0 .rdi := by
          rw [Env.base, Cut.envAt, regions_main rfl, ← h5]
          rfl
        rw [hb1, show (frameC.envAt k g st.data).mem0 = st.data.dmem from rfl, tpl_bytes hpre hF,
          lane_eq _ _ hi]
        rfl
      · show UInt64.ofBitVec _ < _
        rw [hfirst]
        exact hlt
      · show res m0 (startOf m0) = res m0 (UInt64.ofBitVec _)
        rw [hfirst]
        rfl
      · rw [hr9, hkeep 23 (by decide)]
    refine .done _ (.inr ⟨_, mainEdge (S := wF.S2) hA hm hpc hok rfl (fun q hq => ?_) rfl rfl rfl
      (fun r hr => lookup_σB_lt _ (by simp at hr; omega)) (fun q hq => ?_)
      ⟨hbase, fun h => by omega, fun h => by omega⟩ hal⟩)
    · simp only [frameC, List.mem_singleton] at hq
      simp [hq, dirtyM]
    · simp only [batch, mkCut, List.mem_singleton] at hq
      subst hq
      have hr : ((batch (posOf m0)).envAt k (gOf (σB wF.S2) (frameC.envAt k g st.data))
          st'.data).regions[7]? = some (gOf (σB wF.S2) (frameC.envAt k g st.data) 23, 2624) := by
        rw [Cut.envAt, regions_main rfl]
        rfl
      dsimp only
      rw [Env.base_eq hr]
      show gOf (σB wF.S2) (frameC.envAt k g st.data) r9G = _
      rw [hbase.r9, show (896 + 32 * (posOf m0 : Int)) = ((896 + 32 * posOf m0 : Nat) : Int) by omega,
        BitVec.ofInt_natCast]

end

end

end ProverAsm.Keccak.X64.FirstNonce
