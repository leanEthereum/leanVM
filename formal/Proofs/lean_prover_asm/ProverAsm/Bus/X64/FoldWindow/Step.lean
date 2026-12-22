module

public import ProverAsm.Bus.X64.FoldWindow.Facts

/-!
# `fold_scalar`'s window: a leaf at the next cut

`fstep`: a walk's leaf at the next cut, `Bs` carried: the frame (region 0, ghost 17) dirty in its
first 440 bytes, the leaf's writes in the frame's or the output's (`hlim`), the ghosts 23, 24 and 27
kept. What is left is the target's new regions, aliases, bounds and own facts.
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr

public section

theorem gOf_keep [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp [gOf, sv, h, Sym.eval]

theorem gOf_lookup [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} {T : Sym}
    (h : σ.lookup j = some T) : gOf σ env j = T.eval env := by
  simp [gOf, sv, h]

theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} (hk : σ.all (fun q => decide (18 ≤ q.1)) = true)
    {env : Env} {j : Nat} (hj : j < 18) : gOf σ env j = env.vars j := by
  simp only [gOf, fixed_sv hk hj, Sym.eval]

/-- An edge's `σ` sets no ghost below 18. -/
theorem edgeOk2_low [Kraken.Labels] {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p Sy lim = true) :
    σ.all (fun q => decide (18 ≤ q.1)) = true := by
  simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1.1.1.1

/-- The frame's ghosts kept by an edge. -/
theorem fixed_gOf [Kraken.Labels] {m0 : MachineData} {g : Nat → BitVec 64} (hf : Fixed m0 440 g)
    {σ : List (Nat × Sym)} {env : Env} (hv : env.vars = g) (h18 : σ.all (fun q => decide (18 ≤ q.1)) = true) :
    Fixed m0 440 (gOf σ env) :=
  hf.of_low fun j hj => by rw [gOf_low h18 hj, hv]

theorem cut_region0 [Kraken.Labels] {c : Cut2} (h0 : c.rs[0]? = some (17, 448)) {k : Nat} {g : Nat → BitVec 64}
    {d : MachineData} [Host] : (c.envAt k g d).regions[0]? = some (g 17, 448) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, h0]; rfl

section
variable [Host] {k S n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- A byte of the frame's first 440. -/
theorem frame_lim (hI : Inp S identity values r base n m0) (hS : 440 ≤ S) {c : Cut2}
    (h0 : c.rs[0]? = some (17, 448)) {g : Nat → BitVec 64} (hf : Fixed m0 440 g) {d : MachineData}
    {a : BitVec 64} (h : InLim (c.envAt k g d) [(0, 0, 440)] a) :
    (rspOf m0).toNat - 440 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [cut_region0 h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  rw [hf.base_eq, rsp_sub hI hS] at h1 h2
  have := stack_facts hI
  simp only at h1 h2
  omega

omit [Host] in
/-- A word an environment loads. -/
theorem load_word {env : Env} {rr off : Nat} (hm : Mapped env.mem0 (env.base rr + BitVec.ofNat 64 off) 8) :
    env.load rr off 8 = word env.mem0 (env.base rr + BitVec.ofNat 64 off) := by
  have hget : ∀ i < 8, env.mem0.get? (env.base rr + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      some ((env.mem0.get? (env.base rr + BitVec.ofNat 64 off + BitVec.ofNat 64 i)).getD 0) := fun i hi => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hy]; rfl
  unfold word Env.load
  rw [loadInt_of_get? _ _ 8 _ hget]
  simp only [Option.getD_some, addr_add]

/-- The base of a cut's region `j` below the length of `rs` it starts with. -/
theorem base_rs {c : Cut2} {rs : List (Nat × Nat)} (hc : c.rs.take rs.length = rs) {j : Nat} (hj : j < rs.length)
    {g : Nat → BitVec 64} {d : MachineData} : (c.envAt k g d).base j = g (rs[j].1) := by
  have : (c.regions g)[j]? = some (g rs[j].1, rs[j].2) := by
    rw [Cut.regions_get]
    have h1 : c.rs[j]? = rs[j]? := by
      rw [← hc, List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd hj h)]
    rw [h1, List.getElem?_eq_getElem hj]; rfl
  exact Env.base_eq (env := c.envAt k g d) this

theorem region_rs {c : Cut2} {rs : List (Nat × Nat)} (hc : c.rs.take rs.length = rs) {j : Nat} (hj : j < rs.length)
    {g : Nat → BitVec 64} {d : MachineData} : (c.envAt k g d).regions[j]? = some (g rs[j].1, rs[j].2) := by
  show (c.regions g)[j]? = _
  rw [Cut.regions_get]
  have h1 : c.rs[j]? = rs[j]? := by
    rw [← hc, List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd hj h)]
  rw [h1, List.getElem?_eq_getElem hj]; rfl

/-- **The alias every cut from `c0` on has**: the callees' return slot. -/
theorem al0_ok {c : Cut2} (hc : c.rs.take rs0.length = rs0) {g : Nat → BitVec 64} {d : MachineData}
    (h27 : g 27 = g 17 - BitVec.ofNat 64 8) :
    ∀ q ∈ al0, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  simp only [al0, List.mem_cons, List.not_mem_nil, or_false]
  rintro q rfl
  show (c.envAt k g d).base 0 + BitVec.ofInt 64 (-8) = _
  rw [base_rs hc (by decide), base_rs hc (by decide)]
  show g 17 + BitVec.ofInt 64 (-8) = g 27 + 0#64
  rw [h27, BitVec.add_zero, BitVec.sub_eq_add_neg]
  rfl

/-- The kinds of the regions `rs0`. -/
@[expose] def ks0 : List Kd := [.frm, .obj, .lab, .lab, .lab, .lab, .lab, .obj, .obj, .blw]

/-- **The regions `rs0` are of their kinds.** -/
theorem rs0_inK (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {c : Cut2}
    (hc : c.rs.take rs0.length = rs0) {g : Nat → BitVec 64} (hf : Fixed m0 440 g)
    (hlb : ∀ j < 5, g (18 + j) = lab (labs.getD j default).1) (h23 : g 23 = cA m0) (h24 : g 24 = fA m0)
    (h27 : g 27 = g 17 - BitVec.ofNat 64 8) {d : MachineData} :
    ∀ j < rs0.length, ∀ b len, (c.envAt k g d).regions[j]? = some (b, len) →
      InK S n m0 identity values (ks0.getD j .frm) b len ∧ 0 < len := by
  intro j hj b len h
  rw [region_rs hc hj, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have := stack_facts hI
  have h17 := hf.base_eq
  have hs := rsp_sub hI (k := 440) (by omega)
  have hl : ∀ j' < 5, ∀ len, (labs.getD j' default).2 = len →
      InK S n m0 identity values .lab (g (18 + j')) len := fun j' hj' len hlen => by
    rw [hlb j' hj']
    refine ⟨(lab (labs.getD j' default).1, len), ?_, le_rfl, le_rfl⟩
    rw [← hlen]
    match j', hj' with
    | 0, _ => simp [labs, gotLabs, labRegs, gotAddr, lab]
    | 1, _ => simp [labs, gotLabs, cLabs, labRegs]
    | 2, _ => simp [labs, gotLabs, cLabs, labRegs]
    | 3, _ => simp [labs, gotLabs, cLabs, labRegs]
    | 4, _ => simp [labs, gotLabs, cLabs, labRegs]
  match j, hj with
  | 0, _ => exact ⟨⟨by show _ ≤ (g 17).toNat; rw [h17, hs], by show (g 17).toNat + 448 ≤ _; rw [h17, hs]; omega⟩, Nat.zero_lt_succ _⟩
  | 1, _ => exact ⟨⟨(reg m0 .rdi, 16), by simp [objs], by show _ ≤ (g 5).toNat; rw [show (5 : Nat) = Reg64.rdi.idx from rfl, hf.regs],
      by show (g 5).toNat + 16 ≤ _; rw [show (5 : Nat) = Reg64.rdi.idx from rfl, hf.regs]⟩, Nat.zero_lt_succ _⟩
  | 2, _ => exact ⟨hl 0 (by decide) 8 rfl, Nat.zero_lt_succ _⟩
  | 3, _ => exact ⟨hl 1 (by decide) 32 rfl, Nat.zero_lt_succ _⟩
  | 4, _ => exact ⟨hl 2 (by decide) 32 rfl, Nat.zero_lt_succ _⟩
  | 5, _ => exact ⟨hl 3 (by decide) 32 rfl, Nat.zero_lt_succ _⟩
  | 6, _ => exact ⟨hl 4 (by decide) 32 rfl, Nat.zero_lt_succ _⟩
  | 7, _ => exact ⟨⟨(cA m0, 24), by simp [objs], by show _ ≤ (g 23).toNat; rw [h23],
      by show (g 23).toNat + 24 ≤ _; rw [h23]⟩, Nat.zero_lt_succ _⟩
  | 8, _ => exact ⟨⟨(fA m0, 16), by simp [objs], by show _ ≤ (g 24).toNat; rw [h24],
      by show (g 24).toNat + 16 ≤ _; rw [h24]⟩, Nat.zero_lt_succ _⟩
  | 9, _ =>
    have e : (g 27).toNat = (rspOf m0).toNat - 448 := by
      rw [h27, h17, show rspOf m0 - BitVec.ofNat 64 440 - BitVec.ofNat 64 8 = rspOf m0 - BitVec.ofNat 64 448 by
        rw [BitVec.sub_sub, ← BitVec.ofNat_add]]
      exact rsp_sub hI hS
    exact ⟨⟨by show _ ≤ (g 27).toNat; rw [e]; omega, by show (g 27).toNat + 8 ≤ _; rw [e]; omega⟩, Nat.zero_lt_succ _⟩

/-- **`Bs`'s ghosts kept** by an edge that sets none of them. -/
theorem Bs.keep {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S n m0 g d) {σ : List (Nat × Sym)}
    {env : Env} (hv : env.vars = g) (h18 : σ.all (fun q => decide (18 ≤ q.1)) = true)
    (hkeep : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σ.lookup j == none) = true) :
    (∀ j < 5, gOf σ env (18 + j) = lab (labs.getD j default).1) ∧ gOf σ env 23 = cA m0 ∧
      gOf σ env 24 = fA m0 ∧ gOf σ env 27 = gOf σ env 17 - BitVec.ofNat 64 8 := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hkeep
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k27⟩ := hkeep
  refine ⟨fun j hj => ?_, by rw [gOf_keep k23, hv]; exact hB.c, by rw [gOf_keep k24, hv]; exact hB.f,
    by rw [gOf_keep k27, gOf_low h18 (by decide), hv]; exact hB.ret⟩
  have hk : σ.lookup (18 + j) = none := by
    match j, hj with
    | 0, _ => exact k18
    | 1, _ => exact k19
    | 2, _ => exact k20
    | 3, _ => exact k21
    | 4, _ => exact k22
  rw [gOf_keep hk, hv]; exact hB.lb j hj

/-- **A leaf at the next cut**: `Bs` there, from the direction flag and `Mem` here and the ghosts 23,
24 and 27 there. -/
theorem fstep0 (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH A P g st) (hP : P g st.data → st.data.df = false ∧ Mem S n m0 st.data)
    (hA0 : A.rs[0]? = some (17, 448)) (hB0 : B.rs[0]? = some (17, 448))
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, 440)) (hBd : B.dirty = [(0, 0, 440)])
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true)
    (hlb : ∀ j < 5, gOf σ (A.envAt k g st.data) (18 + j) = lab (labs.getD j default).1)
    (h23 : gOf σ (A.envAt k g st.data) 23 = cA m0) (h24 : gOf σ (A.envAt k g st.data) 24 = fA m0)
    (h27 : gOf σ (A.envAt k g st.data) 27 = g 17 - BitVec.ofNat 64 8)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a →
      InLim (A.envAt k g st.data) [(0, 0, 440)] a ∨ InRange (reg m0 .rdx) (outN n) a)
    (hfr : Fresh2 m0 st'.data (Out S n m0) B (gOf σ (A.envAt k g st.data)) p)
    (hal : Mem S n m0 st'.data → ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 440 (Out S n m0) NoH B (fun g d => Bs S n m0 g d ∧ Q' g d) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hdf, hmem⟩ := hP hA.p
  have hfix := hA.fixed
  have h18 := edgeOk2_low hok
  have hw : writesWithin Sy lim = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  have g17 : gOf σ (A.envAt k g st.data) 17 = g 17 := gOf_low h18 (by decide)
  have hS' : 440 ≤ S := by omega
  have hmem' : Mem S n m0 st'.data := fun a ha => by
    rw [← hmem a ha]
    refine hm.sameOutside_within hA.wf hw a fun h => ha ?_
    rcases hlim a h with h | h
    · exact .inl ((scratch_iff hI).mpr (by have := frame_lim hI hS' hA0 hfix h; omega))
    · exact .inr h
  refine hA.next_out hm hpc hok hfr (hal hmem') hbd (fun a h => ?_) ⟨⟨hm.df.trans hdf, hmem', hlb,
    h23, h24, by rw [h27, g17]⟩, hQ⟩
  · -- the frame's writes and the output's
    have hfr0 : ∀ {a}, InLim (A.envAt k g st.data) [(0, 0, 440)] a →
        InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a := fun {a} ⟨q, hq, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_singleton] at hq
      subst hq
      rw [cut_region0 hA0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [hBd]
      exact ⟨_, List.mem_singleton_self _, _, _, cut_region0 hB0, by rw [g17]; exact h1, by rw [g17]; exact h2⟩
    rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · obtain ⟨q, hq, rest⟩ := h
        exact .inl (hfr0 ⟨q, by rw [hAd q hq]; exact List.mem_singleton_self _, rest⟩)
      · rcases hlim a h with h | h
        · exact .inl (hfr0 h)
        · exact .inr (.inr (.inr h))
    · exact absurd h id

/-- **A leaf at the next cut**, `Bs` carried, the ghosts 23, 24 and 27 kept. -/
theorem fstep (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH A (fun g d => Bs S n m0 g d ∧ Q g d) g st)
    (hA0 : A.rs[0]? = some (17, 448)) (hB0 : B.rs[0]? = some (17, 448))
    (hAd : A.dirty = [(0, 0, 440)]) (hBd : B.dirty = [(0, 0, 440)])
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hkeep : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σ.lookup j == none) = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a →
      InLim (A.envAt k g st.data) [(0, 0, 440)] a ∨ InRange (reg m0 .rdx) (outN n) a)
    (hfr : Fresh2 m0 st'.data (Out S n m0) B (gOf σ (A.envAt k g st.data)) p)
    (hal : Mem S n m0 st'.data → ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 440 (Out S n m0) NoH B (fun g d => Bs S n m0 g d ∧ Q' g d) (gOf σ (A.envAt k g st.data)) st' := by
  have h18 := edgeOk2_low hok
  obtain ⟨hlb, h23, h24, h27⟩ := hA.p.1.keep (env := A.envAt k g st.data) rfl h18 hkeep
  exact fstep0 hI hS hA (fun h => ⟨h.1.df, h.1.mem⟩) hA0 hB0 (fun q hq => by rw [hAd] at hq; simpa using hq) hBd
    hm hpc hok hlb h23 h24 (by rw [h27, gOf_low h18 (by decide)]; rfl) hlim hfr hal hbd hQ

end

end

end ProverAsm.Bus.X64.FoldWindow
