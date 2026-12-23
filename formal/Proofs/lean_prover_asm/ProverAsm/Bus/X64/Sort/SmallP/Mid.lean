module

public import ProverAsm.Bus.X64.Sort.SmallP.Left

/-!
# `small_sort_general<(usize, Placement)>`: the presort's ends

`q2_step`: the second `sort4_stable`'s stores, the first group's maximum: each half's first four sorted in the scratch
(`ins_grp`); `s2_step`: below `8` elements, `v[0]` and `v[h]` to the scratch. Then the left half's insertion from its
presorted count, or, when a half has no more, the right half's or the merge.
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-- One element. -/
theorem eat_single {d : MachineData} {a : BitVec 64} {x : T} (h : TripleAt d.dmem a x) : EAt d a [x] := fun j hj => by
  obtain rfl : j = 0 := by simp only [List.length_singleton] at hj; omega
  simp only [List.getElem_singleton, off, Nat.mul_zero]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact h

section
variable [Kraken.Labels] {E : Env}

/-- `4 < x`. -/
theorem c_lt4 {x : Sym} {v : Nat} (hx : x.eval E = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.lit 4) x).eval E = decide (4 < v) := ev_ultN rfl hx (by decide) hv

/-- `1 < x`. -/
theorem c_lt1 {x : Sym} {v : Nat} (hx : x.eval E = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.lit 1) x).eval E = decide (1 < v) := ev_ultN rfl hx (by decide) hv

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- A presort leaf's range in the scratch is outer memory. -/
theorem rest_two (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {n3 n4 a3 b3 b4 : Nat}
    (hE3 : E.regions[3]? = some (sp m0, n3)) (hE4 : E.regions[4]? = some (el (sp m0) (hl xs), n4))
    (h3 : b3 ≤ 1152) (h4 : 24 * hl xs + b4 ≤ 1152) (g : Nat → BitVec 64) :
    ∀ a, InLim E [(3, a3, b3), (4, 0, b4)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
  intro a ⟨q, hq, h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl (rest_sp hpre hSt (o := 0) (by rw [el0]; exact hE3) (by omega) ⟨_, List.mem_singleton_self _, h⟩)
  · exact .inl (rest_sp hpre hSt hE4 h4 ⟨_, List.mem_singleton_self _, h⟩)

/-- A presort leaf's writes, on the stack. -/
theorem stack_two (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {n3 n4 a3 b3 b4 : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) (hE3 : E.regions[3]? = some (sp m0, n3))
    (hE4 : E.regions[4]? = some (el (sp m0) (hl xs), n4)) (h3 : b3 ≤ 1152) (h4 : 24 * hl xs + b4 ≤ 1152) :
    ∀ a, InLim E (frD ++ [(3, a3, b3), (4, 0, b4)]) a →
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  have h32 := hpre.2
  refine inLim_stack fun q hq => ?_
  simp only [frD, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · refine ⟨_, _, h0, ?_, ?_⟩ <;> rw [rsp_sub (by omega)] <;> (try dsimp only) <;> omega
  · refine ⟨_, _, hE3, ?_, ?_⟩ <;> rw [sp_toNat (by omega)] <;> (try dsimp only) <;> omega
  · refine ⟨_, _, hE4, ?_, ?_⟩ <;> rw [el_sp_toNat hpre hSt (by omega), sp_toNat (by omega)] <;>
      (try dsimp only) <;> omega

/-- **A scratch byte a presort leaf keeps**: outside its ranges `[a3, b3)` of the scratch's first half and `[0, b4)` of
its second. -/
theorem keep_two (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {n3 n4 a3 b3 b4 : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) (hE3 : E.regions[3]? = some (sp m0, n3))
    (hE4 : E.regions[4]? = some (el (sp m0) (hl xs), n4)) (h4 : 24 * hl xs + b4 ≤ 1152) {j : Nat}
    (hj : j < 24 * hl xs) (hout : j < a3 ∨ b3 ≤ j) :
    ¬InLim E (frD ++ [(3, a3, b3), (4, 0, b4)]) (sp m0 + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  rintro ⟨q, hq, b', n', hb', h1, h2⟩
  simp only [frD, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rw [sp_add_toNat hpre hSt (by omega)] at h1 h2
  have hsp := sp_toNat (m0 := m0) (by omega)
  rcases hq with rfl | rfl | rfl
  · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [rsp_sub (by omega)] at h1
    simp only at h1
    omega
  · rw [hE3, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    simp only at h1 h2
    omega
  · rw [hE4, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [el_sp_toNat hpre hSt (by omega)] at h1
    simp only at h1
    omega

/-- The group's elements in the half's source: the slice's from `o`. -/
theorem grp_ins (hpre : Pre rt S σ xs m0) (h8 : 8 ≤ xs.length) :
    Ins (srcL xs) (grp xs 0 ++ (srcL xs).drop 4) 4 ∧ Ins (srcR xs) (grp xs (hl xs) ++ (srcR xs).drop 4) 4 := by
  have hh : hl xs = xs.length / 2 := rfl
  have hsl := srcL_length hpre
  exact ⟨ins_grp (by omega) fun j hj => srcL_get (by omega), ins_grp (by rw [srcR_length]; omega) fun j _ => srcR_get⟩

/-- **From the second `sort4_stable`**: both halves' first four sorted in the scratch; the left half's insertion from
`4`, or, at `8` elements, the merge, or the right half's insertion. -/
theorem q2_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 q2 (PQ2 rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 2 g st.data) st := by
  obtain ⟨⟨⟨hdf, hinv⟩, hv, h8⟩, hsc3, h24, h29, h25, h26, h27, h28⟩ := hA.p
  have hlb := len_bound hpre
  have hh : hl xs = xs.length / 2 := rfl
  have h32 := hpre.2
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  obtain ⟨e4, e5, e17, e18, e19, e20⟩ := s_ghosts hpre hA (rest := [24, 25, 26, 27, 28].map (·, 24)) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let E := q2.envAt k g st.data
  obtain ⟨hr4, -, hA0, -, -, b3, -, -, -, hE3⟩ :=
    env_s (k := k) (d := st.data) (rest := [24, 25, 26, 27, 28].map (·, 24)) (B := q2) rfl e4 e5 e17 e18 e19 e20
  have hrA : ∀ r, E.regions[r]? = (q2.rs[r]?).map fun (p : Nat × Nat) => (g p.1, p.2) := Cut.regions_get q2.toCut g
  obtain ⟨l1, l2, l3, l4⟩ := s4_lt (ltI xs) 0
  obtain ⟨m1, m2, m3, m4⟩ := s4_lt (ltI xs) (hl xs)
  have hE4 : E.regions[4]? = some (el (sp m0) (hl xs), 96) := by rw [hrA]; show some (g 20, 96) = _; rw [e20]
  have hr5 : E.regions[5]? = some (el (reg m0 .rdi) (s4 (ltI xs) 0).2.2.2, 24) := by
    rw [hrA]; show some (g 24, 24) = _; rw [h24]
  have hr6 : E.regions[6]? = some (el (reg m0 .rdi) (s4 (ltI xs) (hl xs)).2.2.1, 24) := by
    rw [hrA]; show some (g 25, 24) = _; rw [h25]
  have hr7 : E.regions[7]? = some (el (reg m0 .rdi) (s4 (ltI xs) (hl xs)).2.1, 24) := by
    rw [hrA]; show some (g 26, 24) = _; rw [h26]
  have hr8 : E.regions[8]? = some (el (reg m0 .rdi) (s4 (ltI xs) (hl xs)).1, 24) := by
    rw [hrA]; show some (g 27, 24) = _; rw [h27]
  have hr9 : E.regions[9]? = some (el (reg m0 .rdi) (s4 (ltI xs) (hl xs)).2.2.2, 24) := by
    rw [hrA]; show some (g 28, 24) = _; rw [h28]
  have key : ∀ {r i : Nat}, E.regions[r]? = some (el (reg m0 .rdi) i, 24) → i < xs.length →
      E.load r 16 8 = kb tripleKey xs i := fun hr hi => load_key hr hv hi (by rw [addr_add])
  have hc5 : c5r.eval E = ltI xs (s4 (ltI xs) (hl xs)).2.2.1 (s4 (ltI xs) (hl xs)).2.1 :=
    ev_cmpk hv (by omega) (by omega) (key hr6 (by omega)) (key hr7 (by omega))
  have elx : ∀ {r i : Nat}, E.regions[r]? = some (el (reg m0 .rdi) i, 24) → i < xs.length →
      TripleAt E.mem0 (E.base r + BitVec.ofNat 64 0) (xs.getD i default) :=
    fun hr hi => by rw [Env.base_eq hr]; exact elem_at hv hi
  have hld : ∀ r, ∀ w, 8 * w < 24 → (ldW r w).eval E = E.load r (0 + 8 * w) 8 :=
    fun _ w _ => by rw [Nat.zero_add]; rfl
  have hite : ∀ r1 r2, ∀ w, 8 * w < 24 → (iteW c5r r1 r2 w).eval E =
      E.load (if c5r.eval E then r1 else r2) (0 + 8 * w) 8 := fun r1 r2 w _ => by
    rw [Nat.zero_add]; exact ev_iteLoad c5r r1 r2 (8 * w)
  have hst := stack_two (E := E) (a3 := 72) (b3 := 88) (b4 := 96) hpre hSt hA0 hE3 hE4 (by omega)
    (by omega)
  -- the known key of the first group's maximum
  have hkn : ∀ t < 8, E.mem0.get? (sp m0 + BitVec.ofNat 64 (88 + t)) = some (byteOf (g 29) t) := by
    intro t ht
    have := hA.m.known ⟨3, 88, 8, .var 29⟩ (by show _ ∈ q2.words; simp [q2, pushW]) t ht
    rw [b3] at this
    exact this
  -- the leaves' memory
  have mem : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy limQ2 = true →
      (cpW Sy 4 0 (ldW 8) && cpW Sy 4 24 (iteW c5r 6 7) && cpW Sy 4 48 (iteW c5r 7 6) && cpW Sy 4 72 (ldW 9) &&
        cpB Sy 3 72 16 (ldW 5)) = true →
      LeftDone rt σ xs m0 3 4 (grp xs 0 ++ (srcL xs).drop 4) (grp xs (hl xs) ++ (srcR xs).drop 4) st'.data := by
    intro Sy st' hm hw hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, cm⟩ := hc
    obtain ⟨hinv', hv'⟩ := leaf_stack hpre hA hm hw hst hinv hv
    have hso := hm.sameOutside_within hA.wf hw
    have kp : ∀ {j : Nat}, j < 24 * hl xs → (j < 72 ∨ 88 ≤ j) → ¬InLim E limQ2 (sp m0 + BitVec.ofNat 64 j) :=
      fun hj ho => keep_two (E := E) (a3 := 72) (b3 := 88) (b4 := 96) hpre hSt hA0 hE3 hE4 (by omega) hj ho
    -- the first group
    have hk3 : EAt st'.data (sp m0) ((grp xs 0).take 3) :=
      ElemsAt.of_eq tripleAt_local hsc3 fun j hj => by
        simp only [List.length_take, grp_length] at hj
        exact hso _ (kp (by omega) (.inl (by omega)))
    have hmax : TripleAt st'.data.dmem (sp m0 + BitVec.ofNat 64 72) (xs.getD (s4 (ltI xs) 0).2.2.2 default) := by
      refine copy_bytes tripleAt_moves tripleAt_mapped (E := E) (r' := 5) (o' := 0) (fun i hi => ?_)
        (elx hr5 (by omega))
      rcases Nat.lt_or_ge i 16 with h | h
      · have hb := put_bytes hm hE3 cm (by omega) i h
        rw [addr_add, hb, Nat.zero_add]
        rfl
      · obtain ⟨t, rfl⟩ : ∃ t, i = 16 + t := ⟨i - 16, by omega⟩
        rw [addr_add, show 72 + (16 + t) = 88 + t by omega, hso _ (kp (by omega) (.inr (by omega))), hkn t (by omega),
          show (16 + t) / 8 = 2 by omega, show (16 + t) % 8 = t by omega, show 0 + 8 * 2 = 16 from rfl,
          key hr5 (by omega), h29]
    have hgl : EAt st'.data (sp m0) (grp xs 0) := by
      rw [show grp xs 0 = (grp xs 0).take 3 ++ [xs.getD (s4 (ltI xs) 0).2.2.2 default] by rw [grp_s4]; rfl]
      exact eat_append hk3 (eat_single (by
        rw [List.length_take, grp_length]
        exact hmax))
    -- the second group
    have put4 : ∀ {o : Nat} {src : Nat → Sym} {r' : Nat} {x : T}, cpW Sy 4 o src = true → o + 24 ≤ 96 →
        (∀ w, 8 * w < 24 → (src w).eval E = E.load r' (0 + 8 * w) 8) →
        TripleAt E.mem0 (E.base r' + BitVec.ofNat 64 0) x →
        TripleAt st'.data.dmem (el (sp m0) (hl xs) + BitVec.ofNat 64 o) x :=
      fun hc ho hs hx => put_elem tripleAt_moves tripleAt_mapped hm hE4 hc ho hs hx
    have hgr : EAt st'.data (el (sp m0) (hl xs)) (grp xs (hl xs)) := by
      rw [grp_s4]
      dsimp only
      intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      match j, hj with
      | 0, _ => exact put4 c0 (by omega) (hld 8) (elx hr8 (by omega))
      | 1, _ =>
        refine put4 c1 (by omega) (hite 6 7) ?_
        rw [hc5]
        cases ltI xs (s4 (ltI xs) (hl xs)).2.2.1 (s4 (ltI xs) (hl xs)).2.1 <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        · exact elx hr7 (by omega)
        · exact elx hr6 (by omega)
      | 2, _ =>
        refine put4 c2 (by omega) (hite 7 6) ?_
        rw [hc5]
        cases ltI xs (s4 (ltI xs) (hl xs)).2.2.1 (s4 (ltI xs) (hl xs)).2.1 <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        · exact elx hr6 (by omega)
        · exact elx hr7 (by omega)
      | 3, _ => exact put4 c3 (by omega) (hld 9) (elx hr9 (by omega))
    obtain ⟨iL, iR⟩ := grp_ins hpre h8
    have tL : (grp xs 0 ++ (srcL xs).drop 4).take (3 + 1) = grp xs 0 := List.take_left' (grp_length _ _)
    have tR : (grp xs (hl xs) ++ (srcR xs).drop 4).take 4 = grp xs (hl xs) := List.take_left' (grp_length _ _)
    exact ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv'⟩, hv', iL, by rw [tL, el0]; exact hgl, by omega,
      .inl ⟨rfl, h8⟩, Nat.le_refl _, iR, by rw [tR]; exact hgr⟩
  have hrest := rest_two (E := E) (a3 := 72) (b3 := 88) (b4 := 96) hpre hSt hE3 hE4 (by omega)
    (by omega) g
  have hh4 : (Sym.bin .shr .W64 (.var 4) (.lit 1)).eval E = BitVec.ofNat 64 (xs.length / 2) := ev_h hr4 (by omega)
  have hnh : (Sym.bin .sub .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1))).eval E =
      BitVec.ofNat 64 (xs.length - xs.length / 2) := ev_nh' hr4 (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ2 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- more of the left half: its insertion from `4`
    have c1 := hc.1
    dsimp only at c1
    rw [c_lt4 hh4 (by omega), decide_eq_true_eq] at c1
    have hD := mem hm (ww_edge okQ2La) cQ20
    obtain ⟨g', hA', -⟩ := left_to_la hpre hSt hA rfl rfl hm hpc okQ2La rQ20 hrest rfl rfl rfl hD (by omega)
    exact .done _ (Next.to 4 hA' (μ_rank (n' := 4) (n := 2) (by decide) _ _ _ _))
  · -- `8` elements: the merge
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [ev_not, c_lt4 hnh (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at c1
    rw [c_lt4 hh4 (by omega), decide_eq_false_iff_not] at c2
    have hD := mem hm (ww_edge okQ2Mg) cQ21
    exact .done _ (outL_mg hpre hSt hA rfl rfl hm hpc okQ2Mg rQ21 hrest hD (by omega) (by omega) (by decide))
  · -- the right half's insertion from `4`
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [ev_not, c_lt4 hnh (by omega), Bool.not_eq_false', decide_eq_true_eq] at c1
    rw [c_lt4 hh4 (by omega), decide_eq_false_iff_not] at c2
    have hD := mem hm (ww_edge okQ2Ra) cQ22
    obtain ⟨g', hA'⟩ := left_to_ra hpre hSt hA rfl rfl hm hpc okQ2Ra rQ22 hrest rfl rfl hD (by omega) (by omega)
    exact .done _ (Next.to 7 hA' (μ_rank (n' := 7) (n := 2) (by decide) _ _ _ _))

omit [Host] in
/-- A list's first element. -/
theorem take_one {l : List T} (h : 0 < l.length) : l.take 1 = [l.getD 0 default] := by
  cases l with
  | nil => simp at h
  | cons a l => rfl

/-- **From below `8` elements**: `v[0]` and `v[h]` to the scratch; the left half's insertion from `1`, or, at `2` or
`3` elements, the merge or the right half's insertion. -/
theorem s2_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 s2 (PS2 rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 3 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, h2, h8⟩ := hA.p
  have hlb := len_bound hpre
  have hh : hl xs = xs.length / 2 := rfl
  have h32 := hpre.2
  have hsl := srcL_length hpre
  obtain ⟨e4, e5, e17, e18, e19, e20⟩ := s_ghosts hpre hA (rest := []) rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  let E := s2.envAt k g st.data
  obtain ⟨hr4, -, hA0, -, -, -, -, hE1, hE2, hE3⟩ :=
    env_s (k := k) (d := st.data) (rest := []) (B := s2) rfl e4 e5 e17 e18 e19 e20
  have hE4 : E.regions[4]? = some (el (sp m0) (hl xs), 24) := by
    have h : E.regions[4]? = (s2.rs[4]?).map fun (p : Nat × Nat) => (g p.1, p.2) := Cut.regions_get s2.toCut g 4
    rw [h]; show some (g 20, 24) = _; rw [e20]
  have hst := stack_two (E := E) (a3 := 0) (b3 := 24) (b4 := 24) hpre hSt hA0 hE3 hE4 (by omega) (by omega)
  have hld : ∀ r, ∀ w, 8 * w < 24 → (ldW r w).eval E = E.load r (0 + 8 * w) 8 :=
    fun _ w _ => by rw [Nat.zero_add]; rfl
  have elx : ∀ {r i : Nat}, E.regions[r]? = some (el (reg m0 .rdi) i, 24) → i < xs.length →
      TripleAt E.mem0 (E.base r + BitVec.ofNat 64 0) (xs.getD i default) :=
    fun hr hi => by rw [Env.base_eq hr]; exact elem_at hv hi
  have mem : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy (frD ++ [(3, 0, 24), (4, 0, 24)]) = true →
      (cpW Sy 3 0 (ldW 1) && cpW Sy 4 0 (ldW 2)) = true →
      LeftDone rt σ xs m0 0 1 (srcL xs) (srcR xs) st'.data := by
    intro Sy st' hm hw hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨c0, c1⟩ := hc
    obtain ⟨hinv', hv'⟩ := leaf_stack hpre hA hm hw hst hinv hv
    have p0 := put_elem tripleAt_moves tripleAt_mapped hm hE3 c0 (by omega) (hld 1) (elx hE1 (by omega))
    have p1 := put_elem tripleAt_moves tripleAt_mapped hm hE4 c1 (by omega) (hld 2) (elx hE2 (by omega))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at p0 p1
    refine ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv'⟩, hv', ins_one, ?_, by omega, .inr ⟨rfl, h2, h8⟩, Nat.le_refl _,
      ins_one, ?_⟩
    · rw [take_one (by omega), srcL_get (by omega), el0]
      exact eat_single p0
    · rw [take_one (by rw [srcR_length]; omega), srcR_get, Nat.add_zero]
      exact eat_single p1
  have hrest := rest_two (E := E) (a3 := 0) (b3 := 24) (b4 := 24) hpre hSt hE3 hE4 (by omega) (by omega) g
  have hh4 : (Sym.bin .shr .W64 (.var 4) (.lit 1)).eval E = BitVec.ofNat 64 (xs.length / 2) := ev_h hr4 (by omega)
  have hnh : (Sym.bin .sub .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1))).eval E =
      BitVec.ofNat 64 (xs.length - xs.length / 2) := ev_nh' hr4 (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wS2 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `2` elements: the merge
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [ev_not, c_lt1 hnh (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at c1
    rw [ev_not, c_lt1 hh4 (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at c2
    have hD := mem hm (ww_edge okS2Mg) cS20
    exact .done _ (outL_mg hpre hSt hA rfl rfl hm hpc okS2Mg rS20 hrest hD (by omega) (by omega) (by decide))
  · -- `3` elements: the right half's insertion from `1`
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [ev_not, c_lt1 hnh (by omega), Bool.not_eq_false', decide_eq_true_eq] at c1
    rw [ev_not, c_lt1 hh4 (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at c2
    have hD := mem hm (ww_edge okS2Ra) cS21
    obtain ⟨g', hA'⟩ := left_to_ra hpre hSt hA rfl rfl hm hpc okS2Ra rS21 hrest rfl rfl hD (by omega) (by omega)
    exact .done _ (Next.to 7 hA' (μ_rank (n' := 7) (n := 3) (by decide) _ _ _ _))
  · -- the left half's insertion from `1`
    have c2 := hc.1
    dsimp only at c2
    rw [ev_not, c_lt1 hh4 (by omega), Bool.not_eq_false', decide_eq_true_eq] at c2
    have hD := mem hm (ww_edge okS2La) cS22
    obtain ⟨g', hA', -⟩ := left_to_la hpre hSt hA rfl rfl hm hpc okS2La rS22 hrest rfl rfl rfl hD (by omega)
    exact .done _ (Next.to 4 hA' (μ_rank (n' := 4) (n := 3) (by decide) _ _ _ _))

end

end

end ProverAsm.Bus.X64.Sort.SmallP
