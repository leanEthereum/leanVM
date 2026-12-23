module

public import ProverAsm.Bus.X64.Sort.SmallP.Presort

/-!
# `small_sort_general<(usize, Placement)>`: the edges into the insertions and the merge

At an edge into an insertion cut (`la`, `lb`, `lz`, `ra`, `rb`, `rz`), the merge's loop (`mg`) or its end (`od`), the
target's regions are new (`fresh_parts`): those not born element ranges of the slice, the born ones of the scratch.
`to_cut`: a leaf whose writes beyond the frame lie in the scratch or the slice reaches the target, given its aliases
and facts. The ghosts each edge sets, by the leaf's registers (`toLa` and the others), evaluate as `gLa` and the
others say.
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## Addresses -/

theorem ofInt24 : BitVec.ofInt 64 24 = BitVec.ofNat 64 24 := rfl

theorem ofInt48 : BitVec.ofInt 64 48 = BitVec.ofNat 64 48 := rfl

theorem ofInt8 : BitVec.ofInt 64 8 = BitVec.ofNat 64 8 := rfl

theorem z0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := BitVec.add_zero x

/-- The element after `j`. -/
theorem el_succ (b : BitVec 64) (j : Nat) : el b j + BitVec.ofNat 64 24 = el b (j + 1) := by
  rw [addr_add]; congr 2

/-- An element less one. -/
theorem el_pred (b : BitVec 64) {j : Nat} (hj : 1 ≤ j) : el b j + BitVec.ofNat 64 (2 ^ 64 - 24) = el b (j - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← el_succ, BitVec.add_assoc,
    show BitVec.ofNat 64 24 + BitVec.ofNat 64 (2 ^ 64 - 24) = 0#64 by decide, BitVec.add_zero]

theorem ofNat_pred {j : Nat} (hj : 1 ≤ j) :
    BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 (2 ^ 64 - 24) = BitVec.ofNat 64 (24 * (j - 1)) := by
  have := el_pred 0#64 hj
  simp only [el, BitVec.zero_add] at this
  exact this

section
variable [Kraken.Labels] {E : Env}

/-- `24 i`, as `x24` computes it from `i`. -/
theorem ev_x24n {x : Sym} {i : Nat} (h : x.eval E = BitVec.ofNat 64 i) : (x24 x).eval E = BitVec.ofNat 64 (24 * i) := by
  rw [ev_x24, h, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- `x - c`. -/
theorem ev_subL (x : Sym) (c : Nat) : (subL x c).eval E = x.eval E + BitVec.ofNat 64 (2 ^ 64 - c) := ev_addL x _

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- Element `i` of the slice, as a number. -/
theorem el_v_toNat (hpre : Pre rt S σ xs m0) {i : Nat} (hi : i ≤ xs.length) :
    (el (reg m0 .rdi) i).toNat = (reg m0 .rdi).toNat + 24 * i :=
  slice_addr hpre.1 (by omega)

/-! ## New regions -/

/-- **A cut's regions are new at an edge**: past the frame, those not born element ranges of the slice, the born ones
of the scratch. -/
theorem fresh_parts (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48))
    (hx : ∀ r b n, 1 ≤ r → (B.regions g')[r]? = some (b, n) → 0 < n ∧
      (r ∉ B.born → ∃ i, 24 * i + n ≤ 24 * xs.length ∧ b = el (reg m0 .rdi) i) ∧
      (r ∈ B.born → ∃ o, 24 * o + n ≤ 1152 ∧ b = el (sp m0) o))
    (hap : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → (r ∈ B.born ↔ r2 ∈ B.born) →
      Apart b n b2 n2) :
    Fresh2 m0 d (Out S 40 m0) B g' 1 := by
  obtain ⟨hS0, -⟩ := stack_bounds hpre.1
  have hsp := sp_stack (m0 := m0) hSt hS0
  refine fresh_born hpre.1 (show 40 ≤ S by omega) (slice_area hpre) hk h0 (fun r b n hr hb => ?_) hap
  obtain ⟨hn, h1, h2⟩ := hx r b n hr hb
  refine ⟨hn, fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := h1 h
    exact ⟨_, List.mem_singleton_self _, 24 * i, hi, rfl⟩
  · obtain ⟨o, ho, rfl⟩ := h2 h
    exact ⟨S - 1192 + 24 * o, by omega, by rw [hsp]; exact addr_add _ _ _⟩

omit [Host] in
theorem regions_of {B : Cut2} {g' : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (B.regions g')[r]? = some (b, n)) : ∃ p, B.rs[r]? = some p ∧ g' p.1 = b ∧ p.2 = n := by
  rw [Cut.regions_get] at h
  cases hp : B.rs[r]? with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨p, rfl, h.1, h.2⟩

/-- **An insertion cut's regions are new**: `v[i]` (region 1), the scratch's `[o, o + n2 / 24)` (region 2, born). -/
theorem fresh_ins (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {n2 : Nat} (hrs : B.rs = [fr, (23, 24), (24, n2)]) (hborn : B.born = [2])
    (g17 : g' 17 = rspOf m0 - BitVec.ofNat 64 40) {i o : Nat} (hi : i < xs.length)
    (g23 : g' 23 = el (reg m0 .rdi) i) (ho : 24 * o + n2 ≤ 1152) (hn2 : 0 < n2) (g24 : g' 24 = el (sp m0) o) :
    Fresh2 m0 d (Out S 40 m0) B g' 1 := by
  refine fresh_parts hpre hSt hk (by rw [Cut.regions_get, hrs]; simp [fr, g17]) (fun r b n hr hb => ?_)
    (fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ hbb => ?_)
  · obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
    rw [hborn]
    rw [hrs] at hp
    rcases r with _ | _ | _ | r
    · omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      exact ⟨by decide, fun _ => ⟨i, by omega, g23⟩, fun h => absurd h (by decide)⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      exact ⟨hn2, fun h => absurd (by decide) h, fun _ => ⟨o, ho, g24⟩⟩
    · simp at hp
  · have l1 := regions_lt (B := B.toCut) hb
    have l2 := regions_lt (B := B.toCut) hb2
    rw [show B.toCut.rs = B.rs from rfl, hrs] at l1 l2
    rw [hborn] at hbb
    simp only [List.length_cons, List.length_nil] at l1 l2
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl <;> rcases (by omega : r2 = 1 ∨ r2 = 2) with rfl | rfl <;>
      first | exact absurd rfl hne | simp at hbb

/-- **The merge's regions are new**: the four runs' ends in the scratch (born, read only), the output's two ends in
the slice. -/
theorem fresh_mg (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (hrs : B.rs = [fr, (31, 24), (30, 24), (33, 24), (32, 24), (34, 24), (35, 24)])
    (hborn : B.born = [1, 2, 3, 4]) (hro : B.ro = [1, 2, 3, 4]) (g17 : g' 17 = rspOf m0 - BitVec.ofNat 64 40)
    {a1 a2 a3 a4 k1 k2 : Nat} (h1 : 24 * a1 + 24 ≤ 1152) (h2 : 24 * a2 + 24 ≤ 1152) (h3 : 24 * a3 + 24 ≤ 1152)
    (h4 : 24 * a4 + 24 ≤ 1152) (g31 : g' 31 = el (sp m0) a1) (g30 : g' 30 = el (sp m0) a2)
    (g33 : g' 33 = el (sp m0) a3) (g32 : g' 32 = el (sp m0) a4) (hk1 : k1 < xs.length) (hk2 : k2 < xs.length)
    (hne : k1 ≠ k2) (g34 : g' 34 = el (reg m0 .rdi) k1) (g35 : g' 35 = el (reg m0 .rdi) k2) :
    Fresh2 m0 d (Out S 40 m0) B g' 1 := by
  refine fresh_parts hpre hSt hk (by rw [Cut.regions_get, hrs]; simp [fr, g17]) (fun r b n hr hb => ?_)
    (fun r r2 b n b2 n2 hr hr2 hne' hb hb2 hro' hbb => ?_)
  · obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
    rw [hborn]
    rw [hrs] at hp
    rcases r with _ | _ | _ | _ | _ | _ | _ | r
    · omega
    all_goals simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
    all_goals first | subst hp | simp at hp
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨a1, h1, g31⟩⟩
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨a2, h2, g30⟩⟩
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨a3, h3, g33⟩⟩
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨a4, h4, g32⟩⟩
    · exact ⟨by decide, fun _ => ⟨k1, by omega, g34⟩, fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun _ => ⟨k2, by omega, g35⟩, fun h => absurd h (by decide)⟩
  · have l1 := regions_lt (B := B.toCut) hb
    have l2 := regions_lt (B := B.toCut) hb2
    rw [show B.toCut.rs = B.rs from rfl, hrs] at l1 l2
    simp only [List.length_cons, List.length_nil] at l1 l2
    rw [hro] at hro'
    rw [hborn] at hbb
    obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
    obtain ⟨p2, hp2, rfl, rfl⟩ := regions_of hb2
    rw [hrs] at hp hp2
    have hb5 := el_v_toNat hpre (i := k1) (by omega)
    have hb6 := el_v_toNat hpre (i := k2) (by omega)
    rcases (by omega : r ≤ 4 ∨ r = 5 ∨ r = 6) with h | rfl | rfl <;>
      rcases (by omega : r2 ≤ 4 ∨ r2 = 5 ∨ r2 = 6) with h' | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbb; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbb; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbb; omega
    · exact absurd rfl hne'
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp hp2
      subst hp hp2
      unfold Apart; rw [g34, g35, hb5, hb6]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbb; omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp hp2
      subst hp hp2
      unfold Apart; rw [g34, g35, hb5, hb6]; omega
    · exact absurd rfl hne'

/-- **The merge's end's regions are new**: the runs' fronts in the scratch (born, read only), the output's front in
the slice. -/
theorem fresh_od (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (hrs : B.rs = [fr, (38, 24), (37, 24), (41, 24)]) (hborn : B.born = [1, 2])
    (hro : B.ro = [1, 2]) (g17 : g' 17 = rspOf m0 - BitVec.ofNat 64 40) {a1 a2 k1 : Nat} (h1 : 24 * a1 + 24 ≤ 1152)
    (h2 : 24 * a2 + 24 ≤ 1152) (g38 : g' 38 = el (sp m0) a1) (g37 : g' 37 = el (sp m0) a2)
    (hk1 : k1 < xs.length) (g41 : g' 41 = el (reg m0 .rdi) k1) :
    Fresh2 m0 d (Out S 40 m0) B g' 1 := by
  refine fresh_parts hpre hSt hk (by rw [Cut.regions_get, hrs]; simp [fr, g17]) (fun r b n hr hb => ?_)
    (fun r r2 b n b2 n2 hr hr2 hne' hb hb2 hro' hbb => ?_)
  · obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
    rw [hborn]
    rw [hrs] at hp
    rcases r with _ | _ | _ | _ | r
    · omega
    all_goals simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
    all_goals first | subst hp | simp at hp
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨a1, h1, g38⟩⟩
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨a2, h2, g37⟩⟩
    · exact ⟨by decide, fun _ => ⟨k1, by omega, g41⟩, fun h => absurd h (by decide)⟩
  · have l1 := regions_lt (B := B.toCut) hb
    have l2 := regions_lt (B := B.toCut) hb2
    rw [show B.toCut.rs = B.rs from rfl, hrs] at l1 l2
    simp only [List.length_cons, List.length_nil] at l1 l2
    rw [hro] at hro'
    rw [hborn] at hbb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hro' hbb
    omega

/-! ## Leaves -/

/-- A leaf's range in a region of the scratch is outer memory. -/
theorem rest_sp (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {r o n lo hi : Nat}
    (hr : E.regions[r]? = some (el (sp m0) o, n)) (hhi : 24 * o + hi ≤ 1152) {a : BitVec 64}
    (h : InLim E [(r, lo, hi)] a) : Out S 40 m0 a := by
  obtain ⟨q, hq, b, n', hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  rw [el_sp_toNat hpre hSt (by omega)] at h1 h2
  exact out_of_sp hpre hSt (by omega) (by omega)

/-- A leaf's range in a region of the slice is the heap part. -/
theorem rest_sl (hpre : Pre rt S σ xs m0) [Kraken.Labels] {E : Env} {r i n lo hi : Nat}
    (hr : E.regions[r]? = some (el (reg m0 .rdi) i, n)) (hhi : 24 * i + hi ≤ 24 * xs.length) {a : BitVec 64}
    (h : InLim E [(r, lo, hi)] a) (g : Nat → BitVec 64) : Hs m0 24 xs.length g a := by
  obtain ⟨q, hq, b, n', hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  have hend := slice_end hpre.1
  rw [el_v_toNat hpre (by omega)] at h1 h2
  show InRange _ _ _
  rw [inRange_iff (by omega)]
  omega

/-- **A leaf to a cut**: its writes past the frame (`rest`) in the scratch or the slice, the target's regions new. -/
theorem to_cut {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {σ' : List (Nat × Sym)}
    {rest : List (Nat × Nat × Nat)} (hA : AtP k S xs m0 A P g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 σ' A B 1 Sy (frD ++ rest) = true)
    (hA0 : A.rs[0]? = some fr) (hB0 : B.rs[0]? = some fr) (hdA : A.dirty = frD) (hdB : B.dirty = frD)
    (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    (hfr : Fresh2 m0 st'.data (Out S 40 m0) B (gOf σ' (A.envAt k g st.data)) 1)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP k S xs m0 B P' (gOf σ' (A.envAt k g st.data)) st' := by
  have e17 := base17 hA
  have hE0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48) := by
    have h : (A.envAt k g st.data).regions[0]? = (A.rs[0]?).map fun (p : Nat × Nat) => (g p.1, p.2) :=
      Cut.regions_get A.toCut g 0
    rw [h, hA0]; simp [fr, e17]
  have hB0' : (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 40, 48) := by
    have h : (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).regions[0]? =
        (B.rs[0]?).map fun (p : Nat × Nat) => (gOf σ' (A.envAt k g st.data) p.1, p.2) := Cut.regions_get B.toCut _ 0
    rw [h, hB0]; simp only [fr, Option.map_some]; rw [h17, e17]
  refine At2.next_out hA hm hpc hok hfr hal hbd (fun a h => ?_) hP
  rcases h with h | h
  · rw [hdA, ← List.append_assoc] at h
    rcases inLim_append.mp h with h | h
    · rw [hdB]; exact .inl (by rcases inLim_append.mp h with h | h <;> exact frD_move hE0 hB0' h)
    · exact (hrest a h).elim (fun h => .inr (.inr h)) (fun h => .inr (.inl h))
  · exact .inr (.inl h)

/-! ## The insertion cuts -/

/-- An insertion cut's regions in its environment. -/
theorem ins_regs {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {n2 : Nat}
    (hrs : B.rs = [fr, (23, 24), (24, n2)]) :
    (B.envAt k g' d).regions[0]? = some (g' 17, 48) ∧ (B.envAt k g' d).regions[1]? = some (g' 23, 24) ∧
      (B.envAt k g' d).regions[2]? = some (g' 24, n2) := by
  have h : ∀ r, (B.envAt k g' d).regions[r]? = (B.rs[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    Cut.regions_get B.toCut g'
  refine ⟨?_, ?_, ?_⟩ <;> (rw [h, hrs]; rfl)

/-- **A leaf to an insertion cut**: `v[i]` (region 1), the scratch's `[o, o + n2 / 24)` (region 2, born). -/
theorem to_ins (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    {σ' : List (Nat × Sym)} {rest : List (Nat × Nat × Nat)} (hA : AtP k S xs m0 A P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ' A B 1 Sy (frD ++ rest) = true) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    {n2 : Nat} (hrs : B.rs = [fr, (23, 24), (24, n2)]) (hborn : B.born = [2]) (hdB : B.dirty = frD)
    (hbd : B.bounds = []) (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    {i o : Nat} (hi : i < xs.length) (g23 : gOf σ' (A.envAt k g st.data) 23 = el (reg m0 .rdi) i)
    (ho : 24 * o + n2 ≤ 1152) (hn2 : 0 < n2) (g24 : gOf σ' (A.envAt k g st.data) 24 = el (sp m0) o)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP k S xs m0 B P' (gOf σ' (A.envAt k g st.data)) st' :=
  to_cut hA hm hpc hok hA0 (by rw [hrs]; rfl) hdA hdB h17 hrest
    (fresh_ins hpre hSt (hA.kept.trans (hm.kept_ro hA.wf)) hrs hborn (h17.trans (base17 hA)) hi g23 ho hn2 g24) hal
    (fun q hq => by rw [hbd] at hq; cases hq) hP

end

section
variable [Kraken.Labels] {E : Env} {m0 : MachineData}

/-- `la`'s aliases: `v[i]`, the scratch's `[i]` past its `[i - 1]`. -/
theorem al_la {i : Nat} (hi : 1 ≤ i) (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48))
    (h5 : E.vars 5 = reg m0 .rdi) (h22 : E.vars 22 = BitVec.ofNat 64 i) (h29 : E.vars 29 = BitVec.ofNat 64 (24 * i))
    (b1 : E.base 1 = el (reg m0 .rdi) i) (b2 : E.base 2 = el (sp m0) (i - 1)) :
    ∀ q ∈ la.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have e2 : el (sp m0) (i - 1) + BitVec.ofNat 64 24 = el (sp m0) i := by rw [el_succ, Nat.sub_add_cancel hi]
  intro q hq
  simp only [la, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show (Sym.bin .add .W64 (.var 5) (x24 (.var 22))).eval E = E.base 1 + BitVec.ofInt 64 0
    rw [ev_add, ev_var, ev_x24n (by rw [ev_var, h22]), h5, z0, b1]
  · show (Sym.bin .add .W64 spS (x24 (.var 22))).eval E = E.base 2 + BitVec.ofInt 64 24
    rw [ev_add, ev_spS h0, ev_x24n (by rw [ev_var, h22]), b2, ofInt24, e2]
  · show (Sym.bin .add .W64 spS (.var 29)).eval E = E.base 2 + BitVec.ofInt 64 24
    rw [ev_add, ev_spS h0, ev_var, h29, b2, ofInt24, e2]

/-- `ra`'s aliases: `v[h + i]`, the scratch's `[h + i]` past its `[h + i - 1]`. -/
theorem al_ra {h i : Nat} (hi : 1 ≤ i) (h27 : E.vars 27 = el (reg m0 .rdi) h) (h28 : E.vars 28 = el (sp m0) h)
    (h22 : E.vars 22 = BitVec.ofNat 64 i) (h29 : E.vars 29 = BitVec.ofNat 64 (24 * i))
    (b1 : E.base 1 = el (reg m0 .rdi) (h + i)) (b2 : E.base 2 = el (sp m0) (h + i - 1)) :
    ∀ q ∈ ra.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have e2 : el (sp m0) (h + i - 1) + BitVec.ofNat 64 24 = el (sp m0) (h + i) := by
    rw [el_succ, Nat.sub_add_cancel (by omega)]
  intro q hq
  simp only [ra, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show (Sym.bin .add .W64 (.var 27) (x24 (.var 22))).eval E = E.base 1 + BitVec.ofInt 64 0
    rw [ev_add, ev_var, ev_x24n (by rw [ev_var, h22]), h27, z0, b1, el_add]
  · show (Sym.bin .add .W64 (.var 28) (x24 (.var 22))).eval E = E.base 2 + BitVec.ofInt 64 24
    rw [ev_add, ev_var, ev_x24n (by rw [ev_var, h22]), h28, b2, ofInt24, e2, el_add]
  · show (Sym.bin .add .W64 (.var 28) (.var 29)).eval E = E.base 2 + BitVec.ofInt 64 24
    rw [ev_add, ev_var, ev_var, h28, h29, b2, ofInt24, e2, el_add]

/-- `lb`'s and `rb`'s scratch aliases: the hole's `[p - 1]` and `[p - 2]` from the half's base `sb`. -/
theorem al_hole {sb : Sym} {s : BitVec 64} {p : Nat} (hp : 2 ≤ p) (hsb : sb.eval E = s)
    (h25 : E.vars 25 = BitVec.ofNat 64 (24 * p)) (b2 : E.base 2 = el s (p - 2)) :
    (Sym.bin .add .W64 sb (.var 25)).eval E = E.base 2 + BitVec.ofInt 64 48 ∧
      (Sym.bin .add .W64 sb (addL (.var 25) (2 ^ 64 - 24))).eval E = E.base 2 + BitVec.ofInt 64 24 := by
  rw [ev_add, ev_add, ev_addL, ev_var, hsb, h25, b2, ofInt24, ofInt48, ofNat_pred (by omega), addr_add, addr_add]
  constructor <;> congr 2 <;> omega

theorem al_lb {p : Nat} (hp : 2 ≤ p) (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48))
    (h25 : E.vars 25 = BitVec.ofNat 64 (24 * p)) (b1 : E.base 1 = E.vars 23) (b2 : E.base 2 = el (sp m0) (p - 2)) :
    ∀ q ∈ lb.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have := al_hole hp (ev_spS h0) h25 b2
  intro q hq
  simp only [lb, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (ev_var _).trans (by rw [b1, z0])
  · exact this.1
  · exact this.2

theorem al_rb {h p : Nat} (hp : 2 ≤ p) (h28 : E.vars 28 = el (sp m0) h) (h25 : E.vars 25 = BitVec.ofNat 64 (24 * p))
    (b1 : E.base 1 = E.vars 23) (b2 : E.base 2 = el (sp m0) (h + (p - 2))) :
    ∀ q ∈ rb.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have := al_hole (s := el (sp m0) h) hp (by rw [ev_var, h28]) h25 (by rw [b2, ← el_add])
  intro q hq
  simp only [rb, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (ev_var _).trans (by rw [b1, z0])
  · exact this.1
  · exact this.2

theorem al_lz (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48))
    (h25 : E.vars 25 = BitVec.ofNat 64 24) (b1 : E.base 1 = E.vars 23) (b2 : E.base 2 = sp m0) :
    ∀ q ∈ lz.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [lz, spAt, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (ev_var _).trans (by rw [b1, z0])
  · show E.base 0 + BitVec.ofInt 64 (-1152 + ((0 : Nat) : Int)) = E.base 2 + BitVec.ofInt 64 ((0 : Nat) : Int)
    rw [Env.base_eq h0, sp_off, b2]
  · show E.base 0 + BitVec.ofInt 64 (-1152 + ((8 : Nat) : Int)) = E.base 2 + BitVec.ofInt 64 ((8 : Nat) : Int)
    rw [Env.base_eq h0, sp_off, b2]
  · show (Sym.bin .add .W64 spS (.var 25)).eval E = E.base 2 + BitVec.ofInt 64 24
    rw [ev_add, ev_spS h0, ev_var, h25, b2, ofInt24]

theorem al_rz {h : Nat} (h28 : E.vars 28 = el (sp m0) h) (h25 : E.vars 25 = BitVec.ofNat 64 24)
    (b1 : E.base 1 = E.vars 23) (b2 : E.base 2 = el (sp m0) h) :
    ∀ q ∈ rz.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [rz, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (ev_var _).trans (by rw [b1, z0])
  · exact (ev_var _).trans (by rw [h28, b2, z0])
  · show (Sym.bin .add .W64 (.var 28) (.var 25)).eval E = E.base 2 + BitVec.ofInt 64 24
    rw [ev_add, ev_var, ev_var, h28, h25, b2, ofInt24]

end

/-! ## The ghosts each edge sets -/

section
variable [Kraken.Labels] {E : Env} {Sy : SState}

theorem gLa {p0 i i24 : Sym} (hr : toLa Sy p0 i i24 = true) :
    gOf (σLa Sy) E 21 = p0.eval E ∧ gOf (σLa Sy) E 22 = i.eval E ∧ gOf (σLa Sy) E 29 = i24.eval E ∧
      gOf (σLa Sy) E 23 = (Sym.bin .add .W64 (.var 5) (x24 i)).eval E ∧
      gOf (σLa Sy) E 24 = (subL (.bin .add .W64 spS (x24 i)) 24).eval E := by
  simp only [toLa, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨h1, h2⟩, h3⟩ := hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (rg Sy .rdx).eval E = _; rw [h1]
  · show (rg Sy .r8).eval E = _; rw [h2]
  · show (rg Sy .rcx).eval E = _; rw [h3]
  · show (Sym.bin .add .W64 (.var 5) (x24 (rg Sy .r8))).eval E = _; rw [h2]
  · show (subL (.bin .add .W64 spS (x24 (rg Sy .r8))) 24).eval E = _; rw [h2]

theorem gRa {i vh sh i24 : Sym} (hr : toRa Sy i vh sh i24 = true) :
    gOf (σRa Sy) E 22 = i.eval E ∧ gOf (σRa Sy) E 27 = vh.eval E ∧ gOf (σRa Sy) E 28 = sh.eval E ∧
      gOf (σRa Sy) E 29 = i24.eval E ∧ gOf (σRa Sy) E 23 = (Sym.bin .add .W64 vh (x24 i)).eval E ∧
      gOf (σRa Sy) E 24 = (subL (.bin .add .W64 sh (x24 i)) 24).eval E := by
  simp only [toRa, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (rg Sy .rdx).eval E = _; rw [h1]
  · show (rg Sy .rdi).eval E = _; rw [h2]
  · show (rg Sy .rcx).eval E = _; rw [h3]
  · show (rg Sy .r8).eval E = _; rw [h4]
  · show (Sym.bin .add .W64 (rg Sy .rdi) (x24 (rg Sy .rdx))).eval E = _; rw [h1, h2]
  · show (subL (.bin .add .W64 (rg Sy .rcx) (x24 (rg Sy .rdx))) 24).eval E = _; rw [h1, h3]

/-- Into the left half's inner loop (`σLb`) or hole at `0` (`σLz`). -/
theorem gLh {r10 r11 r9 : Sym} (hr : toLh Sy r10 r11 r9 = true) :
    (gOf (σLb Sy) E 21 = E.vars 21 ∧ gOf (σLb Sy) E 22 = E.vars 22 ∧ gOf (σLb Sy) E 29 = E.vars 29 ∧
      gOf (σLb Sy) E 23 = r10.eval E ∧ gOf (σLb Sy) E 25 = r11.eval E ∧ gOf (σLb Sy) E 26 = r9.eval E ∧
      gOf (σLb Sy) E 24 = (subL (.bin .add .W64 spS r11) 48).eval E) ∧
    (gOf (σLz Sy) E 21 = E.vars 21 ∧ gOf (σLz Sy) E 22 = E.vars 22 ∧ gOf (σLz Sy) E 29 = E.vars 29 ∧
      gOf (σLz Sy) E 23 = r10.eval E ∧ gOf (σLz Sy) E 25 = r11.eval E ∧ gOf (σLz Sy) E 26 = r9.eval E ∧
      gOf (σLz Sy) E 24 = spS.eval E) := by
  simp only [toLh, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hr
  have a1 : (rg Sy .rdx).eval E = E.vars 21 := by rw [h1]; rfl
  have a2 : (rg Sy .r8).eval E = E.vars 22 := by rw [h2]; rfl
  have a3 : (rg Sy .rcx).eval E = E.vars 29 := by rw [h3]; rfl
  have a4 : (rg Sy .r10).eval E = r10.eval E := by rw [h4]
  have a5 : (rg Sy .r11).eval E = r11.eval E := by rw [h5]
  have a6 : (rg Sy .r9).eval E = r9.eval E := by rw [h6]
  have a7 : (subL (.bin .add .W64 spS (rg Sy .r11)) 48).eval E = (subL (.bin .add .W64 spS r11) 48).eval E := by rw [h5]
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨a1, a2, a3, a4, a5, a6, rfl⟩⟩

/-- Into the right half's inner loop (`σRb`) or hole at `0` (`σRz`). -/
theorem gRh {r10 r11 r9 : Sym} (hr : toRh Sy r10 r11 r9 = true) :
    (gOf (σRb Sy) E 22 = E.vars 22 ∧ gOf (σRb Sy) E 27 = E.vars 27 ∧ gOf (σRb Sy) E 28 = E.vars 28 ∧
      gOf (σRb Sy) E 29 = E.vars 29 ∧ gOf (σRb Sy) E 23 = r10.eval E ∧ gOf (σRb Sy) E 25 = r11.eval E ∧
      gOf (σRb Sy) E 26 = r9.eval E ∧ gOf (σRb Sy) E 24 = (subL (.bin .add .W64 (.var 28) r11) 48).eval E) ∧
    (gOf (σRz Sy) E 22 = E.vars 22 ∧ gOf (σRz Sy) E 27 = E.vars 27 ∧ gOf (σRz Sy) E 28 = E.vars 28 ∧
      gOf (σRz Sy) E 29 = E.vars 29 ∧ gOf (σRz Sy) E 23 = r10.eval E ∧ gOf (σRz Sy) E 25 = r11.eval E ∧
      gOf (σRz Sy) E 26 = r9.eval E ∧ gOf (σRz Sy) E 24 = E.vars 28) := by
  simp only [toRh, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hr
  have a1 : (rg Sy .rdx).eval E = E.vars 22 := by rw [h1]; rfl
  have a2 : (rg Sy .rdi).eval E = E.vars 27 := by rw [h2]; rfl
  have a3 : (rg Sy .rcx).eval E = E.vars 28 := by rw [h3]; rfl
  have a4 : (rg Sy .r8).eval E = E.vars 29 := by rw [h4]; rfl
  have a5 : (rg Sy .r10).eval E = r10.eval E := by rw [h5]
  have a6 : (rg Sy .r11).eval E = r11.eval E := by rw [h6]
  have a7 : (rg Sy .r9).eval E = r9.eval E := by rw [h7]
  have a8 : (subL (.bin .add .W64 (rg Sy .rcx) (rg Sy .r11)) 48).eval E =
      (subL (.bin .add .W64 (.var 28) r11) 48).eval E := by rw [h3, h6]
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨a1, a2, a3, a4, a5, a6, a7, a3⟩⟩

theorem gMg {rf lb : Sym} (hr : toMg Sy rf lb = true) :
    gOf (σMg Sy) E 30 = rf.eval E ∧ gOf (σMg Sy) E 31 = spS.eval E ∧ gOf (σMg Sy) E 32 = (endA spS).eval E ∧
      gOf (σMg Sy) E 33 = lb.eval E ∧ gOf (σMg Sy) E 34 = E.vars 5 ∧
      gOf (σMg Sy) E 35 = (endA (.var 5)).eval E ∧ gOf (σMg Sy) E 36 = hS.eval E := by
  simp only [toMg, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (rg Sy .rcx).eval E = _; rw [h1]
  · show (rg Sy .rdi).eval E = _; rw [h2]
  · show (rg Sy .rsi).eval E = _; rw [h3]
  · show (rg Sy .rdx).eval E = _; rw [h4]
  · show (rg Sy .r8).eval E = _; rw [h5]; rfl
  · show (rg Sy .r9).eval E = _; rw [h6]
  · show (rg Sy .rax).eval E = _; rw [h7]

/-- `b + 24 n - 24`. -/
theorem ev_endA {b : Sym} {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) :
    (endA b).eval E = el (b.eval E) n + BitVec.ofNat 64 (2 ^ 64 - 24) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 24)) (BinOp.apply .add .W64 (b.eval E)
    (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.vars 4) (BinOp.apply .mul .W64 (E.vars 4) (BitVec.ofNat 64 2)))
    (BitVec.ofNat 64 8))) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [h4, BitVec.add_mul, BitVec.mul_assoc, ← BitVec.mul_add,
    show BitVec.ofNat 64 8 + BitVec.ofNat 64 2 * BitVec.ofNat 64 8 = BitVec.ofNat 64 24 by decide,
    ← BitVec.ofNat_mul, BitVec.add_comm (BitVec.ofNat 64 (2 ^ 64 - 24)), Nat.mul_comm]

end

end

end ProverAsm.Bus.X64.Sort.SmallP
