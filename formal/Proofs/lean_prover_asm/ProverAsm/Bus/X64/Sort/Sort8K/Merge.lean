module

public import ProverAsm.Bus.X64.Sort.Sort8K.Steps

/-!
# `sort8_stable`: the merge

`b1_step`, `a2_step`: the second group's `sort4_stable`, the first group's run kept in the scratch. `b2_step`: the
second group's run written, the merge's first step from each end. `m_step`: a later step from each end, from `cm j`
to `cm (j + 1)`. The merge's state is `stAt` of the runs' comparisons (`cmpM`), its writes `sort8M`'s
(`out_up`, `out_down`).
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Runtime.LibcWitness (LiveApart.kept GotSlots.frame)

set_option Elab.async false

@[expose] public section

/-! ## The model -/

section
variable (lt : Nat × Nat → Nat × Nat → Bool) (xs : List (Nat × Nat))

theorem run4_length (y : Nat → Nat × Nat) : (run4 lt y).length = 4 := rfl

theorem runs_eq : sort8Runs lt xs = (run0 lt xs, run1 lt xs) := by
  simp only [sort8Runs, run0, run1, run4_eq, grp, Nat.zero_add]

theorem tag_up (s : St) :
    Tag.get (run0 lt xs) (run1 lt xs) (up (cmpM lt xs) s).2 =
      if cmpM lt xs s.a s.b then (run1 lt xs).getD s.b default else (run0 lt xs).getD s.a default := by
  unfold up; split <;> rfl

theorem tag_down (s : St) :
    Tag.get (run0 lt xs) (run1 lt xs) (down (cmpM lt xs) s).2 =
      if cmpM lt xs (s.p - 1) (s.q - 1) then (run0 lt xs).getD (s.p - 1) default
      else (run1 lt xs).getD (s.q - 1) default := by
  unfold down; split <;> rfl

/-- `sort8M`'s element `j < 4`: the `j`th step from the front's. -/
theorem out_up {j : Nat} (hj : j < 4) :
    (sort8M lt xs).getD j default = Tag.get (run0 lt xs) (run1 lt xs) (up (cmpM lt xs) (stAt (cmpM lt xs) j)).2 := by
  simp only [sort8M, mergeM, runs_eq, mTags]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- `sort8M`'s element `7 - j`, `j < 4`: the `j`th step from the back's. -/
theorem out_down {j : Nat} (hj : j < 4) :
    (sort8M lt xs).getD (7 - j) default =
      Tag.get (run0 lt xs) (run1 lt xs) (down (cmpM lt xs) (stAt (cmpM lt xs) j)).2 := by
  simp only [sort8M, mergeM, runs_eq, mTags]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem iter_eq (cmp : Nat → Nat → Bool) (t : St) :
    (iter cmp t).a = t.a + (!cmp t.a t.b).toNat ∧ (iter cmp t).b = t.b + (cmp t.a t.b).toNat ∧
      (iter cmp t).p = t.p - (cmp (t.p - 1) (t.q - 1)).toNat ∧
      (iter cmp t).q = t.q - (!cmp (t.p - 1) (t.q - 1)).toNat := by
  cases h : cmp t.a t.b <;> cases h' : cmp (t.p - 1) (t.q - 1) <;> simp [iter, up, down, h, h']

theorem getD_left {i : Nat} (hi : i < 4) :
    (run0 lt xs ++ run1 lt xs).getD i default = (run0 lt xs).getD i default := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < (run0 lt xs).length from hi)]

theorem getD_right (i : Nat) :
    (run0 lt xs ++ run1 lt xs).getD (4 + i) default = (run1 lt xs).getD i default := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (show (run0 lt xs).length ≤ 4 + i by simp [run4_length])]
  simp [run4_length]

end

/-- `x + a - b + 16`, in numbers. -/
theorem sub_add16 (x : BitVec 64) {a b : Nat} (h : b ≤ a + 16) :
    x + BitVec.ofNat 64 a - BitVec.ofNat 64 b + 16#64 = x + BitVec.ofNat 64 (a + 16 - b) := by
  have e : x + BitVec.ofNat 64 a - BitVec.ofNat 64 b + 16#64 = x + (BitVec.ofNat 64 a + 16#64) - BitVec.ofNat 64 b := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [e, show (16#64) = BitVec.ofNat 64 16 from rfl, ofNat_add2, add_sub_ofNat _ h]

theorem limOk_m {j : Nat} (hj : j ≤ 7) :
    LimOk 1 2 ([(0, 0, 40)] ++ (frW ++ [(1, 16 * j, 16 * j + 16), (1, 16 * (7 - j), 16 * (7 - j) + 16)])) := by
  intro q hq
  simp only [frW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact .inl ⟨rfl, Nat.le_refl _⟩ | exact .inr ⟨.inl rfl, by dsimp only; omega⟩

theorem LimOk.of_append {iD iC : Nat} {l1 l2 : List (Nat × Nat × Nat)} (h : LimOk iD iC (l1 ++ l2)) :
    LimOk iD iC l2 := fun q hq => h q (List.mem_append_right _ hq)

/-- A merge step's writes miss the scratch (region 2). -/
theorem limC_m {j : Nat} (hj : j ≤ 7) : ∀ q ∈ frW ++ [(1, 16 * j, 16 * j + 16), (1, 16 * (7 - j), 16 * (7 - j) + 16)],
    (q.1 = 0 ∧ q.2.2 ≤ 40) ∨ (q.1 = 1 ∧ q.2.2 ≤ 128) ∨ (q.1 = 2 ∧ (128 ≤ q.2.1 ∨ q.2.2 ≤ 0)) := by
  intro q hq
  simp only [frW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact .inl ⟨rfl, Nat.le_refl _⟩
  · exact .inr (.inl ⟨rfl, show 16 * j + 16 ≤ 128 by omega⟩)
  · exact .inr (.inl ⟨rfl, show 16 * (7 - j) + 16 ≤ 128 by omega⟩)

/-- A merge step's writes miss `dst`'s bytes `[lo, hi)` (region 1) away from elements `j` and `7 - j`. -/
theorem limD_m {j lo hi : Nat} (h1 : hi ≤ 16 * j ∨ 16 * j + 16 ≤ lo)
    (h2 : hi ≤ 16 * (7 - j) ∨ 16 * (7 - j) + 16 ≤ lo) :
    ∀ q ∈ frW ++ [(1, 16 * j, 16 * j + 16), (1, 16 * (7 - j), 16 * (7 - j) + 16)],
      (q.1 = 0 ∧ q.2.2 ≤ 40) ∨ (q.1 = 2 ∧ q.2.2 ≤ 128) ∨ (q.1 = 1 ∧ (hi ≤ q.2.1 ∨ q.2.2 ≤ lo)) := by
  intro q hq
  simp only [frW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact .inl ⟨rfl, Nat.le_refl _⟩
  · exact .inr (.inr ⟨rfl, h1⟩)
  · exact .inr (.inr ⟨rfl, h2⟩)

theorem not_toNat_add (c : Bool) : (!c).toNat + c.toNat = 1 := by cases c <;> rfl

/-- The merge's facts at `cm j`, in numbers. -/
structure MAt (lt : Nat × Nat → Nat × Nat → Bool) (xs : List (Nat × Nat)) (j : Nat) (E : Env) (C : BitVec 64) : Prop where
  a : E.base 3 = C + BitVec.ofNat 64 (16 * (stAt (cmpM lt xs) j).a)
  b : E.base 4 = C + BitVec.ofNat 64 (16 * (4 + (stAt (cmpM lt xs) j).b))
  p : E.base 5 = C + BitVec.ofNat 64 (16 * ((stAt (cmpM lt xs) j).p - 1))
  q : E.base 6 = C + BitVec.ofNat 64 (16 * (3 + (stAt (cmpM lt xs) j).q))
  f : mF lt E = cmpM lt xs (stAt (cmpM lt xs) j).a (stAt (cmpM lt xs) j).b
  bk : mB lt E = cmpM lt xs ((stAt (cmpM lt xs) j).p - 1) ((stAt (cmpM lt xs) j).q - 1)
  rf : elAt E 3 0 = (run0 lt xs).getD (stAt (cmpM lt xs) j).a default
  rr : elAt E 4 0 = (run1 lt xs).getD (stAt (cmpM lt xs) j).b default
  rlb : elAt E 5 0 = (run0 lt xs).getD ((stAt (cmpM lt xs) j).p - 1) default
  rrb : elAt E 6 0 = (run1 lt xs).getD ((stAt (cmpM lt xs) j).q - 1) default


/-! ## The merge's pointers -/

/-- A pointer to element `t` of the scratch. -/
theorem el_at [Kraken.Labels] {E : Env} {r t : Nat} {b C : BitVec 64} {L : List (Nat × Nat)}
    (hr : E.regions[r]? = some (b, 16)) (hb : b = C + BitVec.ofNat 64 (16 * t))
    (hs : ElemsAt PairAt 16 E.mem0 C L) (ht : t < L.length) : elAt E r 0 = L.getD t default :=
  elAt_eq hr (by rw [add_ofNat_zero, hb]; exact pair_of hs ht)

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData} {k : Nat}
  {s : Shape} {W : Walks s} (M : Sem W)

omit [Host] in
/-- `cm`'s cut data. -/
theorem cm_rs (j : Nat) : (cm s j).rs = rsM := rfl
omit [Host] in
theorem cm_ro (j : Nat) : (cm s j).ro = [2, 3, 4, 5, 6] := rfl

/-- **The merge's four element regions** are fresh: each an element of the scratch. -/
theorem fresh_m (hl : Lay m0) {j : Nat} {g' : Nat → BitVec 64} {d' : MachineData} (hf : Fixed m0 40 g')
    (hmap : Mapped d'.dmem (reg m0 .rdx) 128)
    (hg : ∀ r, 26 ≤ r → r ≤ 29 → ∃ t < 8, g' r = reg m0 .rdx + BitVec.ofNat 64 (16 * t)) :
    Fresh2 m0 d' NoOut (cm s j) g' 3 := by
  intro r hr bb n hb
  have hR := regions_rsM (k := 0) hf (cm_rs (s := s) j) d'
  change ((cm s j).envAt 0 g' d').regions[r]? = some (bb, n) at hb
  have f40 := hl.f40
  have := hl.f
  have hc := hl.c
  have hfc := hl.fc
  have hdc := hl.dc
  unfold Apart at hfc hdc
  -- the region's base, an element of the scratch
  have key : n = 16 ∧ ∃ t < 8, bb = reg m0 .rdx + BitVec.ofNat 64 (16 * t) := by
    rw [hR] at hb
    match r, hr, hb with
    | 3, _, hb => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm; exact ⟨rfl, hg 26 le_rfl (by omega)⟩
    | 4, _, hb => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm; exact ⟨rfl, hg 27 (by omega) (by omega)⟩
    | 5, _, hb => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm; exact ⟨rfl, hg 28 (by omega) (by omega)⟩
    | 6, _, hb => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm; exact ⟨rfl, hg 29 (by omega) le_rfl⟩
    | r + 7, _, hb => simp at hb
  obtain ⟨rfl, t, ht, rfl⟩ := key
  have hro : r ∈ (cm s j).ro := by
    rw [hR] at hb
    rw [cm_ro]
    match r, hr, hb with
    | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ => simp
    | r + 7, _, hb => simp at hb
  have tt : ∀ i < 16, (reg m0 .rdx + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 i).toNat =
      (reg m0 .rdx).toNat + (16 * t + i) := fun i hi => by rw [addr_add, add_toNat hl.c (by omega)]
  have t0 : (reg m0 .rdx + BitVec.ofNat 64 (16 * t)).toNat = (reg m0 .rdx).toNat + 16 * t :=
    add_toNat hl.c (by omega)
  refine ⟨fun i hi => by rw [addr_add]; exact hmap _ (by omega), by unfold NoWrap; omega,
    fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ i _ h => h, fun h => by cases h⟩
  have hr2 : r2 ∉ (cm s j).ro := hro2.resolve_left (not_not.mpr hro)
  change ((cm s j).envAt 0 g' d').regions[r2]? = some (b2, n2) at hb2
  rw [hR] at hb2
  rw [cm_ro] at hr2
  unfold Apart
  match r2, hb2, hr2 with
  | 0, hb2, _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    rw [t0]; omega
  | 1, hb2, _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    rw [t0]; omega
  | 2, _, h | 3, _, h | 4, _, h | 5, _, h | 6, _, h => exact absurd (by simp) h
  | r2 + 7, hb2, _ => simp at hb2

/-- **Into a merge cut**: its first three regions `A`'s, the four elements fresh, the leaf's writes in the frame,
`dst` (region `iD` of `A`) and the scratch (`iC`). -/
theorem next_m {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hpre : Sort8Pre rt S σ PairAt 16 xs m0) (hS : 40 ≤ S)
    (hA : At2 k m0 40 NoOut (Wr m0) A P g st) {iD iC : Nat}
    (h0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48))
    (hD : (A.envAt k g st.data).regions[iD]? = some (reg m0 .rsi, 128))
    (hC : (A.envAt k g st.data).regions[iC]? = some (reg m0 .rdx, 128))
    (hm : Match (A.envAt k g st.data) Sy st'.data) {j : Nat} (hpc : st'.pc = Host.addrOf (k + (cm s j).i))
    {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σ' A (cm s j) 3 Sy lim = true)
    {dA : List (Nat × Nat × Nat)} (hdA : A.dirty = dA) (hlim : LimOk iD iC (dA ++ lim))
    (hal : ∀ q ∈ (cm s j).aliases, q.1.eval ((cm s j).envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      ((cm s j).envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hg : ∀ r, 26 ≤ r → r ≤ 29 → ∃ t < 8, gOf σ' (A.envAt k g st.data) r = reg m0 .rdx + BitVec.ofNat 64 (16 * t))
    (hP : P' (gOf σ' (A.envAt k g st.data)) st'.data) :
    At2 k m0 40 NoOut (Wr m0) (cm s j) P' (gOf σ' (A.envAt k g st.data)) st' := by
  have hl := lay_of hpre hS
  have hf := fixed_of_edge (k := k) hA.fixed hok st.data
  have hR' := regions_rsM (k := k) hf (cm_rs (s := s) j) st'.data
  have hmap : Mapped st'.data.dmem (reg m0 .rdx) 128 := fun i hi =>
    (hA.kept.trans (hm.kept_ro hA.wf)) _ (hpre.2.2.2.2.1 i hi)
  refine hA.nextF hm hpc hok (fresh_m hl hf hmap hg) hal (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => (cov (g := gOf σ' (A.envAt k g st.data)) hl (hdA ▸ hlim) h0 hD hC h).elim
      (fun hf => .inl (fr_dirty hl (by rw [hR']; rfl) hf)) .inr) .inr) hP


end

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData} {k : Nat}
  {s : Shape} {W : Walks s} (M : Sem W)

/-- **At a merge cut**: its regions, and the elements its four pointers read. -/
theorem m_at {j : Nat} (hj : j < 4) {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed m0 40 g)
    (hP : PM M.lt rt σ xs m0 j g d) :
    ((cm s j).envAt k g d).regions = [(rspOf m0 - BitVec.ofNat 64 40, 48), (reg m0 .rsi, 128), (reg m0 .rdx, 128),
      (g 26, 16), (g 27, 16), (g 28, 16), (g 29, 16)] ∧ MAt M.lt xs j ((cm s j).envAt k g d) (reg m0 .rdx) := by
  have hR := regions_rsM (k := k) hf (cm_rs (s := s) j) d
  obtain ⟨-, hscr, h26, h27, h28, h29, -⟩ := hP
  have hi := stAt_inv (cmpM M.lt xs) j (by omega)
  have hr := reads_lt (cmp := cmpM M.lt xs) hj
  let E := (cm s j).envAt k g d
  have r3 : E.regions[3]? = some (g 26, 16) := by rw [hR]; rfl
  have r4 : E.regions[4]? = some (g 27, 16) := by rw [hR]; rfl
  have r5 : E.regions[5]? = some (g 28, 16) := by rw [hR]; rfl
  have r6 : E.regions[6]? = some (g 29, 16) := by rw [hR]; rfl
  have hlen : (run0 M.lt xs ++ run1 M.lt xs).length = 8 := rfl
  have e3 := el_at r3 h26 hscr (by omega)
  have e4 := el_at r4 h27 hscr (by omega)
  have e5 := el_at r5 h28 hscr (by omega)
  have e6 := el_at r6 h29 hscr (by omega)
  rw [getD_left _ _ hr.1] at e3
  rw [getD_right] at e4
  rw [getD_left _ _ hr.2.2.1] at e5
  rw [show 3 + (stAt (cmpM M.lt xs) j).q = 4 + ((stAt (cmpM M.lt xs) j).q - 1) by omega, getD_right] at e6
  refine ⟨hR, (Env.base_eq r3).trans h26, (Env.base_eq r4).trans h27, (Env.base_eq r5).trans h28,
    (Env.base_eq r6).trans h29, ?_, ?_, e3, e4, e5, e6⟩
  · show M.lt (elAt E 4 0) (elAt E 3 0) = _; rw [e3, e4]; rfl
  · show M.lt (elAt E 6 0) (elAt E 5 0) = _; rw [e5, e6]; rfl


omit [Host] in
/-- The numbers `Lay` gives, for `omega`. -/
theorem Lay.nums {m0 : MachineData} (h : Lay m0) :
    (rspOf m0 - BitVec.ofNat 64 40).toNat = (rspOf m0).toNat - 40 ∧ 40 ≤ (rspOf m0).toNat ∧
      (reg m0 .rsi).toNat + 128 ≤ 2 ^ 64 ∧ (reg m0 .rdx).toNat + 128 ≤ 2 ^ 64 ∧
      ((reg m0 .rsi).toNat + 128 ≤ (reg m0 .rdx).toNat ∨ (reg m0 .rdx).toNat + 128 ≤ (reg m0 .rsi).toNat) ∧
      ((rspOf m0 - BitVec.ofNat 64 40).toNat + 48 ≤ (reg m0 .rsi).toNat ∨
        (reg m0 .rsi).toNat + 128 ≤ (rspOf m0 - BitVec.ofNat 64 40).toNat) ∧
      ((rspOf m0 - BitVec.ofNat 64 40).toNat + 48 ≤ (reg m0 .rdx).toNat ∨
        (reg m0 .rdx).toNat + 128 ≤ (rspOf m0 - BitVec.ofNat 64 40).toNat) :=
  ⟨h.f40, h.f, h.d, h.c, h.dc, h.fd, h.fc⟩

include M in
/-- **The second group's run** written to the scratch's last four, and the merge's first step from each end: from
`b2` to `cm 1`. -/
theorem b2_step (hp : Placed W.code k) (hpre : Sort8Pre rt S σ PairAt 16 xs m0) (hS : 40 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ g d, P g d → PB M.lt rt σ xs 4 g d ∧ ElemsAt PairAt 16 d.dmem (reg m0 .rdx) (run0 M.lt xs))
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 40 NoOut (Wr m0) (b2 s) P g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 40 NoOut (Wr m0) (cm s 1) (PM M.lt rt σ xs m0 1) g' st') st := by
  have hl := lay_of hpre hS
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hl.nums
  obtain ⟨⟨⟨hdf, hinv⟩, h22, h23, h24, h25⟩, hscr⟩ := hP _ _ hA.p
  have hv := rdV (k := k) (c := b2 s) hpre hA.fixed rfl (v_at hpre hS hA rfl (dA := [(0, 0, 40)]) rfl (by decide))
  have hR := regions_rs0 (k := k) hA.fixed (c := b2 s) rfl st.data
  have hC : ((b2 s).envAt k g st.data).regions[3]? = some (reg m0 .rdx, 128) := by rw [hR]; rfl
  have hD : ((b2 s).envAt k g st.data).regions[2]? = some (reg m0 .rsi, 128) := by rw [hR]; rfl
  have h0 : ((b2 s).envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48) := by rw [hR]; rfl
  obtain ⟨bmin, bmax, -, -⟩ := picks_lt M.lt (grp xs 4)
  have l0 : elAt ((b2 s).envAt k g st.data) 3 0 = (run0 M.lt xs).getD 0 default :=
    elAt_eq hC (pair_of hscr (i := 0) (show 0 < 4 by decide))
  have l3 : elAt ((b2 s).envAt k g st.data) 3 48 = (run0 M.lt xs).getD 3 default :=
    elAt_eq hC (pair_of hscr (i := 3) (show 3 < 4 by decide))
  have r0 : elAt ((b2 s).envAt k g st.data) 1 (g 22).toNat = (run1 M.lt xs).getD 0 default := by
    rw [h22, toNat_ofNat_lt (by omega), hv _ (by omega)]; rfl
  have r3 : elAt ((b2 s).envAt k g st.data) 1 (g 23).toNat = (run1 M.lt xs).getD 3 default := by
    rw [h23, toNat_ofNat_lt (by omega), hv _ (by omega)]; rfl
  have ef : m0f M.lt ((b2 s).envAt k g st.data) = cmpM M.lt xs 0 0 := by
    show M.lt (elAt _ 1 (g 22).toNat) _ = _; rw [r0, l0]; rfl
  have eb : m0b M.lt ((b2 s).envAt k g st.data) = cmpM M.lt xs 3 3 := by
    show M.lt (elAt _ 1 (g 23).toNat) _ = _; rw [r3, l3]; rfl
  obtain ⟨g26, g27, g28, g29⟩ := M.sigM1 ((b2 s).envAt k g st.data)
  have hb3 : ((b2 s).envAt k g st.data).base 3 = reg m0 .rdx := Env.base_eq hC
  obtain ⟨ia, ib, ip, iq⟩ := iter_eq (cmpM M.lt xs) St.init
  simp only [St.init, Nat.zero_add, show 4 - 1 = 3 from rfl] at ia ib ip iq
  have s1 : stAt (cmpM M.lt xs) 1 = iter (cmpM M.lt xs) ⟨0, 0, 4, 4⟩ := rfl
  have c1 := Bool.toNat_le (cmpM M.lt xs 0 0)
  have c2 := Bool.toNat_le (cmpM M.lt xs 3 3)
  have c3 := Bool.toNat_le (!cmpM M.lt xs 0 0)
  have c4 := Bool.toNat_le (!cmpM M.lt xs 3 3)
  have p26 : gOf W.σM1 ((b2 s).envAt k g st.data) 26 =
      reg m0 .rdx + BitVec.ofNat 64 (16 * (stAt (cmpM M.lt xs) 1).a) := by
    rw [g26, hb3, ef, s1, ia]
  have p27 : gOf W.σM1 ((b2 s).envAt k g st.data) 27 =
      reg m0 .rdx + BitVec.ofNat 64 (16 * (4 + (stAt (cmpM M.lt xs) 1).b)) := by
    rw [g27, hb3, ef, s1, ib]; congr 2; omega
  have p28 : gOf W.σM1 ((b2 s).envAt k g st.data) 28 =
      reg m0 .rdx + BitVec.ofNat 64 (16 * ((stAt (cmpM M.lt xs) 1).p - 1)) := by
    rw [g28, hb3, eb, add_sub_ofNat _ (by omega), s1, ip]; congr 2; omega
  have p29 : gOf W.σM1 ((b2 s).envAt k g st.data) 29 =
      reg m0 .rdx + BitVec.ofNat 64 (16 * (3 + (stAt (cmpM M.lt xs) 1).q)) := by
    rw [g29, hb3, eb, add_sub_ofNat _ (by omega), s1, iq]; congr 2; omega
  have hi1 := stAt_inv (cmpM M.lt xs) 1 (by decide)
  refine edge_go hp hA W.wB2 fun st' hm hpc => ⟨_, next_m hpre hS hA h0 hD hC hm hpc W.wB2.2
    (dA := [(0, 0, 40)]) rfl (by decide) (M.alM1 g st.data st'.data _ _) (fun r h1 h2 => ?_)
    ⟨⟨(Coarsen.df_leaf hm).trans hdf, inv_leaf (iD := 2) (iC := 3) hpre hS rfl hA.wf hm (ww_of W.wB2.2)
      (by decide) h0 hD hC hinv⟩, ?_, p26, p27, p28, p29, ?_⟩⟩
  · rcases (by omega : r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29) with rfl | rfl | rfl | rfl
    · exact ⟨_, by omega, p26⟩
    · exact ⟨_, by omega, p27⟩
    · exact ⟨_, by omega, p28⟩
    · exact ⟨_, by omega, p29⟩
  · obtain ⟨w0, w1, w2, w3⟩ := copy_run hm M.runB2 (o := 64) hC (by decide) hv (i0 := 4) (by decide)
      h22 h23 h24 h25
    refine elems_of fun i hi => ?_
    by_cases hi4 : i < 4
    · rw [getD_left _ _ hi4]
      refine keep_pair rfl hA.wf hm (ww_of W.wB2.2) (pair_of hscr hi4) fun t ht => ?_
      rw [addr_add]
      refine far_in h0 hC hD n4 hl.fc (by unfold Apart; omega) (lo := 16 * i) (hi := 16 * i + 16) (by omega) (fun q hq => ?_) _
        (by omega) (by omega)
      simp only [frW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp
      omega
    · obtain ⟨t, rfl⟩ : ∃ t, i = 4 + t := ⟨i - 4, by omega⟩
      rw [getD_right]
      have hi8 : 4 + t < 8 := hi
      match t, hi8 with
      | 0, _ => exact w0
      | 1, _ => exact w1
      | 2, _ => exact w2
      | 3, _ => exact w3
      | t + 4, h => omega
  · intro i hi
    obtain rfl : i = 0 := by omega
    obtain ⟨u0, u7⟩ := M.copyM1
    refine ⟨copy_pair hm u0 hD (o := 0) (by decide) ?_, copy_pair hm u7 hD (o := 112) (by decide) ?_⟩
    · show elAt _ (if m0f M.lt ((b2 s).envAt k g st.data) then (1, (g 22).toNat) else (3, 0)).1
        (if m0f M.lt ((b2 s).envAt k g st.data) then (1, (g 22).toNat) else (3, 0)).2 = _
      rw [out_up _ _ (by decide : 0 < 4), tag_up, ef]
      simp only [stAt, St.init]
      by_cases hc : cmpM M.lt xs 0 0 = true
      · simp only [hc, ↓reduceIte]; exact r0
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact l0
    · show elAt _ (if m0b M.lt ((b2 s).envAt k g st.data) then (3, 48) else (1, (g 23).toNat)).1
        (if m0b M.lt ((b2 s).envAt k g st.data) then (3, 48) else (1, (g 23).toNat)).2 = _
      rw [out_down _ _ (by decide : 0 < 4), tag_down, eb]
      simp only [stAt, St.init]
      by_cases hc : cmpM M.lt xs 3 3 = true
      · simp only [hc, ↓reduceIte]; exact l3
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact r3


include M in
/-- **A step from each end** after the first: from `cm j` to `cm (j + 1)`, writing `dst`'s elements `j` and
`7 - j`. -/
theorem m_step (hp : Placed W.code k) (hpre : Sort8Pre rt S σ PairAt 16 xs m0) (hS : 40 ≤ S) {j : Nat}
    (hj : j < 3) {σ' : List (Nat × Sym)} {S0 : SState}
    (hE : Edge W.code W.jt (cuts s) σ' (cm s j) (cm s (j + 1)) 3
      [(1, 16 * j, 16 * j + 16), (1, 16 * (7 - j), 16 * (7 - j) + 16)] S0)
    (hsig : ∀ [Kraken.Labels] (E : Env), SigM M.lt σ' E)
    (hcp : UpW M.lt S0 (16 * j) ∧ DownW M.lt S0 (16 * (7 - j)))
    (hal : ∀ [Kraken.Labels] (g : Nat → BitVec 64) (d d' : MachineData) (ret ret' : BitVec 64),
      AlHyp (cm s j) ((cm s j).toCut.env g d ret) →
      AlIn (cm s (j + 1)) ((cm s (j + 1)).toCut.env (gOf σ' ((cm s j).toCut.env g d ret)) d' ret'))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 40 NoOut (Wr m0) (cm s j) (PM M.lt rt σ xs m0 j) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 40 NoOut (Wr m0) (cm s (j + 1)) (PM M.lt rt σ xs m0 (j + 1)) g' st') st := by
  have hl := lay_of hpre hS
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hl.nums
  obtain ⟨hR, ma⟩ := m_at M (k := k) (s := s) (by omega) hA.fixed hA.p
  obtain ⟨⟨hdf, hinv⟩, hscr, -, -, -, -, hdst⟩ := hA.p
  have h0 : ((cm s j).envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48) := by rw [hR]; rfl
  have hD : ((cm s j).envAt k g st.data).regions[1]? = some (reg m0 .rsi, 128) := by rw [hR]; rfl
  have hC : ((cm s j).envAt k g st.data).regions[2]? = some (reg m0 .rdx, 128) := by rw [hR]; rfl
  have hDC : Apart (reg m0 .rsi) 128 (reg m0 .rdx) 128 := hl.dc
  have hCD : Apart (reg m0 .rdx) 128 (reg m0 .rsi) 128 := by unfold Apart; omega
  obtain ⟨ia, ib, ip, iq⟩ := iter_eq (cmpM M.lt xs) (stAt (cmpM M.lt xs) j)
  have hi := stAt_inv (cmpM M.lt xs) j (by omega)
  have hi1 := stAt_inv (cmpM M.lt xs) (j + 1) (by omega)
  have sj : stAt (cmpM M.lt xs) (j + 1) = iter (cmpM M.lt xs) (stAt (cmpM M.lt xs) j) := rfl
  have hi2 := hi1
  rw [sj, ia, ib, ip, iq] at hi2
  have ef := not_toNat_add (cmpM M.lt xs (stAt (cmpM M.lt xs) j).a (stAt (cmpM M.lt xs) j).b)
  have eb := not_toNat_add (cmpM M.lt xs ((stAt (cmpM M.lt xs) j).p - 1) ((stAt (cmpM M.lt xs) j).q - 1))
  obtain ⟨g26, g27, g28, g29⟩ := hsig ((cm s j).envAt k g st.data)
  have p26 : gOf σ' ((cm s j).envAt k g st.data) 26 =
      reg m0 .rdx + BitVec.ofNat 64 (16 * (stAt (cmpM M.lt xs) (j + 1)).a) := by
    rw [g26, nL, ma.a, ma.f, addr_add, sj, ia]; congr 2; omega
  have p27 : gOf σ' ((cm s j).envAt k g st.data) 27 =
      reg m0 .rdx + BitVec.ofNat 64 (16 * (4 + (stAt (cmpM M.lt xs) (j + 1)).b)) := by
    rw [g27, nR, ma.b, ma.f, addr_add, sj, ib]; congr 2; omega
  have p28 : gOf σ' ((cm s j).envAt k g st.data) 28 =
      reg m0 .rdx + BitVec.ofNat 64 (16 * ((stAt (cmpM M.lt xs) (j + 1)).p - 1)) := by
    rw [g28, nLR, ma.p, ma.bk, add_sub_ofNat _ (by omega), sj, ip]; congr 2; omega
  have p29 : gOf σ' ((cm s j).envAt k g st.data) 29 =
      reg m0 .rdx + BitVec.ofNat 64 (16 * (3 + (stAt (cmpM M.lt xs) (j + 1)).q)) := by
    rw [g29, nRR, ma.q, ma.bk, add_sub_ofNat _ (by omega), sj, iq]; congr 2; omega
  have hlen : (run0 M.lt xs ++ run1 M.lt xs).length = 8 := rfl
  refine edge_go hp hA hE fun st' hm hpc => ⟨_, next_m hpre hS hA h0 hD hC hm hpc hE.2
    (dA := [(0, 0, 40)]) rfl (limOk_m (by omega)) (hal g st.data st'.data _ _ hA.m.aliases) (fun r h1 h2 => ?_)
    ⟨⟨(Coarsen.df_leaf hm).trans hdf, inv_leaf (iD := 1) (iC := 2) hpre hS rfl hA.wf hm (ww_of hE.2)
      (limOk_m (j := j) (by omega)).of_append h0 hD hC hinv⟩, ?_, p26, p27, p28, p29, ?_⟩⟩
  · rcases (by omega : r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29) with rfl | rfl | rfl | rfl
    · exact ⟨_, by omega, p26⟩
    · exact ⟨_, by omega, p27⟩
    · exact ⟨_, by omega, p28⟩
    · exact ⟨_, by omega, p29⟩
  · exact elems_keep rfl hA.wf hm (ww_of hE.2) hscr fun i hi =>
      far_in h0 hC hD n4 n7 hCD (lo := 0) (hi := 128) (Nat.le_refl _) (limC_m (by omega)) i (Nat.zero_le _)
        (by omega)
  · intro i hij
    have far : ∀ i', i' < 8 → i' ≠ j → i' ≠ 7 - j → ∀ t < 16,
        ¬InLim ((cm s j).envAt k g st.data) (frW ++ [(1, 16 * j, 16 * j + 16), (1, 16 * (7 - j), 16 * (7 - j) + 16)])
          (reg m0 .rsi + BitVec.ofNat 64 (16 * i') + BitVec.ofNat 64 t) := fun i' h8 h1 h2 t ht => by
      rw [addr_add]
      exact far_in h0 hD hC n3 n6 hDC (lo := 16 * i') (hi := 16 * i' + 16) (by omega)
        (limD_m (by omega) (by omega)) _ (by omega) (by omega)
    by_cases hlt : i < j
    · obtain ⟨d1, d2⟩ := hdst i hlt
      exact ⟨keep_pair rfl hA.wf hm (ww_of hE.2) d1 (far i (by omega) (by omega) (by omega)),
        keep_pair rfl hA.wf hm (ww_of hE.2) d2 (far (7 - i) (by omega) (by omega) (by omega))⟩
    · obtain rfl : i = j := by omega
      refine ⟨copy_pair hm hcp.1 hD (o := 16 * i) (by omega) ?_, copy_pair hm hcp.2 hD (o := 16 * (7 - i)) (by omega) ?_⟩
      · show elAt _ (if mF M.lt ((cm s i).envAt k g st.data) then (4, 0) else (3, 0)).1
          (if mF M.lt ((cm s i).envAt k g st.data) then (4, 0) else (3, 0)).2 = _
        rw [out_up _ _ (by omega : i < 4), tag_up, ma.f]
        by_cases hc : cmpM M.lt xs (stAt (cmpM M.lt xs) i).a (stAt (cmpM M.lt xs) i).b = true
        · simp only [hc, ↓reduceIte]; exact ma.rr
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ma.rf
      · show elAt _ (if mB M.lt ((cm s i).envAt k g st.data) then (5, 0) else (6, 0)).1
          (if mB M.lt ((cm s i).envAt k g st.data) then (5, 0) else (6, 0)).2 = _
        rw [out_down _ _ (by omega : i < 4), tag_down, ma.bk]
        by_cases hc : cmpM M.lt xs ((stAt (cmpM M.lt xs) i).p - 1) ((stAt (cmpM M.lt xs) i).q - 1) = true
        · simp only [hc, ↓reduceIte]; exact ma.rlb
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ma.rrb


/-- Where a run of `sort8_stable` ends: its return with `Sort8Post`, or a stop entry. -/
def Done (rt : Runtime) (S : Nat) (σ : RtState) (xs : List (Nat × Nat)) (Le : Nat × Nat → Nat × Nat → Prop)
    (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Sort8Post rt S σ PairAt 16 Le xs m0 st.data) ∨ AtStop st

include M in
/-- **The last step from each end, the ends' check and the return**: from `cm 3`, `dst` holds `sort8M`; the ends
meet (`sort8_sorted`), so the panic leaves are refuted. -/
theorem x_step (hp : Placed W.code k) (hpre : Sort8Pre rt S σ PairAt 16 xs m0) (hS : 40 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 40 NoOut (Wr m0) (cm s 3) (PM M.lt rt σ xs m0 3) g st) :
    Eventually (step1 Host.exe) (Done rt S σ xs M.Le m0) st := by
  have hl := lay_of hpre hS
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hl.nums
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hR, ma⟩ := m_at M (k := k) (s := s) (by decide : 3 < 4) hA.fixed hA.p
  obtain ⟨⟨hdf, hinv⟩, -, -, -, -, -, hdst⟩ := hA.p
  have h0 : ((cm s 3).envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48) := by rw [hR]; rfl
  have hD : ((cm s 3).envAt k g st.data).regions[1]? = some (reg m0 .rsi, 128) := by rw [hR]; rfl
  have hC : ((cm s 3).envAt k g st.data).regions[2]? = some (reg m0 .rdx, 128) := by rw [hR]; rfl
  have hDC : Apart (reg m0 .rsi) 128 (reg m0 .rdx) 128 := hl.dc
  have hlen : xs.length = 8 := hpre.2.1
  obtain ⟨hperm, hsort, hmet⟩ := sort8_sorted M.hlt hlen
  rw [runs_eq] at hmet
  -- the merge's ends meet
  have hmetE : MetE M.lt ((cm s 3).envAt k g st.data) := by
    obtain ⟨ma4, mb4⟩ := hmet
    obtain ⟨ia, ib, ip, iq⟩ := iter_eq (cmpM M.lt xs) (stAt (cmpM M.lt xs) 3)
    have s4 : stAt (cmpM M.lt xs) 4 = iter (cmpM M.lt xs) (stAt (cmpM M.lt xs) 3) := rfl
    rw [s4, ia, ip] at ma4
    rw [s4, ib, iq] at mb4
    have hi := stAt_inv (cmpM M.lt xs) 3 (by decide)
    have ef := not_toNat_add (cmpM M.lt xs (stAt (cmpM M.lt xs) 3).a (stAt (cmpM M.lt xs) 3).b)
    have eb := not_toNat_add (cmpM M.lt xs ((stAt (cmpM M.lt xs) 3).p - 1) ((stAt (cmpM M.lt xs) 3).q - 1))
    refine ⟨?_, ?_⟩
    · rw [nL, nLR, ma.a, ma.f, ma.p, ma.bk, addr_add, sub_add16 _ (by omega)]; congr 2; omega
    · rw [nR, nRR, ma.b, ma.f, ma.q, ma.bk, addr_add, sub_add16 _ (by omega)]; congr 2; omega
  obtain ⟨lv, hw, hlast⟩ := M.last
  refine At2.walk hp hA hw (allOf_of_forall fun lf h => ?_) (allOf_of_forall fun lf h => ?_)
  · rcases hlast lf h with ⟨hst, -⟩ | ⟨hst, -⟩ <;> rw [hst] <;> trivial
  rintro st' ⟨hm, hc, hpc⟩
  rcases hlast lf h with ⟨hst, hex, hup, hdown⟩ | ⟨hst, hpanic⟩
  swap
  · exact absurd hmetE (hpanic g st.data _ hA.m.aliases hc)
  rw [hst] at hpc
  have hww : writesWithin lf.S (frW ++ [(1, 48, 80)]) = true := by
    have h := hex
    simp only [exitOk, Bool.and_eq_true] at h
    exact h.2
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hex
  have hlim : LimOk 1 2 ((cm s 3).dirty ++ (frW ++ [(1, 48, 80)])) :=
    (by decide : LimOk 1 2 ([(0, 0, 40)] ++ (frW ++ [(1, 48, 80)])))
  have far : ∀ i', i' < 8 → i' ≠ 3 → i' ≠ 4 → ∀ t < 16,
      ¬InLim ((cm s 3).envAt k g st.data) (frW ++ [(1, 48, 80)])
        (reg m0 .rsi + BitVec.ofNat 64 (16 * i') + BitVec.ofNat 64 t) := fun i' h8 h1 h2 t ht => by
    rw [addr_add]
    refine far_in h0 hD hC n3 n6 hDC (lo := 16 * i') (hi := 16 * i' + 16) (by omega) (fun q hq => ?_) _
      (by omega) (by omega)
    simp only [frW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨rfl, Nat.le_refl _⟩
    · exact .inr (.inr ⟨rfl, show 16 * i' + 16 ≤ 48 ∨ 80 ≤ 16 * i' by omega⟩)
  have got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬(InLim ((cm s 3).envAt k g st.data) ((cm s 3).dirty ++
      (frW ++ [(1, 48, 80)])) (gotAddr l + BitVec.ofNat 64 i) ∨ Wr m0 g (gotAddr l + BitVec.ofNat 64 i) ∨
      NoOut (gotAddr l + BitVec.ofNat 64 i) ∨ Unm m0 (gotAddr l + BitVec.ofNat 64 i)) := by
    intro l hl' i hi h
    obtain ⟨-, -, -, -, -, ⟨hoff, -⟩, -⟩ := id hpre
    have gD := (hoff (reg m0 .rsi, 8 * 16) (by simp)).2.2 l hl' i hi
    have gC := (hoff (reg m0 .rdx, 8 * 16) (by simp)).2.2 l hl' i hi
    have gS := hpre.1.2.2.2.2.2 l hl' i hi
    rcases h with h | h | h | h
    · rcases cov (g := g) hl hlim h0 hD hC h with ⟨h1, h2⟩ | h | h
      · exact gS (frame_ok hpre hS h1 (by omega)).1
      · exact gD h
      · exact gC h
    · rcases h with h | h
      · exact gD h
      · exact gC h
    · exact h
    · have := (hpre.1.2.2.2.2.1.1 l hl').1.1 i hi
      unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  refine .done _ (.inl ⟨e1, e2, sort8M M.lt xs, ⟨⟨e3.1, fun p _ h => e3.2 p h⟩, inv_leaf (iD := 1) (iC := 2) hpre hS rfl hA.wf hm hww
    (by decide) h0 hD hC hinv, LiveApart.kept hpre.1.2.2.1 (hA.kept.trans (hm.kept_ro hA.wf)),
    e4.mono fun a h => ?_, fun a h => .inl h,
    GotSlots.frame hpre.1.2.2.2.2.1 fun l hl' i hi => e4 _ (got l hl' i hi), rfl, rfl⟩, ?_, hperm, hsort,
    (Coarsen.df_leaf hm).trans hdf⟩)
  · rcases h with h | h | h | h
    · rcases cov (g := g) hl hlim h0 hD hC h with ⟨h1, h2⟩ | h | h
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
        omega
      · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inr (.inl h))
    · exact h.elim
    · exact .inr (.inr (.inr h))
  · have hl8 : (sort8M M.lt xs).length = 8 := by rw [hperm.length_eq, hlen]
    refine elems_of fun i hi => ?_
    rw [hl8] at hi
    by_cases h3 : i = 3
    · subst h3
      refine copy_pair hm hup hD (o := 48) (by decide) ?_
      show elAt _ (if mF M.lt ((cm s 3).envAt k g st.data) then (4, 0) else (3, 0)).1
        (if mF M.lt ((cm s 3).envAt k g st.data) then (4, 0) else (3, 0)).2 = _
      rw [out_up _ _ (by decide : 3 < 4), tag_up, ma.f]
      by_cases hc : cmpM M.lt xs (stAt (cmpM M.lt xs) 3).a (stAt (cmpM M.lt xs) 3).b = true
      · simp only [hc, ↓reduceIte]; exact ma.rr
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ma.rf
    by_cases h4 : i = 4
    · subst h4
      refine copy_pair hm hdown hD (o := 64) (by decide) ?_
      show elAt _ (if mB M.lt ((cm s 3).envAt k g st.data) then (5, 0) else (6, 0)).1
        (if mB M.lt ((cm s 3).envAt k g st.data) then (5, 0) else (6, 0)).2 = _
      rw [show (4 : Nat) = 7 - 3 from rfl, out_down _ _ (by decide : 3 < 4), tag_down, ma.bk]
      by_cases hc : cmpM M.lt xs ((stAt (cmpM M.lt xs) 3).p - 1) ((stAt (cmpM M.lt xs) 3).q - 1) = true
      · simp only [hc, ↓reduceIte]; exact ma.rlb
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ma.rrb
    by_cases hlo : i < 3
    · exact keep_pair rfl hA.wf hm hww (hdst i hlo).1 (far i (by omega) h3 h4)
    · have d2 := (hdst (7 - i) (by omega)).2
      rw [show 7 - (7 - i) = i by omega] at d2
      exact keep_pair rfl hA.wf hm hww d2 (far i (by omega) h3 h4)

include M in
/-- **A `sort8_stable` of the shape meets its contract**, with `40` bytes of stack. -/
theorem sort8_spec (hp : Placed W.code k) (hl : Kraken.label! W.l = Host.addrOf (k + 0)) (hS : 40 ≤ S) :
    Sort8Spec W.l rt S PairAt 16 M.Le := by
  intro σ xs m0 hpre
  rw [hl, Nat.add_zero]
  have hL := lay_of hpre hS
  refine Eventually.bind (e_step M hp hpre hS) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (ab_step M hp hpre hS (i0 := 0) (o := 0) rfl (by decide) W.wA1 M.sigB0 (X := fun _ => True)
    (fun _ _ h => ⟨h, trivial⟩) hA fun _ _ => trivial) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (b1_step M hp hpre hS (fun _ _ h => h.1) hA) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (ab_step M hp hpre hS (i0 := 4) (o := 64) rfl (by decide) W.wA2 M.sigB4
    (X := fun d => ElemsAt PairAt 16 d (reg m0 .rdx) (run0 M.lt xs)) (fun _ _ h => h) hA
    fun d' h => ElemsAt.of_eq pairAt_local hA.p.2 fun i hi => h _ (scr_not_fr hL (by
      have : (run0 M.lt xs).length = 4 := rfl
      omega))) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (b2_step M hp hpre hS (fun _ _ h => h) hA) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (m_step M hp hpre hS (j := 1) (by decide) W.wM1 M.sigM12 M.copyM12 M.alM12 hA)
    fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (m_step M hp hpre hS (j := 2) (by decide) W.wM2 M.sigM23 M.copyM23 M.alM23 hA)
    fun _ ⟨_, hA⟩ => ?_
  exact x_step M hp hpre hS hA

end

end

end ProverAsm.Bus.X64.Sort.Sort8K
