module

public import ProverAsm.Bus.X64.Sort.QsK.Lp

/-!
# The 16-byte quicksorts: the ancestor test

`an_step`: the pivot `cur[i]` against the ancestor pivot: at most it, the equal partition, the pivot then at most
every element of `cur` (the ancestor pivot is: the entry's, or the last of the done prefix); else the partition by
`is_less`. Either way to the partition's start for the pivot's place (`posOf i`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-- At a partition's start `pc s i0 r o`: the pivot `cur[i]` at `PosK r o i`; in the equal partition (`eq`) at most
every element of `cur`. -/
abbrev PPc [Kraken.Labels] (Le : T → T → Prop) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T)
    (m0 : MachineData) (eq : Bool) (r : Nat) (o : Int) : (Nat → BitVec 64) → MachineData → Prop :=
  Piv PairAt 16 Le rt S L σ xs m0 fun _ cur i => PosK r o i ∧ (eq = true → ∀ y ∈ cur, Le (cur.getD i default) y)

theorem edgeK_parts [Kraken.Labels] {A B : Cut2} {lf : Leaf} (h : edgeK A B lf = true) :
    edgeOk2 (σOf B lf.S) A B 1 lf.S (limOf A) = true ∧ sv (σOf B lf.S) 20 = .var 20 ∧
      sv (σOf B lf.S) 21 = .var 21 ∧ sv (σOf B lf.S) 22 = .var 22 ∧ sv (σOf B lf.S) 23 = .var 23 ∧
      sv (σOf B lf.S) 24 = .var 24 ∧ al29 B (σOf B lf.S) = true := by
  simp only [edgeK, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2.1.1.1.1, h.1.2.1.1.1.2, h.1.2.1.1.2, h.1.2.1.2, h.1.2.2, h.2⟩

theorem limOf_anC (s : Shape) (born : Bool) : limOf (anC s born) = [(0, 0, s.F)] := by
  simp [limOf, anC, rs0]

/-- A pair's words as two loads of a region based at its address. -/
theorem pair_loads [Kraken.Labels] {E : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hb : E.regions[r]? = some (b, n))
    {x : T} (h : PairAt E.mem0 b x) :
    ((E.load r 0 8).toNat, (E.load r 8 8).toNat) = x := by
  obtain ⟨h0, h8⟩ := h
  rw [Coarsen.load_usize hb (by simpa using h0), Coarsen.load_usize hb h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h0.1, Nat.mod_eq_of_lt h8.1]

section
variable [Host] {Le : T → T → Prop} {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T}
  {m0 : MachineData} {s : Shape} {g : Nat → BitVec 64} {st : MachineState}

/-- **The ancestor pivot's element** at the loop's state: the entry's, kept since; or the last of the done prefix.
Either is at most every element of `cur`. -/
theorem anc_elem (hpre : Pre Le rt S L σ xs m0) {σc : RtState} {d : MachineData}
    (hrt : RtNow 16 rt S σ xs m0 σc d) {pre cur : List T} (hloop : Loop PairAt 16 Le xs m0 g d pre cur)
    (h23 : g 23 ≠ 0) : ∃ p, PairAt d.dmem (g 23) p ∧ ∀ y ∈ cur, Le p y := by
  obtain ⟨hv, hperm, hdone, -, -, hanc⟩ := hloop
  rcases hanc with h0 | ⟨-, ha, -, p, hp, hle⟩ | ⟨hpre0, ha⟩
  · exact absurd h0 h23
  · refine ⟨p, pairAt_local _ _ _ _ hp fun t ht => ?_, hle⟩
    have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
    have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
    have hend := slice_end hpre.1.1
    obtain ⟨hr1, hpw⟩ := hpre.1.2.2.1 (by rw [← ha]; exact h23)
    obtain ⟨⟨hnw0, hap0⟩, hown, -⟩ := hr1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hnw : (reg m0 .rdx).toNat + 16 ≤ 2 ^ 64 := hnw0
    have hap : Apart (reg m0 .rdx) 16 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := hap0
    have happ : Apart (reg m0 .rdi) (16 * xs.length) (reg m0 .rdx) 16 := by simpa using hpw
    have hmap := pairAt_mapped _ _ _ hp
    unfold Apart at hap happ
    rw [rsp_sub hS0] at hap
    rw [ha] at hmap ⊢
    have et : (reg m0 .rdx + BitVec.ofNat 64 t).toNat = (reg m0 .rdx).toNat + t := toNat_add_ofNat _ _ (by omega)
    refine hrt.2.2.1 _ fun h => ?_
    rcases h with h | h | h | h
    · exact hown t ht h
    · unfold scratch at h
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, et] at h
      omega
    · rw [inRange_iff (by omega), et] at h
      omega
    · have := hmap t ht
      revert h this; cases m0.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 t) <;> simp
  · have hlen : 0 < pre.length := List.length_pos_iff.mpr hpre0
    have hx := hv (pre.length - 1) (by simp; omega)
    rw [List.getElem_append_left (by omega)] at hx
    refine ⟨_, by rw [ha]; exact hx, fun y hy => hdone.2 _ (List.getElem_mem _) y hy⟩

/-- **The ancestor test**: to the equal partition's start, the pivot at most every element, or the partition's. -/
theorem an_step (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S) (hp : Placed C.code k)
    {born : Bool} (hA : AtK s k S σ xs m0 (anC s born) (PAn PairAt 16 C.Le rt S L σ xs m0 born) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ eq i g', AtK s k S σ xs m0
      (pc s (if eq then s.iPe else s.iPl) (posOf i).1 (posOf i).2)
      (PPc C.Le rt S L σ xs m0 eq (posOf i).1 (posOf i).2) g' st' ∧ g' 21 = g 21) st := by
  obtain ⟨hdf, h33, hlim, σc, pre, cur, i, hrt, ⟨hv, hperm, hdone, e20, e21, hanc⟩, hi, e24, h23, -⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ : ∃ lv, run C.code C.jt (cuts s) (anC s born).i (anC s born).S = some lv ∧
      lv.all (anOk s (anC s born) C.anC) = true := by
    cases born
    exacts [C.wAn, C.wAnB]
  have hA0 : (anC s born).rs[0]? = some (17, s.F + 8) := rfl
  have hAd : ∀ q ∈ (anC s born).dirty, q = (0, 0, s.F) := fun q h => List.mem_singleton.mp h
  have hfr : ∀ q ∈ limOf (anC s born), q.1 = 0 ∧ q.2.2 ≤ s.F := fun q hq => by
    rw [limOf_anC, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩
  have hl0 : LimOk 16 s.F xs m0 (anC s born) g (limOf (anC s born)) := fun q hq => .inl (hfr q hq)
  have hlen' := hperm.length_eq
  set E := (anC s born).envAt k g st.data with hE
  have hr1 : E.regions[1]? = some (g 29, 16) := rfl
  have hr2 : E.regions[2]? = some (g 23, 16) := rfl
  have b29 : g 29 = g 20 + g 24 := by
    have h := hA.m.aliases pvA 1 0 (by
      rw [show (anC s born).S.aliases = [(pvA, 1, 0), (.var 23, 2, 0)] from rfl]; decide)
    rw [Env.base_eq hr1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    rw [← h, pvA, ev_add]; rfl
  have hx : PairAt st.data.dmem (g 29) (cur.getD i default) := by
    have := (ElemsAt.append.mp hv).2 i hi
    rw [getD_eq hi, b29, e20, e24]
    exact this
  obtain ⟨p, hpa, hple⟩ := anc_elem hpre hrt ⟨hv, hperm, hdone, e20, e21, hanc⟩ h23
  have hcmp : C.anC.eval E = true ↔ C.Le (cur.getD i default) p := by
    rw [C.hanC, pair_loads hr1 hx, pair_loads hr2 hpa]
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold anOk at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold anOk at h
  cases hst : lf.stop with
  | «at» i0 =>
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have mk : ∀ (B : Cut2) (eq : Bool), edgeK (anC s born) B lf = true →
        (eq = true → ∀ y ∈ cur, C.Le (cur.getD i default) y) →
        PPc C.Le rt S L σ xs m0 eq (posOf i).1 (posOf i).2 (gOf (σOf B lf.S) E) st'.data := by
      intro B eq he hle
      obtain ⟨hok, t20, t21, t22, t23, t24, -⟩ := edgeK_parts he
      have hw' := ww_of_edgeOk2 hok
      obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' hl0
      have hv' := leaf_keep pairAt_local hpre hS hA hA0 hm hw' hfr hlen' hv
      have gg : ∀ j, sv (σOf B lf.S) j = .var j → gOf (σOf B lf.S) E j = g j := fun j h => by
        show (sv _ j).eval E = _; rw [h]; rfl
      refine ⟨(Coarsen.df_leaf hm).trans hdf, ?_, ?_, σc, pre, cur, i, hrtf hrt, ⟨hv', hperm, hdone, ?_, ?_, ?_⟩,
        hi, ?_, (posOf_ok i).2, hle⟩
      · rw [gg 21 t21]; exact h33
      · show 0 < L ∧ (gOf _ E 22).toNat < 2 ^ 32 ∧ (gOf _ E 22).toNat ≤ L - 1
        rw [gg 22 t22]; exact hlim
      · rw [gg 20 t20]; exact e20
      · rw [gg 21 t21]; exact e21
      · rw [gg 23 t23]; exact hanc
      · rw [gg 24 t24]; exact e24
    have go : ∀ (eq : Bool) (r : Nat) (o : Int), posOf i = (r, o) →
        edgeK (anC s born) (pc s (if eq then s.iPe else s.iPl) r o) lf = true →
        (eq = true → ∀ y ∈ cur, C.Le (cur.getD i default) y) →
        st'.pc = Host.addrOf (k + (if eq then s.iPe else s.iPl)) →
        Eventually (step1 Host.exe) (fun st' => ∃ eq i g', AtK s k S σ xs m0
          (pc s (if eq then s.iPe else s.iPl) (posOf i).1 (posOf i).2)
          (PPc C.Le rt S L σ xs m0 eq (posOf i).1 (posOf i).2) g' st' ∧ g' 21 = g 21) st' := by
      intro eq r o hpos he hle hpc'
      obtain ⟨hok, -, t21, -, -, -, h29⟩ := edgeK_parts he
      have hr := (posOf_ok i).1
      rw [hpos] at hr
      have hP := mk _ eq he hle
      rw [hpos] at hP
      refine .done _ ⟨eq, i, gOf (σOf (pc s (if eq then s.iPe else s.iPl) r o) lf.S) E, ?_,
        by show (sv _ 21).eval E = _; rw [t21]; rfl⟩
      rw [hpos]
      exact to_pc hs hpre hS hA hA0 hAd hm hr hpc' hok hl0 h29 (fun _ _ _ h => h.1) hP
    have pos2 : 2 ≤ i → posOf i = (2, 0) := fun h2 => by
      unfold posOf; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases h with ⟨⟨⟨⟨hi0, hct⟩, he0⟩, he1⟩, heA⟩ | ⟨⟨⟨⟨hi0, -⟩, hp0⟩, hp1⟩, hpA⟩
    · subst hi0
      have hle : ∀ y ∈ cur, C.Le (cur.getD i default) y := fun y hy =>
        C.le_trans _ _ _ (hcmp.mp (condB_eval hc hct)) (hple y hy)
      rcases Nat.lt_or_ge i 2 with h2 | h2
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact go true 1 0 rfl he0 (fun _ => hle) hpc
        · exact go true 1 16 rfl he1 (fun _ => hle) hpc
      · exact go true 2 0 (pos2 h2) heA (fun _ => hle) hpc
    · subst hi0
      rcases Nat.lt_or_ge i 2 with h2 | h2
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact go false 1 0 rfl hp0 (fun h => nomatch h) hpc
        · exact go false 1 16 rfl hp1 (fun h => nomatch h) hpc
      · exact go false 2 0 (pos2 h2) hpA (fun h => nomatch h) hpc
  | _ => rw [hst] at h; exact absurd h (by simp)

end

end

end ProverAsm.Bus.X64.Sort.QsK
