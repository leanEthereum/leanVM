module

public import ProverAsm.Bus.X64.Sort.QsL.Lp

/-!
# A Lomuto `quicksort`: the ancestor test

`an_step`: the pivot `cur[i]` against the ancestor pivot (`anc_elem`: the entry's, or the last of the done prefix,
either at most every element of `cur`): at most it, the equal partition, the pivot then at most every element of
`cur`; else the partition by `is_less`. Either way to the partition's start for the pivot's place (`PcNext`).
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

theorem edgeK_parts [Kraken.Labels] {A B : Cut2} {lf : Leaf} (h : edgeK A B lf = true) :
    edgeOk2 (σOf B lf.S) A B 1 lf.S limF = true ∧ sv (σOf B lf.S) 20 = .var 20 ∧
      sv (σOf B lf.S) 21 = .var 21 ∧ sv (σOf B lf.S) 22 = .var 22 ∧ sv (σOf B lf.S) 23 = .var 23 ∧
      sv (σOf B lf.S) 24 = .var 24 ∧ al29 B (σOf B lf.S) = true := by
  simp only [edgeK, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2.1.1.1.1, h.1.2.1.1.1.2, h.1.2.1.1.2, h.1.2.1.2, h.1.2.2, h.2⟩

section
variable [Host] {s : Shape} {α : Type} [Inhabited α] {E : Elem α s.sz s.ko} {rt : Runtime} {S L k : Nat}
  {σ : RtState} {xs : List α} {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

omit [Host] [Inhabited α] in
/-- An element's key, as the code loads it from a region based at the element. -/
theorem key_load {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) {x : α}
    (h : E.At env.mem0 b x) : env.load r s.ko 8 = BitVec.ofNat 64 (E.key x) ∧ E.key x < 2 ^ 64 :=
  ⟨Coarsen.load_usize hb (E.hkey _ _ _ h), (E.hkey _ _ _ h).1⟩

omit [Inhabited α] in
/-- **The ancestor pivot's element** at the loop's state: the entry's, kept since; or the last of the done prefix.
Either is at most every element of `cur`. -/
theorem anc_elem (hpre : Pre s E rt S L σ xs m0) {σc : RtState} {d : MachineData}
    (hrt : RtNow s.sz rt S σ xs m0 σc d) {pre cur : List α} (hloop : Loop E.At s.sz E.Le xs m0 g d pre cur)
    (h23 : g 23 ≠ 0) : ∃ p, E.At d.dmem (g 23) p ∧ ∀ y ∈ cur, E.Le p y := by
  obtain ⟨hv, hperm, hdone, -, -, hanc⟩ := hloop
  rcases hanc with h0 | ⟨-, ha, -, p, hp, hle⟩ | ⟨hpre0, ha⟩
  · exact absurd h0 h23
  · refine ⟨p, E.moves.local _ _ _ _ hp fun t ht => ?_, hle⟩
    have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
    have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
    have hend := slice_end hpre.1.1
    obtain ⟨hall, hpw⟩ := hpre.1.2.2.1 (by rw [← ha]; exact h23)
    obtain ⟨⟨hnw, hap⟩, hown, -⟩ := hall _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have hsl : Apart (reg m0 .rdi) (s.sz * xs.length) (reg m0 .rdx) s.sz :=
      List.rel_of_pairwise_cons hpw (List.mem_singleton_self _)
    simp only at hnw hap hown
    unfold NoWrap at hnw
    unfold Apart at hap hsl
    rw [rsp_sub hS0] at hap
    have hmap := E.mapped _ _ _ hp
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
    exact ⟨_, by rw [ha]; exact hx, fun y hy => hdone.2 _ (List.getElem_mem _) y hy⟩

omit [Inhabited α] in
/-- **An edge from the ancestor test**, its ghosts kept. -/
theorem pivIn_keep {B : Cut2} {lf : Leaf} (he : edgeK A B lf = true) (hdf : st.data.df = false) {σc : RtState}
    {pre cur : List α} (hrt : RtNow s.sz rt S σ xs m0 σc st.data) (hloop : Loop E.At s.sz E.Le xs m0 g st.data pre cur)
    (hbig : 33 ≤ cur.length) (hlim : Lim1 L g) {i : Nat} (hi : i < cur.length)
    (h24 : g 24 = BitVec.ofNat 64 (s.sz * i)) :
    PivIn s E rt S L σ xs m0 g (gOf (σOf B lf.S) (A.envAt k g st.data)) st.data σc pre cur i := by
  obtain ⟨hok, t20, t21, t22, t23, t24, -⟩ := edgeK_parts he
  have gg : ∀ j, sv (σOf B lf.S) j = .var j → gOf (σOf B lf.S) (A.envAt k g st.data) j = g j := fun j h => by
    show (sv _ j).eval _ = _; rw [h]; rfl
  refine ⟨hdf, hrt, hloop, hbig, gg 17 (sv_low2 hok (by decide)), gg 20 t20, gg 21 t21, gg 23 t23, ?_, hi,
    (gg 24 t24).trans h24⟩
  show 0 < L ∧ (gOf _ _ 22).toNat < 2 ^ 32 ∧ (gOf _ _ 22).toNat ≤ L - 1
  rw [gg 22 t22]; exact hlim

/-- **The ancestor test**: to the equal partition's start, the pivot at most every element, or the partition's. -/
theorem an_step (C : Code s) (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) (hp : Placed C.code k)
    {born : Bool} (hA : AtP s k S σ xs m0 (anC s born) (PAn E.At s.sz E.Le rt S L σ xs m0 born) g st) :
    Eventually (step1 Host.exe) (PcNext s E k S L rt σ xs m0 (g 21)) st := by
  obtain ⟨hdf, h33, hlim, σc, pre, cur, i, hrt, hloop, hi, e24, h23, -⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := C.wAn born
  have hlb := len_bound hpre
  have hsz8 := hs.sz8
  have hlen : pre.length + cur.length = xs.length := by simpa using hloop.2.1.length_eq
  have hbig : 33 ≤ cur.length := by
    have : cur.length < 2 ^ 64 := by have := Nat.mul_le_mul_right xs.length hsz8; omega
    rw [hloop.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this] at h33; exact h33
  have hA0 : (anC s born).rs[0]? = some (17, 104) := rfl
  have hAd : ∀ q ∈ (anC s born).dirty, q = (0, 0, 96) := fun q h => List.mem_singleton.mp h
  set EE := (anC s born).envAt k g st.data with hEE
  have hr1 : EE.regions[1]? = some (g 29, s.sz) := rfl
  have hr2 : EE.regions[2]? = some (g 23, s.sz) := rfl
  have b29 : g 29 = g 20 + g 24 := by
    have h := hA.m.aliases pvA 1 0 (by
      rw [show (anC s born).S.aliases = [(pvA, 1, 0), (.var 23, 2, 0)] from rfl]; decide)
    rw [Env.base_eq hr1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    rw [← h, pvA, ev_add]; rfl
  have hx : E.At st.data.dmem (g 29) (cur.getD i default) := by
    have := (ElemsAt.append.mp hloop.1).2 i hi
    rw [getD_eq hi, b29, hloop.2.2.2.1, e24]
    exact this
  obtain ⟨p, hpa, hple⟩ := anc_elem hpre hrt hloop h23
  have hcmp : (anLe s).eval EE = true ↔ E.Le (cur.getD i default) p := by
    obtain ⟨l2, k2⟩ := key_load (E := E) hr2 hpa
    obtain ⟨l1, k1⟩ := key_load (E := E) hr1 hx
    show (!(CmpOp.apply .ult .W64 (EE.load 2 s.ko 8) (EE.load 1 s.ko 8))) = true ↔ _
    rw [l2, l1]
    simp only [CmpOp.apply, low_W64, Bool.not_eq_true', Elem.Le]
    rw [show ∀ a b : BitVec 64, a.ult b = decide (a.toNat < b.toNat) from fun _ _ => rfl, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt k1, Nat.mod_eq_of_lt k2, decide_eq_false_iff_not, Nat.not_lt]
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
    have mk : ∀ P : Nat → Int → Cut2, (∀ r o, (P r o).rs = rs0 ++ [(20, 2 * s.sz)] ++
          (if r = 2 then [(29, s.sz)] else [])) → edgeK (anC s born) (P 1 0) lf = true →
        edgeK (anC s born) (P 1 s.sz) lf = true → edgeK (anC s born) (P 2 0) lf = true →
        PcIn s E rt S L σ xs m0 (anC s born) k g st.data lf.S P (fun r o => σOf (P r o) lf.S) σc pre cur i := by
      intro P hrs e0 e1 eA
      have hall : ∀ r o, PosOk s r o i → edgeK (anC s born) (P r o) lf = true := by
        intro r o hp
        rcases hp with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hj1⟩
        · exact eA
        · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · rw [show ((s.sz : Int) * ((0 : Nat) : Int)) = 0 by simp]; exact e0
          · rw [show ((s.sz : Int) * ((1 : Nat) : Int)) = s.sz by simp]; exact e1
      exact ⟨fun r o hp => (edgeK_parts (hall r o hp)).1,
        fun r o hp => pivIn_keep (hall r o hp) hdf hrt hloop hbig hlim hi e24,
        fun o hp => al29_eq (edgeK_parts (hall 2 o hp)).2.2.2.2.2.2 (by rw [hrs]; simp [rs0]) _⟩
    rcases h with ⟨⟨⟨⟨hi0, hct⟩, he0⟩, he1⟩, heA⟩ | ⟨⟨⟨⟨hi0, -⟩, hp0⟩, hp1⟩, hpA⟩
    · subst hi0
      have hle : ∀ y ∈ cur, E.Le (cur.getD i default) y := fun y hy =>
        E.le_trans _ _ _ (hcmp.mp (condB_eval hc hct)) (hple y hy)
      exact .done _ (piv_pe hs hpre hS hA hA0 hAd hm hpc (mk (pe s) (fun _ _ => rfl) he0 he1 heA) hle)
    · subst hi0
      exact .done _ (piv_pl hs hpre hS hA hA0 hAd hm hpc (mk (pl s) (fun _ _ => rfl) hp0 hp1 hpA))
  | _ => rw [hst] at h; exact absurd h (by simp)

end

end

end ProverAsm.Bus.X64.Sort.QsL
