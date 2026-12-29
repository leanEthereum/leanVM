module

public import ProverAsm.Bus.X64.Sort.QsL.Entry

/-!
# A Lomuto `quicksort`: the loop's head and the step after `median3_rec`

`lp_step`: the limit spent, the tail call of `heapsort` on `cur`; from `64` elements the call of `median3_rec` on the
runs of `n / 8` at the candidates `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]`, back at `m3`; else the median of the
candidates the pivot, to the ancestor test (an ancestor pivot) or the partition's start, the limit decremented.
`m3_step`: `median3_rec`'s result the pivot, to the ancestor test or the partition's start.
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## Conditions and ghosts -/

theorem condsOk_mem [Kraken.Labels] {E : Env} {p : SBool × Bool} :
    ∀ {cs : List (SBool × Bool)}, CondsOk E cs → p ∈ cs → p.1.eval E = p.2
  | [], _, h => absurd h List.not_mem_nil
  | _ :: _, ⟨h1, h2⟩, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact h1
    · exact condsOk_mem h2 h

theorem condB_eval [Kraken.Labels] {E : Env} {lf : Leaf} {c : SBool} {b : Bool} (hc : CondsOk E lf.conds)
    (h : condB c b lf = true) : c.eval E = b := by
  have mem : ∀ p ∈ lf.conds, p.1.eval E = p.2 := fun p hp => condsOk_mem hc hp
  simp only [condB, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact mem _ h
  · have := mem _ h
    simp only [SBool.eval] at this
    cases hb : c.eval E <;> cases b <;> simp_all

/-- A ghost an edge's check keeps below `18` is the leaf's. -/
theorem sv_low {σ : List (Nat × Sym)} (h : σ.all (fun q => decide (18 ≤ q.1)) = true) {j : Nat} (hj : j < 18) :
    sv σ j = .var j := by
  unfold sv
  suffices σ.lookup j = none by rw [this]; rfl
  induction σ with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, x⟩ := q
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.lookup, show (j == a) = false by simp; omega, ih h.2]

theorem sv_low2 [Kraken.Labels] {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p Sy lim = true) {j : Nat} (hj : j < 18) :
    sv σ j = .var j := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact sv_low h.1.1.1.1.1.1.1.1 hj

theorem σHas_eq {σ : List (Nat × Sym)} {v n l a : Sym} (h : σHas σ v n l a = true) :
    sv σ 20 = v ∧ sv σ 21 = n ∧ sv σ 22 = l ∧ sv σ 23 = a := by
  simp only [σHas, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem σPiv_parts {σ' : List (Nat × Sym)} {piv : Sym → Bool} (h : σPiv σ' piv = true) :
    sv σ' 20 = .var 20 ∧ sv σ' 21 = .var 21 ∧ dec22 (sv σ' 22) = true ∧ sv σ' 23 = .var 23 ∧ piv (sv σ' 24) = true := by
  simp only [σPiv, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem edgeP_parts [Kraken.Labels] {A B : Cut2} {piv : Sym → Bool} {lf : Leaf}
    (h : edgeP A B piv lf = true) :
    edgeOk2 (σOf B lf.S) A B 1 lf.S limF = true ∧ σPiv (σOf B lf.S) piv = true ∧ al29 B (σOf B lf.S) = true := by
  simp only [edgeP, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Ghost 29 of an edge into a cut with ghost 29: ghost 20 plus ghost 24. -/
theorem al29_eq [Kraken.Labels] {B : Cut2} {σ' : List (Nat × Sym)} (h : al29 B σ' = true)
    (hB : B.rs.any (·.1 == 29) = true) (env : Env) : gOf σ' env 29 = gOf σ' env 20 + gOf σ' env 24 := by
  simp only [al29, hB, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  show (sv σ' 29).eval env = (sv σ' 20).eval env + (sv σ' 24).eval env
  rw [h, ev_add]

/-- The edges into the ancestor test give the same ghosts. -/
theorem σOf_anC (s : Shape) (b : Bool) (Sy : SState) : σOf (anC s b) Sy = σOf (anC s false) Sy := by
  cases b <;> rfl

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_dec22 {x : Sym} (hx : dec22 x = true) (h1 : (E.vars 22).toNat < 2 ^ 32) (hz : 0 < (E.vars 22).toNat) :
    (x.eval E).toNat = (E.vars 22).toNat - 1 := by
  have e : (Sym.var 22).eval E = E.vars 22 := rfl
  simp only [dec22, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with rfl | rfl
  · exact ev_dec32 (.var 22) (by rw [e]; omega) (by rw [e]; omega)
  · rw [ev_dec32 _ (by rw [ev_trunc32, e]; omega) (by rw [ev_trunc32, e]; omega), ev_trunc32, e,
      Nat.mod_eq_of_lt h1]

theorem ev_keep22 {x : Sym} (hx : keep22 x = true) : (x.eval E).toNat = (E.vars 22).toNat % 2 ^ 32 ∨
    x.eval E = E.vars 22 := by
  simp only [keep22, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with rfl | rfl
  · exact .inr rfl
  · exact .inl (ev_trunc32 _)

/-- The limit not spent. -/
theorem lim_pos {lf : Leaf} (hc : CondsOk E lf.conds) (h : condB limZ false lf = true)
    (h1 : (E.vars 22).toNat < 2 ^ 32) : 0 < (E.vars 22).toNat := by
  have := condB_eval hc h
  rw [limZ, cond_lim0 (.var 22) h1] at this
  have h' : ¬((Sym.var 22).eval E).toNat = 0 := of_decide_eq_false this
  exact Nat.pos_of_ne_zero h'

/-- An ancestor pivot. -/
theorem anc_ne {lf : Leaf} (hc : CondsOk E lf.conds) (h : condB ancZ false lf = true) : E.vars 23 ≠ 0 := by
  have := condB_eval hc h
  rw [ancZ, cond_zero] at this
  exact of_decide_eq_false this

end

/-! ## The pivot's leaves -/

section
variable [Host] {Stp : MachineState → Prop} {s : Shape} {α : Type} [Inhabited α] {E : Elem α s.sz s.ko} {rt : Runtime}
  {S S' L k : Nat}
  {σ : RtState} {xs : List α} {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

omit [Inhabited α] in
/-- **An edge after the pivot's choice** gives the loop's state, the pivot element `i` of `cur`. -/
theorem pivIn_of {B : Cut2} {Sy : SState} {piv : Sym → Bool} (hok : edgeOk2 (σOf B Sy) A B 1 Sy limF = true)
    (hσ : σPiv (σOf B Sy) piv = true) (hdf : st.data.df = false) {σc : RtState} {pre cur : List α}
    (hrt : RtNow s.sz rt S σ xs m0 σc st.data) (hloop : Loop E.At s.sz E.Le xs m0 g st.data pre cur)
    (hbig : 33 ≤ cur.length) (hL : Lim L g) (hz : 0 < (g 22).toNat) {i : Nat} (hi : i < cur.length)
    (h24 : (sv (σOf B Sy) 24).eval (A.envAt k g st.data) = BitVec.ofNat 64 (s.sz * i)) :
    PivIn s E rt S L σ xs m0 g (gOf (σOf B Sy) (A.envAt k g st.data)) st.data σc pre cur i := by
  obtain ⟨t20, t21, t22, t23, -⟩ := σPiv_parts hσ
  have gg : ∀ j, sv (σOf B Sy) j = .var j → gOf (σOf B Sy) (A.envAt k g st.data) j = g j := fun j h => by
    show (sv _ j).eval _ = _; rw [h]; rfl
  refine ⟨hdf, hrt, hloop, hbig, gg 17 (sv_low2 hok (by decide)), gg 20 t20, gg 21 t21, gg 23 t23, ?_, hi, h24⟩
  obtain ⟨hL1, hL2⟩ := hL
  have := ev_dec22 (E := A.envAt k g st.data) t22 hL1 hz
  show 0 < L ∧ ((sv _ 22).eval _).toNat < 2 ^ 32 ∧ ((sv _ 22).eval _).toNat ≤ L - 1
  rw [this]
  change 0 < L ∧ (g 22).toNat - 1 < 2 ^ 32 ∧ (g 22).toNat - 1 ≤ L - 1
  omega

/-- Where a step of the loop's head goes: the function's end or `Stp`, `m3`, or a pivot's cut, ghost 21 still `n`. -/
def LpNext (Stp : MachineState → Prop) (s : Shape) {α : Type} [Inhabited α] (E : Elem α s.sz s.ko) (k S L : Nat)
    (rt : Runtime) (σ : RtState) (xs : List α) (m0 : MachineData) (n : BitVec 64) (st : MachineState) : Prop :=
  DoneQ Stp s E rt S σ xs m0 st ∨
    (∃ g, AtP s k S σ xs m0 (m3 s) (PM3 E.At s.sz E.Le rt S L σ xs m0) g st ∧ g 21 = n) ∨
    PivNext s E k S L rt σ xs m0 n st

/-- **A leaf to the pivot's cuts** from the loop's state, the pivot's offset `piv`'s, `sz j` of an element `j` of
`cur`: to the ancestor test or the partition's start. -/
theorem piv_leaf (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) (hA : AtP s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, 104)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {lf : Leaf}
    (hm : Match (A.envAt k g st.data) lf.S st'.data) (hc : CondsOk (A.envAt k g st.data) lf.conds)
    (hdf : st.data.df = false) {σc : RtState} {pre cur : List α} (hrt : RtNow s.sz rt S σ xs m0 σc st.data)
    (hloop : Loop E.At s.sz E.Le xs m0 g st.data pre cur) (hbig : 33 ≤ cur.length) (hL : Lim L g)
    (hz : 0 < (g 22).toNat) {piv : Sym → Bool}
    (hpv : ∀ x, piv x = true → ∃ j < cur.length, x.eval (A.envAt k g st.data) = BitVec.ofNat 64 (s.sz * j)) {i : Nat}
    (hpc : st'.pc = Host.addrOf (k + i))
    (h : (i = s.iAn ∧ edgesAn s A piv lf = true) ∨ (i = s.iPl ∧ edgesPc s A (pl s) piv lf = true)) :
    PivNext s E k S L rt σ xs m0 (g 21) st' := by
  rcases h with ⟨rfl, han⟩ | ⟨rfl, hpl⟩
  · simp only [edgesAn, Bool.and_eq_true, beq_iff_eq] at han
    obtain ⟨⟨⟨haz, hea⟩, heb⟩, -⟩ := han
    obtain ⟨hok, hσ, h29⟩ := edgeP_parts hea
    obtain ⟨j, hj, ej⟩ := hpv _ (σPiv_parts hσ).2.2.2.2
    have hokB := (edgeP_parts heb).1
    rw [σOf_anC] at hokB
    exact piv_an hs hpre hS hA hA0 hAd hm hpc hok hokB
      (pivIn_of hok hσ hdf hrt hloop hbig hL hz hj ej) (al29_eq h29 rfl _) (anc_ne hc haz)
  · simp only [edgesPc, Bool.and_eq_true, beq_iff_eq] at hpl
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, e0⟩, e1⟩ := hpl
    obtain ⟨j, hj, ej⟩ := hpv _ (σPiv_parts (edgeP_parts h2).2.1).2.2.2.2
    have hall : ∀ r o, PosOk s r o j → edgeP A (pl s r o) piv lf = true ∧
        (sv (σOf (pl s r o) lf.S) 24).eval (A.envAt k g st.data) = BitVec.ofNat 64 (s.sz * j) := by
      intro r o hp
      rcases hp with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hj1⟩
      · exact ⟨h2, ej⟩
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · rw [show ((s.sz : Int) * ((0 : Nat) : Int)) = 0 by simp]; exact ⟨h0, by rw [e0]; exact ej⟩
        · rw [show ((s.sz : Int) * ((1 : Nat) : Int)) = s.sz by simp]; exact ⟨h1, by rw [e1]; exact ej⟩
    exact .inr <| piv_pl hs hpre hS hA hA0 hAd hm hpc (σ' := fun r o => σOf (pl s r o) lf.S)
      ⟨fun r o hp => (edgeP_parts (hall r o hp).1).1,
        fun r o hp => pivIn_of (edgeP_parts (hall r o hp).1).1 (edgeP_parts (hall r o hp).1).2.1 hdf hrt hloop hbig hL
          hz hj (hall r o hp).2,
        fun o hp => al29_eq (edgeP_parts (hall 2 o hp).1).2.2 (by simp [pl, part, rs0]) _⟩

omit [Host] [Inhabited α] in
theorem gC28_other [Kraken.Labels] {σ' : List (Nat × Sym)} {E : Env} {d : MachineData} {j : Nat} (hj : j ≠ 28) :
    gC σ' [(.rax, 28)] [] E d j = (sv σ' j).eval E := by
  have h : (28 == j) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp [gC, List.find?, h]

omit [Host] [Inhabited α] in
theorem gC28 [Kraken.Labels] {σ' : List (Nat × Sym)} {E : Env} {d : MachineData} :
    gC σ' [(.rax, 28)] [] E d 28 = d.regs.get64 .rax := by
  simp [gC, List.find?]

/-- **The loop's head**: the limit spent, `heapsort`'s tail call; from `64` elements, `median3_rec`; else the pivot
the median of the candidates, to the ancestor test or the partition's start. -/
theorem lp_step (C : Code s) (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS' : S' + 96 ≤ S)
    (hp : Placed C.code k) {n1 : Nat} (hn1 : xs.length ≤ n1)
    (hheap : UnstableS Stp C.heapL rt S E.At s.sz 1 n1 E.Le) (hm3 : Median3S Stp C.m3L rt S' E.At s.sz)
    (hA : AtP s k S σ xs m0 (lp s) (PLp E.At s.sz E.Le rt S L σ xs m0) g st) :
    Eventually (step1 Host.exe) (LpNext Stp s E k S L rt σ xs m0 (g 21)) st := by
  have hS : 96 ≤ S := by omega
  obtain ⟨hdf, h33, ⟨hL1, hL2⟩, σc, pre, cur, hrt, hv, hperm, hdone, e20, e21, hanc⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := C.wLp
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hsz8 := hs.sz8
  have hlen' : (pre ++ cur).length = xs.length := hperm.length_eq
  have hlen : pre.length + cur.length = xs.length := by simpa using hlen'
  have hpl : s.sz * pre.length + s.sz * cur.length = s.sz * xs.length := by rw [← Nat.mul_add, hlen]
  have hN : cur.length < 2 ^ 60 := by have := Nat.mul_le_mul_right xs.length hsz8; omega
  have hc33 : 33 ≤ cur.length := by
    rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33; exact h33
  obtain ⟨e25, e26⟩ := lp_cand hs hA e21 hN
  have hA0 : (lp s).rs[0]? = some (17, 104) := rfl
  have hAd : ∀ q ∈ (lp s).dirty, q = (0, 0, 96) := fun q h => List.mem_singleton.mp h
  have hregs := lp_regOk (s := s) (S := S) (σ := σ) hpre (by omega) hlen' hc33 e20 (by rw [e25, e20]) (by rw [e26, e20])
  set EE := (lp s).envAt k g st.data with hEE
  have v21 : EE.vars 21 = BitVec.ofNat 64 cur.length := e21
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold lpOk at h
    cases hst : lf.stop with
    | call l i =>
      rw [hst] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      show _ = _
      rw [h.1.1.1.1.1.1.1.1.1.2]
      rfl
    | _ => first | trivial | (rw [hst] at h; exact absurd h (by simp))
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold lpOk at h
  cases hst : lf.stop with
  | out l =>
    -- `heapsort`
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hl, htail⟩, hrdi⟩, hrsi⟩ := h
    subst hl
    have hw' := ww_of_tailOk htail
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' limF_ok
    have hv' := leaf_keep E.moves.local hpre hS hA hA0 hm hw' limF_fr hlen' hv
    exact Eventually.mono (tail_sort E.moves.local E.mapped (by omega) hheap hpre hA hm hpc htail (hrtf hrt) hv'
      hperm hdone ((hm.regs .rdi _ hrdi).trans e20) ((hm.regs .rsi _ hrsi).trans e21) (by omega) (by omega)
      ((Coarsen.df_leaf hm).trans hdf)) fun _ h => .inl h
  | call l i =>
    -- `median3_rec`
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hi⟩, hlz⟩, hok⟩, hσ⟩, hk22⟩, rsp⟩, rdi⟩, rsi⟩, rdx⟩, rcx⟩ := h
    subst hl hi
    have hw' := ww_of_callOk2 hok
    obtain ⟨-, hk1, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' limF_ok
    have hv' := leaf_keep E.moves.local hpre hS hA hA0 hm hw' limF_fr hlen' hv
    have hk01 : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hA.kept.trans hk1
    have b17 := base_fr hA
    have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 96 := by
      rw [show rspOf st'.data = _ from hm.regs .rsp _ rsp]
      show EE.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (show EE.regions[0]? = some (g 17, 104) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero, b17]
    have hrt1 := hrtf hrt
    have hreg := hrt1.region hpre hrsp hS' (j := pre.length) (n := cur.length) (by omega)
    have hq : (reg st'.data .rcx).toNat = cur.length / 8 := by
      rw [show reg st'.data .rcx = _ from hm.regs .rcx _ rcx, ev_q8 (a := .var 21) v21 (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hcur : ElemsAt E.At s.sz st'.data.dmem (g 20) cur := by
      rw [e20]; exact (ElemsAt.append.mp hv').2
    have hPc : Median3Pre rt S' σc E.At s.sz cur (g 20) st'.data := by
      refine ⟨hrt1.rtPre hpre hk01 hrsp hS', hcur, by rw [hq]; omega, fun p hp => ?_, by
        rw [e20, off, toNat_add_ofNat _ _ (by omega)]; omega, ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩,
        (Coarsen.df_leaf hm).trans hdf⟩
      · rw [hq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by omega, by rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rdi]; simp [off]⟩
        · refine ⟨4 * (cur.length / 8), by omega, ?_⟩
          rw [show reg st'.data .rsi = _ from hm.regs .rsi _ rsi, Shape.vB,
            hs.hvB EE (.var 20) (.var 21) (g 20) cur.length rfl v21 hN]
        · refine ⟨7 * (cur.length / 8), by omega, ?_⟩
          rw [show reg st'.data .rdx = _ from hm.regs .rdx _ rdx, Shape.vC,
            hs.hvC EE (.var 20) (.var 21) (g 20) cur.length rfl v21 hN]
      · rw [List.mem_singleton] at hr
        subst hr
        rw [e20]
        exact ⟨hreg.1, fun i hi => hreg.2.1 i hi, hreg.2.2⟩
    have hb0 : ∀ env : Env, env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 96, 96 + 8) →
        ∀ q ∈ (m3 s).bounds, (q.1.eval env).toNat < q.2 := fun env h0 => by
      have hal := frame_al hpre hS hA
      rw [b17] at hal
      exact hs.hbd env _ h0 hal.1 hal.2
    refine Eventually.mono (call_at (B := m3 s)
      (P' := fun g' d => PM3 E.At s.sz E.Le rt S L σ xs m0 g' d ∧ g' 21 = g 21) hpre hS hS' hA hA0 hAd hregs hrt
      rfl rfl hb0 rfl hm hrsp hpc (hm3 σc cur (g 20)) hPc rfl hok limF_ok (G := fun _ => False)
      (fun _ h => h.elim) (fun _ _ _ _ _ _ _ (h : False) => h.elim) (fun a ⟨q, hq, _⟩ => nomatch hq)
      (fun d2 ⟨hpost, _, hdf2⟩ => ⟨σc, hpost, rfl, fun _ h => h.elim, hdf2⟩)
      (fun d2 σc' hq2 hrt2 hpost hdf2 => ?_)) fun st2 h => ?_
    · obtain ⟨-, ⟨i, hi, hrax⟩, -⟩ := hq2
      obtain ⟨t20, t21, -, t23⟩ := σHas_eq hσ
      have g20 : gC (σOf (m3 s) lf.S [28]) [(.rax, 28)] [] EE d2 20 = g 20 := by
        rw [gC28_other (by decide), t20]; rfl
      have g21 : gC (σOf (m3 s) lf.S [28]) [(.rax, 28)] [] EE d2 21 = g 21 := by
        rw [gC28_other (by decide), t21]; rfl
      have g23 : gC (σOf (m3 s) lf.S [28]) [(.rax, 28)] [] EE d2 23 = g 23 := by
        rw [gC28_other (by decide), t23]; rfl
      have g22 : (gC (σOf (m3 s) lf.S [28]) [(.rax, 28)] [] EE d2 22).toNat = (g 22).toNat := by
        rw [gC28_other (by decide)]
        rcases ev_keep22 (E := EE) hk22 with h | h
        · rw [h]; exact Nat.mod_eq_of_lt hL1
        · rw [h]; rfl
      have hvd2 : ElemsAt E.At s.sz d2.dmem (reg m0 .rdi) (pre ++ cur) :=
        ElemsAt.of_eq E.moves.local hv' fun t ht => hrt1.keep hpre hrsp hS' hk01 hpost (by
          unfold Sl
          rw [hlen'] at ht
          rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
          omega) id
      have hz : 0 < (g 22).toNat := lim_pos hc hlz hL1
      refine ⟨⟨⟨hdf2, ?_, ?_, σc', pre, cur, hrt2, hvd2, hperm, hdone, ?_, ?_, ?_⟩, by rw [g22]; exact hz, i, ?_, ?_⟩,
        g21⟩
      · rw [g21]; exact h33
      · show (gC _ _ _ EE d2 22).toNat < _ ∧ (gC _ _ _ EE d2 22).toNat ≤ L
        rw [g22]; exact ⟨hL1, hL2⟩
      · rw [g20]; exact e20
      · rw [g21]; exact e21
      · rw [g23]; exact hanc
      · rw [g21, e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi
      · rw [gC28, g20]; exact hrax
    · rcases h with ⟨g', hA2⟩ | h
      · exact .inr (.inl ⟨g', AtQ.withP hA2 hA2.p.1, hA2.p.2⟩)
      · exact .inl (.inr h)
  | «at» i =>
    -- to the ancestor test or the partition
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hlz, hbr⟩ := h
    refine .done _ (.inr (.inr (piv_leaf hs hpre hS hA hA0 hAd hm hc hdf hrt ⟨hv, hperm, hdone, e20, e21, hanc⟩ hc33
      ⟨hL1, hL2⟩ (lim_pos hc hlz hL1) (fun x hx => ?_) hpc hbr)))
    obtain ⟨j, hj, -, ej⟩ := lp_piv hs e21 hN hc33 hx
    exact ⟨j, hj, ej⟩
  | _ => rw [hst] at h; exact absurd h (by simp)

/-- **After `median3_rec`**: its result `cur[i]` the pivot, to the ancestor test or the partition's start, the limit
decremented. -/
theorem m3_step (C : Code s) (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S)
    (hp : Placed C.code k) (hA : AtP s k S σ xs m0 (m3 s) (PM3 E.At s.sz E.Le rt S L σ xs m0) g st) :
    Eventually (step1 Host.exe) (PivNext s E k S L rt σ xs m0 (g 21)) st := by
  obtain ⟨⟨hdf, h33, hL, σc, pre, cur, hrt, hloop⟩, hz, i, hi, e28⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := C.wM3
  have hlb := len_bound hpre
  have hsz8 := hs.sz8
  have hlen : pre.length + cur.length = xs.length := by simpa using hloop.2.1.length_eq
  have hN : cur.length < 2 ^ 60 := by have := Nat.mul_le_mul_right xs.length hsz8; omega
  have hil : i < cur.length := by
    rw [hloop.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hi; exact hi
  have hc33 : 33 ≤ cur.length := by
    rw [hloop.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33; exact h33
  have hA0 : (m3 s).rs[0]? = some (17, 104) := rfl
  have hAd : ∀ q ∈ (m3 s).dirty, q = (0, 0, 96) := fun q h => List.mem_singleton.mp h
  set EE := (m3 s).envAt k g st.data with hEE
  have ej : ∀ x : Sym, m3Off x = true → ∃ j < cur.length, x.eval EE = BitVec.ofNat 64 (s.sz * j) := fun x hx => by
    simp only [m3Off, beq_iff_eq] at hx
    subst hx
    refine ⟨i, hil, ?_⟩
    rw [ev_sub]
    show g 28 - g 20 = _
    rw [e28, off, BitVec.add_comm, BitVec.add_sub_cancel]
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold m3Ok at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold m3Ok at h
  cases hst : lf.stop with
  | «at» i0 =>
    rw [hst] at hpc h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    exact .done _ (piv_leaf hs hpre hS hA hA0 hAd hm hc hdf hrt hloop hc33 hL hz ej hpc h)
  | _ => rw [hst] at h; exact absurd h (by simp)

end

end

end ProverAsm.Bus.X64.Sort.QsL
