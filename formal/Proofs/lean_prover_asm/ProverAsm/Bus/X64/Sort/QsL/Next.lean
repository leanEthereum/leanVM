module

public import ProverAsm.Bus.X64.Sort.QsL.Back

/-!
# A Lomuto `quicksort`: the loop's next turn

`into_lp`: a leaf into the loop's head by an edge `σLpOk`. `fe_step`: after the equal partition, its left part and the
pivot done, the loop on the right part (or the small sort's tail call on it), no ancestor pivot. `rq_step`: after the
call on the left part, the loop on the right part (or the small sort), the pivot the ancestor.
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

theorem σLpOk_parts {s : Shape} {σ' : List (Nat × Sym)} {v n a : Sym} (h : σLpOk s σ' v n a = true) :
    sv σ' 20 = v ∧ sv σ' 21 = n ∧ sv σ' 22 = .var 22 ∧ sv σ' 23 = a ∧ sv σ' 25 = s.vBOf v n ∧
      sv σ' 26 = s.vCOf v n := by
  simp only [σLpOk, σHas, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

section
variable [Host] {Stp : MachineState → Prop} {s : Shape} {α : Type} [Inhabited α] {E : Elem α s.sz s.ko} {rt : Runtime}
  {S L k : Nat}
  {σ : RtState} {xs : List α} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- Where the loop's next turn goes: the function's end or `Stp`, or the loop's head over a rest shorter than `n`. -/
def RNext (Stp : MachineState → Prop) (s : Shape) (E : Elem α s.sz s.ko) (k S L : Nat) (rt : Runtime) (σ : RtState)
    (xs : List α) (m0 : MachineData) (n : Nat) (st : MachineState) : Prop :=
  DoneQ Stp s E rt S σ xs m0 st ∨
    ∃ g', AtP s k S σ xs m0 (lp s) (PLp E.At s.sz E.Le rt S L σ xs m0) g' st ∧ (g' 21).toNat < n

omit [Inhabited α] in
/-- **A leaf into the loop's head** by an edge giving `v`, `n`, the ancestor pivot `a` and the candidates. -/
theorem into_lp (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtP s k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, 104)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, 96)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + s.iLp))
    {limW : List (Nat × Nat × Nat)} (hok : edgeOk2 (σOf (lp s) Sy) A (lp s) 1 Sy limW = true)
    (hl : LimOk s.sz 96 xs m0 A g limW) {v n a : Sym} (hσ : σLpOk s (σOf (lp s) Sy) v n a = true)
    {pre cur : List α} (hdf : st'.data.df = false) {σc : RtState} (hrt : RtNow s.sz rt S σ xs m0 σc st'.data)
    (hv : ElemsAt E.At s.sz st'.data.dmem (reg m0 .rdi) (pre ++ cur)) (hperm : (pre ++ cur).Perm xs)
    (hdone : Model.Sort.Done E.Le pre cur) (ev : v.eval (A.envAt k g st.data) = off (reg m0 .rdi) (s.sz * pre.length))
    (en : n.eval (A.envAt k g st.data) = BitVec.ofNat 64 cur.length)
    (ea : AncOk E.At s.sz E.Le m0 (a.eval (A.envAt k g st.data)) pre cur) (h33 : 33 ≤ cur.length)
    (hL : Lim L g) :
    AtP s k S σ xs m0 (lp s) (PLp E.At s.sz E.Le rt S L σ xs m0) (gOf (σOf (lp s) Sy) (A.envAt k g st.data)) st' := by
  obtain ⟨t20, t21, t22, t23, t25, t26⟩ := σLpOk_parts hσ
  set E0 := A.envAt k g st.data with hE0
  have hlb := len_bound hpre
  have hlen := hperm.length_eq
  have hN : cur.length < 2 ^ 60 := by
    have := Nat.mul_le_mul_right xs.length hs.sz8; simp at hlen; omega
  have e20 : gOf (σOf (lp s) Sy) E0 20 = off (reg m0 .rdi) (s.sz * pre.length) := by
    show (sv _ 20).eval E0 = _; rw [t20]; exact ev
  have e21 : gOf (σOf (lp s) Sy) E0 21 = BitVec.ofNat 64 cur.length := by
    show (sv _ 21).eval E0 = _; rw [t21]; exact en
  have hcl : cur.length < 2 ^ 64 := by omega
  refine to_lp hs hpre hS hA hA0 hAd hm hpc hok hl hlen
    (by show (sv _ 17).eval E0 = _; rw [sv_low2 hok (by decide)]; rfl) e20 e21 ?_ ?_ h33
    ⟨hdf, by rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]; exact h33, ?_, σc, pre, cur, hrt, hv, hperm, hdone,
      e20, e21, ?_⟩
  · show (sv _ 25).eval E0 = _
    rw [t25, hs.hvB E0 v n _ _ ev en hN]
  · show (sv _ 26).eval E0 = _
    rw [t26, hs.hvC E0 v n _ _ ev en hN]
  · show (gOf _ E0 22).toNat < 2 ^ 32 ∧ (gOf _ E0 22).toNat ≤ L
    show ((sv _ 22).eval E0).toNat < 2 ^ 32 ∧ ((sv _ 22).eval E0).toNat ≤ L
    rw [t22]; exact hL
  · show AncOk E.At s.sz E.Le m0 ((sv _ 23).eval E0) pre cur
    rw [t23]; exact ea


/-- **After the pivot's swap back**: the slice `pre ++ L ++ p :: R`, `L` the left part (at most the pivot, of the
count's length), `R` the right part (at least it), a permutation of the partitioned `p :: ys`. -/
theorem bk_after (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) {eq zero : Bool}
    (hA : AtP s k S σ xs m0 (bcut s eq zero) (PFs s E rt S L σ xs m0 eq zero) g st) {Sy : SState}
    (hm : Match ((bcut s eq zero).envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf (bcut s eq zero)) = true) (hW : backW s zero Sy.mem = true) :
    ∃ σc pre p ys Lp R, RtNow s.sz rt S σ xs m0 σc st'.data ∧
      ElemsAt E.At s.sz st'.data.dmem (reg m0 .rdi) (pre ++ Lp ++ p :: R) ∧ (pre ++ p :: ys).Perm xs ∧
      Model.Sort.Done E.Le pre (p :: ys) ∧ AncOk E.At s.sz E.Le m0 (g 23) pre (p :: ys) ∧
      (p :: ys).Perm (Lp ++ p :: R) ∧ (∀ x ∈ Lp, E.Le x p) ∧ (∀ y ∈ R, E.Le p y) ∧
      (eq = true → ∀ y ∈ ys, E.Le p y) ∧ g 20 = off (reg m0 .rdi) (s.sz * pre.length) ∧
      g 21 = BitVec.ofNat 64 (ys.length + 1) ∧ g 30 = BitVec.ofNat 64 Lp.length ∧ Lim1 L g ∧
      st'.data.df = false ∧ (zero = true ↔ Lp = []) ∧ Lp.length + R.length = ys.length ∧
      LimOk s.sz 96 xs m0 (bcut s eq zero) g (limOf (bcut s eq zero)) := by
  obtain ⟨σc, pre, p, ys, M, kk, hP, hMp, hsp, hkM, hz, h30⟩ := hA.p
  have hlen := part_len hP
  have hML : M.length = ys.length := hMp.length_eq
  have hlb := len_bound hpre
  have hk60 : kk < 2 ^ 60 := by have := Nat.mul_le_mul_right xs.length hs.sz8; omega
  have e40 := bk_e40 hs hA h30 hk60
  have hl := bk_lim (xs := xs) (M := M) (eq := eq) (zero := zero) (by rw [hML]; exact hlen) hkM hP.v e40
  have hmem := bk_mem (M := M) hs hpre hS hA hP.mem (by rw [hML]; exact hlen) hkM hz hP.v e40 hm hw hW
  obtain ⟨he, hc, hL, hR⟩ := bk_split (E := E) hMp hsp hkM
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA (by rw [bcut_rs]; rfl) (fun q hq => by
    have : (bcut s eq zero).dirty = frD := by cases eq <;> rfl
    rw [this] at hq; exact List.mem_singleton.mp hq) hm hw hl
  set V := swapL (p :: M) 0 kk with hV
  have hVl : V.length = M.length + 1 := by rw [hV, swapL_length]; rfl
  have hLl : (V.take kk).length = kk := by rw [List.length_take]; omega
  refine ⟨σc, pre, p, ys, V.take kk, V.drop (kk + 1), hrtf hP.now, ?_, hP.perm, hP.done, hP.anc, hc, hL, hR,
    hP.low, hP.v, hP.n, by rw [hLl]; exact h30, hP.lim, (Coarsen.df_leaf hm).trans hP.df, ?_, ?_, hl⟩
  · rw [List.append_assoc, ← he]; exact hmem
  · rw [hz, ← List.length_eq_zero_iff, hLl]
  · rw [hLl, List.length_drop, hVl]; omega

omit [Inhabited α] in
theorem ev_nextV (hs : ShapeOk s) {E0 : Env} {kk : Nat} (h30 : E0.vars 30 = BitVec.ofNat 64 kk) (hk : kk < 2 ^ 60)
    {pre : List α} (h20 : E0.vars 20 = off (reg m0 .rdi) (s.sz * pre.length)) :
    (nextV s).eval E0 = off (reg m0 .rdi) (s.sz * (pre.length + kk + 1)) := by
  rw [nextV, ev_add, hs.hcnt _ kk h30 hk, h20, ev_lit, off, off, BitVec.add_comm (BitVec.ofNat 64 s.sz),
    BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2
  simp only [Nat.mul_add, Nat.mul_one]; omega

/-- **After the equal partition**: its left part and the pivot done, the loop on the right part, no ancestor pivot,
or the small sort's tail call on it. -/
theorem fe_step (C : Code s) (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) (hp : Placed C.code k)
    (hss : UnstableS Stp C.smallL rt S E.At s.sz 0 32 E.Le) {zero : Bool}
    (hA : AtP s k S σ xs m0 (fe s zero) (PFs s E rt S L σ xs m0 true zero) g st) :
    Eventually (step1 Host.exe) (RNext Stp s E k S L rt σ xs m0 (g 21).toNat) st := by
  obtain ⟨lv, hw, hall⟩ := C.wFe zero
  have hA' : AtP s k S σ xs m0 (bcut s true zero) (PFs s E rt S L σ xs m0 true zero) g st := hA
  have hlb := len_bound hpre
  have hsz8 := hs.sz8
  have hx8 := Nat.mul_le_mul_right xs.length hsz8
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold feOk at h
    cases hst : lf.stop with
    | out _ => trivial
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold feOk at h
  set E0 := (fe s zero).envAt k g st.data with hE0
  -- the state after the leaf, from its writes
  have after : writesWithin lf.S (limOf (fe s zero)) = true → backW s zero lf.S.mem = true →
      ∃ σc pre p Lp R, RtNow s.sz rt S σ xs m0 σc st'.data ∧
        ElemsAt E.At s.sz st'.data.dmem (reg m0 .rdi) ((pre ++ Lp ++ [p]) ++ R) ∧
        ((pre ++ Lp ++ [p]) ++ R).Perm xs ∧ Model.Sort.Done E.Le (pre ++ Lp ++ [p]) R ∧
        (nextV s).eval E0 = off (reg m0 .rdi) (s.sz * (pre ++ Lp ++ [p]).length) ∧
        restN.eval E0 = BitVec.ofNat 64 R.length ∧ R.length < (g 21).toNat ∧ Lim L g ∧ st'.data.df = false ∧
        LimOk s.sz 96 xs m0 (fe s zero) g (limOf (fe s zero)) := by
    intro hw' hW
    obtain ⟨σc, pre, p, ys, Lp, R, hrt, hv, hperm, hdone, -, hc, hL, hR, hlow, e20, e21, h30, hlim, hdf, -, hLR, hl⟩ :=
      bk_after hs hpre hS hA' hm hw' hW
    have hlen : pre.length + (ys.length + 1) = xs.length := by simpa using hperm.length_eq
    have hk60 : Lp.length < 2 ^ 60 := by omega
    obtain ⟨hd', hp'⟩ := bk_loop hdone hperm hc hL hR (List.Perm.refl Lp) (eq_sorted hc hL (hlow rfl))
    have hn : ys.length + 1 < 2 ^ 64 := by omega
    refine ⟨σc, pre, p, Lp, R, hrt, by simpa using hv, hp', hd', ?_, ?_, ?_,
      ⟨hlim.2.1, by have := hlim.2.2; omega⟩, hdf, hl⟩
    · rw [ev_nextV hs h30 hk60 e20]; simp; ring_nf
    · rw [ev_restN h30 e21 (by omega) hn]; congr 1; omega
    · rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
  cases hst : lf.stop with
  | out l =>
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hl, h33⟩, htail⟩, hrdi⟩, hrsi⟩, hW⟩ := h
    subst hl
    obtain ⟨σc, pre', p, Lp, R, hrt, hv, hperm, hdone, enx, ern, hlt, hlim, hdf, hlo⟩ := after (ww_of_tailOk htail) hW
    have hRl : R.length < 33 := by
      have := condB_eval hc h33
      rw [ult_lit ern (by omega) (by decide)] at this
      exact of_decide_eq_true this
    exact Eventually.mono (tail_sort E.moves.local E.mapped (by omega) hss hpre hA hm hpc htail hrt hv hperm hdone
      ((hm.regs .rdi _ hrdi).trans enx) ((hm.regs .rsi _ hrsi).trans ern) (Nat.zero_le _) (by omega) hdf)
      fun _ h => .inl h
  | «at» i =>
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hi, h33⟩, hok⟩, hσ⟩, hW⟩ := h
    subst hi
    obtain ⟨σc, pre', p, Lp, R, hrt, hv, hperm, hdone, enx, ern, hlt, hlim, hdf, hlo⟩ :=
      after (ww_of_edgeOk2 hok) hW
    have hRl : 33 ≤ R.length := by
      have := condB_eval hc h33
      rw [ult_lit ern (by omega) (by decide)] at this
      have := of_decide_eq_false this
      omega
    have hAt := into_lp hs hpre hS hA rfl (fun q hq => List.mem_singleton.mp hq) hm hpc hok hlo hσ hdf hrt hv hperm
      hdone enx ern (.inl rfl) hRl hlim
    refine .done _ (.inr ⟨_, hAt, ?_⟩)
    show ((sv _ 21).eval E0).toNat < _
    rw [(σLpOk_parts hσ).2.1, ern, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hlt
  | _ => rw [hst] at h; exact absurd h (by simp)


omit [Inhabited α] in
/-- **After the call on the left part**: the loop on the right part, the pivot the ancestor, or the small sort's
tail call on it. -/
theorem rq_step (C : Code s) (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) (hp : Placed C.code k)
    (hss : UnstableS Stp C.smallL rt S E.At s.sz 0 32 E.Le)
    (hA : AtP s k S σ xs m0 (rq s) (PRq s E rt S L σ xs m0) g st) :
    Eventually (step1 Host.exe) (RNext Stp s E k S L rt σ xs m0 ((g 43).toNat + 1)) st := by
  obtain ⟨hdf, hlim, σc, pre, cur, hrt, hv, hperm, hdone, hne, e41, e42, e43⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := C.wRq
  have hlb := len_bound hpre
  have hsz8 := hs.sz8
  have hx8 := Nat.mul_le_mul_right xs.length hsz8
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have hA0 : (rq s).rs[0]? = some (17, 104) := rfl
  have hAd : ∀ q ∈ (rq s).dirty, q = (0, 0, 96) := fun q h => List.mem_singleton.mp h
  set E0 := (rq s).envAt k g st.data with hE0
  have v43 : (Sym.var 43).eval E0 = BitVec.ofNat 64 cur.length := e43
  have hcl : cur.length < 2 ^ 64 := by omega
  have t43 : (g 43).toNat = cur.length := by rw [e43, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold rqOk at h
    cases hst : lf.stop with
    | out _ => trivial
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold rqOk at h
  cases hst : lf.stop with
  | out l =>
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hl, h33⟩, htail⟩, hrdi⟩, hrsi⟩ := h
    subst hl
    have hw' := ww_of_tailOk htail
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' limF_ok
    have hv' := leaf_keep E.moves.local hpre hS hA hA0 hm hw' limF_fr hperm.length_eq hv
    have hc33 : cur.length < 33 := by
      have := condB_eval hc h33
      rw [ev_not, ult_lit v43 hcl (by decide)] at this
      simpa using this
    exact Eventually.mono (tail_sort E.moves.local E.mapped (by omega) hss hpre hA hm hpc htail (hrtf hrt) hv'
      hperm hdone ((hm.regs .rdi _ hrdi).trans e42) ((hm.regs .rsi _ hrsi).trans e43) (Nat.zero_le _) (by omega)
      ((Coarsen.df_leaf hm).trans hdf)) fun _ h => .inl h
  | «at» i =>
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hi, h33⟩, hok⟩, hσ⟩ := h
    subst hi
    have hw' := ww_of_edgeOk2 hok
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' limF_ok
    have hv' := leaf_keep E.moves.local hpre hS hA hA0 hm hw' limF_fr hperm.length_eq hv
    have hc33 : 33 ≤ cur.length := by
      have := condB_eval hc h33
      rw [ev_not, ult_lit v43 hcl (by decide)] at this
      simpa using this
    have hAt := into_lp hs hpre hS hA hA0 hAd hm hpc hok limF_ok hσ ((Coarsen.df_leaf hm).trans hdf) (hrtf hrt) hv'
      hperm hdone e42 e43 (.inr (.inr ⟨hne, e41⟩)) hc33 ⟨hlim.2.1, by have := hlim.2.2; omega⟩
    refine .done _ (.inr ⟨_, hAt, ?_⟩)
    show ((sv _ 21).eval E0).toNat < _
    rw [(σLpOk_parts hσ).2.1, v43, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, t43]
    omega
  | _ => rw [hst] at h; exact absurd h (by simp)

end

end

end ProverAsm.Bus.X64.Sort.QsL
