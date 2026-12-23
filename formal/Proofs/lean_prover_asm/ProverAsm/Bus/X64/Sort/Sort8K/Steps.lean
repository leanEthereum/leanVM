module

public import ProverAsm.Bus.X64.Sort.Sort8K.Inv

/-!
# `sort8_stable`: the two `sort4_stable`s

The edges until the merge, for a monomorph whose edges compute what `Sem` says: from the entry, the first group's
first two comparisons (`e_step`, to `a1`), its next two (`a1_step`, to `b1`), its fifth and the four written to the
scratch with the second group's first two (`b1_step`, to `a2`), the second group's next two (`a2_step`, to `b2`).
`v` holds `xs` at each of these cuts (`v_at`).
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort

set_option Elab.async false

@[expose] public section

/-! ## Arithmetic -/

theorem ofNat_add2 (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem add_sub_ofNat (x : BitVec 64) {a b : Nat} (h : b ≤ a) :
    x + BitVec.ofNat 64 a - BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a - b) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, show b + c = c + b from Nat.add_comm _ _, ← addr_add, BitVec.add_sub_cancel]

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem add_ofNat_zero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- A slice of pairs, element by element. -/
theorem elems_of {d : DataMem} {b : BitVec 64} {L : List (Nat × Nat)}
    (h : ∀ i < L.length, PairAt d (b + BitVec.ofNat 64 (16 * i)) (L.getD i default)) : ElemsAt PairAt 16 d b L :=
  fun i hi => by rw [getD_pair hi]; exact h i hi

/-! ## Edges -/

section
variable [Host] {k : Nat} {m0 : MachineData} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **An edge**: the walk from `A`'s one leaf, at `B`. -/
theorem edge_go {code : List Directive} {jt : List (Nat × Nat)} {cs : List Nat} {σ' : List (Nat × Sym)}
    {p : Nat} {lim : List (Nat × Nat × Nat)} {S0 : SState} (hp : Placed code k)
    (hA : At2 k m0 40 NoOut (Wr m0) A P g st) (hE : Edge code jt cs σ' A B p lim S0) {Q : MachineState → Prop}
    (hnext : ∀ st', Match (A.envAt k g st.data) S0 st'.data → st'.pc = Host.addrOf (k + B.i) → Q st') :
    Eventually (step1 Host.exe) Q st :=
  At2.walk hp hA hE.1 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (hnext st' hm hpc), trivial⟩

omit [Host] in
/-- A leaf's writes, from the fast check. -/
theorem ww_of {k0 : Nat} {σ' : List (Nat × Sym)} {p : Nat} {Sy : SState} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF k0 σ' A B p Sy lim = true) : writesWithin Sy lim = true := by
  have h := edgeOk2_of_edgeOkF hok
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

/-- The fixed ghosts across an edge. -/
theorem fixed_of_edge {σ' : List (Nat × Sym)} {p : Nat} {Sy : SState} {lim : List (Nat × Nat × Nat)}
    (hf : Fixed m0 40 g) (hok : edgeOkF 18 σ' A B p Sy lim = true) (d : MachineData) :
    Fixed m0 40 (gOf σ' (A.envAt k g d)) := by
  have h := edgeOk2_of_edgeOkF hok
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact hf.of_low fun j hj => by simp only [gOf, fixed_sv h.1.1.1.1.1.1.1.1 hj]; rfl

/-- **Into a cut before the merge**: its regions `A`'s, the leaf's writes in the frame, `dst` and the scratch. -/
theorem next_pre {Sy : SState} {st' : MachineState} (hl : Lay m0) (hA : At2 k m0 40 NoOut (Wr m0) A P g st)
    (hRA : A.rs = rs0) (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σ' A B 4 Sy lim = true)
    (hRB : B.rs = rs0) (hdB : B.dirty = [(0, 0, 40)]) (hal : B.aliases = []) {dA : List (Nat × Nat × Nat)}
    (hdA : A.dirty = dA) (hlim : LimOk 2 3 (dA ++ lim))
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ' (A.envAt k g st.data)) st'.data) :
    At2 k m0 40 NoOut (Wr m0) B P' (gOf σ' (A.envAt k g st.data)) st' := by
  have hR := regions_rs0 hA.fixed hRA st.data (k := k)
  have hR' := regions_rs0 (fixed_of_edge (k := k) hA.fixed hok st.data) hRB st'.data (k := k)
  refine hA.nextF hm hpc hok (fresh2_none (by rw [hRB]; decide)) (by rw [hal]; intro q hq; cases hq) hbd
    (fun a h => h.elim (fun h => (cov (g := gOf σ' (A.envAt k g st.data)) hl (hdA ▸ hlim) (by rw [hR]; rfl)
      (by rw [hR]; rfl) (by rw [hR]; rfl) h).elim
        (fun hf => .inl (by rw [hdB]; exact fr_dirty hl (by rw [hR']; rfl) hf)) .inr) .inr) hP

variable {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)}

/-- **`v` holds `xs`** at a cut before the merge. -/
theorem v_at (hpre : Sort8Pre rt S σ PairAt 16 xs m0) (hS : 40 ≤ S) (hA : At2 k m0 40 NoOut (Wr m0) A P g st)
    (hrs : A.rs = rs0) {dA : List (Nat × Nat × Nat)} (hd : A.dirty = dA) (hdl : LimOk 2 3 dA) : ElemsAt PairAt 16 st.data.dmem (reg m0 .rdi) xs := by
  have hl := lay_of hpre hS
  have hR := regions_rs0 hA.fixed hrs st.data (k := k)
  have hv := hpre.2.2.1
  have hlen : xs.length = 8 := hpre.2.1
  refine ElemsAt.of_eq pairAt_local hv fun i hi => hA.frame _ fun h => ?_
  rw [hlen] at hi
  have ht := add_toNat hl.v hi
  have hfv := hl.fv
  have hdv := hl.dv
  have hcv := hl.cv
  have f40 := hl.f40
  have := hl.f
  unfold Apart at hfv hdv hcv
  rcases h with h | h | h | h
  · rcases cov (g := g) hl (iD := 2) (iC := 3) (hd ▸ hdl) (by rw [hR]; rfl) (by rw [hR]; rfl) (by rw [hR]; rfl) h with ⟨h1, h2⟩ | h | h
    · omega
    · rw [inRange_iff hl.d] at h; omega
    · rw [inRange_iff hl.c] at h; omega
  · unfold Wr at h
    rcases h with h | h
    · rw [inRange_iff hl.d] at h; omega
    · rw [inRange_iff hl.c] at h; omega
  · exact h
  · have := ElemsAt.mapped pairAt_mapped hv i (by rw [hlen]; exact hi)
    unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this

end

/-! ## The comparisons, on the elements -/

section
variable {lt : Nat × Nat → Nat × Nat → Bool} {xs : List (Nat × Nat)} {E : Env}

theorem c1E_eq (hv : ∀ i < 8, elAt E 1 (16 * i) = xs.getD i default) {i0 : Nat} (hi0 : i0 ≤ 4) :
    c1E lt E i0 = k1 lt (grp xs i0) := by
  simp only [c1E, k1, grp, Nat.add_zero, hv (i0 + 1) (by omega), hv i0 (by omega)]

theorem c2E_eq (hv : ∀ i < 8, elAt E 1 (16 * i) = xs.getD i default) {i0 : Nat} (hi0 : i0 ≤ 4) :
    c2E lt E i0 = k2 lt (grp xs i0) := by
  simp only [c2E, k2, grp, hv (i0 + 3) (by omega), hv (i0 + 2) (by omega)]

/-- **`ca`'s ghosts** from the first two comparisons. -/
theorem pa_of [Kraken.Labels] {σ' : List (Nat × Sym)} (hv : ∀ i < 8, elAt E 1 (16 * i) = xs.getD i default)
    {i0 : Nat} (hi0 : i0 ≤ 4) (h : SigA lt σ' E i0) :
    gOf σ' E 18 = BitVec.ofNat 64 (16 * (k1 lt (grp xs i0)).toNat) ∧
      gOf σ' E 19 = BitVec.ofNat 64 (16 * (!k1 lt (grp xs i0)).toNat) ∧
      gOf σ' E 20 = BitVec.ofNat 64 (16 * (k2 lt (grp xs i0)).toNat) ∧
      gOf σ' E 21 = BitVec.ofNat 64 (16 * (3 - (k2 lt (grp xs i0)).toNat)) := by
  obtain ⟨h18, h19, h20, h21⟩ := h
  rw [h18, h19, h20, h21, c1E_eq hv hi0, c2E_eq hv hi0]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **`cb`'s ghosts** from the next two comparisons, at a cut with `ca`'s. -/
theorem pb_of [Kraken.Labels] {σ' : List (Nat × Sym)} (hv : ∀ i < 8, elAt E 1 (16 * i) = xs.getD i default)
    {i0 : Nat} (hi0 : i0 ≤ 4)
    (h18 : E.vars 18 = BitVec.ofNat 64 (16 * (k1 lt (grp xs i0)).toNat))
    (h19 : E.vars 19 = BitVec.ofNat 64 (16 * (!k1 lt (grp xs i0)).toNat))
    (h20 : E.vars 20 = BitVec.ofNat 64 (16 * (k2 lt (grp xs i0)).toNat))
    (h21 : E.vars 21 = BitVec.ofNat 64 (16 * (3 - (k2 lt (grp xs i0)).toNat))) (h : SigB lt σ' E i0) :
    gOf σ' E 22 = BitVec.ofNat 64 (16 * (i0 + jMin lt (grp xs i0))) ∧
      gOf σ' E 23 = BitVec.ofNat 64 (16 * (i0 + jMax lt (grp xs i0))) ∧
      gOf σ' E 24 = BitVec.ofNat 64 (16 * (i0 + jUL lt (grp xs i0))) ∧
      gOf σ' E 25 = BitVec.ofNat 64 (16 * (i0 + jUR lt (grp xs i0))) := by
  have b1 : (k1 lt (grp xs i0)).toNat ≤ 1 := Bool.toNat_le _
  have b1' : (!k1 lt (grp xs i0)).toNat ≤ 1 := Bool.toNat_le _
  have b2 : (k2 lt (grp xs i0)).toNat ≤ 1 := Bool.toNat_le _
  have t18 : (E.vars 18).toNat = 16 * (k1 lt (grp xs i0)).toNat := by rw [h18, toNat_ofNat_lt (by omega)]
  have t19 : (E.vars 19).toNat = 16 * (!k1 lt (grp xs i0)).toNat := by rw [h19, toNat_ofNat_lt (by omega)]
  have t20 : (E.vars 20).toNat = 16 * (k2 lt (grp xs i0)).toNat := by rw [h20, toNat_ofNat_lt (by omega)]
  have t21 : (E.vars 21).toNat = 16 * (3 - (k2 lt (grp xs i0)).toNat) := by rw [h21, toNat_ofNat_lt (by omega)]
  have eA := jA_eq lt (grp xs i0)
  have eB := jB_eq lt (grp xs i0)
  have eC := jC_eq lt (grp xs i0)
  have eD := jD_eq lt (grp xs i0)
  have y : ∀ j < 4, elAt E 1 (16 * (i0 + j)) = grp xs i0 j := fun j hj => hv _ (by omega)
  have hk3 : c3E lt E i0 = k3 lt (grp xs i0) := by
    unfold c3E k3
    rw [t20, t18, show 16 * i0 + 32 + 16 * (k2 lt (grp xs i0)).toNat = 16 * (i0 + jC lt (grp xs i0)) by omega,
      show 16 * i0 + 16 * (k1 lt (grp xs i0)).toNat = 16 * (i0 + jA lt (grp xs i0)) by omega,
      y _ (by omega), y _ (by omega)]
  have hk4 : c4E lt E i0 = k4 lt (grp xs i0) := by
    unfold c4E k4
    rw [t21, t19, show 16 * i0 + 16 * (3 - (k2 lt (grp xs i0)).toNat) = 16 * (i0 + jD lt (grp xs i0)) by omega,
      show 16 * i0 + 16 * (!k1 lt (grp xs i0)).toNat = 16 * (i0 + jB lt (grp xs i0)) by omega,
      y _ (by omega), y _ (by omega)]
  have oA' : oA E i0 = BitVec.ofNat 64 (16 * (i0 + jA lt (grp xs i0))) := by
    rw [oA, h18, ofNat_add2]; congr 1; omega
  have oB' : oB E i0 = BitVec.ofNat 64 (16 * (i0 + jB lt (grp xs i0))) := by
    rw [oB, h19, ofNat_add2]; congr 1; omega
  have oC' : oC E i0 = BitVec.ofNat 64 (16 * (i0 + jC lt (grp xs i0))) := by
    rw [oC, h20, ofNat_add2]; congr 1; omega
  have oD' : oD E i0 = BitVec.ofNat 64 (16 * (i0 + jD lt (grp xs i0))) := by
    rw [oD, h21, ofNat_add2]; congr 1; omega
  obtain ⟨g22, g23, g24, g25⟩ := h
  rw [g22, g23, g24, g25, hk3, hk4, oA', oB', oC', oD']
  unfold jMin jMax jUL jUR
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases k3 lt (grp xs i0) <;> cases k4 lt (grp xs i0) <;> rfl

/-- **The fifth comparison**, at a cut with `cb`'s ghosts. -/
theorem c5E_eq (hv : ∀ i < 8, elAt E 1 (16 * i) = xs.getD i default) {i0 : Nat} (hi0 : i0 ≤ 4)
    (h24 : E.vars 24 = BitVec.ofNat 64 (16 * (i0 + jUL lt (grp xs i0))))
    (h25 : E.vars 25 = BitVec.ofNat 64 (16 * (i0 + jUR lt (grp xs i0)))) :
    c5E lt E = k5 lt (grp xs i0) := by
  obtain ⟨-, -, hl, hr⟩ := picks_lt lt (grp xs i0)
  unfold c5E k5
  rw [h24, h25, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), hv _ (by omega), hv _ (by omega)]
  rfl

/-- **The four `sort4_stable` writes**, at a cut with `cb`'s ghosts: the group's run, from byte `o` of the
scratch. -/
theorem copy_run [Kraken.Labels] {Sy : SState} {d' : MachineData} (hm : Match E Sy d') {o : Nat}
    (hc : CopyRun lt Sy o) {b : BitVec 64} (hb : E.regions[3]? = some (b, 128)) (ho : o + 64 ≤ 128)
    (hv : ∀ i < 8, elAt E 1 (16 * i) = xs.getD i default) {i0 : Nat} (hi0 : i0 ≤ 4)
    (h22 : E.vars 22 = BitVec.ofNat 64 (16 * (i0 + jMin lt (grp xs i0))))
    (h23 : E.vars 23 = BitVec.ofNat 64 (16 * (i0 + jMax lt (grp xs i0))))
    (h24 : E.vars 24 = BitVec.ofNat 64 (16 * (i0 + jUL lt (grp xs i0))))
    (h25 : E.vars 25 = BitVec.ofNat 64 (16 * (i0 + jUR lt (grp xs i0)))) :
    PairAt d'.dmem (b + BitVec.ofNat 64 o) ((run4 lt (grp xs i0)).getD 0 default) ∧
      PairAt d'.dmem (b + BitVec.ofNat 64 (o + 16)) ((run4 lt (grp xs i0)).getD 1 default) ∧
      PairAt d'.dmem (b + BitVec.ofNat 64 (o + 32)) ((run4 lt (grp xs i0)).getD 2 default) ∧
      PairAt d'.dmem (b + BitVec.ofNat 64 (o + 48)) ((run4 lt (grp xs i0)).getD 3 default) := by
  obtain ⟨hmin, hmax, hl, hr⟩ := picks_lt lt (grp xs i0)
  have h5 := c5E_eq hv hi0 h24 h25
  obtain ⟨w0, w1, w2, w3⟩ := hc
  refine ⟨copy_pair hm w0 hb (by omega) ?_, copy_pair hm w1 hb (by omega) ?_, copy_pair hm w2 hb (by omega) ?_,
    copy_pair hm w3 hb (by omega) ?_⟩
  · show elAt E 1 (E.vars 22).toNat = _
    rw [h22, toNat_ofNat_lt (by omega), hv _ (by omega)]; rfl
  · show elAt E 1 (if c5E lt E then E.vars 25 else E.vars 24).toNat = _
    rw [h5, h24, h25]
    simp only [run4, List.getD_cons_succ, List.getD_cons_zero]
    cases k5 lt (grp xs i0) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [toNat_ofNat_lt (by omega), hv _ (by omega)] <;> rfl
  · show elAt E 1 (if c5E lt E then E.vars 24 else E.vars 25).toNat = _
    rw [h5, h24, h25]
    simp only [run4, List.getD_cons_succ, List.getD_cons_zero]
    cases k5 lt (grp xs i0) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [toNat_ofNat_lt (by omega), hv _ (by omega)] <;> rfl
  · show elAt E 1 (E.vars 23).toNat = _
    rw [h23, toNat_ofNat_lt (by omega), hv _ (by omega)]; rfl

end

/-! ## The steps -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData} {k : Nat}
  {s : Shape} {W : Walks s} (M : Sem W)

/-- `v`'s elements, read through region 1 of a cut before the merge. -/
theorem rdV (hpre : Sort8Pre rt S σ PairAt 16 xs m0) {c : Cut2} {g : Nat → BitVec 64} (hf : Fixed m0 40 g)
    (hrs : c.rs = rs0) {d : MachineData} (hv : ElemsAt PairAt 16 d.dmem (reg m0 .rdi) xs) :
    ∀ i < 8, elAt (c.envAt k g d) 1 (16 * i) = xs.getD i default := fun i hi =>
  elAt_eq (by rw [regions_rs0 hf hrs]; rfl) (pair_of hv (by rw [hpre.2.1]; exact hi))

omit [Host] in
theorem pa_bounds (lt : Nat × Nat → Nat × Nat → Bool) (y : Nat → Nat × Nat) :
    16 * (k1 lt y).toNat < 17 ∧ 16 * (!k1 lt y).toNat < 17 ∧ 16 * (k2 lt y).toNat < 17 ∧
      16 * (3 - (k2 lt y).toNat) < 49 := by
  have := Bool.toNat_le (k1 lt y)
  have := Bool.toNat_le (!k1 lt y)
  have := Bool.toNat_le (k2 lt y)
  omega

include M in
/-- **From the entry** to `a1`: the first group's first two comparisons. -/
theorem e_step (hp : Placed W.code k) (hpre : Sort8Pre rt S σ PairAt 16 xs m0) (hS : 40 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 40 NoOut (Wr m0) (a1 s) (PA M.lt rt σ xs 0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hl := lay_of hpre hS
  have hA := entry_at (k := k) pairAt_mapped hpre hS
  have hv := rdV (k := k) (c := entry) hpre hA.fixed rfl (v_at hpre hS hA rfl (dA := []) rfl (by decide))
  have hR := regions_rs0 (k := k) hA.fixed (c := entry) rfl m0
  refine edge_go hp hA W.wE fun st' hm hpc => ⟨_, next_pre hl hA rfl hm hpc W.wE.2 rfl rfl rfl (dA := []) rfl (by decide) ?_ ?_⟩
  · have b := pa_bounds M.lt (grp xs 0)
    obtain ⟨h18, h19, h20, h21⟩ := pa_of hv (by decide) (M.sigA0 _)
    simp only [a1, ca, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> show (gOf _ _ _).toNat < _
    · rw [h18, toNat_ofNat_lt (by omega)]; omega
    · rw [h19, toNat_ofNat_lt (by omega)]; omega
    · rw [h20, toNat_ofNat_lt (by omega)]; omega
    · rw [h21, toNat_ofNat_lt (by omega)]; omega
  · exact ⟨⟨(Coarsen.df_leaf hm).trans hA.p.1, inv_leaf (iD := 2) (iC := 3) hpre hS rfl hA.wf hm (ww_of W.wE.2) (by decide)
      (by rw [hR]; rfl) (by rw [hR]; rfl) (by rw [hR]; rfl) hA.p.2⟩, pa_of hv (by decide) (M.sigA0 _)⟩


include M in
/-- **`sort4_stable`'s next two comparisons**, on the group from `i0`: from `ca` to `cb`. Memory but the frame is
kept, so a fact `X` of it holds on. -/
theorem ab_step (hp : Placed W.code k) (hpre : Sort8Pre rt S σ PairAt 16 xs m0) (hS : 40 ≤ S) {i0 o iA iB : Nat}
    (ho : o = 16 * i0) (hi0 : i0 ≤ 4) {S0 : SState}
    (hE : Edge W.code W.jt (cuts s) (W.σB o) (ca s iA o) (cb s iB o) 4 [] S0)
    (hsig : ∀ [Kraken.Labels] (E : Env), SigB M.lt (W.σB o) E i0) {X : DataMem → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : ∀ g d, P g d → PA M.lt rt σ xs i0 g d ∧ X d.dmem)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 40 NoOut (Wr m0) (ca s iA o) P g st)
    (hX : ∀ d', SameOutside st.data.dmem d' (Fr m0) → X d') :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 40 NoOut (Wr m0) (cb s iB o)
      (fun g d => PB M.lt rt σ xs i0 g d ∧ X d.dmem) g' st') st := by
  have hl := lay_of hpre hS
  obtain ⟨⟨⟨hdf, hinv⟩, h18, h19, h20, h21⟩, -⟩ := hP _ _ hA.p
  have hv := rdV (k := k) (c := ca s iA o) hpre hA.fixed rfl (v_at hpre hS hA rfl (dA := [(0, 0, 40)]) rfl (by decide))
  have hR := regions_rs0 (k := k) hA.fixed (c := ca s iA o) rfl st.data
  obtain ⟨g22, g23, g24, g25⟩ := pb_of hv hi0 h18 h19 h20 h21 (hsig _)
  obtain ⟨b1, b2, b3, b4⟩ := picks_lt M.lt (grp xs i0)
  refine edge_go hp hA hE fun st' hm hpc => ⟨_, next_pre hl hA rfl hm hpc hE.2 rfl rfl rfl (dA := [(0, 0, 40)]) rfl (by decide) ?_
    ⟨⟨⟨(Coarsen.df_leaf hm).trans hdf, inv_leaf (iD := 2) (iC := 3) hpre hS rfl hA.wf hm (ww_of hE.2)
      (by decide) (by rw [hR]; rfl) (by rw [hR]; rfl) (by rw [hR]; rfl) hinv⟩, g22, g23, g24, g25⟩,
      hX _ ((hm.sameOutside_within hA.wf (ww_of hE.2)).mono fun a h => fr_of hl (by rw [hR]; rfl) h)⟩⟩
  subst ho
  simp only [cb, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> show (gOf _ _ _).toNat < _
  · rw [g22, toNat_ofNat_lt (by omega)]; omega
  · rw [g23, toNat_ofNat_lt (by omega)]; omega
  · rw [g24, toNat_ofNat_lt (by omega)]; omega
  · rw [g25, toNat_ofNat_lt (by omega)]; omega

include M in
/-- **The first group's fifth comparison and its run** written to the scratch's first four, then the second group's
first two comparisons: from `b1` to `a2`. -/
theorem b1_step (hp : Placed W.code k) (hpre : Sort8Pre rt S σ PairAt 16 xs m0) (hS : 40 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : ∀ g d, P g d → PB M.lt rt σ xs 0 g d)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 40 NoOut (Wr m0) (b1 s) P g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 40 NoOut (Wr m0) (a2 s)
      (fun g d => PA M.lt rt σ xs 4 g d ∧ ElemsAt PairAt 16 d.dmem (reg m0 .rdx) (run0 M.lt xs)) g' st') st := by
  have hl := lay_of hpre hS
  obtain ⟨⟨hdf, hinv⟩, h22, h23, h24, h25⟩ := hP _ _ hA.p
  have hv := rdV (k := k) (c := b1 s) hpre hA.fixed rfl (v_at hpre hS hA rfl (dA := [(0, 0, 40)]) rfl (by decide))
  have hR := regions_rs0 (k := k) hA.fixed (c := b1 s) rfl st.data
  have bd := pa_bounds M.lt (grp xs 4)
  obtain ⟨h18, h19, h20, h21⟩ := pa_of hv (i0 := 4) (by decide) (M.sigA4 _)
  refine edge_go hp hA W.wB1 fun st' hm hpc => ⟨_, next_pre hl hA rfl hm hpc W.wB1.2 rfl rfl rfl (dA := [(0, 0, 40)]) rfl (by decide) ?_
    ⟨⟨⟨(Coarsen.df_leaf hm).trans hdf, inv_leaf (iD := 2) (iC := 3) hpre hS rfl hA.wf hm (ww_of W.wB1.2)
      (by decide) (by rw [hR]; rfl) (by rw [hR]; rfl) (by rw [hR]; rfl) hinv⟩, h18, h19, h20, h21⟩, ?_⟩⟩
  · simp only [a2, ca, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> show (gOf _ _ _).toNat < _
    · rw [h18, toNat_ofNat_lt (by omega)]; omega
    · rw [h19, toNat_ofNat_lt (by omega)]; omega
    · rw [h20, toNat_ofNat_lt (by omega)]; omega
    · rw [h21, toNat_ofNat_lt (by omega)]; omega
  · obtain ⟨w0, w1, w2, w3⟩ := copy_run hm M.runB1 (o := 0) (by rw [hR]; rfl) (by decide) hv (i0 := 0) (by decide)
      h22 h23 h24 h25
    refine elems_of fun i hi => ?_
    match i, hi with
    | 0, _ => exact w0
    | 1, _ => exact w1
    | 2, _ => exact w2
    | 3, _ => exact w3

end

end

end ProverAsm.Bus.X64.Sort.Sort8K
