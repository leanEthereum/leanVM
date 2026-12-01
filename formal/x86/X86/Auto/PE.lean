module

public import X86.Auto.PEWalks
public import X86.Auto.PEDefs
public import X86.Auto.CarveOff
public meta import X86.Auto.PEWalks
public meta import X86.Sym

/-!
# `multilinear::poly_eval` by autoproof

The loop's head with `j` coefficients still to read (`Inv`: the accumulator `acc m j` in RAX:RDX), coefficient
`j - 1` carved (`InvS`), back from `mul` (`InvC`: the product and the coefficient's words). The coefficients' bytes
are kept from the entry on (`KeepH`): the footprint at a cut allows the heap range, `Post` does not.
-/

namespace X86.Auto.PE

open X86 X86.Sym X86.Cfg X86.Code.F.Multilinear_poly_eval_b6010970 X86.Pilot X86.Model

@[expose] public section

abbrev jN (g : Nat → BitVec 64) : Nat := (g 23).toNat

section
variable [XHostV] {k : Nat} {m : MachineData}

/-- The coefficients' range. -/
abbrev cR (m : MachineData) : List (BitVec 64 × Nat) := [(baseOf m, 16 * nOf m)]

/-- What every cut of the loop keeps: `1 ≤ j ≤ n`, the base, the point, the coefficients' bytes. -/
def Fx (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  1 ≤ jN g ∧ jN g ≤ nOf m ∧ g 18 = baseOf m ∧ g 20 = reg m .rdx ∧ g 21 = reg m .rcx ∧
    (g 22).toNat = 16 * nOf m ∧ KeepH (cR m) m.dmem d.dmem

/-- **The loop's head**: the accumulator in RAX:RDX. -/
def Inv (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Fx m g d ∧ reg d .rax = (acc m (jN g)).extractLsb' 0 64 ∧ reg d .rdx = (acc m (jN g)).extractLsb' 64 64

/-- Coefficient `j - 1` carved. -/
def InvS (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := Inv m g d ∧ g 24 = cA m (jN g - 1)

/-- `mul`'s product of the accumulator and the point. -/
def prod (m : MachineData) (j : Nat) : V := mulF128 (word128 m.dmem tab) (acc m j) (PolyEval.point m)

/-- Back from `mul`: its product, coefficient `j - 1`'s words in R13 and RBP. -/
def InvC (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Fx m g d ∧ g 25 = (prod m (jN g)).extractLsb' 0 64 ∧ g 26 = (prod m (jN g)).extractLsb' 64 64 ∧
    reg d .r13 = word m.dmem (cA m (jN g - 1)) ∧ reg d .rbp = word m.dmem (cA m (jN g - 1) + BitVec.ofNat 64 8)

/-! ## The contract's facts -/

theorem keepC (hpre : Pre m) {d : DataMem} (h : SameOutside m.dmem d (InRange (rspOf m - BitVec.ofNat 64 64) 64)) :
    KeepH (cR m) m.dmem d := by
  intro x hx a ha
  rw [List.mem_singleton] at hx
  subst hx
  refine h a fun hw => ?_
  have h1 := hpre.cNw
  have h2 := hpre.wNw
  have h3 := hpre.cW
  unfold W NoWrap Apart at *
  simp only at ha
  rw [inRange_iff (by omega)] at ha hw
  omega

/-- `G_SPILL` kept through a footprint. -/
theorem tab_keep (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Foot m 64 [] (cR m))) :
    word128 d tab = word128 m.dmem tab := by
  refine hf.word128 fun i hi h => ?_
  have h1 := hpre.tNw
  have h2 := hpre.wNw
  have h3 := hpre.tW
  have h4 := hpre.tC
  have h5 := hpre.cNw
  unfold W NoWrap Apart at *
  rcases h with h | ⟨o, ho, _⟩ | ⟨o, ho, h⟩
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  · cases ho
  · rw [List.mem_singleton] at ho
    subst ho
    simp only at h
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega

omit [XHostV] in
/-- The footprint and the coefficients kept: only `W`'s 64 bytes written. -/
theorem foot_keep {d : DataMem} (hf : SameOutside m.dmem d (Foot m 64 [] (cR m)))
    (hk : KeepH (cR m) m.dmem d) : SameOutside m.dmem d (InRange (W m) 64) := fun a ha => by
  by_cases hc : InRange (baseOf m) (16 * nOf m) a
  · exact hk _ (List.mem_singleton_self _) a hc
  · refine hf a fun h => ?_
    rcases h with h | ⟨o, ho, _⟩ | ⟨o, ho, h⟩
    · exact ha h
    · cases ho
    · rw [List.mem_singleton] at ho
      subst ho
      exact hc h

/-- Coefficient `j - 1` inside the coefficients. -/
theorem elem_within (hpre : Pre m) {j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ nOf m) :
    Within (cA m (j - 1)) 16 (baseOf m) (16 * nOf m) := by
  have := hpre.cNw
  unfold Within NoWrap cA at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
theorem elem_val (x y : BitVec 64) (h1 : 1 ≤ y.toNat) (h2 : 16 * y.toNat < 2 ^ 64) :
    x + y * 16#64 - 16#64 = x + BitVec.ofNat 64 (16 * (y.toNat - 1)) := by
  bv_omega

omit [XHostV] in
theorem pair_halves (x : V) : pair (x.extractLsb' 64 64) (x.extractLsb' 0 64) = x :=
  BitVec.eq_of_lanes128 (BitVec.extractLsb'_append64_lo _ _) (BitVec.extractLsb'_append64_hi _ _)

/-- Coefficient `j - 1`'s words kept. -/
theorem coef_word (hpre : Pre m) {d : DataMem} (hk : KeepH (cR m) m.dmem d) {j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ nOf m)
    {o : Nat} (ho : o ≤ 8) :
    word d (cA m (j - 1) + BitVec.ofNat 64 o) = word m.dmem (cA m (j - 1) + BitVec.ofNat 64 o) :=
  word_congr (hk.at (List.mem_singleton_self _) hpre.cNw (y := cA m (j - 1) + BitVec.ofNat 64 o) (n := 8) (by
    show Within _ 8 (baseOf m) (16 * nOf m)
    have := elem_within hpre h1 h2
    have := hpre.cNw
    unfold Within NoWrap at *
    rw [toNat_add_ofNat _ _ (by omega)]
    omega))

/-- `mul` on the stack: it writes nothing. -/
theorem mulS (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post) :
    StackSpec X86.Code.F.X86_mul_b93ad682.sym FieldMul.Pre FieldMul.Post 0 :=
  ⟨hmul, fun _ _ h => ⟨SameOutside.of_eq h.2.2.1 _, h.2.2.2⟩⟩

/-! ## The steps -/

/-- **The entry**: the loop's head at `j = n`. -/
theorem entry (hp : Placed code k) (hpre : Pre m) :
    Eventually (stepX) (fun st => ∃ g, At2H k m 64 [] cH (Inv m) g st ∧ jN g = nOf m) ⟨m, Host.addrOf k⟩ := by
  have hE : At2H k m 64 [] cE _ _ _ := entryH (Env.wf_of ⟨⟨hpre.wMap, hpre.wNw⟩, trivial⟩
    (List.pairwise_singleton _ _))
  have h16 := n16 hpre
  have hn1 := hpre.n1
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves (fail "no return")
    (auto_add hE cH (Inv m) [Inv, Fx, nOf, baseOf, reg, h16, jN, hax, hdx] with (named ++ [(23, .var 4)])
       pre (have hax := hm.regs .rax (.lit 0) (by decide +kernel)
            have hdx := hm.regs .rdx (.lit 0) (by decide +kernel))
     · exact hpre.cNw
     · exact hpre.cMap.of_kept (hm.kept hE.wf)
     · exact sep_frame rfl (by auto_vc; exact hpre.cW)
     · exact keepC hpre ((At2H.footLeaf hE rfl (by decide +kernel) hm (writesWithin_limOf _) (by decide +kernel)).mono
         fun _ h => foot_nil h)
     all_goals rw [show (m.regs.get64 .rsi).toNat = nOf m from rfl, acc_n]; rfl)
    (fail "no call")

/-- **The call**: coefficient `j - 1` carved, `mul(acc, point)`; back with its product, `j` kept. -/
theorem callStep (hp : Placed code k) (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre
    FieldMul.Post) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 64 [] cH (Inv m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k m 64 [] cC (InvC m) g' st2 ∧ jN g' = jN g) st := by
  obtain ⟨⟨h1, h2, h18, h20, h21, h22, hk⟩, hax, hdx⟩ := id hA.p
  have hnl := hpre.nLt
  have hj : 16 * (g 23).toNat < 2 ^ 64 := by simp only [jN] at h2; omega
  have hS := At2H.carveO hA 24 16 0 elemX (B := cS) (P' := InvS m) (by decide +kernel) (by rw [H_vars rfl]; rfl)
    (by auto_vc [elemX, jX]; rw [h18, h22, elem_val _ _ h1 hj]; exact elem_within hpre h1 h2)
    (by auto_vc [InvS, Inv, Fx, elemX, jX, jN, cA, baseOf])
  obtain ⟨-, h24⟩ := id hS.p
  have hM : Mapped st.data.dmem (carveG cH cS 24 elemX (cH.envAt k g st.data) 24) 16 :=
    hS.wf.mapped 1 _ _ (by rfl)
  have hHS : cS.H k (carveG cH cS 24 elemX (cH.envAt k g st.data)) st.data = cR m := by
    rw [H_vars rfl]
    auto_vc [cR, h18, h22]
  have hHC : cH.H k g st.data = cR m := by rw [H_vars rfl, h18, h22]
  refine hS.walk hp wS (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callStack hS (mulS hmul) (res := [(.rax, 25), (.rdx, 26)]) (B := cC) (P' := InvC m)
       (by decide +kernel) rfl (fun st1 hm hk1 hf _ _ hw _ => ?_) (fun st1 st2 hm hf hq hk2 => ?_) st1 hl).mono
       fun st2 h => ⟨_, h, ?_⟩
     · have hw' : Within (rspOf st1.data) 8 (W m) 72 := by
         unfold Within at hw ⊢
         simpa [W] using hw
       exact ⟨hpre.tMap.of_kept hk1, hpre.tNw, hpre.tAl, mapped_within hw' hpre.wNw (hpre.wMap.of_kept hk1),
         nowrap_within hw' hpre.wNw, (apart_within hw' hpre.tW.symm).symm⟩
     · rw [hHS] at hf hk2
       obtain ⟨hr25, hr26, -, hsv⟩ := hq
       have hp1 : FieldMul.prod st1.data = prod m (jN g) := by
         unfold FieldMul.prod FieldMul.a FieldMul.b prod
         rw [tab_keep hpre hf, reg, reg, reg, reg, hm.regs .rdi (.reg .rax) (by decide +kernel),
           hm.regs .rsi (.reg .rdx) (by decide +kernel), hm.regs .rdx (.var 20) (by decide +kernel),
           hm.regs .rcx (.var 21) (by decide +kernel)]
         show mulF128 _ (pair (reg st.data .rdx) (reg st.data .rax)) (pair (g 21) (g 20)) = _
         rw [hax, hdx, pair_halves, h20, h21]
         rfl
       have h13 := (hsv.1 .r13 rfl).trans (hm.regs .r13 (.load 1 0 8) (by decide +kernel))
       have hbp := (hsv.1 .rbp rfl).trans (hm.regs .rbp (.load 1 8 8) (by decide +kernel))
       rw [ev_load (by rfl) hM (by decide)] at h13 hbp
       auto_vc [InvC, Fx, jN, hr25, hr26, hp1]
       · exact hk.trans hk2
       · rw [reg, h13, h24]
         simpa using coef_word hpre hk h1 h2 (o := 0) (by omega)
       · rw [reg, hbp, h24]
         exact coef_word hpre hk h1 h2 (o := 8) (by omega)
     · auto_vc [jN])

/-- **Back from `mul`**: coefficient `j - 1` added; the head at `j - 1`, or the return at `j = 1`. -/
theorem backStep (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hC : At2H k m 64 [] cC (InvC m) g st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ ∃ g', At2H k m 64 [] cH (Inv m) g' st' ∧ jN g' + 1 = jN g) st := by
  obtain ⟨⟨j1, j2, h18, h20, h21, h22, hk⟩, h25, h26, h13, hbp⟩ := id hC.p
  have hHC : cC.H k g st.data = cR m := by rw [H_vars rfl, h18, h22]
  have hacc := acc_pred m j1 j2
  have hnl := hpre.nLt
  -- the leaf's accumulator: `mul`'s product plus coefficient `j - 1`
  have acc_of : ∀ {d : MachineData}, reg d .rax = g 25 ^^^ reg st.data .r13 → reg d .rdx = g 26 ^^^ reg st.data .rbp →
      reg d .rax = (acc m (jN g - 1)).extractLsb' 0 64 ∧ reg d .rdx = (acc m (jN g - 1)).extractLsb' 64 64 :=
    fun ha hd => ⟨by rw [ha, h25, h13, hacc, lo_xor, w128_lo]; rfl, by rw [hd, h26, hbp, hacc, hi_xor, w128_hi]; rfl⟩
  have regs_of : ∀ {d : MachineData}, Match (cC.envAt k g st.data) wC.S0 d ∨ Match (cC.envAt k g st.data) wC.S1 d →
      reg d .rax = g 25 ^^^ reg st.data .r13 ∧ reg d .rdx = g 26 ^^^ reg st.data .rbp := fun h => by
    rcases h with h | h
    all_goals exact ⟨(h.regs .rax (.bin .xor .W64 (.var 25) (.reg .r13)) (by decide +kernel)).trans rfl,
      (h.regs .rdx (.bin .xor .W64 (.var 26) (.reg .rbp)) (by decide +kernel)).trans rfl⟩
  refine hC.walk hp wC (by walk_ret) ?_
  auto_leaves
    (auto_ret hC
     have hj1 : jN g = 1 := by auto_vc [jN]
     obtain ⟨ha, hd⟩ := regs_of (.inr hm)
     have hacc0 := acc_of ha hd
     rw [hj1] at hacc0
     have hk' := At2H.keepLeaf hC hm (by decide +kernel) (writesWithin_limOf _)
     rw [hHC] at hk' h4
     exact .inl ⟨h1, h2, hacc0.1, hacc0.2, foot_keep h4 (hk.trans hk'), h3⟩)
    (auto_to hC cH (Inv m) [Inv, Fx, jN] with [(23, .bin .sub .W64 (.var 23) (.lit 1))]
       pre (obtain ⟨ha, hd⟩ := regs_of (.inl hm)
            have hk' := At2H.keepLeaf hC hm (by decide +kernel) (writesWithin_limOf _)
            rw [hHC] at hk')
     · exact hk.trans hk'
     all_goals rw [show (g 23 - 1#64).toNat = (g 23).toNat - 1 by auto_bv]
     · exact (acc_of ha hd).1
     · exact (acc_of ha hd).2)
    (fail "no call")

/-- **The contract**: `poly_eval(coeffs, point)` in RDX:RAX, only `W`'s 64 bytes written, `Saved`. -/
theorem spec (hp : Placed code k)
    (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post) :
    Spec (Host.addrOf k) Pre Post := fun m hpre => (entry hp hpre).bind fun _ ⟨g, hH, _⟩ =>
  Sym.loop (Q := Ret m) (fun n st => ∃ g, n = jN g ∧ At2H k m 64 [] cH (Inv m) g st)
    (fun _ _ ⟨_, hn, hH⟩ => (callStep hp hmul hpre hH).bind fun _ ⟨_, hC, hj⟩ =>
      (backStep hp hpre hC).mono fun _ h => h.elim .inl fun ⟨g4, hH4, hj4⟩ => .inr ⟨_, by omega, g4, rfl, hH4⟩)
    ⟨g, rfl, hH⟩

end

end

end X86.Auto.PE
