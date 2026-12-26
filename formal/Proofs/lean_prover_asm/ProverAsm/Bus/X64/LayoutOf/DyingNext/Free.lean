module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Desc

/-!
# `dying_next`: a call of `free`

`free_step`: a call leaf of `free` on a tree block `x` not yet freed, from a cut with the standard
regions only, the leaf writing only the return address. `free`'s footprint (the runtime's memory,
its scratch stack, the block) misses the cut's regions (`std_not_rc`, `got_not_rc`); after the
call the memory has `x` freed and the iterator as before, and the cut after it holds. Shared by the
climb's `free` (`cc`) and the end's (`zl`, `zc`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (rsp_sub unm_of_kept)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st1 : MachineState}

/-- **A byte of the frame, the result or the iterator** is not in `free`'s footprint. -/
theorem std_not_rc (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S) (hSr : Sr + 64 ≤ S)
    {F : List (BitVec 64 × Nat)} (hF : ∀ f ∈ F, f ∈ fr.blocks) {σ : RtState} {d : MachineData}
    (hrt : RtI rt σ0 m0 F σ d) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    {x : BitVec 64 × Nat} (hx : x ∈ fr.blocks) {a : BitVec 64} (ha : Wide m0 a) :
    ¬(σ.own a ∨ scratch d Sr a ∨ InRange x.1 x.2 a) := by
  obtain ⟨hmap, hown, hnb, -, -⟩ := stdW_facts hpre hS ha
  rintro (h | h | h)
  · rcases hrt.2.1 a h with h | h | ⟨f, hf, hin⟩
    · exact hown h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap
    · exact hnb ⟨f, hF f hf, hin⟩
  · obtain ⟨-, hlt, hsr⟩ := callee_out hpre hSr hd h
    obtain ⟨hS0, hS1⟩ := stack_bounds hpre
    obtain ⟨-, -, -, -, -, ⟨hall, -⟩, -, -⟩ := pre_parts hpre
    obtain ⟨⟨hnwI, hapI⟩, -⟩ := hall (reg m0 .rsi, 72) (by simp)
    obtain ⟨⟨hnwO, hapO⟩, -⟩ := hall (reg m0 .rdi, 24) (by simp)
    have hsub := rsp_sub (x := rspOf m0) hS0
    unfold scratchRet at hsr
    rw [inRange_iff (by rw [hsub]; omega), hsub] at hsr
    unfold NoWrap at hnwI hnwO
    unfold Apart at hapI hapO
    rw [hsub] at hapI hapO
    simp only at hnwI hnwO hapI hapO
    unfold Wide at ha
    omega
  · exact hnb ⟨x, hx, h⟩

/-- **A byte of `free`'s GOT slot** is not in `free`'s footprint. -/
theorem got_not_rc (hpre : DyingNextPre rt S σ0 fr m0) (hSr : Sr + 64 ≤ S)
    {F : List (BitVec 64 × Nat)} (hF : ∀ f ∈ F, f ∈ fr.blocks) {σ : RtState} {d : MachineData}
    (hrt : RtI rt σ0 m0 F σ d) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    {x : BitVec 64 × Nat} (hx : x ∈ fr.blocks) {i : Nat} (hi : i < 8) :
    ¬(σ.own (gotAddr "free" + BitVec.ofNat 64 i) ∨ scratch d Sr (gotAddr "free" + BitVec.ofNat 64 i) ∨
      InRange x.1 x.2 (gotAddr "free" + BitVec.ofNat 64 i)) := by
  obtain ⟨hrt0, -, -, -, -, -, ⟨-, hso⟩, -⟩ := pre_parts hpre
  have hfree : ("free" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
  have hmap := (hrt0.2.2.2.2.1.1 "free" hfree).1.1 i hi
  rintro (h | h | h)
  · rcases hrt.2.1 _ h with h | h | ⟨f, hf, hin⟩
    · exact hso "free" (by simp) i hi h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap
    · obtain ⟨-, -, hga, -⟩ := blk_facts hpre (hF f hf)
      exact hga "free" hfree i hi hin
  · have hsr : scratchRet d Sr (gotAddr "free" + BitVec.ofNat 64 i) := by
      obtain ⟨hS0, hS1⟩ := stack_bounds hpre
      have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
      unfold scratch at h
      unfold scratchRet
      rw [hd] at h ⊢
      have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 64 - Sr :=
        by rw [rsp_sub (by omega), h64]
      rw [inRange_iff (by omega), h3] at h ⊢
      omega
    exact hrt0.2.2.2.2.2 "free" hfree i hi (callee_stack hpre hSr hd hsr).1
  · obtain ⟨-, -, hga, -⟩ := blk_facts hpre hx
    exact hga "free" hfree i hi h

/-- **A byte of a live tree block not freed**, other than `x`, is not in `free`'s footprint. -/
theorem blk_not_rc (hpre : DyingNextPre rt S σ0 fr m0) (hSr : Sr + 64 ≤ S)
    {F : List (BitVec 64 × Nat)} (hF : ∀ f ∈ F, f ∈ fr.blocks) {σ : RtState} {d : MachineData}
    (hrt : RtI rt σ0 m0 F σ d) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    {x : BitVec 64 × Nat} (hx : x ∈ fr.blocks) {y : BitVec 64 × Nat} (hy : y ∈ fr.blocks) (hyF : y ∉ F)
    (hyx : y ≠ x) {j : Nat} (hj : j < y.2) :
    ¬(σ.own (y.1 + BitVec.ofNat 64 j) ∨ scratch d Sr (y.1 + BitVec.ofNat 64 j) ∨
      InRange x.1 x.2 (y.1 + BitVec.ofNat 64 j)) := by
  obtain ⟨⟨-, hapS⟩, hown, -, hmap, hnw, -⟩ := blk_facts hpre hy
  have hin : InRange y.1 y.2 (y.1 + BitVec.ofNat 64 j) := inRange_off hj (blk_lt hpre hy)
  have hyn := inRange_nat hnw hin
  have hpw := blk_apart hpre
  rintro (h | h | h)
  · rcases hrt.2.1 _ h with h | h | ⟨f, hf, hinf⟩
    · exact hown j hj h
    · have := hmap j hj; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · have hfy : f ≠ y := fun he => hyF (he ▸ hf)
      have hap := apart_of_mem hpw (hF f hf) hy hfy
      obtain ⟨-, -, -, -, hnwf, -⟩ := blk_facts hpre (hF f hf)
      have := inRange_nat hnwf hinf
      unfold Apart at hap; omega
  · obtain ⟨-, -, hsr⟩ := callee_out hpre hSr hd h
    obtain ⟨hS0, hS1⟩ := stack_bounds hpre
    unfold scratchRet at hsr
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hsr
    unfold Apart at hapS
    rw [rsp_sub hS0] at hapS
    omega
  · have hap := apart_of_mem hpw hy hx hyx
    obtain ⟨-, -, -, -, hnwx, -⟩ := blk_facts hpre hx
    have := inRange_nat hnwx h
    unfold Apart at hap; omega

omit [Host] in
/-- The ghosts after a call with no results are the cut's. -/
theorem gC_nil [Kraken.Labels] (env : Env) (d2 : MachineData) : gC [] [] [] env d2 = env.vars := by
  funext j; rfl

/-- **A call of `free`** on the tree block `x`, not yet freed, its address in RDI. -/
theorem free_step (hfree : FreeSpec rt Sr) (hSr : Sr + 64 ≤ S) (hpre : DyingNextPre rt S σ0 fr m0)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st (Rl σ0 fr)) (hc : Std A = true) (hlen : A.rs.length ≤ 5)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i))
    (hww : writesWithin Sy [(0, 0, 8)] = true) (hrspS : Sy.reg .rsp = some (.ptr 0 0))
    (hrdiS : Sy.reg .rdi = some (.var 19))
    {x : BitVec 64 × Nat} (hx : x ∈ fr.blocks) {F : List (BitVec 64 × Nat)} (hxF : x ∉ F)
    (hF : ∀ f ∈ F, f ∈ fr.blocks) (hFT : ∀ f ∈ F, f ∈ fr.step.2.2) (hxT : x ∈ fr.step.2.2)
    (h19 : g 19 = x.1) (hM : Mem rt σ0 m0 fr.blocks F st.data)
    (h4 : ∀ b n, (A.regions g)[4]? = some (b, n) →
      ∃ y, Live fr.blocks F y ∧ y ≠ x ∧ b = y.1 ∧ n ≤ y.2)
    (hi : B.i = i) {p : Nat} {res : List (Reg64 × Nat)}
    (hres : ∀ q ∈ res, Sy.reg q.1 = some (.var q.2) ∧ calleeSaved q.1 = true)
    (hok : callOk2 [] res [] A B p Sy [(0, 0, 8)] [] [] = true)
    (hcov : (A.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf res []) A B) = true)
    (hal : B.aliases = []) (hbd : B.bounds = [])
    (hfresh : ∀ d2 : MachineData, Fresh2 m0 d2 (Out σ0 S m0 fr.blocks) B g p)
    (hP' : ∀ d2 : MachineData, Mem rt σ0 m0 fr.blocks (F ++ [x]) d2 →
      (∀ j < 72, d2.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 j) =
        st.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 j)) → P' g d2) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn B P' g st2 (Rl σ0 fr)) st1 := by
  have hS : 64 ≤ S := by omega
  obtain ⟨r0, r1, r2, r3⟩ := std_regions hA hc
  rw [got18 hA hc] at r3
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (Rl σ0 fr) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrspS]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq r0]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = x.1 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdiS]
    exact h19
  have hM1 := mem_leaf hpre hS hA hc hm hww (by decide) hF hM
  obtain ⟨hdf1, ⟨σ, hrt⟩, hkeep⟩ := hM1
  obtain ⟨hPc, -⟩ := free_pre hpre hSr hrsp hk0 hF hrt hx hxF hrdi hdf1
  -- a byte of the cut's regions
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ j < n, ¬(σ.own (b + BitVec.ofNat 64 j) ∨ scratch st1.data Sr (b + BitVec.ofNat 64 j) ∨
        InRange x.1 x.2 (b + BitVec.ofNat 64 j)) := fun r b n hr j hj => by
    replace hr : (A.regions g)[r]? = some (b, n) := hr
    have hr4 : r < 5 := by have := regions_lt (B := A.toCut) (g' := g) hr; omega
    have hnw : b.toNat + n ≤ 2 ^ 64 := hA.wf.noWrap r b n (show (A.envAt k g st.data).regions[r]? = some (b, n) from hr)
    have hbj : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := toNat_add_ofNat _ _ (by omega)
    obtain ⟨hS0, hS1⟩ := stack_bounds hpre
    have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
    match r, hr4 with
    | 0, _ =>
      rw [r0, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
      refine std_not_rc hpre hS hSr hF hrt hrsp hx (.inl ?_)
      rw [hbj, hlo]; omega
    | 1, _ =>
      rw [r1, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
      exact std_not_rc hpre hS hSr hF hrt hrsp hx (.inr (.inl (by rw [hbj]; omega)))
    | 2, _ =>
      rw [r2, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
      exact std_not_rc hpre hS hSr hF hrt hrsp hx (.inr (.inr (by rw [hbj]; omega)))
    | 3, _ =>
      rw [r3, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
      exact got_not_rc hpre hSr hF hrt hrsp hx hj
    | 4, _ =>
      obtain ⟨y, ⟨hy, hyF⟩, hyx, rfl, hny⟩ := h4 b n hr
      exact blk_not_rc hpre hSr hF hrt hrsp hx hy hyF hyx (by omega)
  refine Eventually.mono (At2.call hA hm hpc (hfree σ x.2) ⟨hPc, hdf1⟩ hi (σ := []) (res := res)
    (resM := []) (p := p) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRange x.1 x.2 a ∨ (st1.data.dmem.get? a).isNone)
    (P' := fun g' d => P' g d ∧ g' = g) hok ?_) fun st2 h => by
      obtain ⟨hp', he⟩ := h.p
      rw [he] at h
      exact { h with p := hp' }
  intro st2 ⟨hpost, hdf2⟩
  obtain ⟨hM2, σ', hrp⟩ := mem_free hpre hSr hrsp hk0 hF hrt hkeep hx hrdi hpost hdf2
  have hgC : gC [] res [] (A.envAt k g st.data) st2.data = g := by
    funext j
    unfold gC
    split
    · rename_i q hq
      obtain ⟨hq1, hq2⟩ := List.find?_eq_some_iff_append.mp hq
      have hqm : q ∈ res := List.mem_of_find?_eq_some hq
      obtain ⟨hr, hcs⟩ := hres q hqm
      simp only [beq_iff_eq] at hq1
      rw [hrp.regs q.1 hcs, hm.regs q.1 _ hr, ← hq1]
      rfl
    · rfl
  rw [hgC]
  refine ⟨CallEff.of_rt_free hrp hk0
      (fun a h => by
        rcases hrt.2.1 a h with h | h | ⟨f, hf, hin⟩
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr ⟨f, hFT f hf, hF f hf, hin⟩))
      (fun a h => by
        rcases h with h | ⟨b, -, hb, hin⟩
        · exact .inl (.inl h)
        · exact .inl (.inr (.inr ⟨b, hb, hin⟩)))
      (fun a h => .inl (callee_out hpre hSr hrsp h).1)
      (fun a h => .inl (.inr ⟨x, hxT, hx, h⟩))
      (fun r b n hr j hj => hk1 _ (hA.wf.mapped r b n hr j hj)) hreg,
    (fun c hc => by cases hc), hfresh _, (fun q hq => by rw [hal] at hq; cases hq),
    (fun q hq => by rw [hbd] at hq; cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf res []) (fun _ _ => rfl) hcov h))
      (fun h => h.elim), ⟨hP' _ hM2 fun j hj => ?_, rfl⟩⟩
  · have hb2 : (A.envAt k g st.data).regions[2]? = some (reg m0 .rsi, 72) := r2
    rw [hrp.frame _ fun h => ?_]
    · refine hm.sameOutside_within hA.wf hww _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
      rw [List.mem_singleton] at hq
      subst hq
      replace hb : (A.regions g)[0]? = some (b, sz) := hb
      rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨hS0, hS1⟩ := stack_bounds hpre
      obtain ⟨-, -, -, -, -, ⟨hall, -⟩, -, -⟩ := pre_parts hpre
      obtain ⟨⟨hnwI, hapI⟩, -⟩ := hall (reg m0 .rsi, 72) (by simp)
      unfold NoWrap at hnwI
      unfold Apart at hapI
      have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
      rw [rsp_sub hS0] at hapI
      rw [hlo] at h1 h2
      rw [toNat_add_ofNat _ _ (by simp only at hnwI; omega)] at h1 h2
      simp only at hnwI hapI h1 h2
      omega
    · rcases h with h | h | h | h
      · exact hreg 2 _ _ hb2 j hj (.inl h)
      · exact hreg 2 _ _ hb2 j hj (.inr (.inl h))
      · exact hreg 2 _ _ hb2 j hj (.inr (.inr h))
      · have := hk1 _ (hA.wf.mapped 2 _ _ hb2 j hj)
        rw [Option.isNone_iff_eq_none.mp h] at this; cases this

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
