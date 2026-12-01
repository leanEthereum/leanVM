module

public import X86.Auto.StdAlloc
public import X86.Cfg.Sim2HeapArg

/-!
# `posix_memalign` at a call leaf, after allocating callees

`At2H.posixMemalignJ`: `At2H.posixMemalign` with the outer ranges `allocO ++ J` (`J` one-byte ranges of data memory at
the cut, `At2H.pruneJ`), as `At2H.mallocH` is to `malloc`. Meant for X86/Auto (next to `At2H.mallocH`).
-/

namespace X86.Auto

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)}
  {A B : Cut2H} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState}

theorem At2H.posixMemalignJ (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c) (hc : 0 < c)
    (hJ : ∀ o ∈ J, o.2 = 1 ∧ (st.data.dmem.get? o.1).isSome)
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    (hpm : Spec (Labels.label l) PosixMemalignPre PmSuccess) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim : List (Nat × Nat × Nat)} {o : Nat}
    (ho : 8 ≤ o ∧ o + 8 ≤ fsz + 8) (hok : callOk2H σ0 res resM A B S lim [(0, o, o + 8)] = true)
    (hfc : frameCall A.toCut S fsz = true) (hdi : S.reg .rdi = some (.ptr 0 o))
    (hB : ∀ st2 : MachineState, PmSuccess st1.data st2.data →
      heapOf (B.heap.drop A.heap.length) (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        [(word st2.data.dmem (reg st1.data .rdi), (reg st1.data .rdx).toNat)] ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX)
      (fun st2 => At2H k m0 fsz (allocO m0 fsz c ++ J) B P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data)
        st2) st1 := by
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJ hA hw hm hfc (K := stack) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hk1 := hm.kept hA.wf
  obtain ⟨-, hF⟩ := hw.nat
  have hb0 : (A.regions g)[0]? = some (g 17, fsz + 8) := by
    simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at hfc
    rw [Cut.regions_get, hfc.1]
    rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  have hnw0 := hA.wf.noWrap 0 (g 17) (fsz + 8) hb0
  unfold NoWrap at hnw0
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 o := by
    rw [reg, hm.regs .rdi _ hdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 o = _
    rw [Env.base_eq (env := A.envAt k g st.data) hb0, BitVec.ofInt_natCast]
  have hcn : (g 17 + BitVec.ofNat 64 o).toNat = (g 17).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hnwc : NoWrap (g 17 + BitVec.ofNat 64 o) 8 := by unfold NoWrap; rw [hcn]; omega
  have hgo : Apart (g 17) (fsz + 8) base size :=
    hA.outer 0 (g 17) (fsz + 8) hb0 _ (List.mem_append_left _ (reg_memO m0 fsz c))
  have hr1 := hA.rsp_call hm hfc
  have hsp := hw.sp
  have hpw : Apart (g 17 + BitVec.ofNat 64 o) 8 (rspOf st1.data - BitVec.ofNat 64 stack) (stack + 8) := by
    have hx : (rspOf st1.data - BitVec.ofNat 64 stack).toNat = (rspOf m0).toNat - fsz - stack := by
      rw [hr1, toNat_below (by omega), hF]
    unfold Apart
    rw [hx, hcn, h17]
    omega
  have hPre : PosixMemalignPre st1.data :=
    ⟨⟨hK0, hWm, hWn, hWg, hdf⟩,
      fun j hj => by
        rw [hrdi, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hk1 _ (hA.wf.mapped 0 _ _ hb0 (o + j) (by omega)),
      by rw [hrdi]; exact hnwc,
      by rw [hrdi]; exact hpw,
      by rw [hrdi]; unfold Apart at hgo ⊢; rw [hcn]; omega⟩
  refine At2H.call hA hm hpc hpm hPre hi hok fun st2 hq => ?_
  obtain ⟨hX, hal, hP⟩ := hB st2 hq
  obtain ⟨⟨hz, -, hsv⟩, h0⟩ := hq
  obtain ⟨-, hF2, -, -, hfr⟩ := hz h0
  obtain ⟨hnw, hnone, hmap, hreg⟩ := hF2
  refine ⟨?_, hal, hP⟩
  rw [hX]
  refine CallEffH.one (hfr.mono fun a ha => ?_) hsv hnone hmap hnw fun hn o' ho' => ?_
  · rcases ha with (ha | ha) | ha | ha
    · rw [hrdi] at ha
      have h' := (inRange_iff hnwc).mp ha
      rw [hcn] at h'
      exact .inl ⟨(0, o, o + 8), List.mem_singleton_self _, g 17, fsz + 8, hb0, by dsimp only; omega,
        by dsimp only; omega⟩
    · exact .inr (.inr ha)
    · exact .inr (.inl ⟨_, List.mem_append_left _ (reg_memO m0 fsz c), ha⟩)
    · exact .inr (.inl (by
        obtain ⟨o, ho, h⟩ := hWo a ha
        exact ⟨o, List.mem_append_left _ ho, h⟩))
  · rcases List.mem_append.mp ho' with ho' | ho'
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho'
      rcases ho' with rfl | rfl
      · have hs := sep_fresh (hw.map.of_kept (hA.kept.trans hk1)) hnone
        show Apart _ _ (winBase m0 fsz c) (stack + c)
        unfold SepH at hs
        rcases hs with hs | hs | hs
        · have := hw.sp
          omega
        · omega
        · unfold Apart at hs ⊢
          omega
      · exact hreg
    · obtain ⟨h1, h2⟩ := hJ o' ho'
      have hs := sep_fresh (y := o'.1) (m := 1) (fun i hi => by
        rw [show i = 0 by omega, BitVec.add_zero]
        exact hk1 _ h2) hnone
      rw [h1]
      unfold SepH at hs
      rcases hs with hs | hs | hs
      · omega
      · omega
      · unfold Apart at hs ⊢
        omega

end

end

end X86.Auto
