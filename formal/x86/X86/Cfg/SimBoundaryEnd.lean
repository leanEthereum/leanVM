module

public import X86.Cfg.SimBoundarySteps

/-!
# `boundary_blocks`: `grow_amortized`, the exit, the contract
-/

namespace X86.Cfg.Boundary

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
open X86.Code.F.Layout_boundary_blocks_9b0efd2c (code jumps)

@[expose] public section

/-- A table's literal words, checked by `knownOk` against its bytes. -/
theorem known_of_ok [Labels] {env : Env} {r : Nat} {bs : List UInt8} {ks : List Write}
    (hb : BytesAt env.mem0 (env.base r) bs) (hk : knownOk r bs ks = true) :
    ∀ w ∈ ks, ∀ i < w.n, env.mem0.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  have h := List.all_eq_true.mp hk w hw
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hr, hv⟩ := h
  split at hv
  · rename_i c hc
    have hi' := List.all_eq_true.mp hv i (List.mem_range.mpr hi)
    rw [beq_iff_eq] at hi'
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi'
    rw [hr, hb _ hlt, hget, hc]
    rfl
  · cases hv

theorem inR {b a : BitVec 64} {n lo hi : Nat} (hnw : b.toNat + n ≤ 2 ^ 64) (h1 : b.toNat + lo ≤ a.toNat)
    (h2 : a.toNat < b.toNat + hi) (hhi : hi ≤ n) : InRange b n a := by
  rw [inRange_iff hnw]
  omega

section
variable [AllocModel] [XHostV] {k : Nat} {m : MachineData}

/-- **`grow_amortized`**: the bytecode block, three coordinates, grows to sixteen. -/
theorem cut3 (hp : Placed code k) (hpre : Pre m)
    (hga : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtB k m 3 g st) : Eventually (stepX) (Next k m 3) st := by
  obtain ⟨hlk, hff, h25⟩ := hA.p
  have hw := hpre.win
  refine hA.walk hp wM1 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => (trapNull (c := node 3) (r := 4) rfl hc.1 h25.1).elim,
    fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hdi, hsi, hdx, hcx, hr8, hcapS, hptrS, hregS, hpa⟩ := gaRegs
  have hfc := fc0.2
  obtain ⟨hK, hKm, hKn, hKg, hKo⟩ := hA.win hw hm hfc (K := stack + 200) (by omega)
  have hr := hA.rsp_call hm hfc
  obtain ⟨hWn, hFn⟩ := frame_nat hw
  have hsp := hw.sp
  have hk1 := hm.kept hA.wf
  let E := (node 3).envAt k g st.data
  have hfr0 : (cM1.regions g)[0]? = some (rspOf m - BitVec.ofNat 64 128, 136) := frame_reg hA rfl
  have hb4 : (cM1.regions g)[4]? = some (g 25, 96) := base_of rfl g
  have hF0 : E.base 0 = rspOf m - BitVec.ofNat 64 128 := Env.base_eq (env := E) hfr0
  have hE4 : E.base 4 = g 25 := Env.base_eq (env := E) hb4
  have rv : ∀ {r : Reg64} {v : Nat}, wM1.S1.reg r = some (.lit v) → v < 2 ^ 64 →
      (st1.data.regs.get64 r).toNat = v := fun h hv => by
    rw [hm.regs _ _ h]
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  obtain ⟨hself, hsMap, hsNw, hsO⟩ := hA.arg hm hpa
  have hselfv : GrowAmortized.selfOf st1.data = rspOf m - BitVec.ofNat 64 128 + BitVec.ofNat 64 24 := by
    unfold GrowAmortized.selfOf
    show st1.data.regs.get64 .rdi = _
    rw [hself, hF0]
  have hcap : GrowAmortized.capOf st1.data = 3 := by
    unfold GrowAmortized.capOf
    rw [hselfv, hm.word hA.wf (r := 0) (sz := 136) (o := 24) (by rw [hregS]; rfl) hfr0 (by decide), hcapS]
    rfl
  have hptr : GrowAmortized.ptrOf st1.data = g 25 := by
    unfold GrowAmortized.ptrOf
    rw [hselfv, BitVec.add_assoc, ← BitVec.ofNat_add]
    show word st1.data.dmem (rspOf m - BitVec.ofNat 64 128 + BitVec.ofNat 64 32) = g 25
    rw [hm.word hA.wf (r := 0) (sz := 136) (o := 32) (by rw [hregS]; rfl) hfr0 (by decide), hptrS]
    exact ptr_eval (c := cM1.toCut) rfl
  have hlen : GrowAmortized.lenOf st1.data = 3 := rv hsi (by decide)
  have hadd : GrowAmortized.addOf st1.data = 13 := rv hdx (by decide)
  have halign : GrowAmortized.alignOf st1.data = 8 := rv hcx (by decide)
  have helem : GrowAmortized.elemOf st1.data = 32 := rv hr8 (by decide)
  have hnew : GrowAmortized.newCap st1.data = 16 := by
    unfold GrowAmortized.newCap GrowAmortized.minNZ
    rw [hcap, hlen, hadd, helem]
    decide
  have hosz : GrowAmortized.osz st1.data = 96 := by
    unfold GrowAmortized.osz
    rw [hcap, helem]
    decide
  have hWst : (GrowAmortized.W st1.data).toNat = (rspOf m).toNat - 128 - (stack + 200) := by
    unfold GrowAmortized.W
    rw [hr, toNat_below (by rw [hFn]; omega), hFn]
  have hsv : (GrowAmortized.selfOf st1.data).toNat = (rspOf m).toNat - 128 + 24 := by
    rw [hselfv, toNat_add_ofNat _ _ (by rw [hFn]; omega), hFn]
  have h4nw := hA.wf.noWrap 4 _ _ hb4
  have h40 := hA.wf.disjoint 4 0 _ _ _ _ (by decide) hb4 hfr0
  have h4O : Apart (g 25) 96 (W m) (stack + 200) := hA.outer 4 _ _ hb4 _ List.mem_cons_self
  have h4G := hA.outer 4 _ _ hb4 _ (reg_mem m)
  unfold Apart at h4O
  rw [hWn] at h4O
  rw [hFn] at h40
  have hlive1 : live st1.data.dmem (g 25) = some 96 :=
    (live_leaf hA hm (lim := fr ++ [(4, 0, 96)]) ww0.2.2.2.2.1 (by decide +kernel) _).trans h25.2
  have hpreG : GrowAmortized.Pre st1.data :=
    { al2 := by rw [halign]; decide
      e0 := by rw [helem]; decide
      capOk := by rw [hcap, helem]; decide
      sp := hK
      al := by rw [hr, hFn]; have := hpre.al; omega
      wMap := (show stack + 208 = stack + 200 + 8 by omega) ▸ hKm
      wNw := (show stack + 208 = stack + 200 + 8 by omega) ▸ hKn
      wG := (show stack + 208 = stack + 200 + 8 by omega) ▸ hKg
      sMap := hsMap
      sNw := hsNw
      sG := hsO _ (reg_mem m)
      sW := by unfold Apart; rw [hsv, hWst]; omega
      own := fun _ => by
        rw [hptr, hcap, helem]
        refine ⟨h25.1, hlive1, fun i hi => hk1 _ (hA.wf.mapped 4 _ _ hb4 i hi), h4nw, h4G, ?_, ?_⟩
        · unfold Apart
          rw [hWst]
          omega
        · unfold Apart
          rw [hsv]
          omega
      df := (hm.df.trans hA.df).trans hw.df }
  have hpreNN : GrowAmortized.PreNN st1.data := ⟨hpreG, by rw [hlen, hadd]; decide, by
    rw [hnew, helem, halign]; decide⟩
  obtain ⟨hinh, hdrop, hdb⟩ := callOk2_parts okMG
  refine X86.Eventually.mono (hA.call (B := node 4) (P' := fact m 4) hm hpc hga hpreNN rfl okMG fun st2 hq => ?_)
    fun st2 h => .inr ⟨4, _, h, by decide⟩
  obtain ⟨⟨hok, -, hso⟩, hax⟩ := hq
  obtain ⟨-, hcap2, hmov, hfr2⟩ := hok hax
  rw [hptr, hosz, hnew, helem, halign] at hmov
  rw [hptr, hosz, hnew, helem] at hfr2
  rw [hptr, hosz] at hso
  obtain ⟨hpN0, hpNnw, hpNmap, hpNG, -, hcopy, hfreshN, hfreed, hliveN, -, hothers⟩ := hmov
  let pN := word st2.data.dmem (GrowAmortized.selfOf st1.data + BitVec.ofNat 64 8)
  let g' := gC [] [(.rax, 31)] [(0, 24, 27), (0, 32, 26)] (node 3) (node 4) wM1.S1 E st2.data
  have hg26 : g' 26 = pN := by
    show gC [] [(.rax, 31)] [(0, 24, 27), (0, 32, 26)] (node 3) (node 4) wM1.S1 E st2.data 26 = _
    unfold gC
    simp
    show _ = word st2.data.dmem (GrowAmortized.selfOf st1.data + BitVec.ofNat 64 8)
    rw [hselfv, BitVec.add_assoc, ← BitVec.ofNat_add, hF0]
  have hg27 : g' 27 = word st2.data.dmem (GrowAmortized.selfOf st1.data) := by
    show gC [] [(.rax, 31)] [(0, 24, 27), (0, 32, 26)] (node 3) (node 4) wM1.S1 E st2.data 27 = _
    unfold gC
    simp
    rw [hselfv, hF0]
  have hbN : (cGA.regions g')[4]? = some (pN, 512) := by rw [base_of rfl g', hg26]
  have hBb4 : ((node 4).envAt k g' st2.data).base 4 = pN := Env.base_eq (env := (node 4).envAt k g' st2.data) hbN
  have hpNnw' := hpNnw
  unfold NoWrap at hpNnw'
  have hnewB : ∀ i < 512, st1.data.dmem.get? (pN + BitVec.ofNat 64 i) = none ∨
      InDrop E [4] (pN + BitVec.ofNat 64 i) := fun i hi => by
    by_cases hin : InRange (g 25) 96 (pN + BitVec.ofNat 64 i)
    · rw [inRange_iff h4nw] at hin
      exact .inr ⟨4, List.mem_singleton_self _, g 25, 96, hb4, hin.1, hin.2⟩
    · exact .inl (hfreshN i hi hin)
  refine ⟨⟨hfr2.mono fun a ha => ?_, fun a ha hnd => hso.2.1 a (fun hin => hnd ?_) ha, fun a ha => ?_, hso.1,
      hso.2.2⟩, fun c hc j hj => ?_, fresh2_alloc (drop := [4]) hA hm gC_gok hinh hdrop hdb rfl (by decide) hbN hpNmap
      hpNnw hnewB fun o ho => ?_, fun q hq => (by cases hq), ?_, ?_, ?_, ?_, ?_⟩
  · rcases ha with ha | ha | ha | ha | ha
    · rw [inRange_iff (by rw [hsv]; omega), hsv] at ha
      exact .inl ⟨(0, 24, 40), List.mem_cons_self, _, _, hfr0, by simp only; rw [hFn]; omega,
        by simp only; rw [hFn]; omega⟩
    · rw [inRange_iff h4nw] at ha
      exact .inl ⟨(4, 0, 96), List.mem_cons_of_mem _ List.mem_cons_self, _, _, hb4, by simp only; omega,
        by simp only; omega⟩
    · rw [inRange_iff hpNnw'] at ha
      exact .inr (.inr ⟨4, pN, 512, Nat.le_refl _, hbN, ha.1, ha.2⟩)
    · exact .inr (.inl ⟨_, reg_mem m, ha⟩)
    · exact .inr (.inl (hKo a ha))
  · rw [inRange_iff h4nw] at hin
    exact ⟨4, List.mem_singleton_self _, g 25, 96, hb4, hin.1, hin.2⟩
  · obtain ⟨r, hr4, b, n, hb, h1, h2⟩ := ha
    rw [List.mem_singleton] at hr4
    subst hr4
    rw [show E.regions = cM1.regions g from rfl, hb4, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    by_cases hin : InRange pN 512 (g 25 + BitVec.ofNat 64 i)
    · rw [inRange_iff hpNnw'] at hin
      exact .inl ⟨4, pN, 512, Nat.le_refl _, hbN, hin.1, hin.2⟩
    · exact .inr (hfreed i hi hin)
  · simp only [List.mem_singleton] at hc
    subst hc
    rw [hBb4, show E.base 4 = g 25 from hE4]
    exact hcopy j (by simp only at hj ⊢; omega)
  · simp only [O, allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact .inl ⟨by omega, hw.map⟩
    · exact .inr hpNG
  · intro q hq
    have hq1 := kept_leaf hA hm hq
    have hq0 : (m.dmem.get? q).isSome := by have := hq 0 (by decide); rwa [BitVec.add_zero] at this
    rw [hothers q (fun _ hqe => ?_) (fun hqe => ?_),
      live_leaf hA hm (lim := fr ++ [(4, 0, 96)]) ww0.2.2.2.2.1 (by decide +kernel) q, hlk q hq]
    · subst hqe
      have := hA.born 4 (by decide) _ _ hb4 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this] at hq0
      cases hq0
    · subst hqe
      rcases hnewB 0 (by decide) with h | h
      · rw [BitVec.add_zero] at h
        rw [h] at hq1
        cases hq1
      · have := inDrop_born hA hdb h
        rw [BitVec.add_zero] at this
        rw [this] at hq0
        cases hq0
  · have v : ∀ j, j ∈ gs → [(Reg64.rax, 31)].find? (fun q => q.2 == j) = none →
        [(0, 24, 27), (0, 32, 26)].find? (fun q => q.2.2 == j) = none → g' j = g j :=
      fun j hj h1 h2 => gC_var h1 h2 infMG hj
    exact flagF_congr (v 21 (by decide) (by decide) (by decide)) (v 22 (by decide) (by decide) (by decide))
      (v 23 (by decide) (by decide) (by decide)) (v 24 (by decide) (by decide) (by decide)) hff
  · show g' 31 = _
    rw [show g' 31 = st2.data.regs.get64 .rax from gC_res]
    exact hax
  · show g' 27 = 16
    rw [hg27, hcap2, hnew]
    rfl
  · show live st2.data.dmem (g' 26) = some 512
    rw [hg26]
    exact hliveN

end

end

end X86.Cfg.Boundary
