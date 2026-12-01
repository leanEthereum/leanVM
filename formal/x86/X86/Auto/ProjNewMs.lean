module

public import X86.Auto.ProjNewLoop
public import X86.Pilot.Memset
public import X86.Auto.Align
public meta import X86.Auto.ProjNewLoop
public meta import X86.Sym

/-!
# `Projection::new`: the call to `memset` zeroing a run's mass and sigma
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot X86.Code.F.New_354f5ef1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- Back from `memset` (cut 7): the run in turn zero too. -/
def InvM (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Core m g d ∧ 0 < (g 24).toNat ∧ (g 24).toNat ≤ rn m ∧ Done d (g 23) (rn m - (g 24).toNat + 1)

omit [XHostV] in
/-- The address of the run in turn, as a number. -/
theorem runAddr (hp : PreV m) {g : Nat → BitVec 64} {d : MachineData} (hI : InvH m g d) :
    (g 23 + (g 30 - g 24) * BitVec.ofNat 64 3136).toNat = (g 23).toNat + (rn m - (g 24).toNat) * 3136 ∧
      (g 23).toNat + 3136 * rn m ≤ 2 ^ 64 ∧ 0 < (g 24).toNat ∧ (g 24).toNat ≤ rn m := by
  obtain ⟨⟨d1, h1, hnz, h30, h23, hF, -⟩, hpos, hle, -⟩ := hI
  have hr := hp.rings
  have hN : (g 23).toNat + 3136 * rn m ≤ 2 ^ 64 := hF.1
  have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide +kernel
  have hN' := hN
  rw [e] at hN'
  have hsub : (g 30 - g 24).toNat = rn m - (g 24).toNat := by
    rw [BitVec.toNat_sub_of_le (x := g 30) (y := g 24) (by rw [BitVec.le_def]; omega_only [h30, hle]), h30]
  have hmul : ((g 30 - g 24) * BitVec.ofNat 64 3136).toNat = (rn m - (g 24).toNat) * 3136 := by
    rw [BitVec.toNat_mul, hsub, BitVec.toNat_ofNat, e]
    exact Nat.mod_eq_of_lt (by omega_only [hr, hle])
  refine ⟨?_, hN, hpos, hle⟩
  rw [BitVec.toNat_add, hmul, e]
  exact Nat.mod_eq_of_lt (by omega_only [hN', hle, hpos])

/-- The run block as `c6`'s only heap range. -/
theorem heap6 (hp : PreV m) {g : Nat → BitVec 64} {st : MachineState} {O : List (BitVec 64 × Nat)}
    (hA : At2H k m 96 O c6 (InvC m) g st) : c6.H k g st.data = [(g 23, 3136 * rn m)] := by
  show heapOf c6.heap (c6.envAt k g st.data) = _
  rw [show c6.heap = heapN by decide +kernel]
  simp only [heapN, heapOf, List.map_cons, List.map_nil, ev_var, ev_bin, ev_lit, vars_envAt, ap_mul,
    heap5 hp hA.p.1]

omit [XHostV] [AllocModel] in
/-- Bytes memset to zero, mapped: each is `some 0`. -/
theorem bytes_zero {d : DataMem} {a : BitVec 64} {n : Nat} (hb : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some 0 := by
  intro i hi
  have h1 := congrArg (fun l => l[i]?) hb
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hi, List.getElem?_replicate, hi, ite_true,
    Option.map_some] at h1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
  rw [hy] at h1 ⊢
  simp only [Option.getD_some, Option.some.injEq] at h1
  rw [h1]

omit [XHostV] [AllocModel] in
/-- The earlier runs kept: every byte of the first `i` runs unchanged. -/
theorem done_keep {d d' : MachineData} {rp : BitVec 64} {i : Nat} (hnw : (rp.toNat + 3136 * i ≤ 2 ^ 64))
    (hs : ∀ a : BitVec 64, rp.toNat ≤ a.toNat → a.toNat < rp.toNat + 3136 * i → d'.dmem.get? a = d.dmem.get? a)
    (h : Done d rp i) : Done d' rp i := by
  intro j hj
  obtain ⟨h0, h1⟩ := h j hj
  have e : ∀ o : Nat, o < 3136 →
      (rp + BitVec.ofNat 64 (3136 * j) + BitVec.ofNat 64 o).toNat = rp.toNat + 3136 * j + o := by
    intro o ho
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨?_, fun o ho => ?_⟩
  · have := hs (rp + BitVec.ofNat 64 (3136 * j)) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    rw [this]; exact h0
  · have := hs (rp + BitVec.ofNat 64 (3136 * j) + BitVec.ofNat 64 (1056 + o)) (by rw [e _ (by omega)]; omega)
      (by rw [e _ (by omega)]; omega)
    rw [this]; exact h1 o ho

theorem leafMs (hp : PreV m) (hmem : Spec (Labels.label "memset") X86.Pilot.Memset.Pre X86.Pilot.Memset.Post)
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 96 (allocO m 96 cW ++ J) c6 (InvC m) g st) :
    ∀ st1, Leaf.Holds (c6.envAt k g st.data) k { conds := [], S := w6.S0, stop := .call "memset" c7.i } st1 →
      Eventually (stepX) (fun st2 => At2H k m 96 (allocO m 96 cW ++ J) c7 (InvM m)
        (gCH [] [] [] c6 c7 (relinE [] c6.toCut c7.toCut w6.S0) (c6.envAt k g st.data) st2.data) st2) st1 := by
  intro st1 ⟨hm, hc, hpc⟩
  refine At2H.callL hA hmem (clim := [(0, 0, 8), (3, 1056, 3120)]) okMs rfl ?_ ?_ st1 ⟨hm, hc, hpc⟩
  · intro st1' hm' hk hfoot hdf
    have hH := heap6 hp hA
    obtain ⟨⟨hI, hpos, hle, hDone⟩, hg26⟩ := hA.p
    obtain ⟨d1, h1, hnz, h30, h23, hF, hFd, hL, hAl, hEff, hLq⟩ := hI
    have hb3 : (c6.regions g)[3]? = some (g 26, 3136) := by
      rw [Cut.regions_get, show c6.rs[3]? = some (26, 3136) by decide +kernel]; rfl
    obtain ⟨x, hx, hwi⟩ := hA.hin (3, 0) (by decide +kernel) (g 26) 3136 hb3
    rw [hH] at hx
    obtain rfl : x = (g 23, 3136 * rn m) := (Option.some.inj hx).symm
    have hmapH : Mapped st.data.dmem (g 23) (3136 * rn m) := hA.hmap (g 23, 3136 * rn m) (by rw [hH]; simp)
    have hnwH : NoWrap (g 23) (3136 * rn m) := hA.hnw (g 23, 3136 * rn m) (by rw [hH]; simp)
    have hOH := hA.hO (g 23, 3136 * rn m) (by rw [hH]; simp) (by have := hnz; show 0 < 3136 * rn m; omega)
    reg_of hm' .rdi as hrdi
    reg_of hm' .rdx as hrdx
    obtain ⟨hEa, hN, hpos, hle⟩ :=
      runAddr hp ⟨⟨d1, h1, hnz, h30, h23, hF, hFd, hL, hAl, hEff, hLq⟩, hpos, hle, hDone⟩
    have hk1 := hm'.kept hA.wf
    have hrsp : rspOf st1'.data = fb m 96 := hA.rsp_call hm' (by decide +kernel)
    have hsp := hp.sp
    have hfbn : (fb m 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [hsp])
    have hwc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
    have hW0 : (W m).toNat = (rspOf m).toNat - (stack + 392) := toNat_below hsp
    have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide +kernel
    have hdn : (reg st1'.data .rdi).toNat = (g 23).toNat + (rn m - (g 24).toNat) * 3136 + 1056 := by
      show (st1'.data.regs.get64 .rdi).toNat = _
      rw [hrdi, BitVec.toNat_add, hEa, e]
      show _ % 18446744073709551616 = _
      have hlt : (g 23).toNat + (rn m - (g 24).toNat) * 3136 + (1056#64).toNat < 18446744073709551616 := by
        have : (1056#64).toNat = 1056 := rfl
        omega_only [hN, e, hle, hpos, this]
      exact Nat.mod_eq_of_lt hlt
    have hln : (reg st1'.data .rdx).toNat = 2064 := by
      show (st1'.data.regs.get64 .rdx).toNat = _
      rw [hrdx]; rfl
    have hwi' : (g 23).toNat ≤ (reg st1'.data .rdi).toNat ∧
        (reg st1'.data .rdi).toNat + 2064 ≤ (g 23).toNat + 3136 * rn m := by
      rw [hdn]; constructor
      · omega_only []
      · omega_only [hle, hpos]
    have hmapB : Mapped st1'.data.dmem (g 23) (3136 * rn m) := hmapH.of_kept hk1
    have hSep := sep_fresh (hp.sep.map (W m, stack + 400) (by simp [own])) hF.2.1
    have hwN : (W m).toNat + (stack + 400) ≤ 2 ^ 64 := hwc.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdf.trans hp.df⟩
    · show Mapped st1'.data.dmem (reg st1'.data .rdi) (reg st1'.data .rdx).toNat
      rw [hln]
      exact mapped_sub hmapB hnwH hwi'.1 hwi'.2
    · show NoWrap (reg st1'.data .rdi) (reg st1'.data .rdx).toNat
      rw [hln]
      exact SpecExtend.nw_in hnwH hwi'.2
    · show Mapped st1'.data.dmem (rspOf st1'.data - BitVec.ofNat 64 40) 48
      rw [hrsp]
      have : (fb m 96 - BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 136 := by
        rw [toNat_below (by omega_only [hfbn, hsp]), hfbn]; omega_only []
      exact mapped_sub ((hp.sep.map (W m, stack + 400) (by simp [own])).of_kept hk) hwc.2.1
        (by omega_only [this, hW0, hsp]) (by omega_only [this, hW0, hsp])
    · show NoWrap (rspOf st1'.data - BitVec.ofNat 64 40) 48
      rw [hrsp]
      have : (fb m 96 - BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 136 := by
        rw [toNat_below (by omega_only [hfbn, hsp]), hfbn]; omega_only []
      unfold NoWrap
      omega_only [this, hsp]
    · show Apart (reg st1'.data .rdi) (reg st1'.data .rdx).toNat (rspOf st1'.data - BitVec.ofNat 64 40) 48
      rw [hln, hrsp]
      have : (fb m 96 - BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 136 := by
        rw [toNat_below (by omega_only [hfbn, hsp]), hfbn]; omega_only []
      unfold SepH at hSep
      unfold Apart
      rw [this]
      rcases hSep with h | h | h
      · omega_only [h, hsp, hW0]
      · omega_only [h, hnz]
      · unfold Apart at h
        omega_only [h, hwi', hsp, hW0]
    · show (rspOf st1'.data).toNat % 16 = 8
      rw [hrsp, hfbn]
      omega_only [hp.al, hsp]
  · intro st1' st2 hm' hfoot hq
    have hH := heap6 hp hA
    obtain ⟨⟨hI, hpos, hle, hDone⟩, hg26⟩ := hA.p
    obtain ⟨d1, h1, hnz, h30, h23, hF, hFd, hL, hAl, hEff, hLq⟩ := hI
    obtain ⟨hbytes, hrax, hsame, hsav⟩ := hq
    obtain ⟨hEa, hN, -, -⟩ :=
      runAddr hp ⟨⟨d1, h1, hnz, h30, h23, hF, hFd, hL, hAl, hEff, hLq⟩, hpos, hle, hDone⟩
    have hb3 : (c6.regions g)[3]? = some (g 26, 3136) := by
      rw [Cut.regions_get, show c6.rs[3]? = some (26, 3136) by decide +kernel]; rfl
    have hk1 := hm'.kept hA.wf
    have hrsp : rspOf st1'.data = fb m 96 := hA.rsp_call hm' (by decide +kernel)
    have hsp := hp.sp
    have hfbn : (fb m 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [hsp])
    have hwc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
    have hW0 : (W m).toNat = (rspOf m).toNat - (stack + 392) := toNat_below hsp
    have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide +kernel
    reg_of hm' .rdi as hrdi
    reg_of hm' .rdx as hrdx
    have hdn : (reg st1'.data .rdi).toNat = (g 23).toNat + (rn m - (g 24).toNat) * 3136 + 1056 := by
      show (st1'.data.regs.get64 .rdi).toNat = _
      rw [hrdi, BitVec.toNat_add, hEa, e]
      show _ % 18446744073709551616 = _
      have hlt : (g 23).toNat + (rn m - (g 24).toNat) * 3136 + (1056#64).toNat < 18446744073709551616 := by
        have : (1056#64).toNat = 1056 := rfl
        omega_only [hN, e, hle, hpos, this]
      exact Nat.mod_eq_of_lt hlt
    have hln : (reg st1'.data .rdx).toNat = 2064 := by
      show (st1'.data.regs.get64 .rdx).toNat = _
      rw [hrdx]; rfl
    have hzn : (fb m 96 - BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 136 := by
      rw [toNat_below (by omega_only [hfbn, hsp]), hfbn]; omega_only []
    have hleaf := At2H.leafCells hA rfl hm' (R := [(3, 0, 1)]) (by decide +kernel)
    have hbN : NoWrap base size := base_nw
    have hbT := hF.2.2.2
    have hnwB : NoWrap (g 23) (3136 * rn m) := hF.1
    have hwi : (g 23).toNat ≤ (reg st1'.data .rdi).toNat ∧
        (reg st1'.data .rdi).toNat + 2064 ≤ (g 23).toNat + 3136 * rn m := by
      rw [hdn]; constructor
      · omega_only []
      · omega_only [hle, hpos]
    have hg26n : (g 26).toNat = (g 23).toNat + (rn m - (g 24).toNat) * 3136 := by rw [hg26, hEa]
    -- the bytes changed since the head
    have hF1 : ∀ a, ¬ ((a - (fb m 96)).toNat < 96 ∨ (a - g 26).toNat < 1 ∨
        InRange (reg st1'.data .rdi) 2064 a ∨ InRange (fb m 96 - BitVec.ofNat 64 40) 40 a) →
        st2.data.dmem.get? a = st.data.dmem.get? a := by
      intro a ha
      have h2 : st2.data.dmem.get? a = st1'.data.dmem.get? a := by
        refine hsame a ?_
        rintro (h | h)
        · have h' : InRange (reg st1'.data .rdi) (reg st1'.data .rdx).toNat a := h
          rw [hln] at h'
          exact ha (.inr (.inr (.inl h')))
        · have h' : InRange (rspOf st1'.data - BitVec.ofNat 64 40) 40 a := h
          rw [hrsp] at h'
          exact ha (.inr (.inr (.inr h')))
      have h3 : st1'.data.dmem.get? a = st.data.dmem.get? a := by
        refine hleaf a ?_
        rintro ⟨c, hc, hin⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ha (.inl hin)
        · simp only [cellsOf, List.filterMap_cons, List.filterMap_nil] at hc
          have : c = (g 26 + BitVec.ofNat 64 0, 1) := by
            simpa [show c6.rs[3]? = some (26, 3136) by decide +kernel] using hc
          subst this
          rw [show g 26 + BitVec.ofNat 64 0 = g 26 from BitVec.add_zero _] at hin
          exact ha (.inr (.inl hin))
      rw [h2, h3]
    reg_of hm' .rsi as hrsi
    have hmapB : Mapped st1'.data.dmem (g 23) (3136 * rn m) :=
      (hF.2.2.1.of_kept hk1 : Mapped st1'.data.dmem (g 23) (3136 * rn m))
    have hmapB2 : Mapped st2.data.dmem (g 23) (3136 * rn m) := hmapB.of_kept hsav.2.1
    have hbz : ∀ i < 2064, st2.data.dmem.get? (reg st1'.data .rdi + BitVec.ofNat 64 i) = some 0 := by
      have hb' : bytesOf st2.data.dmem (reg st1'.data .rdi) 2064 = List.replicate 2064 0 := by
        have := hbytes
        simp only [Memset.dst, Memset.len, Memset.byte] at this
        have hrsi' : reg st1'.data .rsi = 0#64 := hrsi
        rw [hln, hrsi'] at this
        exact this
      exact bytes_zero hb' (mapped_sub hmapB2 hnwB hwi.1 hwi.2)
    -- the registry and the bytes changed are apart
    have hreg : ∀ i < size, ¬ ((base + BitVec.ofNat 64 i - (fb m 96)).toNat < 96 ∨
        (base + BitVec.ofNat 64 i - g 26).toNat < 1 ∨ InRange (reg st1'.data .rdi) 2064 (base + BitVec.ofNat 64 i) ∨
        InRange (fb m 96 - BitVec.ofNat 64 40) 40 (base + BitVec.ofNat 64 i)) := by
      intro i hi h
      have hx : (base + BitVec.ofNat 64 i).toNat = base.toNat + i :=
        toNat_add_ofNat _ _ (by unfold NoWrap at hbN; omega_only [hbN, hi])
      have hWg : Apart (W m) (stack + 400) base size := hwc.2.2
      unfold Apart at hWg hbT
      have hwN : (W m).toNat + (stack + 400) ≤ 2 ^ 64 := hwc.2.1
      have hg26b : (g 26).toNat + 3136 ≤ (g 23).toNat + 3136 * rn m := by omega_only [hg26n, hle, hpos]
      have hg26a : (g 23).toNat ≤ (g 26).toNat := by omega_only [hg26n]
      rcases h with h | h | h | h
      · have h' := (inRange_iff (show NoWrap (fb m 96) 96 by unfold NoWrap; omega_only [hfbn, hsp])).mp h
        omega_only [h', hx, hWg, hfbn, hW0, hsp, hi]
      · have h' := (inRange_iff (show NoWrap (g 26) 1 by unfold NoWrap; omega_only [hg26b, hN, e])).mp h
        omega_only [h', hx, hbT, hg26b, hg26a, hnwB, hi]
      · have h' := (inRange_iff (show NoWrap (reg st1'.data .rdi) 2064 by
          unfold NoWrap; omega_only [hwi, hN, e])).mp h
        omega_only [h', hx, hbT, hwi, hnwB, hi]
      · have h' := (inRange_iff (show NoWrap (fb m 96 - BitVec.ofNat 64 40) 40 by
          unfold NoWrap; omega_only [hzn, hsp])).mp h
        omega_only [h', hx, hWg, hzn, hW0, hsp, hi]
    have hlive : live st2.data.dmem = live st.data.dmem := live_congr fun i hi => hF1 _ (hreg i hi)
    have hwN : (W m).toNat + (stack + 400) ≤ 2 ^ 64 := hwc.2.1
    have hnwF : NoWrap (fb m 96) 96 := by unfold NoWrap; omega_only [hfbn, hsp]
    have hnwG : NoWrap (g 26) 1 := by unfold NoWrap; omega_only [hg26n, hN, e, hle, hpos]
    have hnwD : NoWrap (reg st1'.data .rdi) 2064 := by unfold NoWrap; omega_only [hwi, hN, e]
    have hnwZ : NoWrap (fb m 96 - BitVec.ofNat 64 40) 40 := by unfold NoWrap; omega_only [hzn, hsp]
    have hSep := sep_fresh (hp.sep.map (W m, stack + 400) (by simp [own])) hF.2.1
    have hg26a : (g 23).toNat ≤ (g 26).toNat := by omega_only [hg26n]
    have hdst : reg st1'.data .rdi = g 26 + BitVec.ofNat 64 1056 := by
      show st1'.data.regs.get64 .rdi = _
      rw [hrdi, hg26, BitVec.add_assoc]
    have hbyte : st1'.data.dmem.get? (g 26) = some 0 := by
      have := Match.byteW hm' (r := 3) (o := 0) (b := g 26) (sz := 3136) (by
        show (c6.regions g)[3]? = _ ; exact hb3) (by omega) (v := .lit 0) (t := 0) (by decide +kernel)
      rw [BitVec.add_zero] at this
      rw [this, ev_lit]; rfl
    have hI1 : Wi (fb m 96, 96) (W m, stack + 400) := fb_wi hp
    have hI4 : Wi (fb m 96 - BitVec.ofNat 64 40, 40) (W m, stack + 400) := by
      show (W m).toNat ≤ (fb m 96 - BitVec.ofNat 64 40).toNat ∧
        (fb m 96 - BitVec.ofNat 64 40).toNat + 40 ≤ (W m).toNat + (stack + 400)
      omega_only [hzn, hW0, hsp]
    have hI2 : Wi (g 26, 1) (g 23, 3136 * rn m) := by
      show (g 23).toNat ≤ (g 26).toNat ∧ (g 26).toNat + 1 ≤ (g 23).toNat + 3136 * rn m
      omega_only [hg26a, hg26n, hle, hpos]
    have hI3 : Wi (reg st1'.data .rdi, 2064) (g 23, 3136 * rn m) := hwi
    have hnP : ∀ a, ¬ (∃ c ∈ Wc m (g 23), In c a) →
        ¬ ((a - (fb m 96)).toNat < 96 ∨ (a - g 26).toNat < 1 ∨ InRange (reg st1'.data .rdi) 2064 a ∨
          InRange (fb m 96 - BitVec.ofNat 64 40) 40 a) := by
      intro a ha h
      refine ha ?_
      rcases h with h | h | h | h
      · exact ⟨(W m, stack + 400), by simp [Wc], in_wi hI1 hwN h⟩
      · exact ⟨(g 23, 3136 * rn m), by simp [Wc], in_wi hI2 hnwB h⟩
      · exact ⟨(g 23, 3136 * rn m), by simp [Wc], in_wi hI3 hnwB h⟩
      · exact ⟨(W m, stack + 400), by simp [Wc], in_wi hI4 hwN h⟩
    refine ⟨hsame.mono fun a h => ?_, hsav, ?_⟩
    · rcases h with h | h
      · have h' : InRange (reg st1'.data .rdi) (reg st1'.data .rdx).toNat a := h
        rw [hln] at h'
        have h2 := (inRange_iff hnwD).mp h'
        exact .inl ⟨(3, 1056, 3120), by simp, g 26, 3136, hb3, by dsimp only; omega_only [h2, hdn, hg26n],
          by dsimp only; omega_only [h2, hdn, hg26n]⟩
      · have h' : InRange (rspOf st1'.data - BitVec.ofNat 64 40) 40 a := h
        rw [hrsp] at h'
        have h2 := (inRange_iff hnwZ).mp h'
        refine .inr ⟨(winBase m 96 cW, stack + cW), List.mem_append_left _ (by simp [allocO]), ?_⟩
        rw [winBase_eq]
        rw [inRange_iff (show NoWrap (W m) (stack + cW) by unfold NoWrap cW; omega_only [hwN])]
        unfold cW
        omega_only [h2, hzn, hW0, hsp]
    · have e23 : gCH [] [] [] c6 c7 (relinE [] c6.toCut c7.toCut w6.S0) (c6.envAt k g st.data) st2.data 23 = g 23 :=
        (gCH_lin (t := .var 23) (by decide) (by decide) (by decide +kernel)).trans (by rw [ev_var]; rfl)
      have e24 : gCH [] [] [] c6 c7 (relinE [] c6.toCut c7.toCut w6.S0) (c6.envAt k g st.data) st2.data 24 = g 24 :=
        (gCH_lin (t := .var 24) (by decide) (by decide) (by decide +kernel)).trans (by rw [ev_var]; rfl)
      have e30 : gCH [] [] [] c6 c7 (relinE [] c6.toCut c7.toCut w6.S0) (c6.envAt k g st.data) st2.data 30 = g 30 :=
        (gCH_lin (t := .var 30) (by decide) (by decide) (by decide +kernel)).trans (by rw [ev_var]; rfl)
      have hDone' : Done st2.data (g 23) (rn m - (g 24).toNat) := by
        refine done_keep (by omega_only [hN, e, hle, hpos]) (fun a h1 h2 => hF1 a ?_) hDone
        intro h
        have hWc := hSep
        unfold SepH at hWc
        rcases h with h | h | h | h
        · have h' := (inRange_iff hnwF).mp h
          rcases hWc with h0 | h0 | h0
          · omega_only [h0, hnz]
          · omega_only [h0, hnz]
          · unfold Apart at h0
            omega_only [h0, h', h1, h2, hfbn, hW0, hsp, hle, hpos, hg26n]
        · have h' := (inRange_iff hnwG).mp h
          omega_only [h', h2, hg26n, hle, hpos]
        · have h' := (inRange_iff hnwD).mp h
          omega_only [h', h2, hdn, hle, hpos]
        · have h' := (inRange_iff hnwZ).mp h
          rcases hWc with h0 | h0 | h0
          · omega_only [h0, hnz]
          · omega_only [h0, hnz]
          · unfold Apart at h0
            omega_only [h0, h', h1, h2, hzn, hW0, hsp, hle, hpos, hg26n]
      have e20 : gCH [] [] [] c6 c7 (relinE [] c6.toCut c7.toCut w6.S0) (c6.envAt k g st.data) st2.data 20 = g 20 :=
        (gCH_lin (t := .var 20) (by decide) (by decide) (by decide +kernel)).trans (by rw [ev_var]; rfl)
      have e21 : gCH [] [] [] c6 c7 (relinE [] c6.toCut c7.toCut w6.S0) (c6.envAt k g st.data) st2.data 21 = g 21 :=
        (gCH_lin (t := .var 21) (by decide) (by decide) (by decide +kernel)).trans (by rw [ev_var]; rfl)
      refine ⟨⟨d1, Inv1.congr e20 e21 h1, hnz, by rw [e30]; exact h30, by rw [e23]; exact h23, ?_, ?_, ?_,
          by rw [e23]; exact hAl, ?_, ?_⟩,
        by rw [e24]; exact hpos, by rw [e24]; exact hle, ?_⟩
      · rw [e23]
        exact ⟨hF.1, hF.2.1, hmapB2, hF.2.2.2⟩
      · rw [e23]
        exact ⟨hFd.1, hFd.2.1, hFd.2.2.1.of_kept (hk1.trans hsav.2.1), hFd.2.2.2⟩
      · rw [e23, congrFun hlive]; exact hL
      · rw [e23]
        refine ⟨?_, hEff.kept.trans (hk1.trans hsav.2.1)⟩
        intro a ha
        rw [hF1 a (hnP a (by rintro ⟨c, hc, hin⟩; exact ha (.inl ⟨c, hc, hin⟩)))]
        exact hEff.same a ha
      · intro q hq
        rw [e23] at hq
        rw [congrFun hlive q]
        exact hLq q hq
      · rw [e23, e24]
        intro j hj
        by_cases hj' : j < rn m - (g 24).toNat
        · exact hDone' j hj'
        · have hj0 : j = rn m - (g 24).toNat := by omega_only [hj, hj', hpos, hle]
          have hadr : g 23 + BitVec.ofNat 64 (3136 * j) = g 26 := by
            apply BitVec.eq_of_toNat_eq
            rw [toNat_add_ofNat _ _ (by omega_only [hj0, hN, e, hle, hpos]), hj0, hg26n]
            omega_only []
          rw [hadr]
          refine ⟨?_, fun i hi => ?_⟩
          · rw [hsame (g 26) ?_]
            · exact hbyte
            · rintro (h | h)
              · have h' : InRange (reg st1'.data .rdi) (reg st1'.data .rdx).toNat (g 26) := h
                rw [hln] at h'
                have h2 := (inRange_iff hnwD).mp h'
                omega_only [h2, hdn, hg26n]
              · have h' : InRange (rspOf st1'.data - BitVec.ofNat 64 40) 40 (g 26) := h
                rw [hrsp] at h'
                have h2 := (inRange_iff hnwZ).mp h'
                have hWc := hSep
                unfold SepH at hWc
                rcases hWc with h0 | h0 | h0
                · omega_only [h0, hnz]
                · omega_only [h0, hnz]
                · unfold Apart at h0
                  omega_only [h0, h2, hzn, hW0, hsp, hg26a, hg26n, hle, hpos]
          · have := hbz i hi
            rw [hdst, BitVec.add_assoc, ← BitVec.ofNat_add] at this
            exact this
end

end

end X86.Auto.ProjNew
