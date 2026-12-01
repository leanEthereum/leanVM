module

public import X86.Auto.ProjNewCall1
public import X86.Auto.ProjNewPmJ
public import X86.Auto.ViewLoop
public meta import X86.Auto.ProjNewCall1
public meta import X86.Sym

/-!
# `Projection::new`: the allocation of the runs (`posix_memalign`)
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot X86.Code.F.New_354f5ef1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The cells written since `from_elem` returned: the frame with the callees' window, the result's first word and its
`rings` and fields, the runs. -/
def Wc (m : MachineData) (rp : BitVec 64) : List Rng :=
  [(W m, stack + 400), (outP m, 8), (outP m + BitVec.ofNat 64 544, 48), (rp, 3136 * rn m)]

/-- The run's block, `3136 rn` bytes at the word the call wrote (ghost 23), fresh and registered, 32-aligned; the state
`d1` after `from_elem`, changed only in `Wc`. -/
def Core (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ d1 : MachineData, Inv1 m g d1 ∧ rn m ≠ 0 ∧ (g 30).toNat = rn m ∧ g 23 ≠ 0 ∧
    Fresh m.dmem d.dmem (g 23) (3136 * rn m) ∧ Fresh d1.dmem d.dmem (g 23) (3136 * rn m) ∧
    live d.dmem (g 23) = some (3136 * rn m) ∧ (g 23).toNat % 32 = 0 ∧ Eff d1.dmem d.dmem (Wc m (g 23)) ∧
    (∀ q, q ≠ g 23 → live d.dmem q = live d1.dmem q)

/-- Back from `posix_memalign` (cut 2): `Core`, and EAX zero (the allocation succeeded). -/
def Inv2 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Core m g d ∧ (g 25).toNat % 2 ^ 32 = 0

omit [AllocModel] in
/-- A result in memory after a call: the word the callee wrote at region `rA`'s offset `off`. -/
theorem gCH_resM1 {σ0 : List (Nat × Sym)} {r : Reg64} {j' rA off j : Nat} {A B : Cut2H} {S : SState} {env : Env}
    {d2 : MachineData} (h : j' ≠ j) :
    gCH σ0 [(r, j')] [(rA, off, j)] A B S env d2 j = word d2.dmem (env.base rA + BitVec.ofNat 64 off) := by
  unfold gCH gC
  simp [h]

omit [XHostV] [AllocModel] in
theorem J1.sub {m : MachineData} {J J' : List (BitVec 64 × Nat)} (h : J1 m J) (hs : ∀ o ∈ J', o ∈ J) : J1 m J' :=
  ⟨fun o ho => h.1 o (hs o ho), fun o ho => h.2 o (hs o ho)⟩

omit [XHostV] [AllocModel] in
theorem in_terms {o i : Nat} (h : o + i < 72) :
    In (termsP m, 72) (termsP m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  show ((termsP m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) - termsP m).toNat < 72
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm (termsP m), BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHostV] in
/-- The frame below the return slot is inside the owned window cell. -/
theorem fb_wi (hp : PreV m) : Wi (fb m 96, 96) (W m, stack + 400) := by
  have hsp := hp.sp
  have e1 : (fb m 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [hsp])
  have e2 : (W m).toNat = (rspOf m).toNat - (stack + 392) := toNat_below hsp
  show (W m).toNat ≤ (fb m 96).toNat ∧ (fb m 96).toNat + 96 ≤ (W m).toNat + (stack + 400)
  omega_only [e1, e2, hsp]

omit [XHostV] in
/-- A leaf writing only the frame keeps the registry. -/
theorem live_fr (hp : PreV m) {d d' : DataMem} (hfr : SameOutside d d' fun a => ∃ c ∈ [(fb m 96, 96)], In c a) :
    live d' = live d := by
  have hwc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
  refine live_congr fun i hi => hfr _ fun ⟨c, hc, hin⟩ => ?_
  rw [List.mem_singleton] at hc
  subst hc
  have hin' := in_wi (fb_wi hp) hwc.2.1 hin
  have hbi : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by
    have := base_nw; unfold NoWrap at this; omega)
  have hg : Apart (W m) (stack + 400) base size := hwc.2.2
  have h1 := (inRange_iff hwc.2.1).mp hin'
  unfold Apart at hg
  rw [hbi] at h1
  omega_only [hg, h1, hi]

/-- The `n = 0` path (cut 3): no rings, nothing allocated since `from_elem`. -/
def Inv3 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ d1 : MachineData, Inv1 m g d1 ∧ rn m = 0 ∧ (g 30).toNat = 0 ∧ Eff d1.dmem d.dmem [(W m, stack + 400)] ∧
    live d.dmem = live d1.dmem

theorem ld_rn (hp : PreV m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 96 (allocO m 96 cW ++ J) c1 (Inv1 m) g st) :
    (c1.envAt k g st.data).load 2 64 8 = word m.dmem (termsP m + BitVec.ofNat 64 64) := by
  obtain ⟨qp, qc, hqn, hq63, hqc, hqp, hql, hqf, hqz, hqreg, hterm, hEffM, h20i, h21i⟩ := hA.p
  have hr2 : c1.rs[2]? = some (4, 72) := by decide +kernel
  have hb2 : (c1.regions g)[2]? = some (g 4, 72) := by rw [Cut.regions_get, hr2]; rfl
  have g4 : g 4 = termsP m := Fixed.rsi hA.fixed
  rw [← ev_ldS]
  have := ev_load (k := k) (d := st.data) (c := c1.toCut) hb2
    (by rw [g4]; exact (hp.sep.map (termsP m, 72) (by simp [ro])).of_kept hA.kept) (o := 64) (by decide)
  rw [this, g4]
  exact word_congr fun i hi => hterm _ (in_terms (by omega))

theorem leafCall (hlibc : Alloc.Libc) (hp : PreV m) {J : List (BitVec 64 × Nat)} (hJ : J1 m J)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 96 (allocO m 96 cW ++ J) c1 (Inv1 m) g st)
    {st1 : MachineState} (hm : Match (c1.envAt k g st.data) w1.S1 st1.data)
    (hnz0 : (c1.envAt k g st.data).load 2 64 8 * 3136#64 ≠ 0#64)
    (hpc : Stop.Ok (c1.envAt k g st.data) k st1 (.call "posix_memalign" c2.i)) :
    Eventually (stepX) (fun st2 => ∃ J' g', J1 m J' ∧
      At2H k m 96 (allocO m 96 cW ++ J') c2 (Inv2 m) g' st2) st1 := by
  have hA' := At2H.pruneJ hA hJ
  have hJ' : ∀ o ∈ J.filter fun o => decide ((st.data.dmem.get? o.1).isSome), o.2 = 1
      ∧ (st.data.dmem.get? o.1).isSome :=
    fun o ho => ⟨hJ.2 o (List.mem_filter.mp ho).1, by simpa using (List.mem_filter.mp ho).2⟩
  refine (At2H.posixMemalignJ hA' (allocWinE hp) (by unfold cW; omega) hJ'
    (relinE_match born30 c1.toCut c2.toCut hm) hpc
    hlibc.posixMemalignOk rfl (P' := Inv2 m) (σ0 := born30) (res := [(.rax, 25)]) (resM := [(0, 16, 23)]) (lim
        := limOf w1.S1) (o := 16)
    ⟨by omega, by omega⟩ okPm (by decide +kernel) (by decide +kernel) fun st2 hq => ?_).mono fun st2 h => ?_
  · reg_of hm .rdx as hrdx
    reg_of hm .rsi as hrsi
    reg_of hm .rdi as hrdi
    have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
    have hp0 := hA.p
    have g23 : gCH born30 [(Reg64.rax, 25)] [(0, 16, 23)] c1 c2 (relinE born30 c1.toCut c2.toCut w1.S1)
        (c1.envAt k g st.data) st2.data 23 = word st2.data.dmem (reg st1.data .rdi) := by
      rw [gCH_resM1 (by decide)]
      show word st2.data.dmem _ = word st2.data.dmem (st1.data.regs.get64 .rdi)
      rw [hrdi]
      rfl
    have g25 : gCH born30 [(Reg64.rax, 25)] [(0, 16, 23)] c1 c2 (relinE born30 c1.toCut c2.toCut w1.S1)
        (c1.envAt k g st.data) st2.data 25 = reg st2.data .rax := gCH_res
    have g30 : gCH born30 [(Reg64.rax, 25)] [(0, 16, 23)] c1 c2 (relinE born30 c1.toCut c2.toCut w1.S1)
        (c1.envAt k g st.data) st2.data 30 = (c1.envAt k g st.data).load 2 64 8 :=
      gCH_lin (t := .load 2 64 8) (by decide) (by decide) (by decide +kernel)
    have hc0 := hnz0
    obtain ⟨qp, qc, hqn, hq63, hqc, hqp, hql, hqf, hqz, hqreg, hterm, hEffM, h20i, h21i⟩ := hp0
    have hr2 : c1.rs[2]? = some (4, 72) := by decide +kernel
    have hb2 : (c1.regions g)[2]? = some (g 4, 72) := by rw [Cut.regions_get, hr2]; rfl
    have g4 : g 4 = termsP m := Fixed.rsi hA.fixed
    have hld : (c1.envAt k g st.data).load 2 64 8 = word m.dmem (termsP m + BitVec.ofNat 64 64) := by
      rw [← ev_ldS]
      have := ev_load (k := k) (d := st.data) (c := c1.toCut) hb2
        (by rw [g4]; exact (hp.sep.map (termsP m, 72) (by simp [ro])).of_kept hA.kept) (o := 64) (by decide)
      rw [this, g4]
      exact word_congr fun i hi => hterm _ (in_terms (by omega))
    have hrn : (word m.dmem (termsP m + BitVec.ofNat 64 64)).toNat = rn m := rfl
    have hn : (reg st1.data .rdx).toNat = 3136 * rn m := by
      have := hp.rings
      show (st1.data.regs.get64 .rdx).toNat = _
      rw [hrdx, hld, BitVec.toNat_mul, hrn]
      show rn m * 3136 % 2 ^ 64 = _
      omega
    have hnz : rn m ≠ 0 := by
      intro h0
      apply hc0
      rw [hld]
      have : word m.dmem (termsP m + BitVec.ofNat 64 64) = 0 := BitVec.eq_of_toNat_eq (by rw [hrn, h0]; rfl)
      rw [this]
      rfl
    obtain ⟨⟨hz, -, hsv⟩, h0⟩ := hq
    obtain ⟨hne, hF, hal, hadds, hafr⟩ := hz h0
    refine ⟨?_, aliases_var (by decide +kernel) _ _ _, ?_⟩
    · rw [show c2.heap.drop c1.heap.length = heapN by decide +kernel]
      simp only [heapN, heapOf, List.map_cons, List.map_nil, ev_var, ev_bin, ev_lit, vars_envAt, ap_mul, g23, g30]
      have : reg st1.data .rdx = (c1.envAt k g st.data).load 2 64 8 * 3136#64 := hrdx
      rw [this]
    · have hk1 := hA.kept.trans (hm.kept hA.wf)
      have hsz : (reg st1.data .rdx).toNat = 3136 * rn m := hn
      rw [hsz] at hF hadds
      have hl1 : live st1.data.dmem = live st.data.dmem := live_fr hp hfr
      have hrsi32 : (reg st1.data .rsi).toNat = 32 := by
        show (st1.data.regs.get64 .rsi).toNat = 32
        rw [hrsi]; rfl
      have e20 : gCH born30 [(Reg64.rax, 25)] [(0, 16, 23)] c1 c2 (relinE born30 c1.toCut c2.toCut w1.S1)
          (c1.envAt k g st.data) st2.data 20 = g 20 := by
        refine (gCH_lin (t := .var 20) ?_ ?_ ?_).trans ?_
        all_goals first | decide +kernel | (rw [ev_var]; rfl)
      have e21 : gCH born30 [(Reg64.rax, 25)] [(0, 16, 23)] c1 c2 (relinE born30 c1.toCut c2.toCut w1.S1)
          (c1.envAt k g st.data) st2.data 21 = g 21 := by
        refine (gCH_lin (t := .var 21) ?_ ?_ ?_).trans ?_
        all_goals first | decide +kernel | (rw [ev_var]; rfl)
      refine ⟨⟨st.data, Inv1.congr e20 e21 hA.p, hnz, by rw [g30, hld]; exact hrn, by rw [g23]; exact hne,
          ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [g25]; exact h0⟩
      · rw [g23]
        obtain ⟨hnw, hnone, hmap, hap⟩ := hF
        exact ⟨hnw, fun i hi => none_kept hk1 (hnone i hi), hmap, hap⟩
      · rw [g23]
        obtain ⟨hnw, hnone, hmap, hap⟩ := hF
        exact ⟨hnw, fun i hi => none_kept (hm.kept hA.wf) (hnone i hi), hmap, hap⟩
      · rw [g23]; exact hadds.new
      · rw [g23]
        have := hal (by rw [hrsi32]; decide) (by rw [hrsi32]; decide)
        rw [hrsi32] at this
        exact this
      · have hsp := hp.sp
        have hwc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
        have hfbn : (fb m 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [hsp])
        have hW0 : (W m).toNat = (rspOf m).toNat - (stack + 392) := toNat_below hsp
        have hr0 : c1.rs[0]? = some (17, 104) := by decide +kernel
        have hb0 : (c1.regions g)[0]? = some (g 17, 104) := by rw [Cut.regions_get, hr0]; rfl
        have g17 : g 17 = fb m 96 := Fixed.frame hA.fixed
        have hrsp1 : rspOf st1.data = fb m 96 := hA.rsp_call hm (by decide +kernel)
        have hrdi16 : reg st1.data .rdi = fb m 96 + BitVec.ofNat 64 16 := by
          show st1.data.regs.get64 .rdi = _
          rw [hrdi]
          show (c1.envAt k g st.data).base 0 + BitVec.ofInt 64 16 = _
          rw [Env.base_eq (env := c1.envAt k g st.data) hb0, g17]
          rfl
        have hrdn : (reg st1.data .rdi).toNat = (fb m 96).toNat + 16 := by
          rw [hrdi16, toNat_add_ofNat _ _ (by omega_only [hfbn, hsp])]
        have hwn := hwc.2.1
        have hwn' : (W m).toNat + (stack + 400) ≤ 2 ^ 64 := hwn
        rw [g23]
        refine ⟨?_, hm.kept hA.wf |>.trans hsv.2.1⟩
        intro a ha
        have hnb : a ∉ [] ++ [] := by simp
        have h2 : st1.data.dmem.get? a = st.data.dmem.get? a := by
          refine hfr a fun ⟨c, hc, hin⟩ => ?_
          rw [List.mem_singleton] at hc
          subst hc
          exact ha (.inl ⟨(W m, stack + 400), by simp [Wc], in_wi (fb_wi hp) hwn hin⟩)
        have h1 : st2.data.dmem.get? a = st1.data.dmem.get? a := by
          refine hafr a ?_
          rintro ((h | h) | h | h)
          · refine ha (.inl ⟨(W m, stack + 400), by simp [Wc],
              in_wi (c' := (reg st1.data .rdi, 8)) ⟨?_, ?_⟩ hwn h⟩)
            · show (W m).toNat ≤ (reg st1.data .rdi).toNat; omega_only [hrdn, hfbn, hW0, hsp]
            · show (reg st1.data .rdi).toNat + 8 ≤ (W m).toNat + (stack + 400); omega_only [hrdn, hfbn, hW0, hsp]
          · refine ha (.inl ⟨(word st2.data.dmem (reg st1.data .rdi), 3136 * rn m), by simp [Wc], ?_⟩)
            unfold In
            rw [← hn]
            exact h
          · exact ha (.inr (.inl h))
          · refine ha (.inl ⟨(W m, stack + 400), by simp [Wc], in_wi (c' := (rspOf st1.data - BitVec.ofNat 64 stack,
              stack)) ⟨?_, ?_⟩ hwn h⟩)
            · show (W m).toNat ≤ (rspOf st1.data - BitVec.ofNat 64 stack).toNat
              rw [toNat_below (by rw [hrsp1]; omega_only [hfbn, hsp]), hrsp1]; omega_only [hfbn, hW0, hsp]
            · show (rspOf st1.data - BitVec.ofNat 64 stack).toNat + stack ≤ (W m).toNat + (stack + 400)
              rw [toNat_below (by rw [hrsp1]; omega_only [hfbn, hsp]), hrsp1]; omega_only [hfbn, hW0, hsp]
        rw [h1, h2]
      · intro q hq
        rw [hadds.keep q (by rwa [g23] at hq), congrFun hl1 q]
  · exact ⟨_, _, J1.sub hJ fun o ho => (List.mem_filter.mp ho).1, h⟩

theorem leafEmpty (hp : PreV m) {J : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 96 (allocO m 96 cW ++ J) c1 (Inv1 m) g st) {st' : MachineState}
    (hm : Match (c1.envAt k g st.data) w1.S0 st'.data)
    (h1 : (Sym.load 2 64 8).eval (c1.envAt k g st.data) * 3136#64 = 0#64) (h20 : g' 20 = g 20) (h21 : g' 21 = g 21) :
    ∃ d1, Inv1 m g' d1 ∧ rn m = 0 ∧ ((Sym.load 2 64 8).eval (c1.envAt k g st.data)).toNat = 0 ∧
      Eff d1.dmem st'.data.dmem [(W m, stack + 400)] ∧ live st'.data.dmem = live d1.dmem := by
  have hl := ld_rn hp hA
  have hl' : (Sym.load 2 64 8).eval (c1.envAt k g st.data) = word m.dmem (termsP m + BitVec.ofNat 64 64) := by
    rw [ev_ldS]; exact hl
  rw [hl'] at h1 ⊢
  have hr := hp.rings
  have hrn0 : rn m = 0 := by
    have h2 : (word m.dmem (termsP m + BitVec.ofNat 64 64) * 3136#64).toNat = 0 := by rw [h1]; rfl
    rw [BitVec.toNat_mul] at h2
    show rn m = 0
    have h3 : (word m.dmem (termsP m + BitVec.ofNat 64 64)).toNat = rn m := rfl
    rw [h3] at h2
    have h4 : (3136#64).toNat = 3136 := rfl
    rw [h4] at h2
    generalize rn m = r at hr h2 ⊢
    have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide +kernel
    rw [e] at h2
    have hlt : r * 3136 < 18446744073709551616 := by omega_only [hr]
    rw [Nat.mod_eq_of_lt hlt] at h2
    omega_only [h2]
  have hrn1 : (word m.dmem (termsP m + BitVec.ofNat 64 64)).toNat = rn m := rfl
  refine ⟨st.data, Inv1.congr h20 h21 hA.p, hrn0, by rw [hrn1]; exact hrn0, ?_⟩
  have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
  refine ⟨⟨hfr.mono fun a h => ?_, hm.kept hA.wf⟩, live_fr hp hfr⟩
  obtain ⟨c, hc', hin⟩ := h
  rw [List.mem_singleton] at hc'
  subst hc'
  exact .inl ⟨(W m, stack + 400), List.mem_singleton_self _, in_wi (fb_wi hp) (hp.sep.cell (c := (W m, stack
      + 400)) (by simp [own])).2.1 hin⟩

theorem step2 (hpl : Placed code k) (hlibc : Alloc.Libc) (hp : PreV m) {J : List (BitVec 64 × Nat)} (hJ : J1 m J)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 96 (allocO m 96 cW ++ J) c1 (Inv1 m) g st) :
    Eventually (stepX) (fun st2 => (∃ J' g', J1 m J' ∧ At2H k m 96 (allocO m 96 cW ++ J') c2 (Inv2 m) g' st2) ∨
      ∃ J' g', J1 m J' ∧ At2H k m 96 (allocO m 96 cW ++ J') c3 (Inv3 m) g' st2) st := by
  refine hA.walk hpl w1 (by walk_ret) ?_
  auto_leaves cut
    (auto_toH hA c3 (Inv3 m) [Inv3] with born30
     case el =>
       intro q hq
       have : c3.hregs = [] := by decide +kernel
       rw [this] at hq
       cases hq
     case inv =>
       exact leafEmpty hp hA hm hc.1 (edgeG_kept (js := [20, 21]) (by decide +kernel) (by simp))
         (edgeG_kept (js := [20, 21]) (by decide +kernel) (by simp)))
    call
    (refine fun st1 ⟨hm, hc, hpc⟩ => ?_
     have hc0 := hc.1
     simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, BitVec.and_self, low_W64, ext_W64,
       beq_eq_false_iff_ne] at hc0
     exact (leafCall hlibc hp hJ hA hm hc0 hpc).mono fun _ h => .inl h)
    trap
    (have hl := ld_rn hp hA
     have hr := hp.rings
     have hl' : (Sym.load 2 64 8).eval (c1.envAt k g st.data) = word m.dmem (termsP m + BitVec.ofNat 64 64) := by
       rw [ev_ldS]; exact hl
     auto_no [hl]
     simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, Bool.or_eq_false_iff,
       beq_eq_false_iff_ne] at hc
     first | rw [hl] at hc | rw [hl'] at hc
     have h3 : (word m.dmem (termsP m + BitVec.ofNat 64 64)).toNat = rn m := rfl
     have h4 : (2941126287262364#64).toNat = 2941126287262364 := rfl
     have h5 := hc.1
     have h6 := hc.2
     have h7 : (word m.dmem (termsP m + BitVec.ofNat 64 64)).toNat ≠ 2941126287262364
         := fun h => h6 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
     simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h5
     generalize rn m = r at *
     omega)

end

end

end X86.Auto.ProjNew
