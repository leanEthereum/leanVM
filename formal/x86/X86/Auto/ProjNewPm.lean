module

public import X86.Auto.ProjNewCall1
public import X86.Auto.SiteAlloc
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
/-- The stack cell is the owned window cell. -/
theorem winCell_eq : winCell m 96 cW = (W m, stack + 400) :=
  Prod.ext winBase_eq (by show stack + cW + 96 + 8 = stack + 400; unfold cW; omega)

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

/-- **`posix_memalign`** (`At2H.posixMemalignG`): the runs' block, `Core`. -/
theorem leafCall (hlibc : Alloc.Libc) (hp : PreV m) {J : List (BitVec 64 × Nat)} (hJ : J1 m J)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 96 (allocO m 96 cW ++ J) c1 (Inv1 m) g st)
    {st1 : MachineState} {cs : List (SBool × Bool)}
    (hl : Leaf.Holds (c1.envAt k g st.data) k ⟨cs, w1.S1, .call "posix_memalign" c2.i⟩ st1)
    (hnz0 : (c1.envAt k g st.data).load 2 64 8 * 3136#64 ≠ 0#64) :
    Eventually (stepX) (fun st2 => ∃ J' g', J1 m J' ∧
      At2H k m 96 (allocO m 96 cW ++ J') c2 (Inv2 m) g' st2) st1 := by
  refine (At2H.posixMemalignG hA hJ (allocWinE hp) hlibc.posixMemalignOk hl (P' := Inv2 m) (σ0 := born30)
    (res := [(.rax, 25)]) (resM := [(0, 16, 23)]) (oc := 16) fun st2 hm hq hfx _ => ?_).mono
    fun _ ⟨J', hJ', h⟩ => ⟨J', _, hJ', h⟩
  reg_of hm .rdx as hrdx
  reg_of hm .rsi as hrsi
  reg_of hm .rdi as hrdi
  have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
  have g23 : gCH born30 [(Reg64.rax, 25)] [(0, 16, 23)] c1 c2 (relinE born30 c1.toCut c2.toCut w1.S1)
      (c1.envAt k g st.data) st2.data 23 = word st2.data.dmem (reg st1.data .rdi) := by
    rw [gCH_resM1 (by decide)]
    show word st2.data.dmem _ = word st2.data.dmem (st1.data.regs.get64 .rdi)
    rw [hrdi]
    rfl
  have g30 : gCH born30 [(Reg64.rax, 25)] [(0, 16, 23)] c1 c2 (relinE born30 c1.toCut c2.toCut w1.S1)
      (c1.envAt k g st.data) st2.data 30 = (c1.envAt k g st.data).load 2 64 8 :=
    gCH_lin (t := .load 2 64 8) (by decide) (by decide) (by decide +kernel)
  have hld := ld_rn hp hA
  have hrn : (word m.dmem (termsP m + BitVec.ofNat 64 64)).toNat = rn m := rfl
  have hn : (reg st1.data .rdx).toNat = 3136 * rn m := by
    have := hp.rings
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hrdx, hld, BitVec.toNat_mul, hrn]
    show rn m * 3136 % 2 ^ 64 = _
    omega
  have hnz : rn m ≠ 0 := fun h0 => hnz0 (by
    rw [hld, BitVec.eq_of_toNat_eq (x := word m.dmem (termsP m + BitVec.ofNat 64 64)) (y := 0)
      (by rw [hrn, h0]; rfl)]
    rfl)
  have hrsi32 : (reg st1.data .rsi).toNat = 32 := by show (st1.data.regs.get64 .rsi).toNat = 32; rw [hrsi]; rfl
  obtain ⟨⟨hz, -, -⟩, h0⟩ := hq
  obtain ⟨hne, -, hal, -, -⟩ := hz h0
  rw [hn] at hfx
  refine ⟨?_, ⟨⟨st.data, Inv1.congr gCH_var gCH_var hA.p, hnz, by rw [g30, hld]; exact hrn,
    by rw [g23]; exact hne, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [gCH_res]; exact h0⟩⟩
  · rw [show c2.heap.drop c1.heap.length = heapN by decide +kernel]
    simp only [heapN, heapOf, List.map_cons, List.map_nil, ev_var, ev_bin, ev_lit, vars_envAt, ap_mul, g23, g30]
    rw [show reg st1.data .rdx = (c1.envAt k g st.data).load 2 64 8 * 3136#64 from hrdx]
  · rw [g23]; exact hfx.since (hA.kept.trans (hm.kept hA.wf))
  · rw [g23]; exact hfx.since (hm.kept hA.wf)
  · rw [g23]; exact hfx.adds.new
  · rw [g23]
    have := hal (by rw [hrsi32]; decide) (by rw [hrsi32]; decide)
    rwa [hrsi32] at this
  · rw [g23]
    have hwn := (hp.sep.cell (c := (W m, stack + 400)) (by simp [own])).2.1
    refine (Eff.trans ⟨hfr.mono fun a h => .inl h, hm.kept hA.wf⟩ hfx.eff).mono fun a h =>
      ⟨(W m, stack + 400), by simp [Wc], ?_⟩
    rcases inC_append.mp h with ⟨c, hc, h⟩ | ⟨c, hc, h⟩ <;> rw [List.mem_singleton.mp hc] at h
    · exact in_wi (fb_wi hp) hwn h
    · rwa [winCell_eq] at h
  · intro q hq
    rw [hfx.adds.keep q (by rwa [g23] at hq), congrFun (live_fr hp hfr) q]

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
    (refine fun st1 hl => ?_
     have hc0 := hl.2.1.1
     simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, BitVec.and_self, low_W64, ext_W64,
       beq_eq_false_iff_ne] at hc0
     exact (leafCall hlibc hp hJ hA hl hc0).mono fun _ h => .inl h)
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
