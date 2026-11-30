module

public import X86.Pilot.CovEntry
public import X86.Pilot.CovExit
public import X86.Pilot.CovFill2
public import X86.Pilot.CovZeroWalks
public import X86.Cfg.Sim2HeapAdd

/-!
# `coverage::sorted_firsts` at `n = 0`

`toC32`: the entry jumps to 32. `toC40z`: `vec![0; 0]`, its empty block the heap range (`At2H.fromElemUsize`), the
registry the same. `addOut`: `out` joins the heap (`At2H.addHeap`). `toCX`: the walk to the exit's cut, `out` its
element region. `zeroExit`: the result `Vec { cap: 0, ptr: 8, len: 0 }` and `Post`. `zeroPath` composes them.
-/

namespace X86.Pilot.CovZero

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.Cov X86.Pilot.CovFill
open X86.Pilot.CovEntry
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

section
variable [AllocModel]

/-- At 32: the registry kept, `n = 0`. -/
def P32 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := Keep m0 d ∧ g Reg64.rdx.idx = 0

/-- Back from `vec![0; 0]`: its capacity (ghost 23) 0. -/
def P40 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := P32 m0 g d ∧ g 23 = 0

/-- At the exit: `Vec { cap: 0, ptr: 8, len: 0 }`. -/
def PX (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P32 m0 g d ∧ g 19 = 0 ∧ g 18 = BitVec.ofNat 64 8 ∧ g 20 = 0

variable [XHost] {k : Nat} {m0 : MachineData}

/-- **The entry to 32**, `n = 0`. -/
theorem toC32 (hp : Placed code k) (hpre : Pre m0) (hn : nOf m0 = 0) :
    Eventually stepX (fun st => ∃ g, At2H k m0 176 (allocO m0 176 120) c32 (P32 m0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := atEntry (k := k) hpre
  have hN : entryG m0 176 [] Reg64.rdx.idx = reg m0 .rdx := hA.fixed.regs .rdx
  have h0 : reg m0 .rdx = 0 := BitVec.eq_of_toNat_eq (show (reg m0 .rdx).toNat = (0 : BitVec 64).toNat from hn)
  refine hA.walk hp w0z (by walk_ret) ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hlv := hA.live_leaf (reg_memO m0 176 120) hm lim0z fit0z
    have eN := At2H.g'_keep (env := c0.envAt k (entryG m0 176 []) m0) inf0zN
    refine .done _ ⟨_, hA.next (B := c32) (P' := P32 m0) (σ0 := []) (p := 1) hm hpc ok0z
      (fun q hq => by cases hq) (pw_one (by decide)) (fun q hq => by cases hq) ⟨fun q _ => hlv q, ?_⟩⟩
    rw [eN, vars_env, hN, h0]
  · exfalso
    have hc1 := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (entryG m0 176 [] Reg64.rdx.idx)
      (entryG m0 176 [] Reg64.rdx.idx)) (BitVec.ofNat 64 0) = false at hc1
    rw [hN, h0] at hc1
    exact absurd hc1 (by decide)

/-- **32 to 40** through `vec![0; 0]`. -/
theorem toC40z (hp : Placed code k) (hpre : Pre m0)
    (hfe : Spec (Labels.label feL) FromElemUsize.Pre FromElemUsize.Post) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m0 176 (allocO m0 176 120) c32 (P32 m0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c40z (P40 m0) g' st') st := by
  obtain ⟨hkp, hN0⟩ := hA.p
  refine hA.walk hp w32 (by walk_ret) ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let E := c32.envAt k g st.data
  have hb0 : (c32.regions g)[0]? = some (g 17, 184) := rfl
  have hlv := hA.live_leaf (reg_memO m0 176 120) hm lim32 fit32
  have hdx : reg st1.data .rdx = g Reg64.rdx.idx := hm.regs .rdx _ dx32
  have hdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 56 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ di32]
    show E.base 0 + BitVec.ofInt 64 56 = _
    rw [Env.base_eq (env := E) hb0]
    rfl
  have hsi : reg st1.data .rsi = 0 := hm.regs .rsi _ si32
  refine X86.Eventually.mono (At2H.fromElemUsize hA hpre.win (by decide) hpre.al (by decide) hm hpc hfe rfl ok32
    fc32 (o := 56) (by decide) (by decide) hdi hsi (by rw [hdx, hN0]; decide) fun st2 hq => ?_) fun _ h => ⟨_, h⟩
  have eN : gCH [] [] resM40 c32 c40z w32.S0 E st2.data Reg64.rdx.idx = g Reg64.rdx.idx :=
    gC_var (by decide) (by decide) gs32 (by decide)
  have eb : ∀ o, E.base 0 + BitVec.ofNat 64 o = g 17 + BitVec.ofNat 64 o := fun o => by
    rw [Env.base_eq (env := E) hb0]
  have e22 : gCH [] [] resM40 c32 c40z w32.S0 E st2.data 22 = FromElemUsize.blk st1.data st2.data := by
    show word st2.data.dmem (E.base 0 + BitVec.ofNat 64 64) = word st2.data.dmem (reg st1.data .rdi + _)
    rw [eb, hdi, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e23 : gCH [] [] resM40 c32 c40z w32.S0 E st2.data 23 = word st2.data.dmem (reg st1.data .rdi) := by
    show word st2.data.dmem (E.base 0 + BitVec.ofNat 64 56) = _
    rw [eb, hdi]
  obtain ⟨hcap, -, hz, -, -, -⟩ := hq
  have hn0 : FromElemUsize.nOf st1.data = 0 := by
    show (reg st1.data .rdx).toNat = 0
    rw [hdx, hN0]
    rfl
  obtain ⟨-, hsame⟩ := hz hn0
  refine ⟨?_, fun q hq => (by cases hq), ⟨fun q hq => ?_, ?_⟩, ?_⟩
  · show [((Sym.var 22).eval _, (n8S.eval _).toNat)] = _
    rw [n8S, ev_var, ev_bin, ev_var, ev_lit, vars_env, e22, eN, hdx, hN0]
    rfl
  · rw [hsame q, hlv q]
    exact hkp q hq
  · rw [eN]
    exact hN0
  · unfold FromElemUsize.outOf at hcap
    rw [e23, hcap, hdx, hN0]

omit [AllocModel] in
theorem c40z_H {k : Nat} {g : Nat → BitVec 64} {d : MachineData} (hN0 : g Reg64.rdx.idx = 0) :
    c40z.H k g d = [(g 22, 0)] := by
  show [((Sym.var 22).eval _, (n8S.eval _).toNat)] = _
  rw [n8S, ev_var, ev_bin, ev_var, ev_lit, vars_env, hN0]
  rfl

/-- **`out` joins the heap** at 40. -/
theorem addOut (hpre : Pre m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m0 176 (allocO m0 176 120) c40z (P40 m0) g st) :
    At2H k m0 176 (allocO m0 176 120) c40zo (P40 m0) g st := by
  have hw := hpre.win
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have hrdi : g Reg64.rdi.idx = outOf m0 := hA.fixed.regs .rdi
  have hN0 := hA.p.1.2
  have oW := hpre.oW
  unfold Apart at oW
  have h17 : (g 17).toNat = (rspOf m0).toNat - 176 := by rw [hA.fixed.base_eq, hF]
  have h := hA.addHeap rfl (e := (.var Reg64.rdi.idx, .lit 24)) (x := outOf m0) (l := 24) (by
      show ((Sym.var Reg64.rdi.idx).eval _, ((Sym.lit 24).eval _).toNat) = _
      rw [ev_var, ev_lit, vars_env, hrdi]
      rfl) hpre.oNw (fun i hi => hA.kept _ (hpre.oMap i hi)) (fun _ o ho => by
      simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · unfold Apart
        simp only
        omega
      · exact hpre.oG) (fun y hy => by
      rw [c40z_H hN0, List.mem_singleton] at hy
      subst hy
      exact .inl rfl) (fun r b n hb => by
      have hr : c40z.regions g = [(g 17, 184)] := rfl
      rw [hr] at hb
      match r, hb with
      | 0, hb =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine .inr (.inr ?_)
        unfold Apart
        rw [h17]
        rw [hW] at oW
        omega) hA.p
  exact h

/-- **40 to the exit's cut**: the result's words, `out` the element region. -/
theorem toCX (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m0 176 (allocO m0 176 120) c40zo (P40 m0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) (CovExit.c238 c40zo.heap 1) (PX m0) g' st')
      st := by
  obtain ⟨⟨hkp, hN0⟩, h23⟩ := hA.p
  refine hA.walk hp w40z (by walk_ret) ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · let E := c40zo.envAt k g st.data
    have hlv := hA.live_leaf (reg_memO m0 176 120) hm lim40z (by decide)
    have e21 := At2H.g'_eq (env := E) inf40z21
    have e18 := At2H.g'_eq (env := E) inf40z18
    have e19 := At2H.g'_eq (env := E) inf40z19
    have e20 := At2H.g'_eq (env := E) inf40z20
    have eN := At2H.g'_keep (env := E) inf40zN
    refine .done _ ⟨_, hA.next (B := CovExit.c238 c40zo.heap 1) (P' := PX m0) (σ0 := σX) (p := 1) hm hpc ok40z
      (fun q hq b n hb => ?_) (pw_one (by decide)) (At2H.aliases_of al40z)
      ⟨⟨fun q hq => (hlv q).trans (hkp q hq), ?_⟩, ?_, ?_, ?_⟩⟩
    · simp only [CovExit.c238, List.mem_singleton] at hq
      subst hq
      simp only at hb
      rw [show ((CovExit.c238 c40zo.heap 1).regions (At2H.g' σX c40zo (CovExit.c238 c40zo.heap 1) w40z.S0 E))[1]? =
        some (At2H.g' σX c40zo (CovExit.c238 c40zo.heap 1) w40z.S0 E 21, 24) from rfl, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨(g Reg64.rdi.idx, 24), rfl, ?_⟩
      unfold Within
      rw [e21]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · rw [eN, vars_env]
      exact hN0
    · rw [e19]
      rfl
    · rw [e18]
      rfl
    · rw [e20]
      rfl
  · exfalso
    have hc1 := hc.1
    change CmpOp.apply .eq .W64 (g 23) (BitVec.ofNat 64 0) = false at hc1
    rw [h23] at hc1
    exact absurd hc1 (by decide)
  · exfalso
    have hc1 := hc.1
    change CmpOp.apply .ult .W64 (g Reg64.rdx.idx) (BitVec.ofNat 64 2) = false at hc1
    rw [hN0] at hc1
    exact absurd hc1 (by decide)

/-- **The exit at `n = 0`**: `Post`. -/
theorem zeroExit (hp : Placed code k) (hn : nOf m0 = 0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m0 176 (allocO m0 176 120) (CovExit.c238 c40zo.heap 1) (PX m0) g st) :
    Eventually stepX (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Post m0 st'.data) st := by
  obtain ⟨⟨hkp, hN0⟩, h19, h18, h20⟩ := hA.p
  have hrdi : g Reg64.rdi.idx = outOf m0 := hA.fixed.regs .rdi
  have hH : (CovExit.c238 c40zo.heap 1).H k g st.data = [(g 22, 0), (outOf m0, 24)] := by
    show [((Sym.var 22).eval _, (n8S.eval _).toNat), ((Sym.var Reg64.rdi.idx).eval _, ((Sym.lit 24).eval _).toNat)] =
      _
    rw [n8S, ev_var, ev_bin, ev_var, ev_lit, ev_var, ev_lit, vars_env, hN0, hrdi]
    rfl
  refine X86.Eventually.mono (exit238 hp hA) fun st' ⟨hpc, hsp, hsv, hw0, hw8, hw16, hlv, _, hso⟩ => ?_
  rw [hrdi] at hw0 hw8 hw16 hso
  rw [hH] at hso
  refine ⟨hpc, hsp, ?_, ?_, fun _ => ?_, fun h => absurd hn h, fun q hq => (hlv q).trans (hkp q hq), ?_, hsv⟩
  · rw [hw0, h19, hn]
    rfl
  · rw [hw16, h20]
    show 0 = BitVec.ofNat 64 (CovModel.sortedFirsts (keyOf m0) (nOf m0)).length
    rw [hn]
    rfl
  · unfold ptrOf
    rw [hw8, h18]
  · refine hso.mono fun a h => ?_
    rcases h with h | h | ⟨o, ho, h⟩ | ⟨o, ho, h⟩
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inl h
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inl h))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact absurd h (Nat.not_lt_zero _)
      · exact .inl h

/-- **`sorted_firsts` at `n = 0`**: from the entry, `Post`. -/
theorem zeroPath (hp : Placed code k) (hpre : Pre m0) (hn : nOf m0 = 0)
    (hfe : Spec (Labels.label feL) FromElemUsize.Pre FromElemUsize.Post) :
    Eventually stepX (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Post m0 st.data)
      ⟨m0, Host.addrOf k⟩ :=
  X86.Eventually.bind (toC32 hp hpre hn) fun _ ⟨_, h32⟩ =>
    X86.Eventually.bind (toC40z hp hpre hfe h32) fun _ ⟨_, h40⟩ =>
      X86.Eventually.bind (toCX hp (addOut hpre h40)) fun _ ⟨_, hX⟩ => zeroExit hp hn hX

end

end

end X86.Pilot.CovZero
