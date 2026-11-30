module

public import X86.Pilot.CovZero
public import X86.Pilot.CovToC40
public import X86.Pilot.CovOneWalks

/-!
# `coverage::sorted_firsts` at `n = 1`

From `c40`: `out` joins the heap (`addOut1`), the vector's block first (`At2H.permHeap`); `toC171` frees that block
(`At2H.free`), the order's word `0` kept; `toC1X` walks to the exit's cut; `oneExit` gives `Post` with the result
`Vec { cap: 1, ptr: order, len: 1 }`; `onePath` composes them after `toC40`.
-/

namespace X86.Pilot.CovOne

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.Cov X86.Pilot.CovFill
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

section
variable [AllocModel]

/-- Back from `free`: the order (ghost 18) live, born, its word 0; `n = 1`. -/
def P171 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m0 d ∧ HeapBlk m0 (g 18) ((g Reg64.rdx.idx).toNat * 8) d ∧ word d.dmem (g 18) = 0 ∧
    (g Reg64.rdx.idx).toNat = 1

/-- At the exit: capacity and length `n`. -/
def P1X (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P171 m0 g d ∧ g 19 = g Reg64.rdx.idx ∧ g 20 = g Reg64.rdx.idx

variable [XHost] {k : Nat} {m0 : MachineData}

omit [AllocModel] in
theorem n8_eval {c : Cut2H} {g : Nat → BitVec 64} {d : MachineData} (h8 : (g Reg64.rdx.idx).toNat * 8 < 2 ^ 64) :
    (n8S.eval (c.envAt k g d)).toNat = (g Reg64.rdx.idx).toNat * 8 := by
  rw [n8S, ev_bin, ev_var, ev_lit, vars_env, mul8_toNat h8]

/-- **`out` joins the heap** at 40, `n` positive. -/
theorem addOut1 (hpre : Pre m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m0 176 (allocO m0 176 120) c40 (P40 m0) g st) :
    At2H k m0 176 (allocO m0 176 120) CovOne.c40o (P40 m0) g st := by
  obtain ⟨-, hb18, hb22, -, -, -, -, hlt⟩ := hA.p
  have h8 : (g Reg64.rdx.idx).toNat * 8 < 2 ^ 64 := by omega
  have hw := hpre.win
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have hrdi : g Reg64.rdi.idx = outOf m0 := hA.fixed.regs .rdi
  have oW := hpre.oW
  unfold Apart at oW
  have h17 : (g 17).toNat = (rspOf m0).toNat - 176 := by rw [hA.fixed.base_eq, hF]
  have hH : c40.H k g st.data = [(g 18, (g Reg64.rdx.idx).toNat * 8), (g 22, (g Reg64.rdx.idx).toNat * 8)] := by
    show [((Sym.var 18).eval _, (n8S.eval _).toNat), ((Sym.var 22).eval _, (n8S.eval _).toNat)] = _
    rw [n8_eval h8, ev_var, ev_var, vars_env]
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
      rw [hH] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact sepH_comm (sep_fresh hpre.oMap hb18.born)
      · exact sepH_comm (sep_fresh hpre.oMap hb22.born)) (fun r b n hb => by
      have hr : c40.regions g = [(g 17, 184)] := rfl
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

/-- **40 to 171**: `free` of the vector's block, `n = 1`. -/
theorem toC171 (hp : Placed code k) (hpre : Pre m0) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m0 176 (allocO m0 176 120) CovOne.c40p (P40 m0) g st)
    (hn1 : (g Reg64.rdx.idx).toNat = 1) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) CovOne.c171o (P171 m0) g' st') st := by
  obtain ⟨hkp, hb18, hb22, h23, -, hfill, -, hlt⟩ := hA.p
  have hN1 : g Reg64.rdx.idx = 1#64 := BitVec.eq_of_toNat_eq (show _ = (1#64).toNat from hn1)
  have h8 : (g Reg64.rdx.idx).toNat * 8 < 2 ^ 64 := by omega
  have hH : CovOne.c40p.H k g st.data = [(g 22, (g Reg64.rdx.idx).toNat * 8), (g 18, (g Reg64.rdx.idx).toNat * 8),
      (g Reg64.rdi.idx, 24)] := by
    show [((Sym.var 22).eval _, (n8S.eval _).toNat), ((Sym.var 18).eval _, (n8S.eval _).toNat),
      ((Sym.var Reg64.rdi.idx).eval _, ((Sym.lit 24).eval _).toNat)] = _
    rw [n8_eval h8, ev_var, ev_var, ev_var, ev_lit, vars_env]
    rfl
  refine hA.walk hp CovOne.w40 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, _, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · exfalso
    have hc1 := hc.2.1
    change CmpOp.apply .eq .W64 (g 23) (BitVec.ofNat 64 0) = true at hc1
    rw [h23, hN1] at hc1
    exact absurd hc1 (by decide)
  · exfalso
    have hc1 := hc.2.1
    change CmpOp.apply .eq .W64 (g 23) (BitVec.ofNat 64 0) = true at hc1
    rw [h23, hN1] at hc1
    exact absurd hc1 (by decide)
  · let E := CovOne.c40p.envAt k g st.data
    have hb0 : (CovOne.c40p.regions g)[0]? = some (g 17, 184) := rfl
    have hx18 : ((g 18, (g Reg64.rdx.idx).toNat * 8) : BitVec 64 × Nat) ∈ CovOne.c40p.H k g st.data := by
      rw [hH]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have hnw18 := hA.hnw _ hx18
    have hnw22 : NoWrap (g 22) ((g Reg64.rdx.idx).toNat * 8) := hA.hnw _ (by rw [hH]; exact List.mem_cons_self)
    simp only at hnw18
    unfold NoWrap at hnw18 hnw22
    have hap : Apart (g 22) ((g Reg64.rdx.idx).toNat * 8) (g 18) ((g Reg64.rdx.idx).toNat * 8) := by
      have h := hA.hpair
      rw [hH] at h
      have h' := List.rel_of_pairwise_cons h List.mem_cons_self
      unfold SepH at h'
      rcases h' with h' | h' | h'
      · simp only at h'
        omega
      · simp only at h'
        omega
      · exact h'
    have hap0 : Apart (g 17) 184 (g 18) ((g Reg64.rdx.idx).toNat * 8) := by
      have h := hA.hout 0 _ _ hb0 rfl _ hx18
      unfold SepH at h
      rcases h with h | h | h
      · omega
      · simp only at h
        omega
      · exact h
    unfold Apart at hap hap0
    have hlv := hA.live_leaf (reg_memO m0 176 120) hm CovOne.lim40f CovOne.fit40f
    have hdi : reg st1.data .rdi = g 22 := hm.regs .rdi _ CovOne.di40f
    have hw1 : word st1.data.dmem (g 18) = 0 := by
      have h0 := hfill 0 (by omega)
      rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
      rw [hA.keep_word hm CovOne.lim40f (by unfold NoWrap; omega) fun q hq b nr hb => ?_]
      · exact h0
      · obtain rfl := List.mem_singleton.mp hq
        simp only at hb
        rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only
        omega
    have noO : ∀ a, InRange (g 18) ((g Reg64.rdx.idx).toNat * 8) a → InOuter (allocO m0 176 120) a → False := by
      intro a ha ⟨o, ho, hin⟩
      have hapO : Apart (g 18) ((g Reg64.rdx.idx).toNat * 8) o.1 o.2 := hA.hO _ hx18 (by simp only; omega) o ho
      have honw := hpre.win.onw o ho
      unfold NoWrap at honw
      rw [inRange_iff honw] at hin
      rw [inRange_iff (by omega)] at ha
      unfold Apart at hapO
      omega
    obtain ⟨-, -, -, -, hWo⟩ := hA.win hpre.win hm CovOne.fc40f (K := stack) (by omega)
    refine X86.Eventually.mono (At2H.free hA hpre.win hm hpc hfree rfl CovOne.ok40f CovOne.fc40f rfl (x := g 22)
      (n := (g Reg64.rdx.idx).toNat * 8) (by rw [hH]; rfl) (by omega) hdi (by rw [hlv]; exact hb22.lv) hb22.nz
      hb22.born fun st2 hq => ⟨fun q hq' => (by cases hq'), ?_⟩) fun _ h => ⟨_, h⟩
    have e18 : gCH [] [] [] CovOne.c40p CovOne.c171o CovOne.w40.S2 E st2.data 18 = g 18 :=
      gC_var (by decide) (by decide) CovOne.gs40f (by decide)
    have eN : gCH [] [] [] CovOne.c40p CovOne.c171o CovOne.w40.S2 E st2.data Reg64.rdx.idx = g Reg64.rdx.idx :=
      gC_var (by decide) (by decide) CovOne.gs40f (by decide)
    obtain ⟨-, hq2⟩ := hq
    rw [hdi] at hq2
    obtain ⟨-, -, hoth, hAF, -⟩ := hq2 _ (by rw [hlv]; exact hb22.lv) hb22.nz
    have hso : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (g 22) ((g Reg64.rdx.idx).toNat * 8) q ∨
      InRange base size q ∨ InRange (win st1.data) stack q) := hAF
    have hne : ∀ q, (m0.dmem.get? q).isSome → q ≠ g 22 := by
      rintro q hq rfl
      have h0 := hb22.born 0 (by omega)
      rw [BitVec.add_zero] at h0
      rw [h0] at hq
      cases hq
    have h18ne : g 18 ≠ g 22 := by
      intro h
      rw [h] at hap
      omega
    refine ⟨fun q hq' => ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hoth q (hne q hq'), hlv q]
      exact hkp q hq'
    · rw [e18, eN, hoth _ h18ne, hlv]
      exact hb18.lv
    · rw [e18]
      exact hb18.nz
    · rw [e18, eN]
      exact hb18.born
    · rw [e18, hso.word fun i hi hR => ?_]
      · exact hw1
      · have hyi : (g 18 + BitVec.ofNat 64 i).toNat = (g 18).toNat + i := toNat_add_ofNat _ _ (by omega)
        have hin : InRange (g 18) ((g Reg64.rdx.idx).toNat * 8) (g 18 + BitVec.ofNat 64 i) := by
          rw [inRange_iff (by omega), hyi]
          omega
        rcases hR with hR | hR | hR
        · rw [inRange_iff (by omega), hyi] at hR
          omega
        · exact noO _ hin ⟨_, reg_memO m0 176 120, hR⟩
        · exact noO _ hin (hWo _ hR)
    · rw [eN]
      exact hn1
  · exfalso
    have hc1 := hc.1
    change CmpOp.apply .ult .W64 (g Reg64.rdx.idx) (BitVec.ofNat 64 2) = false at hc1
    rw [hN1] at hc1
    exact absurd hc1 (by decide)

/-- **171 to the exit's cut**, `n = 1`. -/
theorem toC1X (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m0 176 (allocO m0 176 120) CovOne.c171o (P171 m0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) (CovExit.c238 CovOne.c171o.heap 1) (P1X m0)
      g' st') st := by
  obtain ⟨hkp, hb18, hw18, hn1⟩ := hA.p
  have hN1 : g Reg64.rdx.idx = 1#64 := BitVec.eq_of_toNat_eq (show _ = (1#64).toNat from hn1)
  refine hA.walk hp CovOne.w171 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · exfalso
    have hc1 := hc.1
    change (!CmpOp.apply .ult .W64 (g Reg64.rdx.idx) (BitVec.ofNat 64 2)) = true at hc1
    rw [hN1] at hc1
    exact absurd hc1 (by decide)
  · let E := CovOne.c171o.envAt k g st.data
    have hlv := hA.live_leaf (reg_memO m0 176 120) hm CovOne.lim171 (by decide)
    have e21 := At2H.g'_eq (env := E) CovOne.inf171_21
    have e18 := At2H.g'_eq (env := E) CovOne.inf171_18
    have e19 := At2H.g'_eq (env := E) CovOne.inf171_19
    have e20 := At2H.g'_eq (env := E) CovOne.inf171_20
    have eN := At2H.g'_keep (env := E) CovOne.inf171N
    have hwk : word st1.data.dmem (g 18) = word st.data.dmem (g 18) :=
      (hm.sameOutside_within hA.wf CovOne.lim171).word fun i _ ⟨q, hq, _⟩ => by cases hq
    refine .done _ ⟨_, hA.next (B := CovExit.c238 CovOne.c171o.heap 1) (P' := P1X m0) (σ0 := CovZero.σX) (p := 1) hm
      hpc CovOne.ok171 (fun q hq b n hb => ?_) (pw_one (by decide)) (At2H.aliases_of CovOne.al171)
      ⟨⟨fun q hq => (hlv q).trans (hkp q hq), ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩⟩
    · simp only [CovExit.c238, List.mem_singleton] at hq
      subst hq
      simp only at hb
      rw [show ((CovExit.c238 CovOne.c171o.heap 1).regions
        (At2H.g' CovZero.σX CovOne.c171o (CovExit.c238 CovOne.c171o.heap 1) CovOne.w171.S1 E))[1]? =
        some (At2H.g' CovZero.σX CovOne.c171o (CovExit.c238 CovOne.c171o.heap 1) CovOne.w171.S1 E 21, 24) from rfl,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨(g Reg64.rdi.idx, 24), rfl, ?_⟩
      unfold Within
      rw [e21]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · rw [e18, eN, ev_var, vars_env, hlv]
      exact hb18.lv
    · rw [e18, ev_var, vars_env]
      exact hb18.nz
    · rw [e18, eN, ev_var, vars_env]
      exact hb18.born
    · rw [e18, ev_var, vars_env, hwk]
      exact hw18
    · rw [eN, vars_env]
      exact hn1
    · rw [e19, eN, ev_var, vars_env]
    · rw [e20, eN, ev_var, vars_env]

/-- **The exit at `n = 1`**: `Post`. -/
theorem oneExit (hp : Placed code k) (hpre : Pre m0) (hn : nOf m0 = 1) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m0 176 (allocO m0 176 120) (CovExit.c238 CovOne.c171o.heap 1) (P1X m0) g st) :
    Eventually stepX (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Post m0 st'.data) st := by
  obtain ⟨⟨hkp, hb18, hw18, hn1⟩, h19, h20⟩ := hA.p
  have hN1 : g Reg64.rdx.idx = 1#64 := BitVec.eq_of_toNat_eq (show _ = (1#64).toNat from hn1)
  have hrdi : g Reg64.rdi.idx = outOf m0 := hA.fixed.regs .rdi
  have hrdx : (g Reg64.rdx.idx).toNat = nOf m0 := by rw [hA.fixed.regs .rdx]; rfl
  have hH : (CovExit.c238 CovOne.c171o.heap 1).H k g st.data = [(g 18, nOf m0 * 8), (outOf m0, 24)] := by
    show [((Sym.var 18).eval _, (n8S.eval _).toNat), ((Sym.var Reg64.rdi.idx).eval _, ((Sym.lit 24).eval _).toNat)] =
      _
    rw [n8_eval (by omega), ev_var, ev_var, ev_lit, vars_env, hrdi, hrdx]
    rfl
  have hsep := sep_fresh hpre.oMap hb18.born
  have hnw18 : NoWrap (g 18) (nOf m0 * 8) := hA.hnw (g 18, nOf m0 * 8) (by rw [hH]; exact List.mem_cons_self)
  have hnwo := hpre.oNw
  unfold NoWrap at hnw18 hnwo
  refine X86.Eventually.mono (exit238 hp hA) fun st' ⟨hpc, hsp, hsv, hw0, hw8, hw16, hlv, hst, hso⟩ => ?_
  rw [hrdi] at hw0 hw8 hw16 hso hst
  rw [hH] at hso
  have hf : firsts m0 = [0] := by
    show CovModel.sortedFirsts (keyOf m0) (nOf m0) = _
    rw [hn]
    rfl
  have hptr : ptrOf m0 st'.data = g 18 := hw8
  refine ⟨hpc, hsp, ?_, ?_, fun h => absurd hn (by rw [h]; decide), fun _ => ⟨⟨?_, ?_, ?_⟩, fun t ht => ?_⟩,
    fun q hq => (hlv q).trans (hkp q hq), ?_, hsv⟩
  · rw [hw0, h19, hN1, hn]
  · rw [hw16, h20, hN1, hf]
    rfl
  · rw [hptr, hlv, ← hrdx]
    exact hb18.lv
  · rw [hptr]
    exact hb18.nz
  · rw [hptr, ← hrdx]
    exact hb18.born
  · rw [hf] at ht
    obtain rfl : t = 0 := by simp at ht; omega
    rw [hptr, hf, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, hst.word fun i hi hR => ?_]
    · exact hw18
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hR
      unfold SepH Apart at hsep
      omega
  · rw [hptr]
    refine hso.mono fun a h => ?_
    rcases h with h | h | ⟨o, ho, h⟩ | ⟨o, ho, h⟩
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inl h
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inl h))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact .inr (.inl ⟨by omega, h⟩)
      · exact .inl h

/-- **`sorted_firsts` at `n = 1`**: from the entry, `Post`. -/
theorem onePath (hp : Placed code k) (hpre : Pre m0) (hn : nOf m0 = 1)
    (hra : Spec (Labels.label CovEntry.raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hfe : Spec (Labels.label feL) FromElemUsize.Pre FromElemUsize.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Eventually stepX (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Post m0 st.data)
      ⟨m0, Host.addrOf k⟩ :=
  X86.Eventually.bind (toC40 hp hpre (by rw [hn]; decide) hra hfe) fun _ ⟨g, h40⟩ =>
    have hn1 : (g Reg64.rdx.idx).toNat = 1 := by rw [h40.fixed.regs .rdx]; exact hn
    X86.Eventually.bind (toC171 hp hpre hfree ((addOut1 hpre h40).permHeap rfl (hp := CovOne.c40p.heap)
      (List.Perm.swap _ _ _)) hn1) fun _ ⟨_, h171⟩ =>
      X86.Eventually.bind (toC1X hp h171) fun _ ⟨_, hX⟩ => oneExit hp hpre hn hX

end

end

end X86.Pilot.CovOne
