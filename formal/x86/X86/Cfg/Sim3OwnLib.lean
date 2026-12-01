module

public import X86.Cfg.Sim3OwnCall

/-!
# Symbolic cuts, phase 3: `AtO` with the allocator

`AtO3 k m0 fsz w c P g st` is `AtO` with the allocator's outer ranges (`allocO`, window `w`) and the registry (`Live`)
carried, as `At3` is for `At2`. Over an erased entry (`eraseM m0 X`, `X` the caller blocks the function may move or
free), `AllocWin.erase` and `Live.erase` move the window and the registry, `AtO3.entry` the entry.

- `AtO.rspCall`, `AtO.win`, `AtO.apartWin`: a call from the frame's base, its stack, and a range of bytes not data
  memory at the entry and in no region apart from the callee's window and return address.
- `AtO3.next`: a plain edge; `AtO3.nextO`: an edge that carves new regions (not born) and forgets ranges of bytes not
  data memory at the entry; `hnew_of_newDirty`: new regions dirty whole.
- `AtO3.call`: a callee whose effect is a `CallEff` and that keeps the registry.
-/

namespace X86.Cfg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [AllocModel]

/-- **The window over the erased entry**, the erased bytes outside it. -/
theorem AllocWin.erase {m0 : MachineData} {fsz w : Nat} {X : BitVec 64 → Prop} (hw : AllocWin m0 fsz w)
    (hX : ∀ i < stack + w, ¬X (winBase m0 fsz w + BitVec.ofNat 64 i)) : AllocWin (eraseM m0 X) fsz w :=
  ⟨hw.sp, fun i hi => by
    show ((eraseM m0 X).dmem.get? (winBase m0 fsz w + BitVec.ofNat 64 i)).isSome
    rw [eraseM_out (hX i hi)]
    exact hw.map i hi, hw.nw, hw.g, hw.df⟩

/-- **The registry over the erased entry**, the erased bytes outside the registry. -/
theorem Live.erase {m0 : MachineData} {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {X : BitVec 64 → Prop}
    (h : Live m0 c g d) (hX : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) : Live (eraseM m0 X) c g d := by
  have hl : ∀ q, live (eraseM m0 X).dmem q = live m0.dmem q := fun q => by
    rw [live_congr fun i hi => eraseM_out (hX i hi)]
  refine ⟨fun q hq => ?_, h.born⟩
  rw [eraseM_get] at hq
  split at hq
  · cases hq
  · rw [hl q]
    exact h.keep q hq

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz w : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' st1 : MachineState} {S : SState}

omit [AllocModel] in
/-- RSP at a call from the frame's base. -/
theorem AtO.rspCall (hA : AtO k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st1.data)
    (h : frameCall A.toCut S fsz = true) : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
  simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
  have hb : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, h.1]; rfl
  rw [show rspOf st1.data = _ from hm.regs .rsp _ h.2]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (env := A.envAt k g st.data) hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    hA.fixed.base_eq]

/-- **A callee's stack** from a call at the frame's base: `At2.win` for `AtO`. -/
theorem AtO.win (hA : AtO k m0 fsz (allocO m0 fsz w) A P g st) (hw : AllocWin m0 fsz w)
    (hm : Match (A.envAt k g st.data) S st1.data) (h : frameCall A.toCut S fsz = true) {K : Nat} (hK : K ≤ stack + w) :
    K ≤ (rspOf st1.data).toNat ∧ Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) ∧
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) ∧
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size ∧
      (∀ a, InRange (rspOf st1.data - BitVec.ofNat 64 K) K a → InOuter (allocO m0 fsz w) a) := by
  obtain ⟨J, -, h2⟩ := hA.at2
  have hr := hA.rspCall hm h
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have hnw := hw.nw
  have hg := hw.g
  unfold NoWrap at hnw
  unfold Apart at hg
  have hk1 := hm.kept hA.wf
  have hb : (A.regions g)[0]? = some (g 17, fsz + 8) := by
    simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
    rw [Cut.regions_get, h.1]; rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  refine ⟨by rw [hr, hF]; omega, fun i hi => ?_, by unfold NoWrap; rw [hr, toNat_below (by omega), hF]; omega,
    by unfold Apart; rw [hr, toNat_below (by omega), hF]; omega, fun a ha => ?_⟩
  · have hx : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (rspOf m0).toNat - fsz - K := by
      rw [hr, toNat_below (by omega), hF]
    by_cases hiK : i < K
    · rw [addr_eq (b := winBase m0 fsz w) (j := stack + w - K + i) (by omega) (by omega)]
      exact (hw.map.of_kept (hA.kept.trans hk1)) _ (by omega)
    · rw [addr_eq (b := g 17) (j := i - K) (by omega) (by omega)]
      exact hk1 _ (hA.wf.mapped 0 _ _ hb (i - K) (by omega))
  · have hx : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (rspOf m0).toNat - fsz - K := by
      rw [hr, toNat_below (by omega), hF]
    refine ⟨(winBase m0 fsz w, stack + w), List.mem_cons_self, ?_⟩
    rw [inRange_iff (by omega)] at ha
    show InRange (winBase m0 fsz w) (stack + w) a
    rw [inRange_iff (by omega)]
    omega

/-- **Bytes not data memory at the entry and in no region** are apart from a callee's window and return address, for
a call from the frame's base. -/
theorem AtO.apartWin (hA : AtO k m0 fsz (allocO m0 fsz w) A P g st) (hw : AllocWin m0 fsz w)
    (hm : Match (A.envAt k g st.data) S st1.data) (h : frameCall A.toCut S fsz = true) {K : Nat} (hK : K ≤ stack + w)
    {x : BitVec 64} {n : Nat} (hn : 0 < n) (hx : NoWrap x n)
    (hout : ∀ a, InRange x n a → m0.dmem.get? a = none ∧ ¬InRegs (A.regions g) a) :
    Apart x n (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) := by
  have hr := hA.rspCall hm h
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have hnw := hw.nw
  unfold NoWrap at hnw hx
  have hb : (A.regions g)[0]? = some (g 17, fsz + 8) := by
    simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
    rw [Cut.regions_get, h.1]; rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  have hX : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (rspOf m0).toNat - fsz - K := by
    rw [hr, toNat_below (by omega), hF]
  by_cases hap : Apart x n (rspOf st1.data - BitVec.ofNat 64 K) (K + 8)
  · exact hap
  exfalso
  obtain ⟨a, ha1, ha2⟩ := common_of_not_apart hn (by omega) hap
  obtain ⟨h0, hR⟩ := hout a ((inRange_iff hx).mpr ha1)
  rw [hX] at ha2
  by_cases hlo : a.toNat < (rspOf m0).toNat - fsz
  · have hm0 := hw.map (a.toNat - (winBase m0 fsz w).toNat) (by omega)
    have ea : winBase m0 fsz w + BitVec.ofNat 64 (a.toNat - (winBase m0 fsz w).toNat) = a := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    rw [ea, h0] at hm0
    cases hm0
  · exact hR ⟨0, g 17, fsz + 8, hb, by rw [inRange_iff (by have := hA.wf.noWrap 0 _ _ hb; omega)]; omega⟩

/-! ## `AtO3` -/

/-- **At cut `c`** under `AtO` with the allocator's outer ranges and the registry carried. -/
abbrev AtO3 (k : Nat) (m0 : MachineData) (fsz w : Nat) (c : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtO k m0 fsz (allocO m0 fsz w) c (fun g d => Live m0 c g d ∧ P g d) g st

/-- **The entry over the erased machine**: an `At3` from the entry, the erased bytes outside its regions, the return
address and the registry. -/
theorem AtO3.entry {X : BitVec 64 → Prop} {c : Cut2} (hA : At3 k m0 fsz w c P g st)
    (hX : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ a, InRange b n a → ¬X a)
    (hXr : ∀ i < 8, ¬X (rspOf m0 + BitVec.ofNat 64 i)) (hXg : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) :
    AtO3 k (eraseM m0 X) fsz w c P g st :=
  (AtO.erase hA hX hXr).congrP fun h => ⟨h.1.erase hXg, h.2⟩

theorem AtO3.lv (hA : AtO3 k m0 fsz w A P g st) : Live m0 A g st.data := hA.p.1

/-- A walk keeps the registry. -/
theorem AtO3.liveLeaf (hA : AtO3 k m0 fsz w A P g st) (hm : Match (A.envAt k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true) (hfit : fits A.toCut lim = true) :
    ∀ q, live st1.data.dmem q = live st.data.dmem q :=
  let ⟨_, _, h2⟩ := hA.at2
  live_leaf h2 (List.mem_append_left _ (reg_memO m0 fsz w)) hm hlim hfit

omit [AllocModel] [XHostV] in
/-- New regions dirty whole. -/
theorem hnew_of_newDirty [Labels] {B : Cut2} {p : Nat} (h : newDirty B p = true) {g' : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} {d' : DataMem} {m : DataMem} :
    ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → NoWrap b n → ∀ a, InRange b n a →
      InLim (B.env g' d ret) B.dirty a ∨ d'.get? a = m.get? a := by
  intro r hp b n hb hnw a hin
  have hr : r < B.rs.length := by
    rw [Cut.regions_get] at hb
    by_cases hc : r < B.rs.length
    · exact hc
    · rw [List.getElem?_eq_none (by omega)] at hb
      cases hb
  have h1 := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  simp only [Bool.or_eq_true, decide_eq_true_eq, show ¬r < p by omega, false_or, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨q, hq, ⟨rfl, hq0⟩, hqs⟩ := h1
  rw [sizeAt_of hb] at hqs
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hin
  exact .inl ⟨q, hq, b, n, hb, by omega, by omega⟩

/-- **A plain edge** under `AtO3`: no new region, the registry carried. -/
theorem AtO3.next (hA : AtO3 k m0 fsz w A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ0 : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ0 A B B.rs.length S lim = true)
    (heq : bornEq (infer σ0 [] A.toCut B.toCut S) [] A B B.rs.length = true) (hfit : fits A.toCut lim = true)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) =
      (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) :
    AtO3 k m0 fsz w B P' (At2.g' σ0 A B S (A.envAt k g st.data)) st' := by
  have hok' := hok
  simp only [edgeOk2, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hinh⟩, hlim⟩, -⟩, hbo⟩, -⟩ := hok'
  have hlv := hA.liveLeaf hm hlim hfit
  have hv : GOk (infer σ0 [] A.toCut B.toCut S) [] (A.envAt k g st.data) (At2.g' σ0 A B S (A.envAt k g st.data)) :=
    fun _ _ => rfl
  exact AtO.nextS hA hm hpc hok (fresh2_none (Nat.le_refl _)) (fun r hr _ _ hb => (none_from hr hb).elim) hal
    ⟨Live.inherit hv hinh hbo heq hA.lv (fun _ _ b _ _ => .inr (hlv b)) (fun q _ => hlv q)
      (fun _ _ hp _ _ hb => (none_from hp hb).elim), hP⟩

/-- **An edge that carves and forgets** under `AtO3`: new regions from `p` on (none born), dirty whole; forgotten
ranges `fg` of bytes not data memory at the entry. -/
theorem AtO3.nextO (hA : AtO3 k m0 fsz w A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ0 : List (Nat × Sym)} {p : Nat} {lim fg : List (Nat × Nat × Nat)}
    (hok : edgeOkO σ0 A B p S lim fg = true)
    (heq : bornEq (infer σ0 [] A.toCut B.toCut S) [] A B p = true) (hfit : fits A.toCut lim = true)
    (hnb : (B.born.all fun r => decide (r < p)) = true) (hnd : newDirty B p = true)
    (hfg : ∀ a, InLim (A.envAt k g st.data) fg a → m0.dmem.get? a = none)
    (hfr : Fresh2 m0 st'.data (allocO m0 fsz w) B (At2.g' σ0 A B S (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) =
      (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) :
    AtO3 k m0 fsz w B P' (At2.g' σ0 A B S (A.envAt k g st.data)) st' := by
  have hok' := hok
  simp only [edgeOkO, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hinh⟩, hlim⟩, -⟩, -⟩, hbo⟩, -⟩ := hok'
  have hlv := hA.liveLeaf hm hlim hfit
  have hv : GOk (infer σ0 [] A.toCut B.toCut S) [] (A.envAt k g st.data) (At2.g' σ0 A B S (A.envAt k g st.data)) :=
    fun _ _ => rfl
  refine AtO.next hA hm hpc hok (fun a h => .inl (hfg a h)) (fun a h => .inl h) (fun r hr b n hb o ho => ?_)
    hA.onw hfr (fun r hp b n hb => hnew_of_newDirty hnd r hp b n hb (hfr r hp b n hb).2.1) hal
    ⟨Live.inherit hv hinh hbo heq hA.lv (fun _ _ b _ _ => .inr (hlv b)) (fun q _ => hlv q)
      (fun r hr hp _ _ _ => ?_), hP⟩
  · obtain ⟨r', nA, -, hA', hs⟩ := inherited hv hinh hr hb
    exact (hA.outer r' b nA hA' o ho).mono hs (Nat.le_refl _)
  · have := List.all_eq_true.mp hnb r hr
    simp only [decide_eq_true_eq] at this
    omega

/-- **A call to a callee that keeps the registry**: `AtO.callS`, its effect a `CallEff`, no region new or freed. -/
theorem AtO3.call (hA : AtO3 k m0 fsz w A P g st) (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 res resM A B B.rs.length S lim clim [] [] = true)
    (heq : bornEq (infer σ0 (exOf res resM) A.toCut B.toCut S) (exOf res resM) A B B.rs.length = true)
    (hfit : fits A.toCut lim = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) (allocO m0 fsz w) B (gC σ0 res resM A B S (A.envAt k g st.data) st2.data)
        B.rs.length clim [] st1.data st2.data ∧
      (∀ q, live st2.data.dmem q = live st1.data.dmem q) ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually stepX
      (fun st2 => AtO3 k m0 fsz w B P' (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hinh, -, -⟩ := callOk2_parts hok
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  have hlim := hok'.1.1.1.1.1.2
  have hbo := hok'.1.1.2
  have hlv := hA.liveLeaf hm hlim hfit
  refine AtO.callS hA hm hpc hspec hPc hi hok fun st2 hq => ?_
  obtain ⟨he, hl2, hal, hP⟩ := hB st2 hq
  exact ⟨CallEffO.of_eff he, fun c hc => (by cases hc), fresh2_none (Nat.le_refl _), hal,
    Live.inherit gC_gok hinh hbo heq hA.lv (fun _ _ b _ _ => .inr ((hl2 b).trans (hlv b)))
      (fun q _ => (hl2 q).trans (hlv q)) (fun _ _ hp _ _ hb => (none_from hp hb).elim), hP⟩

end

end

end X86.Cfg
