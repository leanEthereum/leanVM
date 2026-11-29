module

public import X86.Cfg.Sim2Kit
public import X86.Pilot.MallocKit

/-!
# Symbolic cuts, phase 2: the stack below the frame and `malloc`

A function whose callees use the stack below its frame (`fsz` bytes from the calls' return slot up, region 0) keeps a
window of `stack + c` bytes below it, data memory at the entry (`AllocWin`); its outer ranges are that window and the
allocator's registry (`allocO`). `At2.win` gives a callee's stack (`K` bytes below its RSP and its return address) from
a call at the frame's base; `At2.malloc` is a whole call to `malloc` with a nonnull result, its block `B`'s new region;
`effSaved` is the effect of a callee that writes only its stack and keeps the rest (`Saved`).
-/

namespace X86.Cfg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [AllocModel]

/-- The window's base: `stack + c` bytes below the frame. -/
def winBase (m0 : MachineData) (fsz c : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 (stack + c + fsz)

/-- The outer ranges: the window, the registry. -/
def allocO (m0 : MachineData) (fsz c : Nat) : List (BitVec 64 × Nat) := [(winBase m0 fsz c, stack + c), (base, size)]

/-- The window and the frame: data memory, not wrapping, apart from the registry; DF clear. -/
structure AllocWin (m0 : MachineData) (fsz c : Nat) : Prop where
  sp : stack + c + fsz ≤ (rspOf m0).toNat
  map : Mapped m0.dmem (winBase m0 fsz c) (stack + c)
  nw : NoWrap (winBase m0 fsz c) (stack + c + fsz + 8)
  g : Apart (winBase m0 fsz c) (stack + c + fsz + 8) base size
  df : m0.df = false

omit [AllocModel] in
theorem addr_eq {a b : BitVec 64} {i j : Nat} (h : a.toNat + i = b.toNat + j) (ha : a.toNat + i < 2 ^ 64) :
    a + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ ha, toNat_add_ofNat _ _ (by omega)]
  exact h

theorem AllocWin.nat {m0 : MachineData} {fsz c : Nat} (hw : AllocWin m0 fsz c) :
    (winBase m0 fsz c).toNat = (rspOf m0).toNat - (stack + c + fsz) ∧
      (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz :=
  ⟨toNat_below hw.sp, toNat_below (by have := hw.sp; omega)⟩

theorem AllocWin.onw {m0 : MachineData} {fsz c : Nat} (hw : AllocWin m0 fsz c) :
    ∀ o ∈ allocO m0 fsz c, NoWrap o.1 o.2 := by
  intro o ho
  simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact hw.nw.mono (by omega)
  · exact base_nw

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz c : Nat} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

/-- The frame's base is region 0's, at the call's RSP. -/
def frameCall (A : Cut) (S : SState) (fsz : Nat) : Bool :=
  A.rs[0]? == some (17, fsz + 8) && S.reg .rsp == some (.ptr 0 0)

theorem At2.rsp_call (hA : At2 k m0 fsz (allocO m0 fsz c) A P g st) (hm : Match (A.envAt k g st.data) S st1.data)
    (h : frameCall A.toCut S fsz = true) : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
  simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
  have hb : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, h.1]; rfl
  rw [show rspOf st1.data = _ from hm.regs .rsp _ h.2]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (env := A.envAt k g st.data) hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    hA.fixed.base_eq]

/-- **A callee's stack** from a call at the frame's base: `K` bytes below its RSP and its return address. -/
theorem At2.win (hA : At2 k m0 fsz (allocO m0 fsz c) A P g st) (hw : AllocWin m0 fsz c)
    (hm : Match (A.envAt k g st.data) S st1.data) (h : frameCall A.toCut S fsz = true) {K : Nat} (hK : K ≤ stack + c) :
    K ≤ (rspOf st1.data).toNat ∧ Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) ∧
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) ∧
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size ∧
      (∀ a, InRange (rspOf st1.data - BitVec.ofNat 64 K) K a → InOuter (allocO m0 fsz c) a) := by
  have hr := hA.rsp_call hm h
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have hnw := hw.nw
  have hg := hw.g
  unfold NoWrap at hnw
  unfold Apart at hg
  have hx : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (rspOf m0).toNat - fsz - K := by
    rw [hr, toNat_below (by omega), hF]
  have hk1 := hm.kept hA.wf
  simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
  have hb : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, h.1]; rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  refine ⟨by rw [hr, hF]; omega, fun i hi => ?_, by unfold NoWrap; omega, by unfold Apart; omega, fun a ha => ?_⟩
  · by_cases hiK : i < K
    · rw [addr_eq (b := winBase m0 fsz c) (j := stack + c - K + i) (by omega) (by omega)]
      exact (hw.map.of_kept (hA.kept.trans hk1)) _ (by omega)
    · rw [addr_eq (b := g 17) (j := i - K) (by omega) (by omega)]
      exact hk1 _ (hA.wf.mapped 0 _ _ hb (i - K) (by omega))
  · refine ⟨(winBase m0 fsz c, stack + c), List.mem_cons_self, ?_⟩
    have hnw' : (rspOf st1.data - BitVec.ofNat 64 K).toNat + K ≤ 2 ^ 64 := by omega
    rw [inRange_iff hnw'] at ha
    show InRange (winBase m0 fsz c) (stack + c) a
    rw [inRange_iff (by omega)]
    omega

/-- A callee's effect, when it writes only `K` bytes of its stack and keeps the rest (`Saved`). -/
theorem effSaved (hA : At2 k m0 fsz (allocO m0 fsz c) A P g st) (hw : AllocWin m0 fsz c)
    (hm : Match (A.envAt k g st.data) S st1.data) (h : frameCall A.toCut S fsz = true) {K : Nat} (hK : K ≤ stack + c)
    {g' : Nat → BitVec 64} {p : Nat} {d2 : MachineData}
    (hf : SameOutside st1.data.dmem d2.dmem (InRange (rspOf st1.data - BitVec.ofNat 64 K) K)) (hs : Saved st1.data d2) :
    CallEff (A.envAt k g st.data) (allocO m0 fsz c) B g' p [] [] st1.data d2 :=
  CallEff.of_saved (hf.mono fun a ha => .inr (.inl ((hA.win hw hm h hK).2.2.2.2 a ha))) hs

/-- The shape of a call to `malloc(n)`: from the frame's base, its block `B`'s new region `p` (base ghost `j`). -/
def mallocShape (A B : Cut2) (S : SState) (fsz p j n : Nat) : Bool :=
  frameCall A.toCut S fsz && S.reg .rdi == some (.lit n) && B.rs.length == p + 1 && B.rs[p]? == some (j, n) &&
    B.rs.all (fun q => decide (0 < q.2)) && B.aliases.isEmpty && decide (n < 2 ^ 64)

/-- **A call to `malloc(n)`** with a nonnull result: `B`, its new region the block, its facts `P'` from `malloc`'s. -/
theorem At2.malloc (hA : At2 k m0 fsz (allocO m0 fsz c) A P g st) (hw : AllocWin m0 fsz c) (hc : 0 < c)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" i))
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {p j n : Nat} {lim : List (Nat × Nat × Nat)} (hok : callOk2 σ0 [(.rax, j)] [] A B p S lim [] [] [] = true)
    (hsh : mallocShape A B S fsz p j n = true)
    (hP : ∀ st2 : MachineState, NonNull MallocPost st1.data st2.data →
      P' (gC σ0 [(.rax, j)] [] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 => At2 k m0 fsz (allocO m0 fsz c) B P' (gC σ0 [(.rax, j)] [] A B S (A.envAt k g st.data) st2.data) st2)
      st1 := by
  simp only [mallocShape, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hsh
  obtain ⟨⟨⟨⟨⟨⟨hfc, hdi⟩, hlen⟩, hrp⟩, hpos⟩, hal⟩, hn64⟩ := hsh
  obtain ⟨hK0, hWm, hWn, hWg, -⟩ := hA.win hw hm hfc (K := stack) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hwin : Alloc.win st1.data = rspOf st1.data - BitVec.ofNat 64 stack := rfl
  have hpre : MallocPre st1.data := ⟨hK0, by rw [hwin]; exact hWm, by rw [hwin]; exact hWn, by rw [hwin]; exact hWg,
    hdf⟩
  have hrdi : (reg st1.data .rdi).toNat = n := by
    show (st1.data.regs.get64 .rdi).toNat = n
    rw [hm.regs .rdi _ hdi]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  simp only [callOk2, Bool.and_eq_true] at hok
  have hinh := hok.1.1.1.1.1.1.2
  have hdrop := hok.1.1.1.2
  refine hA.call hm hpc hmal hpre hi (by simp only [callOk2, Bool.and_eq_true]; exact hok) fun st2 hq => ?_
  have hq' := hq
  obtain ⟨⟨-, hok2, hsv⟩, h0⟩ := hq'
  obtain ⟨hF, -, -, hfr⟩ := hok2 h0
  let E := A.envAt k g st.data
  let ex := exOf [(.rax, j)] []
  let σ := infer σ0 ex A.toCut B.toCut S
  let g' := gC σ0 [(.rax, j)] [] A B S E st2.data
  have hj : g' j = reg st2.data .rax := by
    show gC σ0 [(.rax, j)] [] A B S E st2.data j = _
    unfold gC
    simp
  have hbp : (B.regions g')[p]? = some (reg st2.data .rax, n) := by rw [Cut.regions_get, hrp]; simp [hj]
  rw [hrdi] at hF hfr
  have hnw : NoWrap (reg st2.data .rax) n := hF.1
  have hv : GOk σ ex E g' := fun jj hjj => by
    show gC σ0 [(.rax, j)] [] A B S E st2.data jj = _
    unfold gC
    have : (j == jj) = false := by
      cases h : j == jj with
      | false => rfl
      | true => simp only [ex, exOf, beq_iff_eq] at h hjj; subst h; simp at hjj
    simp [this]
    rfl
  refine ⟨CallEff.of_saved (hfr.mono fun a ha => ?_) hsv, fun cc hcc => (by cases hcc), ?_,
    fun q hq => (by rw [hal] at hq; cases hq), hP st2 hq⟩
  · rcases ha with ha | ha | ha
    · refine .inr (.inr ⟨p, _, n, Nat.le_refl _, hbp, ?_⟩)
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at ha
      exact ha
    · exact .inr (.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ha⟩)
    · exact .inr (.inl ((hA.win hw hm hfc (K := stack) (by omega)).2.2.2.2 a ha))
  · exact fresh2_alloc (drop := []) hA hm hv hinh (fun r hr => by cases hr) (by rfl) hlen hpos hbp hF.2.2.1 hnw
      (fun ii hii => .inl (hF.2.1 ii hii)) fun o ho => by
        simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact .inl ⟨by omega, hw.map⟩
        · exact .inr hF.2.2.2

/-! ## Pieces of a call's check, for a new region's proof -/

omit [AllocModel] in
theorem gC_gok {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {env : Env}
    {d2 : MachineData} : GOk (infer σ0 (exOf res resM) A.toCut B.toCut S) (exOf res resM) env
      (gC σ0 res resM A B S env d2) := fun j hj => by
  simp only [exOf, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, List.mem_map, not_or,
    not_exists, not_and] at hj
  unfold gC
  rw [List.find?_eq_none.mpr fun q hq he => hj.1 q hq (by simpa using he),
    List.find?_eq_none.mpr fun q hq he => hj.2 q hq (by simpa using he)]

omit [AllocModel] [Host] in
theorem callOk2_parts {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {drop : List Nat} {cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ0 res resM A B p S lim clim drop cp = true) :
    inherits (infer σ0 (exOf res resM) A.toCut B.toCut S) (exOf res resM) A.toCut B.toCut p = true ∧
      (∀ r ∈ drop, ∀ r2 < p, rmap (infer σ0 (exOf res resM) A.toCut B.toCut S) (exOf res resM) A.toCut B.toCut r2 ≠
        some r) ∧ drop.all (A.born.contains ·) = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  have hd := h.1.1.1.2
  refine ⟨h.1.1.1.1.1.1.2, fun r hr r2 hr2 => ?_, List.all_eq_true.mpr fun r hr => ?_⟩
  · have := List.all_eq_true.mp hd r hr
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at this
    exact this.2 r2 hr2
  · have := List.all_eq_true.mp hd r hr
    simp only [Bool.and_eq_true] at this
    exact this.1

omit [AllocModel] in
theorem gC_res {σ0 : List (Nat × Sym)} {r : Reg64} {j : Nat} {resM : List (Nat × Nat × Nat)} {env : Env}
    {d2 : MachineData} : gC σ0 [(r, j)] resM A B S env d2 j = d2.regs.get64 r := by
  unfold gC
  simp

end

end

end X86.Cfg
