module

public import X86.Auto.ViewGrp
public import X86.Auto.AlignJ
public import X86.Auto.StdAlloc
public import X86.Cfg.Sim2HeapLib
public import X86.Cfg.Sim2HeapArg

/-!
# Allocation sites without `J` bookkeeping

A function whose cuts run with outer ranges `allocO ++ J` (`J1 m0 J`, as `At2H.callOJ`/`callG` leave them) calls the
allocator through one rule each: `At2H.mallocG`, `At2H.rustAllocG` (any frame, the call's RSP `o` bytes above the
frame's base), `At2H.posixMemalignG` (RSP at the base). Each prunes `J` itself (`At2H.pruneJ`), returns
`∃ J', J1 m0 J'`, and hands the continuation the call's effect digested (`Fx`): the block fresh and registered, every
other byte written inside the function's stack cell `winCell` (the frame with the callees' window below it). The
decidable side conditions (`allocOk`/`pmOk`, `B.i`, the window's size) are auto-params.

`Fx.mov` is the effect as a `Mov` of any groups (`Mov.fresh`), `Fx.sep` the views with the block joining the owned
cells, `Fx.since` the block fresh since an earlier state.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot
open X86.Pilot.MallocKit (NonNull)

@[expose] public section

/-- The function's stack cell: the frame (`fsz + 8` bytes with the return address) and the callees' window below. -/
def winCell [AllocModel] (m0 : MachineData) (fsz c : Nat) : Rng := (winBase m0 fsz c, stack + c + fsz + 8)

section
variable [AllocModel] {d d' : DataMem} {p : BitVec 64} {n : Nat} {F : List Rng}

/-- **An allocation's effect**: the block `(p, n)` fresh and registered, every other change inside `F`. -/
structure Fx (d d' : DataMem) (p : BitVec 64) (n : Nat) (F : List Rng) : Prop where
  fresh : Fresh d d' p n
  adds : Adds d d' p n
  eff : Eff d d' F

/-- The allocation as a move of any groups. -/
theorem Fx.mov (h : Fx d d' p n F) (hn : 0 < n) (C : List Rng) : Mov d d' C C F :=
  Mov.fresh h.eff h.fresh h.adds hn C

/-- The block fresh since an earlier state `d0` (data memory kept from `d0` to `d`). -/
theorem Fx.since {d0 : DataMem} (h : Fx d d' p n F) (hk : Kept d0 d) : Fresh d0 d' p n :=
  ⟨h.fresh.1, fun i hi => X86.Auto.V.none_kept hk (h.fresh.2.1 i hi), h.fresh.2.2.1, h.fresh.2.2.2⟩

/-- Wider written cells. -/
theorem Fx.mono {G : List Rng} (h : Fx d d' p n F) (hF : ∀ a, InC F a → InC G a) : Fx d d' p n G :=
  ⟨h.fresh, h.adds, h.eff.mono hF⟩

/-- **The views across an allocation**: the block joins the owned cells; every owned cell but those `F` is matched
into (`I`) and every read-only cell unchanged. -/
theorem Fx.sep {own ro : List Rng} (h : Fx d d' p n F) (hS : Sep d own ro) {I : List Nat} (hF : All2 (WIn own) I F) :
    Sep d' (own ++ [(p, n)]) ro ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧
      ∀ c ∈ ro, SameOn d d' c := by
  obtain ⟨hS', ho, hr⟩ := hS.frame h.eff hF
  exact ⟨hS.fresh hS' h.fresh, ho, hr⟩

end

/-- **A named value a call keeps**: its ghost after the call the cut's (each side condition decided). -/
theorem gCH_var [XHostV] {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {A B : Cut2H} {S : SState} {k : Nat} {g : Nat → BitVec 64} {d d2 : MachineData} {j : Nat}
    (hr : res.find? (fun q => q.2 == j) = none := by decide)
    (hm : resM.find? (fun q => q.2.2 == j) = none := by decide)
    (h : linEq (sv (infer σ0 (exOf res resM) A.toCut B.toCut S) j) (.var j) = true := by decide +kernel) :
    gCH σ0 res resM A B S (A.envAt k g d) d2 j = g j :=
  (gCH_lin hr hm h).trans (by rw [ev_var]; rfl)

/-! ## The rules -/

/-- An allocator call from an aligned frame: the edge, the frame's first `o` bytes among the call's dirty ranges, the
aliases by base ghosts. -/
def allocOk (σ0 : List (Nat × Sym)) (fsz o : Nat) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2H) (S : SState) (clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2H σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (limOf S) clim &&
    frameCallAt A.toCut (relinE σ0 A.toCut B.toCut S) fsz o && clim.contains (0, 0, o) && decide (o ≤ fsz) &&
    aliasVarOk B

/-- `posix_memalign(&cell, a, n)` from the frame's base, the cell the frame's word at `oc`. -/
def pmOk (σ0 : List (Nat × Sym)) (fsz oc : Nat) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2H) (S : SState) : Bool :=
  callOk2H σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (limOf S) [(0, oc, oc + 8)] &&
    frameCall A.toCut (relinE σ0 A.toCut B.toCut S) fsz &&
    (relinE σ0 A.toCut B.toCut S).reg .rdi == some (.ptr 0 oc) && decide (8 ≤ oc ∧ oc + 8 ≤ fsz + 8) &&
    aliasVarOk B

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)}
  {A B : Cut2H} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState}

omit [XHostV] in
/-- A callee's window, `K` bytes below a call's RSP `o` bytes above the frame's base, is in the stack cell. -/
theorem winCell_in (hw : AllocWin m0 fsz c) {x : BitVec 64} {o K : Nat}
    (hx : x = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) (ho : o ≤ fsz) (hK : K ≤ stack + c) :
    ∀ a, InRange (x - BitVec.ofNat 64 K) K a → InC [winCell m0 fsz c] a := by
  intro a ha
  have hsp := hw.sp
  have hn := hw.nw
  unfold NoWrap at hn
  have hb : (winBase m0 fsz c).toNat = (rspOf m0).toNat - (stack + c + fsz) := toNat_below hsp
  have hxn : x.toNat = (rspOf m0).toNat - fsz + o := by
    rw [hx]; exact toNat_below_add (by omega) (by omega)
  have hxk : (x - BitVec.ofNat 64 K).toNat = x.toNat - K := toNat_below (by omega)
  refine ⟨winCell m0 fsz c, List.mem_singleton_self _, ?_⟩
  have h1 := (inRange_iff (show NoWrap (x - BitVec.ofNat 64 K) K by unfold NoWrap; omega)).mp ha
  show InRange (winBase m0 fsz c) (stack + c + fsz + 8) a
  rw [inRange_iff hw.nw]
  omega

omit [XHostV] in
/-- A frame word at offset `o` is in the stack cell. -/
theorem winCell_fr (hw : AllocWin m0 fsz c) {o l : Nat} (ho : o + l ≤ fsz + 8) (hl : 0 < l) :
    ∀ a, InRange (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) l a → InC [winCell m0 fsz c] a := by
  intro a ha
  have hsp := hw.sp
  have hn := hw.nw
  unfold NoWrap at hn
  have hb : (winBase m0 fsz c).toNat = (rspOf m0).toNat - (stack + c + fsz) := toNat_below hsp
  have hxn : (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - fsz + o := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)]
  refine ⟨winCell m0 fsz c, List.mem_singleton_self _, ?_⟩
  have h1 := (inRange_iff (show NoWrap (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) l by
    unfold NoWrap; omega)).mp ha
  show InRange (winBase m0 fsz c) (stack + c + fsz + 8) a
  rw [inRange_iff hw.nw]
  omega

omit [XHostV] in
/-- **An allocation's window as the stack cell**: the call's RSP `o` above the frame's base, its window `K` bytes. -/
theorem Fx.winCell {d d' : DataMem} {p : BitVec 64} {n : Nat} {x : BitVec 64} {o K : Nat} (hw : AllocWin m0 fsz c)
    (hx : x = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) (ho : o ≤ fsz) (hK : K ≤ stack + c)
    (h : Fx d d' p n [(x - BitVec.ofNat 64 K, K)]) : Fx d d' p n [winCell m0 fsz c] :=
  h.mono fun a ⟨_, hc', ha⟩ => by
    rw [List.mem_singleton.mp hc'] at ha
    exact winCell_in hw hx ho hK a ha

omit [XHostV] in
/-- `malloc`'s success as `Fx`, its window the bytes below the call's RSP. -/
theorem mallocFx {m m' : MachineData} (hq : Success MallocPost m m') :
    Fx m.dmem m'.dmem (reg m' .rax) (reg m .rdi).toNat [(rspOf m - BitVec.ofNat 64 stack, stack)] := by
  obtain ⟨hfr, -, had, hfa⟩ := hq.1.2.1 hq.2
  refine ⟨hfr, had, fun a ha => ?_, hq.1.2.2.2.1⟩
  have hfa' : SameOutside m.dmem m'.dmem fun q => InRange (reg m' .rax) (reg m .rdi).toNat q ∨
      InRange base size q ∨ InRange (win m) stack q := hfa
  refine hfa' a fun h => ha ?_
  rcases h with h | h | h
  · obtain ⟨i, hi, rfl⟩ := in_off_eq (show In (reg m' .rax, (reg m .rdi).toNat) a from h)
    exact .inr (.inr (hfr.2.1 i hi))
  · exact .inr (.inl h)
  · exact .inl ⟨_, List.mem_singleton_self _, h⟩

/-- **`malloc(n)`** (libc's, never null) from a cut with outer ranges `allocO ++ J`: `B`'s new heap range the block;
the continuation gets the leaf's `Match`, the post, the effect as `Fx` inside the stack cell, the call's RSP. -/
theorem At2H.mallocG (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hw : AllocWin m0 fsz c)
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) {i : Nat} {cs : List (SBool × Bool)}
    (hl : Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call "malloc" i⟩ st1) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {clim : List (Nat × Nat × Nat)} {o : Nat}
    (hB : ∀ st2 : MachineState, Match (A.envAt k g st.data) S st1.data → Success MallocPost st1.data st2.data →
      Fx st1.data.dmem st2.data.dmem (reg st2.data .rax) (reg st1.data .rdi).toNat
        [(rspOf st1.data - BitVec.ofNat 64 stack, stack)] →
      rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o →
      heapOf (B.heap.drop A.heap.length) (B.envAt k (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S)
          (A.envAt k g st.data) st2.data) st2.data) = [(reg st2.data .rax, (reg st1.data .rdi).toNat)] ∧
        P' (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data)
    (hc : 0 < c := by decide) (hok : allocOk σ0 fsz o res resM A B S clim = true := by decide +kernel)
    (hi : B.i = i := by rfl) :
    Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
      (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [allocOk, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hok
  obtain ⟨⟨⟨⟨hcall, hfc⟩, hcl⟩, ho⟩, hal⟩ := hok
  have hA' := At2H.pruneJ hA hJ
  have hm1 := relinE_match σ0 A.toCut B.toCut hl.1
  have hr := At2H.rsp_callAt hA hm1 hfc
  refine (At2H.mallocHL hA' hw hc (fun o ho => ⟨hJ.2 o (List.mem_filter.mp ho).1,
    of_decide_eq_true (List.mem_filter.mp ho).2⟩) hm1 hl.2.2 hmal hi hcall hfc hcl ho fun st2 hq => ?_).mono
    fun _ h => ⟨_, J1.filter hJ _, h⟩
  obtain ⟨hH, hP⟩ := hB st2 hl.1 hq (mallocFx hq) hr
  exact ⟨hH, aliases_var hal _ _ _, hP⟩

omit [XHostV] in
/-- `__rust_alloc`'s success as `Fx`, its window the `stack + 32` bytes below the call's RSP. -/
theorem rustAllocFx {m m' : MachineData} (hq : NonNull RustAlloc.Post m m') :
    Fx m.dmem m'.dmem (reg m' .rax) (RustAlloc.sizeOf m)
      [(rspOf m - BitVec.ofNat 64 (stack + 32), stack + 32)] := by
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hfr, -, had, hfa⟩ := hok h0
  refine ⟨hfr, had, fun a ha => hfa a fun h => ha ?_, hsv.2.1⟩
  rcases h with h | h | h
  · obtain ⟨i, hi, rfl⟩ := in_off_eq (show In (reg m' .rax, RustAlloc.sizeOf m) a from h)
    exact .inr (.inr (hfr.2.1 i hi))
  · exact .inr (.inl h)
  · exact .inl ⟨_, List.mem_singleton_self _, h⟩

/-- **`__rust_alloc(n, a)`** with a nonnull result from an aligned frame, outer ranges `allocO ++ J`: `B`'s new
heap range the block. -/
theorem At2H.rustAllocHL (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c)
    (hc : 32 ≤ c) (hJ : ∀ o ∈ J, o.2 = 1 ∧ (st.data.dmem.get? o.1).isSome)
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    (hra : Spec (Labels.label l) RustAlloc.Pre (NonNull RustAlloc.Post)) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim clim : List (Nat × Nat × Nat)} {o : Nat}
    (hok : callOk2H σ0 res resM A B S lim clim = true) (hfc : frameCallAt A.toCut S fsz o = true)
    (hcl : (0, 0, o) ∈ clim) (ho : o ≤ fsz)
    (hal2 : RustAlloc.alignOf st1.data = 2 ^ (RustAlloc.alignOf st1.data).log2)
    (hB : ∀ st2 : MachineState, NonNull RustAlloc.Post st1.data st2.data →
      heapOf (B.heap.drop A.heap.length) (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        [(reg st2.data .rax, RustAlloc.sizeOf st1.data)] ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX)
      (fun st2 => At2H k m0 fsz (allocO m0 fsz c ++ J) B P'
        (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJL hA hw hm hfc ho (K := stack + 32) (by omega)
  have hr0 : A.rs[0]? = some (17, fsz + 8) := by
    simp only [frameCallAt, Bool.and_eq_true, beq_iff_eq] at hfc
    exact hfc.1
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hk1 := hm.kept hA.wf
  have e40 : stack + 40 = stack + 32 + 8 := by omega
  refine At2H.call hA hm hpc hra ⟨hal2, hK0, e40 ▸ hWm, e40 ▸ hWn, e40 ▸ hWg, hdf⟩ hi hok fun st2 hq => ?_
  obtain ⟨hX, hal, hP⟩ := hB st2 hq
  obtain ⟨⟨-, hok2, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, -, hfr⟩ := hok2 h0
  obtain ⟨hnw, hnone, hmap, hreg⟩ := hF
  refine ⟨?_, hal, hP⟩
  rw [hX]
  refine CallEffH.one (hfr.mono fun a ha => ?_) hsv hnone hmap hnw fun hn o' ho' => ?_
  · rcases ha with ha | ha | ha
    · exact .inr (.inr ha)
    · exact .inr (.inl ⟨_, List.mem_append_left _ (reg_memO m0 fsz c), ha⟩)
    · rcases hWo a ha with ⟨o', ho', h⟩ | h
      · exact .inr (.inl ⟨o', List.mem_append_left _ ho', h⟩)
      · refine .inl (At2H.inLimR hA hr0 hcl (by omega) ?_)
        rw [← hA.fixed.base_eq] at h
        show InRange (g 17 + BitVec.ofNat 64 0) (o - 0) a
        rw [BitVec.add_zero, Nat.sub_zero]
        exact h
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

/-- **`__rust_alloc(n, a)`** with a nonnull result, from a cut with outer ranges `allocO ++ J`: as `At2H.mallocG`. -/
theorem At2H.rustAllocG (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hw : AllocWin m0 fsz c)
    {l : Label} (hra : Spec (Labels.label l) RustAlloc.Pre (NonNull RustAlloc.Post)) {i : Nat}
    {cs : List (SBool × Bool)} (hl : Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1)
    {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} {o : Nat}
    (hal2 : RustAlloc.alignOf st1.data = 2 ^ (RustAlloc.alignOf st1.data).log2)
    (hB : ∀ st2 : MachineState, Match (A.envAt k g st.data) S st1.data →
      NonNull RustAlloc.Post st1.data st2.data →
      Fx st1.data.dmem st2.data.dmem (reg st2.data .rax) (RustAlloc.sizeOf st1.data)
        [(rspOf st1.data - BitVec.ofNat 64 (stack + 32), stack + 32)] →
      rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o →
      heapOf (B.heap.drop A.heap.length) (B.envAt k (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S)
          (A.envAt k g st.data) st2.data) st2.data) = [(reg st2.data .rax, RustAlloc.sizeOf st1.data)] ∧
        P' (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data)
    (hc : 32 ≤ c := by decide) (hok : allocOk σ0 fsz o res resM A B S clim = true := by decide +kernel)
    (hi : B.i = i := by rfl) :
    Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
      (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [allocOk, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hok
  obtain ⟨⟨⟨⟨hcall, hfc⟩, hcl⟩, ho⟩, hal⟩ := hok
  have hA' := At2H.pruneJ hA hJ
  have hm1 := relinE_match σ0 A.toCut B.toCut hl.1
  have hr := At2H.rsp_callAt hA hm1 hfc
  refine (At2H.rustAllocHL hA' hw hc (fun o ho => ⟨hJ.2 o (List.mem_filter.mp ho).1,
    of_decide_eq_true (List.mem_filter.mp ho).2⟩) hm1 hl.2.2 hra hi hcall hfc hcl ho hal2 fun st2 hq => ?_).mono
    fun _ h => ⟨_, J1.filter hJ _, h⟩
  obtain ⟨hH, hP⟩ := hB st2 hl.1 hq (rustAllocFx hq) hr
  exact ⟨hH, aliases_var hal _ _ _, hP⟩

/-- **`posix_memalign(&cell, a, n)` with success**, the cell the frame's word at `o` (RDI the pointer to it), outer
ranges `allocO ++ J` (`J`'s bytes data memory at the cut, `At2H.pruneJ`): `B`'s new heap range the block. -/
theorem At2H.posixMemalignJ (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c)
    (hc : 0 < c) (hJ : ∀ o ∈ J, o.2 = 1 ∧ (st.data.dmem.get? o.1).isSome)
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
        · omega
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

omit [XHostV] in
/-- `posix_memalign`'s success as `Fx`: the block the cell holds; the cell and the window below the call's RSP
written. -/
theorem pmFx {m m' : MachineData} (hq : PmSuccess m m') :
    Fx m.dmem m'.dmem (word m'.dmem (reg m .rdi)) (reg m .rdx).toNat
      [(reg m .rdi, 8), (rspOf m - BitVec.ofNat 64 stack, stack)] := by
  obtain ⟨⟨hz, -, hsv⟩, h0⟩ := hq
  obtain ⟨-, hfr, -, had, hfa⟩ := hz h0
  refine ⟨hfr, had, fun a ha => hfa a fun h => ha ?_, hsv.2.1⟩
  rcases h with (h | h) | h | h
  · exact .inl ⟨_, List.mem_cons_self .., h⟩
  · obtain ⟨i, hi, rfl⟩ := in_off_eq (show In (word m'.dmem (reg m .rdi), (reg m .rdx).toNat) a from h)
    exact .inr (.inr (hfr.2.1 i hi))
  · exact .inr (.inl h)
  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩

/-- **`posix_memalign(&cell, a, n)` with success** from the frame's base, the cell the frame's word at `oc`, outer
ranges `allocO ++ J`: as `At2H.mallocG`; the post (`PmSuccess`: EAX zero, the alignment) given too. -/
theorem At2H.posixMemalignG (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J)
    (hw : AllocWin m0 fsz c) {l : Label} (hpm : Spec (Labels.label l) PosixMemalignPre PmSuccess) {i : Nat}
    {cs : List (SBool × Bool)} (hl : Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1)
    {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {oc : Nat}
    (hB : ∀ st2 : MachineState, Match (A.envAt k g st.data) S st1.data → PmSuccess st1.data st2.data →
      Fx st1.data.dmem st2.data.dmem (word st2.data.dmem (reg st1.data .rdi)) (reg st1.data .rdx).toNat
        [winCell m0 fsz c] →
      reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 oc →
      heapOf (B.heap.drop A.heap.length) (B.envAt k (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S)
          (A.envAt k g st.data) st2.data) st2.data) =
          [(word st2.data.dmem (reg st1.data .rdi), (reg st1.data .rdx).toNat)] ∧
        P' (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data)
    (hc : 0 < c := by decide) (hok : pmOk σ0 fsz oc res resM A B S = true := by decide +kernel)
    (hi : B.i = i := by rfl) :
    Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
      (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [pmOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hcall, hfc⟩, hdi⟩, ho⟩, hal⟩ := hok
  have hA' := At2H.pruneJ hA hJ
  have hm1 := relinE_match σ0 A.toCut B.toCut hl.1
  have hb0 : (A.regions g)[0]? = some (g 17, fsz + 8) := by
    simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at hfc
    rw [Cut.regions_get, hfc.1]
    rfl
  have hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 oc := by
    rw [reg, hm1.regs .rdi _ hdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 oc = _
    rw [Env.base_eq (env := A.envAt k g st.data) hb0, BitVec.ofInt_natCast, hA.fixed.base_eq]
  have hr := hA.rsp_call hm1 hfc
  refine (At2H.posixMemalignJ hA' hw hc (fun o ho => ⟨hJ.2 o (List.mem_filter.mp ho).1,
    of_decide_eq_true (List.mem_filter.mp ho).2⟩) hm1 hl.2.2 hpm hi ho hcall hfc hdi fun st2 hq => ?_).mono
    fun _ h => ⟨_, J1.filter hJ _, h⟩
  have hfx := (pmFx hq).mono (G := [winCell m0 fsz c]) fun a ⟨x, hx, h⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [hrdi] at h
      exact winCell_fr hw (l := 8) (by omega) (by omega) a h
    · exact winCell_in hw (o := 0) (by rw [hr, BitVec.add_zero]) (Nat.zero_le _) (Nat.le_add_right _ _) a h
  obtain ⟨hH, hP⟩ := hB st2 hl.1 hq hfx hrdi
  exact ⟨hH, aliases_var hal _ _ _, hP⟩

end

end

end X86.Auto.V
