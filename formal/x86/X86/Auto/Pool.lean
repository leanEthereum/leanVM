module

public import X86.Auto.StdAlloc
public import X86.Pilot.DispatchInline
public meta import Lean.Elab.Tactic

/-!
# Pool wrappers: `dispatch` at a call leaf, the slots family, the `map_collect` contract

`map_collect(n, f)` (`crates/stable_prover/parallel/src/lib.rs`) is `Vec::with_capacity(n)`, a `Task` on the stack
(the closure's bytes and the buffer's pointer), `dispatch(n, call, &task)`, the length set. Every instance (29 in
the binary, one per element type and closure) is proved from three things: its skeleton (the entry, back from the
allocator, the block given back to the outer bytes, back from `dispatch`; every template inferred), the task's
program theorem, and `dispatch`'s contract as a parameter.

- `DispSpecX D X`: `dispatch`'s contract for every family `F` from `Pre D F` and an entry condition `X F`.
  `DispatchSpecI` is one (`X := InlineEntry D`, the single-thread machine, `DispSpecX.ofI`) and `DispatchSpec` another
  (`X` true, the multithreaded statement, `DispSpecX.ofMT`). A wrapper's theorem takes `DispSpecX D X` and discharges
  `X` from what the leaf gives (`DispEntry`).
- `At2H.callDispatch`: the call leaf (`At2H.callO` with `dispatch`'s window `D + F.S` below the frame), its
  precondition's stack, alignment and DF from the frame, the rest (`PreF`: the window apart from the footprint, the
  outputs' tiling, the tasks) from the caller; its outputs written into the outer bytes `J` (the buffer, given back by
  `.heapDrop`), its `Post` handed to the next cut.
- Slots families (`slots_sub`, `slots_disj`): range `s..e`'s outputs `es (e - s)` bytes at `G + es s`.
- `MCPost`: the `Vec` written (`cap = len = n`, the buffer fresh at the entry for `n > 0`, every slot's item), the
  frame (the header, the stack window, the registry, bytes not data memory at the entry), `Saved`.
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.PoolInline
open X86.End (dispatchLabel stackWin)

@[expose] public section

/-! ## `dispatch`'s contract with an entry condition -/

section
variable [XHostV]

/-- **`dispatch`'s contract with an entry condition** `X`, for every family. -/
def DispSpecX (D : Nat) (X : Family → MachineData → Prop) : Prop :=
  ∀ F : Family, Spec (Labels.label dispatchLabel) (fun m => Pre D F m ∧ X F m) (Post D F)

/-- The single-thread contract (`dispatchSpecI_of`). -/
theorem DispSpecX.ofI {D : Nat} (h : DispatchSpecI D) : DispSpecX D (InlineEntry D) := h

/-- The multithreaded contract, no entry condition. -/
theorem DispSpecX.ofMT {D : Nat} (h : DispatchSpec D) : DispSpecX D (fun _ _ => True) :=
  fun F => Spec.pre (h F) fun _ hm => hm.1

end

/-- The output's header (RDI at the entry). -/
def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- `n_tasks` (RSI at the entry). -/
def nIn (m : MachineData) : Nat := (reg m .rsi).toNat
/-- The buffer's pointer in the header. -/
def ptrOf (m0 : MachineData) (d : DataMem) : BitVec 64 := word d (outOf m0 + 8#64)

/-- `Pre`'s fields the caller gives: the window apart from the footprint, the outputs' tiling, the tasks. -/
structure PreF [XHostV] (D : Nat) (F : Family) (m : MachineData) : Prop where
  apart : ∀ p, InRange (stackWin (D + F.S) m) (D + F.S + 8) p → ¬ (F.ro m p ∨ F.out m 0 (nOf m) p)
  sub : ∀ s e p, s < e → e ≤ nOf m → F.out m s e p → F.out m 0 (nOf m) p ∧ ¬ F.ro m p
  disj : ∀ s1 e1 s2 e2 p, s1 < e1 → e1 ≤ s2 → s2 < e2 → e2 ≤ nOf m → F.out m s1 e1 p → ¬ F.out m s2 e2 p
  tasks : Tasks F m

/-- No outer bytes. -/
theorem J1.nil {m : MachineData} : J1 m [] := ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

/-! ## Slots families -/

/-- Range `s..e`'s slots inside the buffer's. -/
theorem slots_sub {G p : BitVec 64} {es n s e : Nat} (hnw : NoWrap G (es * n)) (hs : s < e) (he : e ≤ n)
    (hp : InRange (G + BitVec.ofNat 64 (es * s)) (es * (e - s)) p) : InRange G (es * n) p := by
  unfold NoWrap at hnw
  rcases Nat.eq_zero_or_pos es with rfl | hes
  · exact absurd hp (by unfold InRange; simp)
  have h1 : es * s + es * (e - s) = es * e := by rw [← Nat.mul_add]; congr 1; omega
  have h2 : es * e ≤ es * n := Nat.mul_le_mul_left _ he
  have h3 : es * s < es * e := Nat.mul_lt_mul_of_pos_left hs hes
  have := G.isLt
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hp
  rw [inRange_iff hnw]
  omega

/-- Slots of two ranges one after the other are apart. -/
theorem slots_disj {G p : BitVec 64} {es n s1 e1 s2 e2 : Nat} (hnw : NoWrap G (es * n)) (h1 : s1 < e1)
    (h12 : e1 ≤ s2) (h2 : s2 < e2) (he : e2 ≤ n) (hp1 : InRange (G + BitVec.ofNat 64 (es * s1)) (es * (e1 - s1)) p)
    (hp2 : InRange (G + BitVec.ofNat 64 (es * s2)) (es * (e2 - s2)) p) : False := by
  unfold NoWrap at hnw
  rcases Nat.eq_zero_or_pos es with rfl | hes
  · exact absurd hp1 (by unfold InRange; simp)
  have a1 : es * s1 + es * (e1 - s1) = es * e1 := by rw [← Nat.mul_add]; congr 1; omega
  have a2 : es * s2 + es * (e2 - s2) = es * e2 := by rw [← Nat.mul_add]; congr 1; omega
  have b1 : es * e1 ≤ es * s2 := Nat.mul_le_mul_left _ h12
  have b2 : es * e2 ≤ es * n := Nat.mul_le_mul_left _ he
  have c1 : es * s1 < es * e1 := Nat.mul_lt_mul_of_pos_left h1 hes
  have c2 : es * s2 < es * e2 := Nat.mul_lt_mul_of_pos_left h2 hes
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hp1 hp2
  omega

/-- A byte of a range is in its one-byte ranges. -/
theorem inOuter_bytesJ {x a : BitVec 64} {l : Nat} (hnw : NoWrap x l) (h : InRange x l a) : InOuter (bytesJ x l) a := by
  unfold NoWrap at hnw
  have h' := (inRange_iff hnw).mp h
  refine ⟨_, List.mem_map.mpr ⟨a.toNat - x.toNat, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
  show InRange (x + BitVec.ofNat 64 (a.toNat - x.toNat)) 1 a
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## `dispatch` at a call leaf -/

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)}
  {A B : Cut2H} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {S : SState}

omit [XHostV] in
/-- `dispatch`'s window: its `K` bytes below the call's RSP in the allocator's window, the return address's slot. -/
theorem win_split {st1 : MachineData} {K : Nat} (hK0 : K ≤ (rspOf st1).toNat)
    (hWn : NoWrap (rspOf st1 - BitVec.ofNat 64 K) (K + 8))
    (hWo : ∀ a, InRange (rspOf st1 - BitVec.ofNat 64 K) K a → InOuter (allocO m0 fsz c) a) {a : BitVec 64}
    (ha : InRange (stackWin K st1) (K + 8) a) : InOuter (allocO m0 fsz c) a ∨ InRange (rspOf st1) 8 a := by
  have hb := toNat_below hK0
  unfold NoWrap at hWn
  have ha' := (inRange_iff hWn).mp ha
  by_cases h : a.toNat < (rspOf st1).toNat
  · exact .inl (hWo a ((inRange_iff (by omega)).mpr (by omega)))
  · exact .inr ((inRange_iff (by omega)).mpr (by omega))

/-- **A call of `dispatch`** over family `F`, from `DispSpecX D X`, at the leaf state `st1`: its window `D + F.S` below
the frame (in the allocator's window), its stack, alignment and DF from the frame; the caller gives `PreF` and `X`
(with the window's place), and the outputs inside `clim` or the outer bytes `J`; back at `B` with `P'` from
`Post D F`. -/
theorem At2H.callDispatch {D : Nat} {X : Family → MachineData → Prop} (hd : DispSpecX D X) (F : Family)
    (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hw : AllocWin m0 fsz c)
    {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} {i : Nat} {cs : List (SBool × Bool)}
    (hok : callOkO σ0 fsz res resM A B S clim = true) (hi : B.i = i) (hK : D + F.S ≤ stack + c)
    (hal : (rspOf m0).toNat % 16 = 8) (hf16 : fsz % 16 = 0) {st1 : MachineState}
    (hl : Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call dispatchLabel i⟩ st1)
    (hPc : Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz →
      (∀ a, InRange (stackWin (D + F.S) st1.data) (D + F.S + 8) a →
        InOuter (allocO m0 fsz c) a ∨ InRange (rspOf st1.data) 8 a) →
      PreF D F st1.data ∧ X F st1.data)
    (hout : ∀ a, F.out st1.data 0 (nOf st1.data) a → InLim (A.envAt k g st.data) clim a ∨ InOuter J a)
    (hB : ∀ st2 : MachineState,
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      Post D F st1.data st2.data →
      P' (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
      (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkO, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hcall, hfc⟩, hhl⟩, hal'⟩ := hok
  obtain ⟨hm, _, hpc⟩ := hl
  obtain ⟨hK0, hWm, hWn, -, hWo⟩ := At2H.winJ hA hw hm hfc hK
  have hk1 := hm.kept hA.wf
  have hfoot := At2H.leafFoot hA hm
  have hr := hA.rsp_call hm hfc
  have := hw.sp
  have := toNat_below hK0
  have : (rspOf st1.data).toNat = (rspOf m0).toNat - fsz := by rw [hr, toNat_below (by omega)]
  have hWn' := hWn
  unfold NoWrap at hWn'
  obtain ⟨hp, hx⟩ := hPc (hA.kept.trans hk1) hfoot hr fun a ha => win_split hK0 hWn hWo ha
  have hPc' : Pre D F st1.data ∧ X F st1.data :=
    ⟨⟨⟨hK0, by omega, hWm⟩, by omega, (hm.df.trans hA.df).trans hw.df, hp.apart, hp.sub, hp.disj, hp.tasks⟩, hx⟩
  have hA' := At2H.addFree hA hk1
  rw [List.append_assoc] at hA'
  refine Eventually.mono (At2H.call hA' (relinE_match σ0 A.toCut B.toCut hm) hpc (hd F) hPc' hi hcall
    fun st2 hq => ?_) fun st2 h => ⟨_, hJ.append (J1.free (hA.kept.trans hk1)), h⟩
  refine ⟨?_, aliases_var hal' _ _ _, hB st2 hfoot hq⟩
  rw [List.drop_eq_nil_of_le hhl]
  refine CallEffH.nil (hq.2.1.mono fun a h => ?_) hq.2.2
  rcases h with h | h
  · rcases hout a h with h | ⟨o, ho, h⟩
    · exact .inl h
    · exact .inr ⟨o, List.mem_append_right _ (List.mem_append_left _ ho), h⟩
  · obtain ⟨o, ho, h⟩ := hWo a h
    exact .inr ⟨o, List.mem_append_left _ ho, h⟩

omit [AllocModel] in
/-- **A walk from a cut, the FS base kept**: `At2H.walk` with each leaf's FS base the cut's. -/
theorem At2H.walkFs (hx : ExtFs) {O : List (BitVec 64 × Nat)} {code : List Directive} {jt : List (Nat × Nat)}
    {cuts : List Nat}
    (hp : Placed code k) (hA : At2H k m0 fsz O A P g st) {lv : List Leaf}
    (hw : run code jt cuts A.i A.toCut2.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      st'.data.regs.fsBase = st.data.regs.fsBase → Eventually (stepX) R st') lv) :
    Eventually (stepX) R st :=
  walkThenFs hx hp hw hA.wf hret hA.pc hA.m cont

/-- **`dispatch`'s entry as the wrapper's frame sees it**: RSP at the frame's base, memory changed only in the
header, the stack window (with the frame), the registry and bytes not data memory at the entry, the FS base kept. -/
structure DispEntry [AllocModel] (fsz c : Nat) (m0 d : MachineData) : Prop where
  rsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz
  kept : Kept m0.dmem d.dmem
  same : SameOutside m0.dmem d.dmem fun a => InRange (outOf m0) 24 a ∨
    InRange (winBase m0 fsz c) (stack + c + fsz + 8) a ∨ InRange base size a ∨ m0.dmem.get? a = none
  fs : d.regs.fsBase = m0.regs.fsBase

omit [XHostV] [AllocModel] in
/-- A byte of a data-memory range is data memory. -/
theorem mapped_at {d : DataMem} {x a : BitVec 64} {n : Nat} (hm : Mapped d x n) (hnw : NoWrap x n)
    (h : InRange x n a) : (d.get? a).isSome := by
  have h' := (inRange_iff hnw).mp h
  obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
  exact hm i hi

/-- **A byte of ranges of a cut whose regions 0 and 1 are the frame and the header** (each range inside one of them,
decided): in the stack window or the header. -/
theorem inLim_mc {O : List (BitVec 64 × Nat)} (hA : At2H k m0 fsz O A P g st) (hw : AllocWin m0 fsz c)
    (hr0 : A.rs[0]? = some (17, fsz + 8)) (hr1 : A.rs[1]? = some (5, 24))
    {lim : List (Nat × Nat × Nat)} (hlim : lim.all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    {a : BitVec 64} (h : InLim (A.envAt k g st.data) lim a) :
    InRange (winBase m0 fsz c) (stack + c + fsz + 8) a ∨ InRange (outOf m0) 24 a := by
  have hsp := hw.sp
  have hnw := hw.nw
  unfold NoWrap at hnw
  have hwb : (winBase m0 fsz c).toNat = (rspOf m0).toNat - (stack + c + fsz) := toNat_below (by omega)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hbA : (A.regions g)[q.1]? = some (b, sz) := hb
  have hq' := of_decide_eq_true (List.all_eq_true.mp hlim q hq)
  rw [sizeAt_of hbA] at hq'
  rw [Cut.regions_get] at hbA
  match hq1 : q.1, hbA with
  | 0, hbA =>
    rw [hr0] at hbA
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbA
    obtain ⟨rfl, rfl⟩ := hbA
    rw [Fixed.frame hA.fixed, toNat_below (by omega)] at h1 h2
    exact .inl ((inRange_iff (by omega)).mpr (by omega))
  | 1, hbA =>
    rw [hr1] at hbA
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbA
    obtain ⟨rfl, rfl⟩ := hbA
    have hn := hA.wf.noWrap 1 (g 5) 24 (by show (A.regions g)[1]? = some (g 5, 24); rw [Cut.regions_get, hr1]; rfl)
    unfold NoWrap at hn
    rw [show outOf m0 = g 5 from (Fixed.rdi hA.fixed).symm]
    exact .inr ((inRange_iff hn).mpr ⟨by omega, by omega⟩)
  | r + 2, _ => omega

/-- **`DispEntry` at a leaf** of a cut whose regions are the frame and the header, no heap range, its writes inside
its regions (decided). -/
theorem dispEntry_of (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hw : AllocWin m0 fsz c)
    (hr0 : A.rs[0]? = some (17, fsz + 8)) (hr1 : A.rs[1]? = some (5, 24)) (hH : A.heap = [])
    (hlim : (A.dirty ++ limOf S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (hf : SameOutside m0.dmem d.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S))
    (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hfs : d.regs.fsBase = m0.regs.fsBase) :
    DispEntry fsz c m0 d := by
  refine ⟨hr, hk, hf.mono fun a h => ?_, hfs⟩
  have hsp := hw.sp
  have hnw := hw.nw
  unfold NoWrap at hnw
  rcases h with h | ⟨o, ho, h⟩ | ⟨o, ho, _⟩
  · rcases inLim_mc hA hw hr0 hr1 hlim h with h | h
    · exact .inr (.inl h)
    · exact .inl h
  · rcases List.mem_append.mp ho with ho | ho
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · dsimp only at h
        refine .inr (.inl ((inRange_iff (by omega)).mpr ?_))
        have := (inRange_iff (by omega)).mp h
        omega
      · exact .inr (.inr (.inl h))
    · have h1 := hJ.2 o ho
      have h0 := hJ.1 o ho 0 (by rw [h1]; omega)
      rw [BitVec.add_zero] at h0
      rw [h1] at h
      have : a = o.1 := by unfold InRange at h; bv_omega
      subst this
      exact .inr (.inr (.inr h0))
  · simp [Cut2H.H, heapOf, hH] at ho
end

/-! ## The `map_collect` contract -/

/-- **A wrapper's frame at its entry**: the stack window below the return address (the allocator's and `dispatch`'s
`stack + c` bytes, the frame's `fsz`, the return address) data memory, ABI-aligned, apart from the registry; the
output's header data memory, apart from the window and the registry. -/
structure MCWin [AllocModel] (fsz c : Nat) (m : MachineData) : Prop where
  win : AllocWin m fsz c
  map : Mapped m.dmem (winBase m fsz c) (stack + c + fsz + 8)
  al : (rspOf m).toNat % 16 = 8
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (winBase m fsz c) (stack + c + fsz + 8)
  oG : Apart (outOf m) 24 base size

/-- **Read-only ranges** a wrapper's tasks read (tables, a closure's buffers): data memory, not wrapping, apart from
the header, the stack window and the registry. -/
structure ROk [AllocModel] (fsz c : Nat) (m : MachineData) (rs : List (BitVec 64 × Nat)) : Prop where
  map : ∀ x ∈ rs, Mapped m.dmem x.1 x.2
  nw : ∀ x ∈ rs, NoWrap x.1 x.2
  out : ∀ x ∈ rs, Apart x.1 x.2 (outOf m) 24
  win : ∀ x ∈ rs, Apart x.1 x.2 (winBase m fsz c) (stack + c + fsz + 8)
  reg : ∀ x ∈ rs, Apart x.1 x.2 base size

section
variable [AllocModel] {fsz c : Nat} {m d : MachineData}

/-- **Bytes apart from what a wrapper writes**, data memory at its entry, are as at the entry at `dispatch`'s. -/
theorem DispEntry.agree (hW : MCWin fsz c m) (hE : DispEntry fsz c m d) {x : BitVec 64} {n : Nat} (hnw : NoWrap x n)
    (hmap : Mapped m.dmem x n) (hO : Apart x n (outOf m) 24) (hw : Apart x n (winBase m fsz c) (stack + c + fsz + 8))
    (hG : Apart x n base size) {p : BitVec 64} (hp : InRange x n p) : d.dmem.get? p = m.dmem.get? p := by
  refine hE.same p fun h => ?_
  rcases h with h | h | h | h
  · exact not_in_apart hnw hW.oNw hO hp h
  · exact not_in_apart hnw hW.win.nw hw hp h
  · exact not_in_apart hnw base_nw hG hp h
  · have hp' := (inRange_iff hnw).mp hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range hp'.1 hp'.2
    have := hmap i hi
    rw [h] at this
    cases this

/-- A read-only range's bytes at `dispatch`'s entry. -/
theorem ROk.same {rs : List (BitVec 64 × Nat)} (hW : MCWin fsz c m) (h : ROk fsz c m rs) (hE : DispEntry fsz c m d)
    {x : BitVec 64 × Nat} (hx : x ∈ rs) {p : BitVec 64} (hp : InRange x.1 x.2 p) : d.dmem.get? p = m.dmem.get? p :=
  hE.agree hW (h.nw x hx) (h.map x hx) (h.out x hx) (h.win x hx) (h.reg x hx) hp

/-- The window's and the header's bytes are data memory at the entry. -/
theorem MCWin.mapped (hW : MCWin fsz c m) {a : BitVec 64}
    (h : InRange (winBase m fsz c) (stack + c + fsz + 8) a ∨ InRange (outOf m) 24 a) : (m.dmem.get? a).isSome :=
  h.elim (mapped_at hW.map hW.win.nw) (mapped_at hW.oMap hW.oNw)

/-- **Bytes not data memory at the entry are kept by a leaf** of a cut whose regions are the frame and the header. -/
theorem leaf_fresh [XHostV] {k : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
    {d' : MachineData} (hW : MCWin fsz c m) (hA : At2H k m fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8))
    (hr1 : A.rs[1]? = some (5, 24))
    (hlim : (limOf S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    (hm : Match (A.envAt k g st.data) S d') {a : BitVec 64} (ha : m.dmem.get? a = none) :
    d'.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hA.wf (writesWithin_limOf S) a fun h => by
    have := hW.mapped (inLim_mc hA hW.win hr0 hr1 hlim h)
    rw [ha] at this
    cases this

/-- **Bytes data memory at the entry outside the stack window are kept by `dispatch`**, its outputs fresh. -/
theorem post_keep {d d' : MachineData} (hW : MCWin fsz c m) (hE : DispEntry fsz c m d) {D : Nat} {F : Family}
    (hK : D + F.S ≤ stack + c) (hof : ∀ p, F.out d 0 (nOf d) p → m.dmem.get? p = none) (hq : Post D F d d')
    {p : BitVec 64} (hp : (m.dmem.get? p).isSome) (hw : ¬ InRange (winBase m fsz c) (stack + c + fsz + 8) p) :
    d'.dmem.get? p = d.dmem.get? p := by
  refine hq.2.1 p fun h => h.elim (fun h => by rw [hof p h] at hp; cases hp) fun h => hw ?_
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have hr : (rspOf d).toNat = (rspOf m).toNat - fsz := by rw [hE.rsp, toNat_below (by omega)]
  have : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below (by omega)
  have h' : InRange (rspOf d - BitVec.ofNat 64 (D + F.S)) (D + F.S) p := h
  rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at h'
  exact (inRange_iff (by omega)).mpr (by omega)

/-- The header's bytes are kept by `dispatch`. -/
theorem post_header {d d' : MachineData} (hW : MCWin fsz c m) (hE : DispEntry fsz c m d) {D : Nat} {F : Family}
    (hK : D + F.S ≤ stack + c) (hof : ∀ p, F.out d 0 (nOf d) p → m.dmem.get? p = none) (hq : Post D F d d')
    {p : BitVec 64} (hp : InRange (outOf m) 24 p) : d'.dmem.get? p = d.dmem.get? p :=
  post_keep hW hE hK hof hq (hW.mapped (.inr hp)) fun h => not_in_apart hW.oNw hW.win.nw hW.oW hp h

omit [AllocModel] in
/-- A 32-bit immediate (`movl $l, %esi`) below `2^32` is the value. -/
theorem trunc_small (x : BitVec 64) (h : x.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

omit [AllocModel] in
/-- Byte `o + i` of a range. -/
theorem inRange_off {x : BitVec 64} {n o i : Nat} (hnw : NoWrap x n) (h : o + i < n) :
    InRange x n (x + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact DispatchKit.inRange_self hnw h

/-- **`dispatch`'s window** (`InOuter` of the allocator's ranges or the return address's slot): the stack window
or the registry. -/
theorem win_in {d : MachineData} (hW : MCWin fsz c m) (hE : DispEntry fsz c m d) {a : BitVec 64}
    (h : InOuter (allocO m fsz c) a ∨ InRange (rspOf d) 8 a) :
    InRange (winBase m fsz c) (stack + c + fsz + 8) a ∨ InRange base size a := by
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below (by omega)
  rcases h with ⟨o, ho, h⟩ | h
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · dsimp only at h
      have := (inRange_iff (by omega)).mp h
      exact .inl ((inRange_iff (by omega)).mpr (by omega))
    · exact .inr h
  · have hr : (rspOf d).toNat = (rspOf m).toNat - fsz := by rw [hE.rsp, toNat_below (by omega)]
    have := (inRange_iff (by omega)).mp h
    exact .inl ((inRange_iff (by omega)).mpr (by omega))

/-- **The frame's bytes from `dispatch`'s entry RSP** (the task's data on the stack): data memory, not wrapping, in
the stack window. -/
theorem frame_at {d : MachineData} (hW : MCWin fsz c m) (hE : DispEntry fsz c m d) {o n : Nat}
    (h : o + n ≤ fsz + 8) (hn : 0 < n) :
    Mapped d.dmem (rspOf d + BitVec.ofNat 64 o) n ∧ NoWrap (rspOf d + BitVec.ofNat 64 o) n ∧
      ∀ a, InRange (rspOf d + BitVec.ofNat 64 o) n a → InRange (winBase m fsz c) (stack + c + fsz + 8) a := by
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have hb : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below (by omega)
  have hr : (rspOf d).toNat = (rspOf m).toNat - fsz := by rw [hE.rsp, toNat_below (by omega)]
  have ho : (rspOf d + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - fsz + o := by
    rw [toNat_add_ofNat _ _ (by omega), hr]
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, fun a ha => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      addr_eq (b := winBase m fsz c) (j := stack + c + o + i) (by omega) (by omega)]
    exact hW.map.of_kept hE.kept _ (by omega)
  · have := (inRange_iff (by omega)).mp ha
    exact (inRange_iff (by omega)).mpr (by omega)

/-- **The wrapper's entry**: the frame and the header its regions, the allocator's ranges outer. -/
theorem mcEntry [XHostV] {k ret : Nat} (hW : MCWin fsz c m) :
    At2H k m fsz (allocO m fsz c ++ []) { toCut2 := Cut2.entry fsz [(5, 24)] [] [] ret } (fun _ _ => True)
      (entryG m fsz []) ⟨m, Host.addrOf k⟩ := by
  have hsp : stack + c + fsz ≤ (rspOf m).toNat := hW.win.sp
  have hnw : (winBase m fsz c).toNat + (stack + c + fsz + 8) ≤ 2 ^ 64 := hW.win.nw
  have hg : (winBase m fsz c).toNat + (stack + c + fsz + 8) ≤ base.toNat ∨
    base.toNat + size ≤ (winBase m fsz c).toNat := hW.win.g
  have ho : (outOf m).toNat + 24 ≤ (winBase m fsz c).toNat ∨
    (winBase m fsz c).toNat + (stack + c + fsz + 8) ≤ (outOf m).toNat := hW.oW
  have hoG : (outOf m).toNat + 24 ≤ base.toNat ∨ base.toNat + size ≤ (outOf m).toNat := hW.oG
  have hb : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below hsp
  have hf : (rspOf m - BitVec.ofNat 64 fsz).toNat = (rspOf m).toNat - fsz := toNat_below (by omega)
  rw [List.append_nil]
  refine entryO (Env.wf_of ⟨⟨fun i hi => ?_, (by unfold NoWrap; omega : NoWrap (rspOf m - BitVec.ofNat 64 fsz)
    (fsz + 8))⟩, ⟨hW.oMap, hW.oNw⟩, trivial⟩ ?_) (fun r b n hb' o ho' => ?_) hW.win.onw
  · have hi' : i < fsz + 8 := hi
    show (m.dmem.get? (rspOf m - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i)).isSome
    rw [addr_eq (b := winBase m fsz c) (j := stack + c + i) (by omega) (by omega)]
    exact hW.map _ (by omega)
  · show List.Pairwise (fun e e' => Apart e.1 e.2 e'.1 e'.2) [(rspOf m - BitVec.ofNat 64 fsz, fsz + 8), (outOf m, 24)]
    exact List.pairwise_pair.mpr (show Apart (rspOf m - BitVec.ofNat 64 fsz) (fsz + 8) (outOf m) 24 by
      unfold Apart; omega)
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho'
    have hb'' : [(rspOf m - BitVec.ofNat 64 fsz, fsz + 8), (outOf m, 24)][r]? = some (b, n) := hb'
    unfold Apart
    rcases r with _ | _ | r <;> simp at hb'' <;> obtain ⟨rfl, rfl⟩ := hb'' <;> rcases ho' with rfl | rfl <;>
      (try dsimp only) <;> omega

omit [AllocModel] in
/-- **`dispatch`'s arguments at a leaf** of a wrapper's cut: the task's code (`movl $call, %esi`, below `2^32`) and
its data on the frame (`rdx` at `o` above the call's RSP). -/
theorem dispArgs [XHostV] {k : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
    {d : MachineData} (hA : At2H k m fsz O A P g st) (hrs : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S d) (hr : rspOf d = rspOf m - BitVec.ofNat 64 fsz) {l : Label} {o : Nat}
    (hsi : S.reg .rsi = some (.un .trunc .W32 (.label l))) (hdx : S.reg .rdx = some (.ptr 0 o))
    (hl : (Labels.label l).toBitVec.toNat < 2 ^ 32) :
    reg d .rsi = (Labels.label l).toBitVec ∧ reg d .rdx = rspOf d + BitVec.ofNat 64 o := by
  have hb : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, hrs]; rfl
  refine ⟨by rw [reg, hm.regs .rsi _ hsi]; exact trunc_small _ hl, ?_⟩
  rw [reg, hm.regs .rdx _ hdx]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 o = _
  rw [Env.base_eq (env := A.envAt k g st.data) hb, hr, ← Fixed.frame hA.fixed]
  rfl

omit [AllocModel] in
/-- **A frame word at a leaf** (`o` above the call's RSP): the value the leaf leaves there. -/
theorem frameWord [XHostV] {k : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
    {d : MachineData} (hA : At2H k m fsz O A P g st) (hrs : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S d) (hr : rspOf d = rspOf m - BitVec.ofNat 64 fsz) {o : Nat}
    (hS : S.regions[0]? = some (fsz + 8)) (ho : o + 8 ≤ fsz + 8) :
    word d.dmem (rspOf d + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (A.envAt k g st.data) := by
  have hb : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, hrs]; rfl
  rw [hr, ← Fixed.frame hA.fixed]
  exact Sym.Match.word hm hA.wf hS hb ho

omit [AllocModel] in
/-- **A header word at a leaf** (region 1, the caller's `out`). -/
theorem hdrWord [XHostV] {k : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
    {d : MachineData} (hA : At2H k m fsz O A P g st) (hrs : A.rs[1]? = some (5, 24))
    (hm : Match (A.envAt k g st.data) S d) {o : Nat} (hS : S.regions[1]? = some 24) (ho : o + 8 ≤ 24) :
    word d.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym S.mem 1 o 8).eval (A.envAt k g st.data) := by
  have hb : (A.regions g)[1]? = some (g 5, 24) := by rw [Cut.regions_get, hrs]; rfl
  rw [show outOf m = g 5 from (Fixed.rdi hA.fixed).symm]
  exact Sym.Match.word hm hA.wf hS hb ho

omit [AllocModel] in
/-- **A header word a leaf left as it was** (its symbolic value the region's load). -/
theorem hdrKeep [XHostV] {k : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
    {d : MachineData} (hA : At2H k m fsz O A P g st) (hrs : A.rs[1]? = some (5, 24))
    (hm : Match (A.envAt k g st.data) S d) {o : Nat} (hS : S.regions[1]? = some 24) (ho : o + 8 ≤ 24)
    (hl : loadSym S.mem 1 o 8 = .load 1 o 8) :
    word d.dmem (outOf m + BitVec.ofNat 64 o) = word st.data.dmem (outOf m + BitVec.ofNat 64 o) := by
  have hb : (A.regions g)[1]? = some (g 5, 24) := by rw [Cut.regions_get, hrs]; rfl
  rw [hdrWord hA hrs hm hS ho, hl, ev_load hb (fun i hi => hA.wf.mapped 1 _ _ hb i hi) ho,
    show g 5 = outOf m from Fixed.rdi hA.fixed]

open X86.End (numThreads numThreadsAddr inTaskAddr) in
/-- **`dispatch`'s inline entry from the wrapper's ambient state** (`Amb` over its stack window): the statics kept
(apart from the header, the window, the registry, and data memory at the entry), the FS base kept, `dispatch`'s
window inside the wrapper's. The family's inputs and outputs must miss `IN_TASK` (`hro`, `hout`). -/
theorem inline_of_amb [XHostV] {d : MachineData} {D : Nat} {F : Family} (hW : MCWin fsz c m)
    (ha : Amb (stack + c + fsz) m) (hno : Apart numThreadsAddr 8 (outOf m) 24)
    (hio : ¬ InRange (outOf m) 24 (inTaskAddr m)) (hE : DispEntry fsz c m d) (hK : D + F.S ≤ stack + c)
    (hro : ¬ F.ro d (inTaskAddr d)) (hout : ¬ F.out d 0 (nOf d) (inTaskAddr d)) : InlineEntry D F d := by
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have hwb : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below (by omega)
  have hsw : stackWin (stack + c + fsz) m = winBase m fsz c := rfl
  have hia : inTaskAddr d = inTaskAddr m := by simp only [inTaskAddr, hE.fs]
  have hr : (rspOf d).toNat = (rspOf m).toNat - fsz := by rw [hE.rsp, toNat_below (by omega)]
  have hdw : (stackWin (D + F.S) d).toNat = (rspOf m).toNat - fsz - (D + F.S) := by
    show (rspOf d - BitVec.ofNat 64 (D + F.S)).toNat = _
    rw [toNat_below (by omega), hr]
  have hnn := ha.numNw
  have hnwin := ha.numWin
  unfold NoWrap at hnn
  unfold Apart at hnwin hno
  rw [hsw] at hnwin
  have hnum : ∀ i < 8, d.dmem.get? (numThreadsAddr + BitVec.ofNat 64 i) =
      m.dmem.get? (numThreadsAddr + BitVec.ofNat 64 i) := fun i hi =>
    hE.agree hW hnn ha.num (by unfold Apart; omega) (by unfold Apart; omega) ha.numReg
      (DispatchKit.inRange_self hnn hi)
  have hin : d.dmem.get? (inTaskAddr m) = m.dmem.get? (inTaskAddr m) := by
    refine hE.same _ fun h => ?_
    rcases h with h | h | h | h
    · exact hio h
    · exact ha.inTaskWin (by rw [hsw]; exact (inRange_iff (by omega)).mpr ((inRange_iff (by omega)).mp h))
    · exact ha.inTaskReg h
    · rw [ha.inTask] at h; cases h
  have hwin : ∀ p, InRange (stackWin (D + F.S) d) (D + F.S + 8) p →
      InRange (stackWin (stack + c + fsz) m) (stack + c + fsz + 8) p := fun p hp => by
    rw [inRange_iff (by omega), hdw] at hp
    rw [hsw, inRange_iff (by omega)]
    omega
  refine ⟨.inl ?_, ?_, ha.num.of_kept hE.kept, ha.numNw, ?_, by rw [hia]; exact ha.numInTask,
    fun h => ha.inTaskWin (by rw [← hia]; exact hwin _ h), hro, hout⟩
  · unfold numThreads
    rw [word_congr hnum]
    exact ha.single
  · rw [hia, hin]
    exact ha.inTask
  · unfold Apart
    omega

/-- **The wrapper's footprint at its return**: the frame, the allocator's outer ranges and `J`, the header (region 1)
are the header, the stack window, the registry, bytes not data memory at the entry. -/
theorem mc_frame {J : List (BitVec 64 × Nat)} (hW : MCWin fsz c m) (hJ : J1 m J) {g : Nat → BitVec 64}
    {A : Cut2H} (hr1 : A.rs[1]? = some (5, 24)) (hfx : Fixed m fsz g) {a : BitVec 64}
    (h : Foot m fsz (allocO m fsz c ++ J) [] a ∨ ∃ r ∈ [1], ∃ b n, (A.regions g)[r]? = some (b, n) ∧ InRange b n a) :
    InRange (outOf m) 24 a ∨ InRange (winBase m fsz c) (stack + c + fsz) a ∨ InRange base size a ∨
      m.dmem.get? a = none := by
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have hwb : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below (by omega)
  rcases h with (h | ⟨o, ho, h⟩ | ⟨o, ho, _⟩) | ⟨r, hr, b, n, hb, h⟩
  · rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at h
    exact .inr (.inl ((inRange_iff (by omega)).mpr (by omega)))
  · rcases List.mem_append.mp ho with ho | ho
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · dsimp only at h
        have := (inRange_iff (by omega)).mp h
        exact .inr (.inl ((inRange_iff (by omega)).mpr (by omega)))
      · exact .inr (.inr (.inl h))
    · have h1 := hJ.2 o ho
      have h0 := hJ.1 o ho 0 (by rw [h1]; omega)
      rw [BitVec.add_zero] at h0
      rw [h1] at h
      have : a = o.1 := by unfold InRange at h; bv_omega
      subst this
      exact .inr (.inr (.inr h0))
  · cases ho
  · rw [List.mem_singleton] at hr
    subst hr
    rw [Cut.regions_get, hr1] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [show g 5 = outOf m from Fixed.rdi hfx] at h
    exact .inl h

end

/-- **`map_collect`'s return** with elements of `es` bytes, the dangling pointer `al`, slot `i`'s item
`R m i d (slot)`: the `Vec` (`cap = len = n`; the buffer `es n` bytes fresh at the entry for `n > 0`, `al` for
`n = 0`; every slot's item), only the header, the stack window, the registry and bytes not data memory at the entry
written, `Saved`. -/
structure MCPost [AllocModel] (es al fsz c : Nat) (R : MachineData → Nat → DataMem → BitVec 64 → Prop)
    (m m' : MachineData) : Prop where
  cap : word m'.dmem (outOf m) = reg m .rsi
  len : word m'.dmem (outOf m + 16#64) = reg m .rsi
  zero : nIn m = 0 → ptrOf m m'.dmem = BitVec.ofNat 64 al
  fresh : 0 < nIn m → Fresh m.dmem m'.dmem (ptrOf m m'.dmem) (es * nIn m)
  items : ∀ i < nIn m, R m i m'.dmem (ptrOf m m'.dmem + BitVec.ofNat 64 (es * i))
  frame : SameOutside m.dmem m'.dmem fun a => InRange (outOf m) 24 a ∨
    InRange (winBase m fsz c) (stack + c + fsz) a ∨ InRange base size a ∨ m.dmem.get? a = none
  saved : Saved m m'

end

open Lean Elab Tactic in
/-- `call_on l (t₁) (t₂)`: on a call leaf's goal, `t₁` if the leaf calls label `l` (a string literal), else `t₂`. -/
syntax (name := callOn) "call_on " str " (" tacticSeq ")" " (" tacticSeq ")" : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| call_on $l ($t1) ($t2)) => do
    let tgt := (← instantiateMVars (← getMainTarget)).headBeta
    let hit := (tgt.find? fun e => e.isAppOfArity ``Stop.call 2 &&
      match e.appFn!.appArg! with
      | .lit (.strVal v) => v == l.getString
      | _ => false).isSome
    if hit then evalTactic t1 else evalTactic t2

end X86.Auto
