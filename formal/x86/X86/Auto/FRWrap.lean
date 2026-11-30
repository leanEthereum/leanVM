module

public import X86.Auto.PoolWrap

/-!
# `map_collect` wrappers with no `n = 0` test, the registry tracked

`PoolWrap.lean`'s `MCW` for a wrapper whose entry calls the allocator at once (`n > 0` the caller's, as `fold_reduce`'s
`min(n, 128)` with `n > 0`): `MCW.okN` decides the entry's one leaf (`eLeafN`, no `cZ`), the walk to `dispatch` and the
return. The postcondition `MCPostL` adds what a caller freeing the buffer needs: the buffer's registry entry, every
other entry as at the entry (`RegB`). Back from the allocator the entry comes from `Adds`; the leaves write only the
frame and the header, `dispatch` only its outputs and its window, so the registry stays (`leafReg`, `post_reg`).
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.MallocKit
open X86.End (dispatchLabel stackWin)

@[expose] public section

/-- **The registry after the allocation**: `p`'s entry `n` bytes, every other entry as at `m`; every byte not data
memory at `m` outside the block and the registry still not. -/
def RegB [AllocModel] (m : MachineData) (p : BitVec 64) (n : Nat) (d : DataMem) : Prop :=
  live d p = some n ∧ (∀ q, q ≠ p → live d q = live m.dmem q) ∧
    ∀ q, m.dmem.get? q = none → ¬ InRange p n q → ¬ InRange base size q → d.get? q = none

/-! ## The registry kept -/

section
variable [AllocModel] {fsz c : Nat} {m : MachineData}

/-- The registry's bytes outside a range apart from it. -/
theorem regOut {x : BitVec 64} {n : Nat} (hnw : NoWrap x n) (hg : Apart x n base size) {i : Nat} (hi : i < size) :
    ¬ InRange x n (base + BitVec.ofNat 64 i) :=
  fun h => not_in_apart hnw base_nw hg h (DispatchKit.inRange_self base_nw hi)

/-- **A leaf of a cut whose regions 0 and 1 are the frame and the header keeps the registry** (its writes inside
them, decided). -/
theorem leafReg [XHost] {k : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
    {d' : MachineData} (hW : MCWin fsz c m) (hA : At2H k m fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8))
    (hr1 : A.rs[1]? = some (5, 24))
    (hlim : (limOf S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    (hm : Match (A.envAt k g st.data) S d') : live d'.dmem = live st.data.dmem :=
  live_congr fun _ hi => hm.sameOutside_within hA.wf (writesWithin_limOf S) _ fun h =>
    (inLim_mc hA hW.win hr0 hr1 hlim h).elim (regOut hW.win.nw hW.win.g hi) (regOut hW.oNw hW.oG hi)

/-- **`dispatch` keeps the registry**: its outputs miss it, its window lies in the stack window. -/
theorem post_reg {d d' : MachineData} (hW : MCWin fsz c m) (hE : DispEntry fsz c m d) {D : Nat} {F : Family}
    (hK : D + F.S ≤ stack + c) (hof : ∀ p, F.out d 0 (nOf d) p → ¬ InRange base size p) (hq : Post D F d d') :
    live d'.dmem = live d.dmem := by
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have hr : (rspOf d).toNat = (rspOf m).toNat - fsz := by rw [hE.rsp, toNat_below (by omega)]
  have : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below (by omega)
  refine live_congr fun i hi => hq.2.1 _ fun h => h.elim (fun h => hof _ h (DispatchKit.inRange_self base_nw hi))
    fun h => regOut hW.win.nw hW.win.g hi ?_
  have h' : InRange (rspOf d - BitVec.ofNat 64 (D + F.S)) (D + F.S) (base + BitVec.ofNat 64 i) := h
  rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at h'
  exact (inRange_iff (by omega)).mpr (by omega)

/-- **A range below a wrapper's frame inside its stack window misses what was not data memory at the entry.** -/
theorem below_frame {d : MachineData} (hW : MCWin fsz c m) (hr : rspOf d = rspOf m - BitVec.ofNat 64 fsz) {K : Nat}
    (hK : K ≤ stack + c) {q : BitVec 64} (hq : m.dmem.get? q = none) :
    ¬ InRange (rspOf d - BitVec.ofNat 64 K) K q := by
  intro h
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have hb : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below (by omega)
  have hd : (rspOf d).toNat = (rspOf m).toNat - fsz := by rw [hr, toNat_below (by omega)]
  rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at h
  have := hW.mapped (a := q) (.inl ((inRange_iff (by omega)).mpr (by omega)))
  rw [hq] at this
  cases this

end

/-! ## The code facts -/

namespace MCW

variable (W : MCW) (es cb : Nat) (task : Label)

/-- **The entry's one leaf**: the allocator with size `es n` (no `n = 0` test), back at `cA`, its writes in the frame
and the header. -/
def eLeafN (lf : Leaf) : Bool := match lf.stop with
  | .call l i => l == W.alloc && i == W.cA.i &&
      callOk2H named [(.rax, 19)] [] (W.cE cb) W.cA (relinE named (W.cE cb).toCut W.cA.toCut lf.S) (limOf lf.S)
        [] &&
      frameCall (W.cE cb).toCut (relinE named (W.cE cb).toCut W.cA.toCut lf.S) W.fsz &&
      linReg (relinE named (W.cE cb).toCut W.cA.toCut lf.S) .rdi (.bin .mul .W64 (.var 4) (.lit es)) &&
      (!W.rust || linReg (relinE named (W.cE cb).toCut W.cA.toCut lf.S) .rsi (.lit 8)) && aliasVarOk W.cA &&
      linEq (sv (infer named (exOf [(.rax, 19)] []) (W.cE cb).toCut W.cA.toCut
        (relinE named (W.cE cb).toCut W.cA.toCut lf.S)) 18) (.var 4) &&
      (limOf lf.S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt (W.cE cb).toCut q.1))
  | _ => false

/-- **The wrapper's code facts** (no `n = 0` path), decided. -/
def okN : Bool :=
  W.cA.rs == (17, W.fsz + 8) :: rest cb && W.cA.hregs.isEmpty && W.cA.heap == [blk es] &&
    W.cA.rs.all (fun q => decide (0 < q.2)) &&
    W.cD.rs == (17, W.fsz + 8) :: rest cb && W.cD.heap.isEmpty && W.cD.hregs.isEmpty &&
    decide (cb + 16 ≤ W.fsz + 8) && decide (W.fsz % 16 = 0) && (W.rust || W.alloc == "malloc") &&
    walkAll W.code W.jumps W.stops (W.cE cb) (eLeafN W es cb) &&
    walkAll W.code W.jumps W.stops W.cB (dLeaf W cb task W.cB [] (.var 19) (.var 18) true) &&
    walkAll W.code W.jumps W.stops W.cD (rLeaf W)

end MCW

/-- `MCW.okN`'s conjuncts. -/
structure MCW.FactsN (W : MCW) (Q : SlotsFam) : Prop where
  rsA : W.cA.rs = (17, W.fsz + 8) :: MCW.rest Q.cb
  hrA : W.cA.hregs = []
  hpA : W.cA.heap = [MCW.blk Q.es]
  posA : W.cA.rs.all (fun q => decide (0 < q.2)) = true
  rsD : W.cD.rs = (17, W.fsz + 8) :: MCW.rest Q.cb
  hpD : W.cD.heap = []
  hrD : W.cD.hregs = []
  cbf : Q.cb + 16 ≤ W.fsz + 8
  f16 : W.fsz % 16 = 0
  mal : W.rust = true ∨ W.alloc = "malloc"
  wE : walkAll W.code W.jumps W.stops (W.cE Q.cb) (MCW.eLeafN W Q.es Q.cb) = true
  wB : walkAll W.code W.jumps W.stops W.cB (MCW.dLeaf W Q.cb Q.task W.cB [] (.var 19) (.var 18) true) = true
  wD : walkAll W.code W.jumps W.stops W.cD (MCW.rLeaf W) = true

theorem MCW.factsN {W : MCW} {Q : SlotsFam} (h : W.okN Q.es Q.cb Q.task = true) : W.FactsN Q := by
  simp only [MCW.okN, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff, Bool.or_eq_true,
    and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-! ## The contract -/

section
variable [XHost] [AllocModel]

/-- Back from the allocator: `InvA` and the registry. -/
def MCW.InvAL (es : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MCW.InvA es m g d ∧ RegB m (g 19) (es * nIn m) d.dmem

/-- Back from `dispatch`: `InvDQ` and the registry. -/
def InvDL (Q : SlotsFam) (al : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvDQ Q al m g d ∧ RegB m (ptrOf m d.dmem) (Q.es * nIn m) d.dmem

/-- **`map_collect`'s return, the registry tracked**: `MCPost`, the buffer's registry entry, the others kept. -/
def MCPostL (es al fsz c : Nat) (R : MachineData → Nat → DataMem → BitVec 64 → Prop) (m m' : MachineData) :
    Prop :=
  MCPost es al fsz c R m m' ∧ RegB m (ptrOf m m'.dmem) (es * nIn m) m'.dmem

end

/-! ## The entry -/

section
variable [XHost] [AllocModel] {W : MCW} {Q : SlotsFam} {k D : Nat} {m : MachineData}

/-- **The entry**: the allocator's call, back at `cA`, the block in the registry. -/
theorem MCW.entryN (hp : Placed W.code k) (hx : ExtFs) (hF : W.FactsN Q) (hpre : MCPre W Q D m) (hn0 : 0 < nIn m)
    (hmal : W.rust = false → Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hra : W.rust = true → Spec (Labels.label W.alloc) RustAlloc.Pre (NonNull RustAlloc.Post)) :
    Eventually (stepX) (fun st =>
      ∃ g, At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ []) W.cA (MCW.InvAL Q.es m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := MCW.entryAt (k := k) hpre
  refine At2H.walkAll hx hp hE hF.wE fun ⟨cs, S, s⟩ hf st1 hl _ => ?_
  cases s with
  | call l i =>
    simp only [MCW.eLeafN, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', and_assoc] at hf
    obtain ⟨rfl, rfl, hc2, hfc, hdi, hsi, hav, h18, hlim⟩ := hf
    have hm := relinE_match MCW.named (W.cE Q.cb).toCut W.cA.toCut hl.1
    have hk1 := hE.kept.trans (hl.1.kept hE.wf)
    have hes : Q.es < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hn0) hpre.nes
    have hdiv : reg st1.data .rdi = reg m .rsi * BitVec.ofNat 64 Q.es := by
      rw [MCW.linReg_eval hm hdi, ev_bin, At2H.ev_rsi hE, ev_lit, ap_mul]
    have hsz : (reg st1.data .rdi).toNat = Q.es * nIn m := by
      rw [hdiv, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hes, Nat.mul_comm]
      exact Nat.mod_eq_of_lt hpre.nes
    have hr0 : (W.cE Q.cb).rs[0]? = some (17, W.fsz + 8) := rfl
    have hr1 : (W.cE Q.cb).rs[1]? = some (5, 24) := by
      unfold MCW.cE MCW.rest
      split <;> rfl
    have hreg1 : live st1.data.dmem = live m.dmem := leafReg hpre.w hE hr0 hr1 hlim hl.1
    have hrsp := hE.rsp_call hm hfc
    -- what both allocators give back
    have hB : ∀ st2 : MachineState, reg st2.data .rax ≠ 0 →
        Fresh st1.data.dmem st2.data.dmem (reg st2.data .rax) (reg st1.data .rdi).toNat →
        Adds st1.data.dmem st2.data.dmem (reg st2.data .rax) (reg st1.data .rdi).toNat →
        (∀ q, m.dmem.get? q = none → ¬ InRange (reg st2.data .rax) (reg st1.data .rdi).toNat q →
          ¬ InRange base size q → st2.data.dmem.get? q = st1.data.dmem.get? q) →
        heapOf (W.cA.heap.drop (W.cE Q.cb).heap.length) (W.cA.envAt k (gCH MCW.named [(.rax, 19)] [] (W.cE Q.cb) W.cA
          (relinE MCW.named (W.cE Q.cb).toCut W.cA.toCut S) ((W.cE Q.cb).envAt k (entryG m W.fsz []) m)
          st2.data) st2.data) = [(reg st2.data .rax, (reg st1.data .rdi).toNat)] ∧
        (∀ q ∈ W.cA.aliases, q.1.eval (W.cA.envAt k (gCH MCW.named [(.rax, 19)] [] (W.cE Q.cb) W.cA
          (relinE MCW.named (W.cE Q.cb).toCut W.cA.toCut S) ((W.cE Q.cb).envAt k (entryG m W.fsz []) m)
          st2.data) st2.data) = (W.cA.envAt k (gCH MCW.named [(.rax, 19)] [] (W.cE Q.cb) W.cA
          (relinE MCW.named (W.cE Q.cb).toCut W.cA.toCut S) ((W.cE Q.cb).envAt k (entryG m W.fsz []) m)
          st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
        MCW.InvAL Q.es m (gCH MCW.named [(.rax, 19)] [] (W.cE Q.cb) W.cA
          (relinE MCW.named (W.cE Q.cb).toCut W.cA.toCut S) ((W.cE Q.cb).envAt k (entryG m W.fsz []) m)
          st2.data) st2.data := by
      intro st2 hax hfr had hfrm
      have g19 : gCH MCW.named [(.rax, 19)] [] (W.cE Q.cb) W.cA (relinE MCW.named (W.cE Q.cb).toCut W.cA.toCut S)
          ((W.cE Q.cb).envAt k (entryG m W.fsz []) m) st2.data 19 = reg st2.data .rax := gCH_res
      have g18 : gCH MCW.named [(.rax, 19)] [] (W.cE Q.cb) W.cA (relinE MCW.named (W.cE Q.cb).toCut W.cA.toCut S)
          ((W.cE Q.cb).envAt k (entryG m W.fsz []) m) st2.data 18 = reg m .rsi :=
        (gCH_lin (t := .var 4) (by decide) (by decide) h18).trans (At2H.ev_rsi hE)
      obtain ⟨hnw, hnone, hmap, hreg⟩ := hfr
      rw [hsz] at hnw hnone hmap hreg had
      refine ⟨?_, aliases_var hav _ _ _, ⟨g18, hn0, ?_, ?_, ?_, ?_, fun i hi => ?_⟩, ?_, fun q hq => ?_,
        fun q hq h1 h2 => ?_⟩
      · rw [hF.hpA]
        show heapOf [MCW.blk Q.es] _ = _
        simp only [heapOf, MCW.blk, List.map_cons, List.map_nil, ev_var, ev_bin, ev_lit, vars_envAt, ap_mul, g18,
          g19, hdiv]
      · rw [g19]; exact hax
      · rw [g19]; exact hnw
      · rw [g19]; exact hmap
      · rw [g19]; exact hreg
      · rw [g19]
        cases h : m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with
        | none => rfl
        | some v =>
          have := hk1 _ (by rw [h]; rfl)
          rw [hnone i hi] at this
          cases this
      · rw [g19]; exact had.new
      · rw [g19] at hq
        rw [had.keep q hq, hreg1]
      · rw [g19] at h1
        rw [hfrm q hq (by rw [hsz]; exact h1) h2, leaf_fresh hpre.w hE hr0 hr1 hlim hl.1 hq]
        exact hq
    cases hr : W.rust
    · have hal : W.alloc = "malloc" := hF.mal.resolve_left (by rw [hr]; decide)
      have hpc := hl.2.2
      rw [hal] at hpc
      refine (At2H.mallocH hE hpre.w.win (by have := hpre.c32; omega) (fun o ho => by cases ho) hm hpc (hmal hr) rfl
        (σ0 := MCW.named) (res := [(.rax, 19)]) (resM := []) (lim := limOf S) hc2 hfc fun st2 hq => ?_).mono
        fun _ h => ⟨_, h⟩
      obtain ⟨hfr, -, had, hf⟩ := hq.1.2.1 hq.2
      exact hB st2 hq.2 hfr had fun q h0 h1 h2 => hf q fun h => h.elim h1 fun h => h.elim h2 fun h =>
        below_frame hpre.w hrsp (K := stack) (by omega) h0 h
    · have hsi' := hsi.resolve_left (by rw [hr]; decide)
      have hE' := hE
      rw [List.append_nil] at hE'
      have hal2 : RustAlloc.alignOf st1.data = 2 ^ (RustAlloc.alignOf st1.data).log2 := by
        unfold RustAlloc.alignOf
        rw [MCW.linReg_eval hm hsi', ev_lit]
        decide
      refine (At2H.rustAlloc hE' hpre.w.win hpre.c32 hm hl.2.2 (hra hr) rfl (σ0 := MCW.named) (res := [(.rax, 19)])
        (resM := []) (lim := limOf S) hc2 hfc hal2 fun st2 hq => ?_).mono fun _ h => ⟨_, by
          rw [List.append_nil]; exact h⟩
      obtain ⟨hfr, -, had, hf⟩ := hq.1.2.1 hq.2
      exact hB st2 hq.2 hfr had fun q h0 h1 h2 => hf q fun h => h.elim h1 fun h => h.elim h2 fun h =>
        below_frame hpre.w hrsp (K := stack + 32) (by have := hpre.c32; omega) h0 h
  | «at» i => simp [MCW.eLeafN] at hf
  | ret a => simp [MCW.eLeafN] at hf
  | out l => simp [MCW.eLeafN] at hf
  | stuck i => simp [MCW.eLeafN] at hf

end

end

end X86.Auto
