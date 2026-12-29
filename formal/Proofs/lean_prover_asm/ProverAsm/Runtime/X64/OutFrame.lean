module

public import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.X64.RtCall
public import ProverAsm.Runtime.RtTail

/-!
# A function with an `out` at RDI that calls the runtime through its GOT slots

The cut proofs of `finish_growB7_` (`FinishGrowB7`) and of the pin's `string_of`
(`Shim/Start/Callees/StringOf`) share these facts. Such a function keeps an `fsz`-byte frame
below its entry RSP (its pushes, its locals and its calls' return slot), writes the 24 bytes `out`
at RDI, and calls through the GOT slots of `syms` (runtime functions) with the rest of its `S`
bytes of stack. Its cuts' regions are the frame, `out` and the slots (`frameRs`).

- `OutPre`: DF clear, the runtime's precondition, `out` data memory, not wrapping, apart from the
  stack, none of the runtime's memory nor of its GOT slots.
- `Out`, `Ent`: the function's outer memory (the runtime's at the entry, the stack below the frame)
  and the bytes it owns.
- `entry`, `mid`: the entry cut and a cut inside the function; `entry_at`, `mid_regions`.
- `RtAt`, `rtpre_callee`, `scratch_out`, `handed_up`: the runtime across a call. These, with
  `stack_ok`, `not_stack` and `rtAt0`, take the runtime's precondition alone, so that a function
  without an `out` (`RandomState::new`'s keys) uses them too.
- `exit_rt`: a `ret` leaf whose writes lie in the frame and `out`.
-/

namespace ProverAsm.Runtime.X64.OutFrame

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of)

@[expose] public section

/-! ## The precondition, the regions and the cuts -/

/-- **The function's precondition**, the runtime at `σ` with `S` bytes of stack: DF clear; the
runtime's precondition; `out`'s 24 bytes data memory, not wrapping, apart from the stack, not the
runtime's and apart from its GOT slots. -/
def OutPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let out := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ Mapped m.dmem out 24 ∧ NoWrap out 24 ∧
    Apart out 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    (∀ i < 24, ¬σ.own (out + BitVec.ofNat 64 i)) ∧ GotApart out 24

/-- The GOT slots of `syms`. -/
def slotRs [Kraken.Labels] (syms : List Label) : List (BitVec 64 × Nat) :=
  syms.map fun l ↦ (gotAddr l, 8)

/-- The regions of every cut: the frame (`fsz` bytes and the return address), `out`, the slots. -/
def frameRs [Kraken.Labels] (fsz : Nat) (syms : List Label) (m0 : MachineData) :
    List (BitVec 64 × Nat) :=
  (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) :: (reg m0 .rdi, 24) :: slotRs syms

/-- The entry: the frame, `out` (region 1), the slots (regions `2 + j`, read only); the calls of
its walk return to `ret`. -/
abbrev entry (fsz : Nat) (syms : List Label) (ret : Nat) : Cut2 :=
  Cut2.entryGot fsz [(5, 24)] syms ret

/-- The regions of a cut inside the function: the frame and `out` at the ghosts the entry fixed,
slot `j` at ghost `18 + j`. -/
def midRs (fsz : Nat) (syms : List Label) : List (Nat × Nat) :=
  (17, fsz + 8) :: (5, 24) :: syms.mapIdx fun j _ ↦ (18 + j, 8)

/-- The slots' labels: slot `j` is region `2 + j`. -/
def midLabels (syms : List Label) : List (Label × Nat) :=
  syms.mapIdx fun j l ↦ (gotLabel l, 2 + j)

/-- The slots' words. -/
def slotWords (syms : List Label) : List Write :=
  syms.mapIdx fun j l ↦ ⟨2 + j, 0, 8, .label l⟩

/-- **A cut inside the function** at `i`, its calls returning to `ret`, the registers `regs`, the
frame's words `words`; the frame dirty. -/
def mid (fsz : Nat) (syms : List Label) (i ret : Nat) (regs : List (Reg64 × Sym))
    (words : List Write) : Cut2 where
  i := i
  rs := midRs fsz syms
  regs := regs
  words := words ++ slotWords syms
  dirty := [(0, 0, fsz)]
  labels := midLabels syms
  ret := ret
  ro := (List.range syms.length).map (2 + ·)

/-- The slots' labels name their regions (each symbol once). -/
def LabsOk (syms : List Label) : Prop :=
  ∀ j (h : j < syms.length), (midLabels syms).lookup (gotLabel syms[j]) = some (2 + j)

end

section
variable [Host] {k fsz : Nat} {syms : List Label} {rt : Runtime} {S Sr : Nat} {σ0 : RtState}
  {m0 : MachineData}

@[expose] public section

/-- The function's outer memory: the runtime's at the entry, the stack below the frame. -/
def Out (σ0 : RtState) (S fsz : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) a

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (σ0 : RtState) (S fsz : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out σ0 S fsz m0 a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The runtime at `σ1` in `d`: its invariant, its live blocks apart from its memory and mapped,
its GOT slots, its memory what it owned at the entry or was not data memory then. -/
def RtAt (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ1 : RtState) (d : MachineData) : Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ RtTail σ0 σ1 m0.dmem d.dmem ∧ ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a

/-- The ranges a walk may write: in the frame, or in `out`. -/
def okq (fsz : Nat) (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ fsz + 8)) || (q.1 == 1 && decide (q.2.2 ≤ 24))

end

/-! ## The function's memory -/

public section

/-- **The GOT slots of `syms`** (`RtPre.gotAt`): they hold their functions, do not wrap, are apart
from each other, from the stack and from `out`, and are not the runtime's. -/
theorem got (hs : syms.Sublist runtimeSyms) (hpre : OutPre rt S σ0 m0) :
    GotAt m0 S [(reg m0 .rdi, 24)] syms ∧
      ∀ l ∈ syms, ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨-, hrt, -, hnw, -, -, hga⟩ := hpre
  exact hrt.gotAt hs fun x hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨hnw, Nat.succ_pos 23, hga⟩

/-- **A byte is the function's** when it is data memory, not the runtime's and not in the stack
below the frame. -/
theorem ent_of (hpre : OutPre rt S σ0 m0) {a : BitVec 64} (hmap : (m0.dmem.get? a).isSome)
    (hown : ¬σ0.own a)
    (hst : ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - fsz)) :
    Ent σ0 S fsz m0 a := by
  have hS0 := hpre.2.1.1.1
  refine ⟨hmap, fun h => h.elim hown fun hb => hst ?_⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hb
  omega

/-- The stack's bytes, the return address's included, are data memory and not the runtime's. -/
theorem stack_ok (hpre : RtPre rt S σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩ := hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_⟩
  unfold scratchRet InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **The regions of the cuts are the function's**, do not wrap and are pairwise apart. -/
theorem frame_facts (hs : syms.Sublist runtimeSyms) (hpre : OutPre rt S σ0 m0) (hS : fsz ≤ S) :
    (∀ x ∈ frameRs fsz syms m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent σ0 S fsz m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (frameRs fsz syms m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, hmo, hnwo, hapo, hono, -⟩ := id hpre
  obtain ⟨hgot, hgown⟩ := got hs hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hlof := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  unfold Apart at hapo
  unfold NoWrap at hnwo
  rw [hlo] at hapo
  -- a slot: not wrapping, apart from the stack and `out`, its bytes the function's
  have hslot : ∀ l ∈ syms, NoWrap (gotAddr l) 8 ∧
      ((gotAddr l).toNat + 8 ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ (gotAddr l).toNat) ∧
      Apart (gotAddr l) 8 (reg m0 .rdi) 24 ∧ ∀ i < 8, Ent σ0 S fsz m0 (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl
    obtain ⟨-, hnw, hap, har⟩ := hgot.1 l hl
    have hao := har (reg m0 .rdi, 24) (List.mem_singleton_self _)
    unfold Apart at hap
    rw [hlo] at hap
    have hap' : (gotAddr l).toNat + 8 ≤ (rspOf m0).toNat - S ∨
        (rspOf m0).toNat + 8 ≤ (gotAddr l).toNat := by omega
    refine ⟨hnw, hap', hao, fun i hi => ?_⟩
    have ht := toNat_off hnw hi
    exact ent_of hpre (GotAt.mapped hgot hl i hi) (hgown l hl i hi) (by omega)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [frameRs, slotRs, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨l, hl, rfl⟩ <;> dsimp only
    · refine ⟨by unfold NoWrap; rw [hlof]; omega, fun i hi => ?_⟩
      have ht : (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - fsz + i := by
        rw [toNat_add_ofNat _ _ (by omega), hlof]
      obtain ⟨hm, ho⟩ := stack_ok hpre.2.1 (a := rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i)
        (by omega) (by omega)
      exact ent_of hpre hm ho (by omega)
    · exact ⟨hnwo, fun i hi => ent_of hpre (hmo i hi) (hono i hi) (by have := toNat_off hnwo hi; omega)⟩
    · exact ⟨(hslot l hl).1, (hslot l hl).2.2.2⟩
  · refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons (fun y hy => ?_) ?_)
    · simp only [slotRs, List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | ⟨l, hl, rfl⟩ <;> dsimp only
      · unfold Apart
        rw [hlof]
        omega
      · have := (hslot l hl).2.1
        unfold Apart
        rw [hlof]
        omega
    · simp only [slotRs, List.mem_map] at hy
      obtain ⟨l, hl, rfl⟩ := hy
      dsimp only
      have := (hslot l hl).2.2.1
      unfold Apart at this ⊢
      omega
    · exact List.pairwise_map.mpr hgot.2

/-! ## The cuts' regions -/

/-- The entry's ghosts. -/
abbrev g0 (fsz : Nat) (syms : List Label) (m0 : MachineData) : Nat → BitVec 64 :=
  entryG m0 fsz (gotLabs syms)

/-- The entry's regions are `frameRs`. -/
theorem entry_regions (ret : Nat) (m0 : MachineData) :
    (entry fsz syms ret).regions (g0 fsz syms m0) = frameRs fsz syms m0 := by
  show ((17, fsz + 8) :: ((5, 24) :: (gotLabs syms).mapIdx fun j q => (18 + j, q.2))).map
    (fun p => (g0 fsz syms m0 p.1, p.2)) = _
  simp only [List.map_cons, frameRs, slotRs]
  rw [g0, entryG_low (by decide), entryG_low (by decide), show (5 : Nat) = Reg64.rdi.idx from rfl,
    fixedG_reg]
  refine congrArg _ (congrArg _ (List.ext_getElem (by simp [gotLabs]) fun j h1 h2 => ?_))
  have hj : j < syms.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_mapIdx]
  have hl : j < (gotLabs syms).length := by simpa [gotLabs] using hj
  show (entryG m0 fsz (gotLabs syms) (18 + j), _) = _
  unfold entryG
  rw [dite_eq_left ⟨by omega, by simpa using hl⟩]
  simp [gotLabs, gotAddr]

/-- **The regions of a cut inside the function** are `frameRs`: the frame and `out` at the ghosts
the entry fixed, the slots at their labels. -/
theorem mid_regions (hlab : LabsOk syms) {i ret : Nat} {regs : List (Reg64 × Sym)}
    {words : List Write} {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz O H (mid fsz syms i ret regs words) P g st rel) :
    (mid fsz syms i ret regs words).regions g = frameRs fsz syms m0 := by
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base]; bv_omega
  have hj : ∀ j (h : j < syms.length), g (18 + j) = gotAddr syms[j] := fun j h => by
    have hl := hA.m.labels (gotLabel syms[j]) (2 + j) (hlab j h)
    have hb : ((mid fsz syms i ret regs words).envAt k g st.data).base (2 + j) = g (18 + j) := by
      refine Env.base_eq (n := 8) ?_
      show ((mid fsz syms i ret regs words).regions g)[2 + j]? = _
      rw [Cut.regions_get]
      show ((midRs fsz syms)[2 + j]?).map _ = _
      rw [show 2 + j = j + 1 + 1 by omega]
      simp [midRs, h]
    rw [hb] at hl
    exact hl
  show (midRs fsz syms).map (fun p => (g p.1, p.2)) = _
  simp only [midRs, List.map_cons, frameRs, slotRs]
  rw [h17, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  refine congrArg _ (congrArg _ (List.ext_getElem (by simp) fun j h1 h2 => ?_))
  have hj' : j < syms.length := by simpa using h2
  simp [hj j hj']

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (hs : syms.Sublist runtimeSyms) (hpre : OutPre rt S σ0 m0) (hS : fsz ≤ S)
    {rs : List (BitVec 64 × Nat)} (he : rs = frameRs fsz syms m0) {r : Nat} {b : BitVec 64}
    {n : Nat} (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S fsz m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts hs hpre hS).1 _ (List.mem_of_getElem? h)

/-- **The entry.** -/
theorem entry_at (ret : Nat) (hs : syms.Sublist runtimeSyms) (hpre : OutPre rt S σ0 m0)
    (hS : fsz ≤ S) :
    At2 k m0 fsz (Out σ0 S fsz m0) NoH (entry fsz syms ret) (fun _ d => d.df = false)
      (g0 fsz syms m0) ⟨m0, Host.addrOf k⟩ := by
  have he : ((entry fsz syms ret).envAt k (g0 fsz syms m0) m0).regions = frameRs fsz syms m0 :=
    entry_regions ret m0
  obtain ⟨h1, h2⟩ := frame_facts hs hpre hS
  have hwf : ((entry fsz syms ret).envAt k (g0 fsz syms m0) m0).WFRo :=
    wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
      (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2)
  exact At2.entry2 (rest := [(5, 24)]) (labs := gotLabs syms) (lw := gotWords 1 syms) (ret := ret)
    (ro := gotRo 1 syms.length) hwf
    (entryGot_words (rest := [(5, 24)]) (ret := ret) (k := k)
      (fun _ hl _ hi => (got hs hpre).1.byte hl hi))
    (fun _ _ _ hr i hi => (regions_ent hs hpre hS (entry_regions ret m0) hr).2 i hi |>.2) hpre.1

/-! ## The runtime across the cuts -/

/-- The entry's runtime. -/
theorem rtAt0 (hpre : RtPre rt S σ0 m0) : RtAt rt σ0 m0 σ0 m0 :=
  ⟨hpre.2.1, hpre.2.2.1, .refl hpre.2.2.2.2.1, fun _ h => .inl h⟩

/-- A byte the runtime owned or that was not data memory is not on the stack. -/
theorem not_stack (hpre : RtPre rt S σ0 m0) {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a)
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : False := by
  obtain ⟨hm, ho⟩ := stack_ok hpre h1 h2
  rcases h with h | h
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

omit [Host] in
/-- Such a byte is not the function's. -/
theorem not_ent {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a) (he : Ent σ0 S fsz m0 a) : False := by
  rcases h with h | h
  · exact he.2 (.inl h)
  · have := he.1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this

omit [Host] in
/-- A byte of a call's stack, from its offset. -/
theorem scratchRet_of_lt {m : MachineData} {S i : Nat} (hi : i < S + 8) (hS : S + 8 ≤ 2 ^ 64) :
    scratchRet m S (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := by
  unfold scratchRet InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **A callee's stack**: entered with RSP `fsz` bytes below the entry's, its `Sr` bytes and
return address are data memory, inside the function's stack. -/
theorem stackOk_callee (hpre : RtPre rt S σ0 m0) (hS : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel σ0.own) m0.dmem d.dmem) : StackOk d Sr := by
  obtain ⟨hS0, hS1, hmap⟩ := hpre.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - fsz - Sr := by rw [rsp_sub (by omega), hf]
  refine ⟨by rw [hd, hf]; omega, by rw [hd, hf]; omega, fun i hi => ?_⟩
  have := hk.getRt (hpre.2.2.2.1 _ (scratchRet_of_lt (i := S - fsz - Sr + i) (by omega) (by omega))) (hmap (S - fsz - Sr + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz - Sr + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega), hlo]
    omega
  rw [hd, he]
  exact this

/-- **A callee's stack's bytes**, its return address's included, lie in the function's stack. -/
theorem scratch_stack (hpre : RtPre rt S σ0 m0) (hS : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (ha : scratchRet d Sr a) :
    (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - fsz + 8 := by
  have hS0 := hpre.1.1
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - fsz - Sr := by rw [rsp_sub (by omega), hf]
  unfold scratchRet at ha
  rw [hd, inRange_iff (by have := hpre.1.2.1; omega), h3] at ha
  omega

/-- **A callee's stack**: entered with RSP `fsz` bytes below the entry's, its `Sr` bytes and
return address are the function's outer stack and frame. -/
theorem rtpre_callee (hpre : RtPre rt S σ0 m0) (hS : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel σ0.own) m0.dmem d.dmem)
    (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) : RtPre rt Sr σ0 d := by
  obtain ⟨⟨hS0, hS1, -⟩, -, hla, -, -, hoff⟩ := id hpre
  have hin : ∀ a, scratchRet d Sr a → scratchRet m0 S a := fun a ha => by
    have := scratch_stack hpre hS hd ha
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨stackOk_callee hpre hS hd hk, hinv, hla.kept_rt hk,
    fun a ha ho => ?_, hgs, fun l hl i hi h => hoff l hl i hi (hin _ h)⟩
  have := scratch_stack hpre hS hd ha
  exact (stack_ok hpre (a := a) (by omega) (by omega)).2 ho

/-- **A callee's stack, return address included, is on the function's.** -/
theorem scratchRet_callee (hpre : RtPre rt S σ0 m0) (hS : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1, -⟩ := hpre.1
  have := scratch_stack hpre hS hd ha
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A callee's runtime precondition at a state the function reached** (`RtAt`): entered with RSP
`fsz` bytes below the entry's, the runtime at `σ1`. -/
theorem rtpre_of_rtAt (hpre : RtPre rt S σ0 m0) (hS : Sr + fsz ≤ S) {σ1 : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel σ0.own) m0.dmem d.dmem)
    (hrt : RtAt rt σ0 m0 σ1 d) : RtPre rt Sr σ1 d := by
  refine ⟨stackOk_callee hpre hS hd hk, hrt.1, hrt.2.1, fun a ha ho => ?_, hrt.2.2.1.1,
    fun l hl i hi h => hpre.2.2.2.2.2 l hl i hi (scratchRet_callee hpre hS hd h)⟩
  have := scratch_stack hpre hS hd ha
  exact not_stack hpre (hrt.2.2.2 a ho) (by omega) (by omega)

/-- **A callee's scratch stack's bytes** lie in the function's stack below the frame. -/
theorem scratch_bounds (hpre : RtPre rt S σ0 m0) (hS : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (ha : scratch d Sr a) :
    (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - fsz := by
  have hS0 := hpre.1.1
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - fsz - Sr := by rw [rsp_sub (by omega), hf]
  rw [inRange_iff (by omega), h3] at ha
  omega

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hpre : RtPre rt S σ0 m0) (hS : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S fsz m0 a := by
  have hS0 := hpre.1.1
  have := scratch_bounds hpre hS hd ha
  refine .inr ?_
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's scratch stack is on the function's stack, the return address included. -/
theorem scratch_ret (hpre : RtPre rt S σ0 m0) (hS : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (ha : scratch d Sr a) :
    scratchRet m0 S a := by
  have hS0 := hpre.1.1
  have hS1 := hpre.1.2.1
  have := scratch_bounds hpre hS hd ha
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A block an allocator handed out** to a callee entered `fsz` bytes below, given nothing, is
one handed out to the function. -/
theorem handed_up (hpre : RtPre rt S σ0 m0) {σ1 : RtState} {d1 d2 : MachineData}
    (hk1 : KeptRel (NativeRustcX64.Sym.Cfg.rtRel σ0.own) m0.dmem d1.dmem) {q : BitVec 64} {n : Nat}
    (h : Handed Sr σ0 σ1 (fun _ ↦ False) d1 d2 q n) :
    Handed S σ0 σ1 (fun _ ↦ False) m0 d2 q n := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨h1, h2, -⟩ := h.2.2 i hi
  have h1' : σ0.own (q + BitVec.ofNat 64 i) ∨ Unm m0 (q + BitVec.ofNat 64 i) :=
    h1.elim .inl fun h => h.elim hk1.isNoneRt False.elim
  refine ⟨h1'.elim .inl fun h => .inr (.inl h), h2, fun hs => ?_⟩
  have hS0 := hpre.1.1
  have hS1 := hpre.1.2.1
  unfold scratchRet at hs
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
  exact not_stack hpre h1' (by omega) (by omega)

/-- A byte a walk wrote is the function's. -/
theorem inLim_ent (hs : syms.Sublist runtimeSyms) (hpre : OutPre rt S σ0 m0) (hS : fsz ≤ S)
    {env : Env} (he : env.regions = frameRs fsz syms m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (okq fsz) = true) {a : BitVec 64} (h : InLim env L a) : Ent σ0 S fsz m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hsz : q.2.2 ≤ sz := by
    rw [he] at hb
    rcases q with ⟨_ | _ | r, lo, hi⟩ <;> dsimp only at hq' ⊢ <;> simp [okq] at hq' <;>
      simp [frameRs] at hb <;> omega
  obtain ⟨hnw, hent⟩ := regions_ent hs hpre hS he hb
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hent i hi

/-- A byte the walk wrote, in the frame or in `out`, is on the stack, the return address
included, or in `out`; in the frame's first `fsz` bytes, on the scratch stack. -/
theorem inLim_ret (hS0 : S ≤ (rspOf m0).toNat) (hS : fsz ≤ S) (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hnwo : NoWrap (reg m0 .rdi) 24) {env : Env} (he : env.regions = frameRs fsz syms m0)
    {L : List (Nat × Nat × Nat)} (hL : L.all (okq fsz) = true) {a : BitVec 64}
    (h : InLim env L a) : scratchRet m0 S a ∨ InRange (reg m0 .rdi) 24 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp [okq] at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    simp only at h1 h2
    rw [hf] at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr ?_
    rw [inRange_nat hnwo]
    simp only at h1 h2
    omega

/-- A byte a walk wrote in the frame alone is on the stack, the return address included. -/
theorem inLim_frame (hS0 : S ≤ (rspOf m0).toNat) (hS : fsz ≤ S)
    (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {env : Env}
    (he : env.regions = frameRs fsz syms m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => q.1 == 0 && decide (q.2.2 ≤ fsz + 8)) = true) {a : BitVec 64}
    (h : InLim env L a) : scratchRet m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | r, lo, hi⟩ <;> simp at hq'
  simp [frameRs] at hb
  obtain ⟨rfl, rfl⟩ := hb
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  simp only at h1 h2
  rw [hf] at h1 h2
  omega

/-- A byte the walk wrote, in the frame's first `fsz` bytes or in `out`, is on the scratch stack
or in `out`. -/
theorem inLim_out (hS0 : S ≤ (rspOf m0).toNat) (hS : fsz ≤ S) (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hnwo : NoWrap (reg m0 .rdi) 24) {env : Env} (he : env.regions = frameRs fsz syms m0)
    {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    {a : BitVec 64} (h : InLim env L a) : scratch m0 S a ∨ InRange (reg m0 .rdi) 24 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    simp only at h1 h2
    rw [hf] at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr ?_
    rw [inRange_nat hnwo]
    simp only at h1 h2
    omega

/-- A byte a walk wrote is no byte of the runtime's GOT slots. -/
theorem inLim_not_got (hpre : OutPre rt S σ0 m0) (hS : fsz ≤ S) {env : Env}
    (he : env.regions = frameRs fsz syms m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (okq fsz) = true) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env L (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi h
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩, -, hnwo, -, -, hga⟩ := id hpre
  rcases inLim_ret hS0 hS hS1 hnwo he hL h with h | h
  · exact hoff l hl i hi h
  · exact hga l hl i hi h

/-- The runtime's GOT slots across a walk's writes. -/
theorem gotSlots_write (hpre : OutPre rt S σ0 m0) (hS : fsz ≤ S) {env : Env}
    (he : env.regions = frameRs fsz syms m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (okq fsz) = true) {σ : RtState} {d d' : DataMem} (hg : GotSlots σ d)
    (hso : SameOutside d d' (InLim env L)) : GotSlots σ d' :=
  ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hg hso (inLim_not_got hpre hS he hL)

/-- `RtAt` across writes to the function's bytes, none of the runtime's GOT slots. -/
theorem RtAt.frame {σ1 : RtState} {d d' : MachineData} (hrt : RtAt rt σ0 m0 σ1 d)
    {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hW : ∀ a, W a → Ent σ0 S fsz m0 a)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W (gotAddr l + BitVec.ofNat 64 i)) :
    RtAt rt σ0 m0 σ1 d' :=
  ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hw => not_ent (hrt.2.2.2 a ha) (hW a hw),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    hrt.2.2.1.frame hso hgot, hrt.2.2.2⟩

/-- **A `ret` leaf**, its writes in the frame's first `fsz` bytes and `out`: the return, DF
clear, the runtime at `σ1`, the frame as `RtPost` says; the leaf wrote only the function's bytes. -/
theorem exit_rt (hs : syms.Sublist runtimeSyms) (hpre : OutPre rt S σ0 m0) (hS : fsz ≤ S)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 fsz (Out σ0 S fsz m0) NoH c P g st (NativeRustcX64.Sym.Cfg.rtRel σ0.own)) (hreg : c.regions g = frameRs fsz syms m0)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk fsz c.toCut S' (.var 16) lim = true)
    (hL : (c.dirty ++ lim).all
      (fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    (hdf : st.data.df = false) {σ1 : RtState} (hrt : RtAt rt σ0 m0 σ1 st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
      RtAt rt σ0 m0 σ1 st'.data ∧
      RtPost rt S σ0 σ1 (InRange (reg m0 .rdi) 24) m0 st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (Ent σ0 S fsz m0) ∧ Kept st.data.dmem st'.data.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hokq : (c.dirty ++ lim).all (okq fsz) = true := by
    rw [List.all_eq_true] at hL ⊢
    intro q hq
    have := hL q hq
    simp only [okq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
    omega
  have hwl : writesWithin S' lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hso := hm.sameOutside_within hA.wf hwl
  have hlimq : lim.all (okq fsz) = true := by
    rw [List.all_eq_true] at hokq ⊢
    exact fun q hq => hokq q (List.mem_append_right _ hq)
  have hW : ∀ a, InLim (c.envAt k g st.data) lim a → Ent σ0 S fsz m0 a :=
    fun a h => inLim_ent hs hpre hS hreg hlimq h
  have hrt' := hrt.frame hso (hm.kept_ro hA.wf) hW (inLim_not_got hpre hS hreg hlimq)
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, -, hnwo, -⟩ := id hpre
  refine ⟨h1, h2, hm.df.trans hdf, hrt', ⟨rtPost_saved h3 fun _ h => h, hrt'.1, hrt'.2.1, h4.mono fun a h => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, hso.mono hW, hm.kept_ro hA.wf⟩
  · rcases h with h | h | h | h
    · rcases inLim_out hS0 hS hS1 hnwo hreg hL h with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact h.elim
    · rcases h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
        omega
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2.2.2 a ha with h | h
    · exact .inl h
    · exact .inr (.inl h)

end

end

end ProverAsm.Runtime.X64.OutFrame
