module

public import ProverX64V3Clmul.KeccakGkr.IntoPcs
public import ProverAsm.Runtime.X64.RustAlloc
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.LibcWitness.Heap
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpeningIntoPcsClaims
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpeningIntoPcsClaims
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
import ProverAsm.Heavy
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `Opening::into_pcs_claims` meets `IntoPcsSpec`

From `malloc`'s contract. The cuts: the entry (the frame of 80 bytes, its offset `8` aligned to
`16`; the result at RDI, the `Opening` at RSI, `malloc`'s GOT slot), `post` after the call of
`malloc` (directive 10), and `got` past the test of its result (directive 12), the block a new born
region.
-/

namespace ProverX64V3Clmul.KeccakGkr.IntoPcs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.End ProverAsm.Statement ProverX64V3Clmul.Shim
open ProverX64V3Clmul.KeccakGkr.OpeningIntoPcsClaims (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of word_of_bytes rtpost_mono)
open ProverAsm.Runtime.X64.RustAlloc (stack_ok)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- The entry: region 0 the frame (the three pushes, the 48 bytes, the callee's return slot),
region 1 the result (RDI), region 2 the `Opening` (RSI), region 3 `malloc`'s GOT slot; the frame's
offset `8` (RSP past the pushes) is 16-aligned; the call of `malloc` returns to directive 10. -/
def entry : Cut2 :=
  Cut2.entry 80 [(Reg64.rdi.idx, 32), (Reg64.rsi.idx, 48)] (gotLabs ["malloc"])
    (gotWords 2 ["malloc"]) 10 (gotRo 2 1) [alignFactAt 0 8 16]

/-- The pushed registers and the return address. -/
def keepW : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var Reg64.r15.idx⟩, ⟨0, 64, 8, .var Reg64.r14.idx⟩,
    ⟨0, 56, 8, .var Reg64.rbx.idx⟩, ⟨3, 0, 8, .label "malloc"⟩]

/-- A cut past the entry at `i`, RAX `rax`, the extra regions `extra` (born), its calls returning
to `ret`. -/
def mid (i : Nat) (rax : Sym) (extra : List (Nat × Nat)) (ret : Nat := 0) : Cut2 where
  i := i
  ret := ret
  rs := [(17, 88), (Reg64.rdi.idx, 32), (Reg64.rsi.idx, 48), (18, 8)] ++ extra
  regs := [(.rsp, .ptr 0 8), (.rax, rax), (.rbx, .ptr 2 0), (.r14, .ptr 1 0),
    (.r15, .var Reg64.rdx.idx), (.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx),
    (.r13, .var Reg64.r13.idx)]
  words := keepW
  bounds := [alignFactAt 0 8 16]
  dirty := [(0, 0, 80)]
  born := (List.range extra.length).map (4 + ·)
  labels := [(gotLabel "malloc", 3)]
  ro := [3]

/-- After the call of `malloc`: RAX its result (ghost 20). -/
def post : Cut2 := mid 10 (.var 20) [] 45

/-- Past the test, RAX not `0`: the block, region 4 (48 bytes at ghost 20). -/
def got : Cut2 := mid 12 (.ptr 4 0) [(20, 48)]

def cuts : List Nat := [10, 12]

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wPost := run code (jumpTable code) cuts post.i post.S

sym_walk wGot := run code (jumpTable code) cuts got.i got.S

end

/-! ## The function's memory -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sm : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The function's outer memory: the runtime's at the entry, the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 80) a

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out σ0 S m0 a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The frame's base. -/
def base (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 80

/-- The regions of every cut: the frame, the result, the `Opening`, `malloc`'s GOT slot. -/
def frameRs (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(base m0, 88), (reg m0 .rdi, 32), (reg m0 .rsi, 48), (gotAddr "malloc", 8)]

omit [Host] in
theorem malloc_mem : "malloc" ∈ runtimeSyms := by decide

/-- A byte off the call stack that is data memory and not the runtime's is the function's. -/
theorem ent_obj (hS : 80 ≤ S) {a : BitVec 64} (hmap : (m0.dmem.get? a).isSome) (hown : ¬σ0.own a)
    (hoff : ¬scratchRet m0 S a) : Ent σ0 S m0 a :=
  ⟨hmap, fun h ↦ h.elim hown fun h ↦ hoff (by unfold scratchRet; unfold InRange at h ⊢; omega)⟩

/-- A frame byte is the function's and on the call stack. -/
theorem frame_byte (hpre : RtPre rt S σ0 m0) (hS : 80 ≤ S) {i : Nat} (hi : i < 88) :
    Ent σ0 S m0 (base m0 + BitVec.ofNat 64 i) ∧ scratchRet m0 S (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hb : (base m0).toNat = (rspOf m0).toNat - 80 := rsp_sub (by omega)
  have ht : (base m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 80 + i := by
    rw [toNat_add_ofNat _ _ (by omega), hb]
  obtain ⟨hm, ho⟩ := stack_ok hpre (a := base m0 + BitVec.ofNat 64 i) (by omega) (by omega)
  have hsr : scratchRet m0 S (base m0 + BitVec.ofNat 64 i) := by
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ht]
    omega
  refine ⟨⟨hm, fun h ↦ h.elim ho fun h ↦ ?_⟩, hsr⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ht] at h
  omega

/-- A range off the call stack is apart from the frame. -/
theorem apart_frame (hpre : RtPre rt S σ0 m0) (hS : 80 ≤ S) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hoff : ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) :
    Apart (base m0) 88 b n := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hb : (base m0).toNat = (rspOf m0).toNat - 80 := rsp_sub (by omega)
  by_contra h
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn h
  obtain ⟨j, hj, rfl⟩ := addr_of_range h3 h4
  obtain ⟨i, hi, he⟩ := addr_of_range (b := base m0) (n := 88) (a := b + BitVec.ofNat 64 j) h1 h2
  exact hoff j hj (he ▸ (frame_byte hpre hS hi).2)

/-- A range apart from the GOT slots is apart from `malloc`'s. -/
theorem apart_got {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n) (hg : GotApart a n)
    (hnwg : NoWrap (gotAddr "malloc") 8) : Apart a n (gotAddr "malloc") 8 := by
  unfold Apart
  unfold NoWrap at hnw hnwg
  by_contra h
  by_cases hle : a.toNat ≤ (gotAddr "malloc").toNat
  · apply hg "malloc" malloc_mem 0 (by decide)
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  · apply hg "malloc" malloc_mem (a.toNat - (gotAddr "malloc").toNat) (by omega)
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega

/-- **The regions of every cut** do not wrap, are the function's, and are pairwise apart. -/
theorem frame_facts (hpre : IntoPcsPre rt S σ0 m0) (hS : 80 ≤ S) :
    (∀ x ∈ frameRs m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (frameRs m0).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨hrt, -, -, hobj, hap, hgd, hgs⟩ := hpre
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, ⟨hslot, -, -⟩, hgoff⟩ := id hrt
  have hb : (base m0).toNat = (rspOf m0).toNat - 80 := rsp_sub (by omega)
  obtain ⟨hmd, hnwd, hod⟩ := hobj _ (List.mem_cons_self ..)
  obtain ⟨hms, hnws, hos⟩ := hobj _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨⟨hgm, -⟩, hnwg, hgo⟩ := hslot "malloc" malloc_mem
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by unfold NoWrap; omega, fun i hi ↦ (frame_byte hrt hS hi).1⟩,
      ⟨hnwd, fun i hi ↦ ent_obj hS (hmd i hi) (hod i hi).1 (hod i hi).2⟩,
      ⟨hnws, fun i hi ↦ ent_obj hS (hms i hi) (hos i hi).1 (hos i hi).2⟩,
      ⟨hnwg, fun i hi ↦ ent_obj hS (hgm i hi) (hgo i hi) (hgoff _ malloc_mem i hi)⟩⟩
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨apart_frame hrt hS (by decide) fun i hi ↦ (hod i hi).2,
        apart_frame hrt hS (by decide) fun i hi ↦ (hos i hi).2,
        apart_frame hrt hS (by decide) fun i hi ↦ hgoff _ malloc_mem i hi⟩,
      ⟨hap, apart_got (by decide) hnwd hgd hnwg⟩, apart_got (by decide) hnws hgs hnwg⟩

/-- The regions of an environment that are `frameRs`. -/
theorem regions_ent (hpre : IntoPcsPre rt S σ0 m0) (hS : 80 ≤ S) {rs : List (BitVec 64 × Nat)}
    (he : rs = frameRs m0) {r : Nat} {b : BitVec 64} {n : Nat} (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts hpre hS).1 _ (List.mem_of_getElem? h)

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 80 (gotLabs ["malloc"])

theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, 88), (g0 m0 5, 32), (g0 m0 4, 48), (g0 m0 18, 8)] = _
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h18, g0, entryG_low (by decide), entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m0 80 17, 88), (fixedG m0 80 Reg64.rdi.idx, 32), (fixedG m0 80 Reg64.rsi.idx, 48),
    _] = _
  rw [fixedG_reg, fixedG_reg]
  rfl

/-- **The regions of a cut past the entry** begin with `frameRs`. -/
theorem mid_regions {i : Nat} {rax : Sym} {extra : List (Nat × Nat)} {ret : Nat}
    {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 80 O H (mid i rax extra ret) P g st rel) :
    (mid i rax extra ret).regions g = frameRs m0 ++ extra.map fun p ↦ (g p.1, p.2) := by
  have h18 := hA.m.labels (gotLabel "malloc") 3 rfl
  have hb3 : ((mid i rax extra ret).envAt k g st.data).base 3 = g 18 :=
    Env.base_eq (env := (mid i rax extra ret).envAt k g st.data) (b := g 18) (n := 8) rfl
  rw [hb3] at h18
  have h17 : g 17 = base m0 := by unfold base; rw [← hA.fixed.base]; bv_omega
  show [(g 17, 88), (g 5, 32), (g 4, 48), (g 18, 8)] ++ extra.map (fun p ↦ (g p.1, p.2)) = _
  rw [h17, h18, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi,
    show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]
  rfl

/-- The 16-alignment of the frame's offset `8`. -/
theorem align_ok (hpre : IntoPcsPre rt S σ0 m0) (hS : 80 ≤ S) {env : Env} {n : Nat}
    (h0 : env.regions[0]? = some (base m0, n)) :
    ((alignFactAt 0 8 16).1.eval env).toNat < (alignFactAt 0 8 16).2 := by
  obtain ⟨⟨⟨hS0, hS1, -⟩, -⟩, -, hal, -⟩ := hpre
  have hb : (base m0).toNat = (rspOf m0).toNat - 80 := rsp_sub (by omega)
  show ((BinOp.apply .and .W64 ((Sym.ptr 0 8).eval env) (BitVec.ofNat 64 15))).toNat < 1
  rw [show (Sym.ptr 0 8).eval env = base m0 + BitVec.ofNat 64 8 from eval_ptr h0 8]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [toNat_add_ofNat _ _ (by omega), show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem entry_wf (hpre : IntoPcsPre rt S σ0 m0) (hS : 80 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := frame_facts hpre hS
  exact wfro_of (by rw [he]; exact fun x hx ↦ (h1 x hx).1)
    (by rw [he]; exact fun x hx i hi ↦ ((h1 x hx).2 i hi).1) (by rw [he]; exact h2)

/-- **The entry.** -/
theorem entry_at (hpre : IntoPcsPre rt S σ0 m0) (hS : 80 ≤ S) :
    At2 k m0 80 (Out σ0 S m0) NoH entry (fun _ d ↦ d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  At2.entry2b (rest := [(Reg64.rdi.idx, 32), (Reg64.rsi.idx, 48)]) (labs := gotLabs ["malloc"])
    (lw := gotWords 2 ["malloc"]) (ret := 10) (ro := gotRo 2 1) (bd := [alignFactAt 0 8 16])
    (entry_wf hpre hS)
    (fun w hw i hi ↦ by
      have := entryGot_words (fsz := 80) (rest := [(Reg64.rdi.idx, 32), (Reg64.rsi.idx, 48)])
        (syms := ["malloc"]) (ret := 10) (k := k) (m0 := m0)
        (fun _ hl _ hi ↦ (hpre.1.gotAt (by decide : ["malloc"].Sublist runtimeSyms) (areas := [])
          (fun _ h ↦ by cases h)).1.byte hl hi) w hw i hi
      exact this)
    (fun _ _ _ hr i hi ↦ (regions_ent hpre hS (entry_regions m0) hr).2 i hi |>.2)
    (fun q hq ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      exact align_ok hpre hS (env := entry.envAt k (g0 m0) m0) (n := 88)
        (by rw [show (entry.envAt k (g0 m0) m0).regions = frameRs m0 from entry_regions m0]; rfl))
    hpre.2.1

end

/-! ## Facts across the cuts -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sm : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The runtime at `σ1` in `d`: its invariant, its live blocks apart and mapped, its GOT slots, its
memory what it owned at the entry or what was not data memory then, the threads the entry's. -/
def RtAt (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ1 : RtState) (d : MachineData) :
    Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ GotSlots σ1 d.dmem ∧ (∀ a, σ1.own a → σ0.own a ∨ Unm m0 a) ∧
    SameThreads σ0 σ1

/-- After the call of `malloc`: RAX (ghost 20) `0` and the live blocks as they were, or a block of
48 bytes handed out, aligned as `malloc` aligns it, live. -/
def PostP (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧
    ((g 20 = 0 ∧ σ1.live = σ0.live) ∨
      (g 20 ≠ 0 ∧ Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 20) 48 ∧ MallocAligned 48 (g 20) ∧
        σ1.live = (g 20, 48) :: σ0.live))

/-- Past the test: the block. -/
def GotP (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ g 20 ≠ 0 ∧
    Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 20) 48 ∧ MallocAligned 48 (g 20) ∧
    σ1.live = (g 20, 48) :: σ0.live

/-- The function's return, its contract's. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ IntoPcsPost rt S σ0 m0 st.data

/-- A byte of the frame's first 80 is on the scratch stack. -/
theorem frame_scratch (hpre : RtPre rt S σ0 m0) (hS : 80 ≤ S) {i : Nat} (hi : i < 80) :
    scratch m0 S (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hb : (base m0).toNat = (rspOf m0).toNat - 80 := rsp_sub (by omega)
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb]
  omega

/-- A byte of a walk's frame range. -/
theorem inLim0 {env : Env} (h0 : env.regions[0]? = some (base m0, 88)) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 80)) = true) {a : BitVec 64}
    (h : InLim env L a) : ∃ i < 80, a = base m0 + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  obtain ⟨hr, hhi⟩ := hq'
  rw [hr, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := 80) (by omega) (by omega)
  exact ⟨i, hi, rfl⟩

/-- A byte the function owns is not the runtime's nor unmapped at the entry. -/
theorem not_ent {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a) (he : Ent σ0 S m0 a) : False := by
  rcases h with h | h
  · exact he.2 (.inl h)
  · have := he.1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this

/-- **A callee's stack**: entered with RSP 80 bytes below the entry's. -/
theorem rtpre_callee (hpre : RtPre rt S σ0 m0) (hS : Sm + 80 ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) (hk : Kept m0.dmem d.dmem) {σ1 : RtState}
    (h1 : RtAt rt σ0 m0 σ1 d) : RtPre rt Sm σ1 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, -, -, hoff⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hb : (base m0).toNat = (rspOf m0).toNat - 80 := rsp_sub (by omega)
  have h3 : (base m0 - BitVec.ofNat 64 Sm).toNat = (rspOf m0).toNat - 80 - Sm := by
    rw [rsp_sub (by omega), hb]
  have hin : ∀ a, scratchRet d Sm a → scratchRet m0 S a := fun a ha ↦ by
    unfold scratchRet at ha ⊢
    rw [hd, inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨⟨by rw [hd, hb]; omega, by rw [hd, hb]; omega, fun i hi ↦ ?_⟩, h1.1, h1.2.1,
    fun a ha ho ↦ ?_, h1.2.2.1, fun l hl i hi h ↦ hoff l hl i hi (hin _ h)⟩
  · have := hk _ (hmap (S - 80 - Sm + i) (by omega))
    have he : base m0 - BitVec.ofNat 64 Sm + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 80 - Sm + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · have hs := hin a ha
    unfold scratchRet at hs
    rw [inRange_iff (by omega), hlo] at hs
    obtain ⟨hm, hno⟩ := stack_ok hpre (a := a) (by omega) (by omega)
    rcases h1.2.2.2.1 a ho with h | h
    · exact hno h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hpre : RtPre rt S σ0 m0) (hS : Sm + 80 ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (ha : scratch d Sm a) : Out σ0 S m0 a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hb : (base m0).toNat = (rspOf m0).toNat - 80 := rsp_sub (by omega)
  unfold scratch at ha
  rw [hd, inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  refine .inr ?_
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- The number in 8 bytes holding a value's bytes is the value. -/
theorem wordOf_of_bytes {d : DataMem} {a v : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i)) : wordOf d a 8 = v.toNat :=
  (LibcWitness.wordAt_of_byteOf fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact h i hi).2

/-- **A word a leaf wrote**, as a number. -/
theorem wordOf_at [Kraken.Labels] {env : Env} {S' : SState} {m : MachineData} (hm : Match env S' m)
    {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : ∀ t < 8, findWrite r (off + t) S'.mem = some (v, t)) :
    wordOf m.dmem (b + BitVec.ofNat 64 off) 8 = (v.eval env).toNat :=
  wordOf_of_bytes fun t ht ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
    unfold memByte
    rw [hw t ht]

/-! ## The walks -/

/-- **The call of `malloc`**. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sm) (hS : Sm + 80 ≤ S)
    (hpre : IntoPcsPre rt S σ0 m0) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k m0 80 (Out σ0 S m0) NoH post (PostP rt σ0 S m0) g' st' (rtRel σ0.own)) ⟨m0, Host.addrOf k⟩ := by
  have hS80 : 80 ≤ S := by omega
  have hA : At2 k m0 80 (Out σ0 S m0) NoH entry (fun _ d ↦ d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩
      (rtRel σ0.own) := (entry_at (k := k) hpre hS80).toRel
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have h0 : (entry.envAt k (g0 m0) m0).regions[0]? = some (base m0, 88) := by rw [hreg]; rfl
  obtain ⟨hrt, hdf, -⟩ := id hpre
  obtain ⟨-, hinv0, hla0, -, hgs0, hoff⟩ := id hrt
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hrsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) (by heavy_decide),
      show (0 : Int) = ((0 : Nat) : Int) from rfl, eval_ptr h0 0]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by heavy_decide)
  have hW : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 80)] a → ∃ i < 80,
      a = base m0 + BitVec.ofNat 64 i := fun a h ↦ inLim0 h0 (by decide) h
  have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hinv0 fun a ha ↦
    hso1 a fun h ↦ by
      obtain ⟨i, hi, rfl⟩ := hW a h
      exact (frame_byte hrt hS80 (by omega)).1.2 (.inl ha)
  have hgs : GotSlots σ0 st1.data.dmem :=
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs0 hso1 fun l hl i hi h ↦ by
      obtain ⟨j, hj, he⟩ := hW _ h
      exact hoff l hl i hi (he ▸ (frame_byte hrt hS80 (by omega)).2)
  have hrt1 : RtAt rt σ0 m0 σ0 st1.data :=
    ⟨hinv, ProverX64V3Clmul.Runtime.LiveApart.of_kept hla0 hk1, hgs, fun _ h ↦ .inl h, rfl, rfl⟩
  have hPc := rtpre_callee hrt hS hrsp hk1 hrt1
  have hrdi : (reg st1.data .rdi).toNat = 48 := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi (.lit 48) (by heavy_decide)]
    rfl
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, by rw [hrdi]; decide, hm.df.trans hdf⟩ rfl (σ := [])
    (res := [(.rax, 20)]) (resM := []) (p := 4) (lim := [(0, 0, 80)]) (clim := []) (cp := [])
    (B := post) (H' := NoH) (P' := PostP rt σ0 S m0)
    (Rc := fun a ↦ σ0.own a ∨ scratch st1.data Sm a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by heavy_decide) ?_) fun st2 h ↦ ⟨_, h⟩
  rintro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  have hpost := hal.1
  have h17 : gC [] [(.rax, 20)] [] (entry.envAt k (g0 m0) m0) st2.data 17 = base m0 := by
    show (entry.envAt k (g0 m0) m0).vars 17 = _
    show g0 m0 17 = _
    rw [g0, entryG_low (by decide)]
    rfl
  refine ⟨CallEff.of_rt hpost hk1.toRel (fun a h ↦ .inl h) (fun a h ↦ .inl (.inl h))
      (fun a h ↦ .inl (scratch_out hrt hS hrsp h)) (fun a h ↦ h.elim)
      (fun r b n hr i hi ↦ hk1 _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi h ↦ ?_),
    (fun c hc ↦ by cases hc), fresh2_none (by decide : post.rs.length ≤ 4),
    (fun q hq ↦ by cases hq), fun q hq ↦ ?_,
    fun a h ↦ .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _)
      (by heavy_decide) (h.elim id False.elim)), ?_⟩
  · have he := (regions_ent hpre hS80 hreg hr).2 i hi
    rcases h with h | h | h
    · exact he.2 (.inl h)
    · exact he.2 (scratch_out hrt hS hrsp h)
    · exact h.elim
  · simp only [post, mid, List.mem_singleton] at hq
    subst hq
    exact align_ok hpre hS80 (n := 88)
      (by show some (gC [] [(.rax, 20)] [] (entry.envAt k (g0 m0) m0) st2.data 17, 88) = _; rw [h17])
  · refine ⟨hdf2, σ1, ⟨hpost.2.1, hpost.2.2.1, hpost.got, fun a ha ↦ ?_, hpost.threads⟩, ?_⟩
    · rcases hpost.2.2.2.2.1 a ha with h | h | h
      · exact .inl h
      · exact .inr (unm_of_kept hk1 h)
      · exact h.elim
    · show (reg st2.data .rax = 0 ∧ _) ∨ (reg st2.data .rax ≠ 0 ∧
        Handed S σ0 σ1 (fun _ ↦ False) m0 st2.data (reg st2.data .rax) 48 ∧
        MallocAligned 48 (reg st2.data .rax) ∧ σ1.live = (reg st2.data .rax, 48) :: σ0.live)
      rcases hal.2 with ⟨h0', hlv⟩ | ⟨h0', hH, hal', hlv⟩
      · exact .inl ⟨h0', hlv⟩
      · rw [hrdi] at hH hal' hlv
        refine .inr ⟨h0', ⟨hH.1, hH.2.1, fun i hi ↦ ?_⟩, hal', hlv⟩
        obtain ⟨h1, h2, -⟩ := hH.2.2 i hi
        have h1' : σ0.own (reg st2.data .rax + BitVec.ofNat 64 i) ∨
            Unm m0 (reg st2.data .rax + BitVec.ofNat 64 i) := by
          rcases h1 with h | h | h
          · exact .inl h
          · exact .inr (unm_of_kept hk1 h)
          · exact h.elim
        refine ⟨h1'.elim .inl fun h ↦ .inr (.inl h), h2, fun hs ↦ ?_⟩
        obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
        unfold scratchRet at hs
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
        obtain ⟨hm', ho'⟩ := stack_ok hrt (a := reg st2.data .rax + BitVec.ofNat 64 i)
          (by omega) (by omega)
        rcases h1' with h | h
        · exact ho' h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sm : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The cuts' ghosts across an edge without a substitution. -/
theorem gOf_nil {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} :
    gOf [] (c.envAt k g d) = g := rfl

/-- **The test of `malloc`'s result**: `0` stops at `handle_alloc_error`, else the block. -/
theorem post_step (hp : Placed code k) (hpre : IntoPcsPre rt S σ0 m0) (hS : 80 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S m0) NoH post (PostP rt σ0 S m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k m0 80 (Out σ0 S m0) NoH got (GotP rt σ0 S m0) g' st' (rtRel σ0.own)) ∨ AtAllocFailure st')
      st := by
  have hreg : (post.envAt k g st.data).regions = frameRs m0 := by
    have := mid_regions (k := k) (i := 10) (rax := .var 20) (extra := []) (ret := 45) hA
    rw [List.map_nil, List.append_nil] at this
    exact this
  obtain ⟨hdf, σ1, hrt1, hcase⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPost ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- `0`: `handle_alloc_error`
    rintro st' ⟨-, -, hpc⟩
    exact .done _ (.inr ⟨_, by simp [allocFailureEntries], hpc.1⟩)
  · -- the block
    rintro st' ⟨hm, hc, hpc⟩
    have hz : (ProverAsm.Runtime.X64.FinishGrow.cZero (.var 20)).eval (post.envAt k g st.data) =
        false := hc.1
    have h20 : g 20 ≠ 0 :=
      of_decide_eq_false (ProverAsm.Runtime.X64.FinishGrow.cZero_spec hz).symm
    obtain ⟨-, hH, hal, hlv⟩ := hcase.resolve_left fun h ↦ h20 h.1
    have hmem : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (by heavy_decide)
    have hk : Kept st.data.dmem st'.data.dmem := by rw [hmem]; exact fun _ h ↦ h
    have hgot' : got.regions g = frameRs m0 ++ [(g 20, 48)] := by
      show [(g 17, 88), (g 5, 32), (g 4, 48), (g 18, 8), (g 20, 48)] = _
      have := hreg
      simp only [show (post.envAt k g st.data).regions = post.regions g from rfl] at this
      show [(g 17, 88), (g 5, 32), (g 4, 48), (g 18, 8)] ++ [(g 20, 48)] = _
      rw [show [(g 17, 88), (g 5, 32), (g 4, 48), (g 18, 8)] = post.regions g from rfl, this]
    obtain ⟨hff, -⟩ := frame_facts hpre hS
    refine .done _ (.inl ⟨_, hA.next (B := got) hm hpc (σ := []) (p := 4) (lim := [])
      (by heavy_decide) ?_ (fun q hq ↦ by cases hq) (fun q hq ↦ ?_)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by heavy_decide)
        (h.elim id False.elim))) ?_⟩)
    · rw [gOf_nil]
      refine fresh2_rt (Rel := σ0.own) (σ := σ0) (σ' := σ1) (d1 := m0) (d2 := st'.data) (S := S)
        (by rfl) (by decide) (Kept.refl _).toRel (fun a h ↦ .inl h) (fun a h ↦ .inl (.inl h))
        (b := g 20) (n := 48) (by rw [hgot']; rfl) (by decide)
        ⟨fun i hi ↦ hk _ (hH.1 i hi), hH.2.1, hH.2.2⟩ fun r2 b2 n2 hne hb2 ↦ ?_
      rw [hgot'] at hb2
      have hr2 : r2 < 4 := by
        rcases Nat.lt_or_ge r2 4 with h | h
        · exact h
        · rcases Nat.lt_or_ge r2 5 with h' | h'
          · exact absurd (by omega : r2 = 4) hne
          · rw [List.getElem?_eq_none (by simp [frameRs]; omega)] at hb2; cases hb2
      rw [List.getElem?_append_left (by simp [frameRs]; omega)] at hb2
      obtain ⟨-, hent⟩ := hff _ (List.mem_of_getElem? hb2)
      have hn2 : 0 < n2 := by
        simp only [frameRs] at hb2
        interval_cases r2 <;> simp at hb2 <;> omega
      exact ⟨hn2, fun i hi ↦ (hent i hi).1, fun i hi ↦ fun h ↦ (hent i hi).2 (.inl h)⟩
    · simp only [got, mid, List.mem_singleton] at hq
      subst hq
      exact align_ok hpre hS (n := 88) (by rw [gOf_nil]; show (got.regions g)[0]? = _; rw [hgot']; rfl)
    · rw [gOf_nil]
      exact ⟨hm.df.trans hdf, σ1, ⟨by rw [hmem]; exact hrt1.1, by rw [hmem]; exact hrt1.2.1,
        by rw [hmem]; exact hrt1.2.2.1, hrt1.2.2.2⟩, h20,
        ⟨fun i hi ↦ hk _ (hH.1 i hi), hH.2.1, hH.2.2⟩, hal, hlv⟩

/-- The block's writes: each 8-byte word `j` of the block holds the `Opening`'s word `j`. -/
def blockOk (S' : SState) : Bool :=
  (List.range 48).all fun t ↦ findWrite 4 t S'.mem == some (.load 2 (8 * (t / 8)) 8, t % 8)

/-- **The return**: the result `(1, block, 1, offset)`, the block the `Opening`'s bytes. -/
theorem got_step (hp : Placed code k) (hpre : IntoPcsPre rt S σ0 m0) (hS : 80 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S m0) NoH got (GotP rt σ0 S m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hgot : (got.envAt k g st.data).regions = frameRs m0 ++ [(g 20, 48)] := mid_regions hA
  have hb0 : (got.envAt k g st.data).regions[0]? = some (base m0, 88) := by rw [hgot]; rfl
  have hb1 : (got.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 32) := by rw [hgot]; rfl
  have hb2 : (got.envAt k g st.data).regions[2]? = some (reg m0 .rsi, 48) := by rw [hgot]; rfl
  have hb4 : (got.envAt k g st.data).regions[4]? = some (g 20, 48) := by rw [hgot]; rfl
  obtain ⟨hdf, σ1, ⟨hinv1, hla1, hgs1, hown1, hth1⟩, h20, hH, hal, hlv⟩ := hA.p
  obtain ⟨hrt, -, -, hobj, -, hgd, -⟩ := id hpre
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, -, hgoff⟩ := id hrt
  obtain ⟨hmd, hnwd, hod⟩ := hobj _ (List.mem_cons_self ..)
  obtain ⟨hms, hnws, hos⟩ := hobj _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hbl : (g 20, 48) ∈ σ1.live := by rw [hlv]; exact List.mem_cons_self ..
  replace hnwd : NoWrap (reg m0 .rdi) 32 := hnwd
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wGot ⟨trivial, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st' ⟨hm, -, hpc⟩
  have hw : writesWithin wGot.S0 [(0, 0, 80), (1, 0, 32), (4, 0, 48)] = true := by heavy_decide
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc
    (lim := [(0, 0, 80), (1, 0, 32), (4, 0, 48)]) (by heavy_decide)
  have hso := hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  -- A byte the walk wrote: the frame's, the result's or the block's.
  have hcases : ∀ a, InLim (got.envAt k g st.data)
      (got.dirty ++ [(0, 0, 80), (1, 0, 32), (4, 0, 48)]) a →
      (∃ i < 80, a = base m0 + BitVec.ofNat 64 i) ∨ InRange (reg m0 .rdi) 32 a ∨
        ∃ i < 48, a = g 20 + BitVec.ofNat 64 i := fun a h ↦ by
    obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := h
    simp only [got, mid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl (addr_of_range (b := base m0) (a := a) (n := 80) (by simpa using hlo)
        (by simpa using hhi))
    · rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl (addr_of_range (b := base m0) (a := a) (n := 80) (by simpa using hlo)
        (by simpa using hhi))
    · rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr (.inl ?_)
      unfold NoWrap at hnwd
      rw [inRange_iff hnwd]
      dsimp only at hlo hhi
      omega
    · rw [hb4, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (.inr (addr_of_range (b := g 20) (a := a) (n := 48) (by simpa using hlo)
        (by simpa using hhi)))
  have hlimw : ∀ a, InLim (got.envAt k g st.data) [(0, 0, 80), (1, 0, 32), (4, 0, 48)] a →
      InLim (got.envAt k g st.data) (got.dirty ++ [(0, 0, 80), (1, 0, 32), (4, 0, 48)]) a :=
    fun a h ↦ inLim_append.mpr (.inr h)
  -- None of them is the runtime's at `σ1`, nor a GOT slot's.
  have hnot : ∀ a, (∃ i < 80, a = base m0 + BitVec.ofNat 64 i) ∨ InRange (reg m0 .rdi) 32 a ∨
      (∃ i < 48, a = g 20 + BitVec.ofNat 64 i) →
      ¬σ1.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i := by
    intro a h
    rcases h with ⟨i, hi, rfl⟩ | h | ⟨i, hi, rfl⟩
    · obtain ⟨he, hsr⟩ := frame_byte hrt hS (i := i) (by omega)
      exact ⟨fun ho ↦ not_ent (hown1 _ ho) he, fun l hl j hj heq ↦ hgoff l hl j hj (heq ▸ hsr)⟩
    · unfold NoWrap at hnwd
      have h' := (inRange_iff hnwd).mp h
      obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
      exact ⟨fun ho ↦ not_ent (hown1 _ ho) (ent_obj hS (hmd i hi) (hod i hi).1 (hod i hi).2),
        fun l hl j hj heq ↦ hgd l hl j hj (heq ▸ h)⟩
    · refine ⟨(hH.2.2 i hi).2.1, fun l hl j hj heq ↦ hgs1.2.1 _ hbl l hl j hj ?_⟩
      rw [← heq, inRange_iff hH.2.1, toNat_add_ofNat _ _ (by have := hH.2.1; unfold NoWrap at this; omega)]
      omega
  have hrt' : rt.Inv σ1 st'.data.dmem := rt.inv_frame σ1 _ _ hinv1 fun a ha ↦
    hso a fun h ↦ (hnot a (hcases a (hlimw a h))).1 ha
  have hgs' : GotSlots σ1 st'.data.dmem :=
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs1 hso fun l hl i hi h ↦
      (hnot _ (hcases _ (hlimw _ h))).2 l hl i hi rfl
  have hpost : RtPost rt S σ0 σ1 (InRange (reg m0 .rdi) 32) m0 st'.data := by
    refine ⟨rtPost_saved h3 fun _ h ↦ h, hrt', ProverX64V3Clmul.Runtime.LiveApart.of_kept hla1 hk,
      h4.mono fun a h ↦ ?_, fun a ha ↦ ?_, hgs', hth1⟩
    · rcases h with h | h | h | h
      · rcases hcases a h with ⟨i, hi, rfl⟩ | h | ⟨i, hi, rfl⟩
        · exact .inr (.inl (frame_scratch hrt hS hi))
        · exact .inr (.inr (.inl h))
        · rcases (hH.2.2 i hi).1 with h | h | h
          · exact .inl h
          · exact .inr (.inr (.inr h))
          · exact h.elim
      · exact h.elim
      · rcases h with h | h
        · exact .inl h
        · refine .inr (.inl ?_)
          unfold scratch
          unfold InRange at h ⊢
          omega
      · exact .inr (.inr (.inr h))
    · rcases hown1 a ha with h | h
      · exact .inl h
      · exact .inr (.inl h)
  -- The result's words.
  have hres : ∀ j < 4, ∀ v : Sym, (∀ t < 8, findWrite 1 (8 * j + t) wGot.S0.mem = some (v, t)) →
      fieldOf st'.data.dmem (reg m0 .rdi) j = (v.eval (got.envAt k g st.data)).toNat :=
    fun j hj v hv ↦ wordOf_at hm hb1 (by omega) hv
  have hblock : blockOk wGot.S0 = true := by heavy_decide
  refine .done _ ⟨h1, h2, σ1, g 20, ⟨hpost, fun a ha ↦ hown1 a ha⟩, fun i hi ho ↦ ?_,
    hm.df.trans hdf, ⟨fun i hi ↦ hk _ (hH.1 i hi), hH.2.1, hH.2.2⟩, h20,
    hal 4 (by decide) (by decide), hlv, fun t ht ↦ ?_,
    hres 0 (by decide) (.lit 1) (by heavy_decide), ?_, hres 2 (by decide) (.lit 1) (by heavy_decide),
    ?_⟩
  · rcases hown1 _ ho with h | h
    · exact (hod i hi).1 h
    · have := hmd i hi; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  · -- the block's byte `t`: the `Opening`'s
    have ht' : t < 48 := by simpa [NativeRustcX64.bytesOf] using ht
    have hft := List.all_eq_true.mp hblock t (List.mem_range.mpr ht')
    rw [beq_iff_eq] at hft
    rw [hm.mem 4 (g 20) 48 hb4 t ht']
    unfold memByte
    rw [hft]
    simp only [Sym.eval]
    rw [byteOf_load (Nat.mod_lt _ (by decide)) (le_refl _), Env.base_eq hb2,
      show 8 * (t / 8) + t % 8 = t by omega]
    -- the `Opening`'s bytes are the entry's at the cut
    have hsame : st.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 t) =
        m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 t) := by
      refine hA.frame _ fun h ↦ ?_
      have he := ent_obj hS (hms t ht') (hos t ht').1 (hos t ht').2
      rcases h with h | h | h | h
      · obtain ⟨i, hi, he'⟩ := inLim0 hb0 (by decide) h
        exact (hos t ht').2 (he' ▸ (frame_byte hrt hS (i := i) (by omega)).2)
      · exact h
      · exact he.2 h
      · exact not_ent (.inr h) he
    show some _ = some ((NativeRustcX64.bytesOf m0.dmem (reg m0 .rsi) 48)[t]'ht)
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [show (got.envAt k g st.data).mem0 = st.data.dmem from rfl, hsame]
  · rw [hres 1 (by decide) (.ptr 4 0) (by heavy_decide),
      show ((0 : Int)) = ((0 : Nat) : Int) from rfl, eval_ptr hb4 0, BitVec.add_zero]
  · rw [hres 3 (by decide) (.var Reg64.rdx.idx) (by heavy_decide)]
    exact congrArg BitVec.toNat (hA.fixed.regs .rdx)

end

/-- **`Opening::into_pcs_claims` meets `IntoPcsSpec`**, from `malloc`'s contract with `Sm`
bytes of stack, `Sm + 80 ≤ S` (the three pushes, the 48 bytes and the return address of the call
of `malloc`). -/
public theorem into_pcs_spec [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sm : Nat}
    (hmal : MallocSpec rt Sm) (hS : Sm + 80 ≤ S) : IntoPcsSpec rt S := by
  intro σ0 m0 hpre
  rw [show Kraken.label! intoPcsLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step hp hmal hS hpre) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bind (post_step hp hpre (by omega) hA) fun st h ↦ ?_
  rcases h with ⟨g, hA⟩ | h
  · exact Eventually.mono (got_step hp hpre (by omega) hA) fun _ h ↦ .inl h
  · exact .done _ (.inr h)

#guard_axioms into_pcs_spec

end ProverX64V3Clmul.KeccakGkr.IntoPcs
