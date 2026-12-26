module

public import ProverAsm.Runtime.RtTail
public import ProverAsm.Runtime.X64.FinishGrow
public meta import ProverAsm.Runtime.X64.FinishGrow
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir
public import Elf.X64.Sym.Cfg.RtKeep
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir

/-!
# `finish_grow` of `fiat_shamir_prover`, by its cuts

`RawVecInner::finish_grow(out, cap, ptr, new_cap)` (RDI, RSI, RDX, RCX) of the `fiat_shamir_prover`
crate, for bytes: a new capacity of `2^63` or more writes the error `1` at `out`; else it regrows the
block with `realloc` (`cap ≠ 0`) or takes one from `malloc`, and writes `0` and the block, or `1`
when the allocator fails. The memory lemmas are `FinishGrow.lean`'s with a frame of 32 bytes.
-/

namespace ProverAsm.Runtime.X64.FinishGrowFs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.FinishGrowFiatShamir

set_option Elab.async false

public section

@[expose] public section

def entry : Cut2 := Cut2.entryGot 32 [(5, 24)] ["malloc", "realloc"] 18

def frameWords : List Write :=
  [⟨0, 32, 8, .var 16⟩, ⟨0, 24, 8, .var 15⟩, ⟨0, 16, 8, .var 14⟩, ⟨0, 8, 8, .var 1⟩]

def slotWords : List Write := [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "realloc"⟩]

def mid (i ret : Nat) (rax : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := [(17, 40), (5, 24), (18, 8), (19, 8)]
  regs := ([(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 2), (.r15, .lit 1), (.rbp, .var 7),
    (.r12, .var 12), (.r13, .var 13)] : List (Reg64 × Sym)) ++ rax
  words := frameWords ++ slotWords
  dirty := [(0, 0, 32)]
  labels := [(gotLabel "malloc", 2), (gotLabel "realloc", 3)]
  ret := ret
  ro := [2, 3]

def mal : Cut2 := mid 25 28 []
def postR : Cut2 := mid 18 0 [(.rax, .var 20)]
def postM : Cut2 := mid 28 0 [(.rax, .var 20)]

sym_walk wEntry := run code (jumpTable code) [25] entry.i entry.S
sym_walk wMal := run code (jumpTable code) [] mal.i mal.S
sym_walk wPostR := run code (jumpTable code) [] postR.i postR.S
sym_walk wPostM := run code (jumpTable code) [] postM.i postM.S

end

/-! ## The contract -/

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.FinishGrow (hdr old nbOf NoH rsp_sub add_ofNat_sub inRange_nat toNat_off
  unm_of_kept wfro_of word_at rtpost_mono old_of_ne old_of_eq bytesOf_congr cZero cZero_spec
  fgGot_sub)

@[expose] public section

/-- `finish_grow`'s symbol in `fiat_shamir_prover`. -/
def fgSym : Label :=
  "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul"

/-- `finish_grow`'s precondition, for elements of `size` bytes, the runtime at `σ` and `S` bytes of
stack: DF clear; a new block of at least one byte; the old block live; `out`'s 24 bytes data
memory, not wrapping, apart from the stack, not the runtime's and apart from its GOT slots; the old
block apart from the stack and `out`. The GOT slots of `malloc` and `realloc` are `RtPre`'s. -/
def FgPreFs [Kraken.Labels] (rt : Runtime) (S size : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let out := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ 0 < nbOf size m ∧ BlocksLive σ m.dmem (old size m) ∧
    Mapped m.dmem out 24 ∧ NoWrap out 24 ∧ Apart out 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    (∀ i < 24, ¬σ.own (out + BitVec.ofNat 64 i)) ∧
    (∀ r ∈ old size m, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ Apart r.1 r.2 out 24) ∧
    GotApart out 24

/-- `finish_grow`'s postcondition: as `FinishGrow.FgPostAl`, the block below `2^63` bytes and of no
alignment. -/
def FgPostFs [Kraken.Labels] (rt : Runtime) (S size : Nat) (σ : RtState) (m m' : MachineData) :
    Prop :=
  let out := reg m .rdi; let n := nbOf size m; let q := word m'.dmem (out + 8#64)
  m'.df = false ∧ ∃ σ', RtPostRel rt S σ σ' (fun a ↦ InRange out 24 a ∨ InRegions (old size m) a)
      (InRegions (old size m)) m m' ∧
    (∀ a, σ'.own a → σ.own a ∨ (m.dmem.get? a).isNone ∨ InRegions (old size m) a) ∧
    ((word m'.dmem out = 1#64 ∧ σ'.live = σ.live ∧ HoleKept m m') ∨
      (word m'.dmem out = 0#64 ∧ n < 2 ^ 63 ∧ q ≠ 0 ∧
        Handed S σ σ' (InRegions (old size m)) m m' q n ∧
        BytesAt m'.dmem q (bytesOf m.dmem (hdr m).ptr (min (size * (hdr m).cap.toNat) n)) ∧
        σ'.live = (q, n) :: (old size m).foldl List.erase σ.live ∧ HoleKept m m'))

/-- **`finish_grow`'s contract**, for every runtime state. -/
def FgSpecFs [Host] (rt : Runtime) (S size : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! fgSym) (FgPreFs rt S size σ) (FgPostFs rt S size σ)

/-- The new capacity is below `2^63` (`test rcx, rcx; jns`). -/
def cPos : SBool := .not (.msb .W64 (.bin .and .W64 (.var 2) (.var 2)))

end

theorem cPos_spec [Kraken.Labels] {env : Env} (h : cPos.eval env = true) :
    (env.vars 2).toNat < 2 ^ 63 := by
  simp only [cPos, SBool.eval, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    BitVec.and_self, BitVec.msb_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not] at h
  omega

/-! ## The function's memory -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr size : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The function's outer memory: the runtime's at the entry, the stack below the frame, the old
block. -/
def Out (σ0 : RtState) (S size : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 32) a ∨ InRegions (old size m0) a

/-- What the function's calls may release: the runtime's memory at the entry, the old block. -/
def Rls (σ0 : RtState) (size : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRegions (old size m0) a

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (σ0 : RtState) (S size : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out σ0 S size m0 a


/-- The regions of every cut: the frame, `out`, the GOT slots of `malloc` and `realloc`. -/
def frameRs (m0 : MachineData) : List Region :=
  [(rspOf m0 - BitVec.ofNat 64 32, 40), (reg m0 .rdi, 24), (gotAddr "malloc", 8),
    (gotAddr "realloc", 8)]

/-- The old block does not wrap. -/
theorem old_noWrap (hpre : FgPreFs rt S size σ0 m0) {r : Region} (hr : r ∈ old size m0) :
    NoWrap r.1 r.2 := (hpre.2.2.2.1 r hr).2.2

/-- **The GOT slots of `malloc` and `realloc`** (`RtPre.gotAt`), as `FinishGrow.got`. -/
theorem got (hpre : FgPreFs rt S size σ0 m0) :
    (GotAt m0 S [(reg m0 .rdi, 24)] ["malloc", "realloc"] ∧
      ∀ l ∈ ["malloc", "realloc"], ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i)) ∧
    ∀ l ∈ runtimeSyms, ∀ i < 8, ∀ r ∈ old size m0, ¬InRange r.1 r.2 (gotAddr l + BitVec.ofNat 64 i) :=
  ⟨hpre.2.1.gotAt fgGot_sub fun x hx => by
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨hpre.2.2.2.2.2.1, Nat.succ_pos 23, hpre.2.2.2.2.2.2.2.2.2⟩,
    fun l hl i hi r hr => hpre.2.1.2.2.2.2.1.2.1 r (hpre.2.2.2.1 r hr).1 l hl i hi⟩

/-- **A byte is the function's** when it is data memory, not the runtime's, not in the stack
below the frame and not in the old block. -/
theorem ent_of (hpre : FgPreFs rt S size σ0 m0) {a : BitVec 64} (hmap : (m0.dmem.get? a).isSome)
    (hown : ¬σ0.own a)
    (hst : ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 32))
    (hold : ∀ r ∈ old size m0, ¬(r.1.toNat ≤ a.toNat ∧ a.toNat < r.1.toNat + r.2)) :
    Ent σ0 S size m0 a := by
  have hS0 := hpre.2.1.1.1
  refine ⟨hmap, fun h => h.elim hown fun h => h.elim (fun hb => hst ?_) fun ⟨r, hr, hin⟩ => ?_⟩
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hb
    omega
  · exact hold r hr ((inRange_nat (old_noWrap hpre hr)).mp hin)

/-- An address of the stack and the return address is apart from the old block. -/
theorem stack_not_old (hpre : FgPreFs rt S size σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    ∀ r ∈ old size m0, ¬(r.1.toNat ≤ a.toNat ∧ a.toNat < r.1.toNat + r.2) := by
  intro r hr ha
  have hap := (hpre.2.2.2.2.2.2.2.2.1 r hr).1
  unfold Apart at hap
  rw [rsp_sub hpre.2.1.1.1] at hap
  omega

/-- The stack's bytes, the return address's included, are data memory and not the runtime's. -/
theorem stack_ok (hpre : FgPreFs rt S size σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩ := hpre.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_⟩
  unfold scratchRet InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **The regions of the cuts are the function's**, do not wrap and are pairwise apart. -/
theorem frame_facts (hpre : FgPreFs rt S size σ0 m0) (hS : 32 ≤ S) :
    (∀ x ∈ frameRs m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent σ0 S size m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (frameRs m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, -, -, hmo, hnwo, hapo, hono, -⟩ := id hpre
  obtain ⟨⟨hgot, hgown⟩, hgold⟩ := got hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hlo32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  obtain ⟨hbm, hnwm, hapm, harm⟩ := hgot.1 "malloc" (by simp)
  obtain ⟨hbr, hnwr, hapr, harr⟩ := hgot.1 "realloc" (by simp)
  have hmr := hgot.2
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, List.Pairwise.nil, and_true] at hmr
  have hom := harm (reg m0 .rdi, 24) (by simp)
  have hor := harr (reg m0 .rdi, 24) (by simp)
  unfold Apart at hapo hapm hapr hom hor hmr
  unfold NoWrap at hnwo hnwm hnwr
  rw [hlo] at hapo hapm hapr
  simp only at hom hor
  -- each region's bytes
  have hslot : ∀ l ∈ ["malloc", "realloc"], ∀ i < 8,
      Ent σ0 S size m0 (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl i hi
    obtain ⟨-, hnw, hap, -⟩ := hgot.1 l hl
    have ht := toNat_off hnw hi
    unfold Apart at hap
    rw [hlo] at hap
    refine ent_of hpre (GotAt.mapped hgot hl i hi) (hgown l hl i hi) (by omega) fun r hr hin =>
      hgold l (fgGot_sub.subset hl) i hi r hr ((inRange_nat (old_noWrap hpre hr)).mpr hin)
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hlo32]; omega, fun i hi => ?_⟩, ⟨hnwo, fun i hi => ?_⟩,
      ⟨hnwm, hslot "malloc" (by simp)⟩, ⟨hnwr, hslot "realloc" (by simp)⟩⟩
    · have ht : (rspOf m0 - BitVec.ofNat 64 32 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 32 + i := by
        rw [toNat_add_ofNat _ _ (by omega), hlo32]
      obtain ⟨hm, ho⟩ := stack_ok hpre (a := rspOf m0 - BitVec.ofNat 64 32 + BitVec.ofNat 64 i)
        (by omega) (by omega)
      exact ent_of hpre hm ho (by omega) (stack_not_old hpre (by omega) (by omega))
    · have ht := toNat_off hnwo hi
      refine ent_of hpre (hmo i hi) (hono i hi) (by omega) fun r hr hin => ?_
      have := (hpre.2.2.2.2.2.2.2.2.1 r hr).2
      unfold Apart at this
      omega
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Apart, List.Pairwise.nil, and_true, false_implies,
      implies_true]
    rw [hlo32]
    have := Nat.sub_add_cancel hS0
    have := Nat.sub_add_cancel (show 32 ≤ (rspOf m0).toNat by omega)
    omega

/-! ## The cuts' regions -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 32 (gotLabs ["malloc", "realloc"])

/-- The entry's regions are `frameRs`. -/
theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, 40), (g0 m0 5, 24), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  have h19 : g0 m0 19 = gotAddr "realloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h18, h19, g0, entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m0 32 17, 40), (fixedG m0 32 Reg64.rdi.idx, 24), _, _] = _
  rw [fixedG_reg]
  rfl

/-- **The regions of a cut inside the function** are `frameRs`: the frame and `out` at the ghosts
the entry fixed, the slots at their labels. -/
theorem mid_regions {i ret : Nat} {rax : List (Reg64 × Sym)} {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 32 O H (mid i ret rax) P g st rel) :
    (mid i ret rax).regions g = frameRs m0 := by
  have h18 := hA.m.labels (gotLabel "malloc") 2 rfl
  have h19 := hA.m.labels (gotLabel "realloc") 3 rfl
  have hb2 : ((mid i ret rax).envAt k g st.data).base 2 = g 18 :=
    Env.base_eq (env := (mid i ret rax).envAt k g st.data) (b := g 18) (n := 8) rfl
  have hb3 : ((mid i ret rax).envAt k g st.data).base 3 = g 19 :=
    Env.base_eq (env := (mid i ret rax).envAt k g st.data) (b := g 19) (n := 8) rfl
  rw [hb2] at h18
  rw [hb3] at h19
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 32 := by rw [← hA.fixed.base]; bv_omega
  show [(g 17, 40), (g 5, 24), (g 18, 8), (g 19, 8)] = _
  rw [h17, h18, h19, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  rfl

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (hpre : FgPreFs rt S size σ0 m0) (hS : 32 ≤ S) {rs : List Region}
    (he : rs = frameRs m0) {r : Nat} {b : BitVec 64} {n : Nat} (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S size m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts hpre hS).1 _ (List.mem_of_getElem? h)

/-- The entry is well formed. -/
theorem entry_wf (hpre : FgPreFs rt S size σ0 m0) (hS : 32 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := frame_facts hpre hS
  exact wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
    (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2)

/-- **The entry.** -/
theorem entry_at (hpre : FgPreFs rt S size σ0 m0) (hS : 32 ≤ S) :
    At2 k m0 32 (Out σ0 S size m0) NoH entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (rest := [(5, 24)]) (labs := gotLabs ["malloc", "realloc"])
    (lw := gotWords 1 ["malloc", "realloc"]) (ret := 18) (ro := gotRo 1 2) (entry_wf hpre hS)
    (entryGot_words (rest := [(5, 24)]) (syms := ["malloc", "realloc"]) (ret := 18) (k := k)
      (fun _ hl _ hi => (got hpre).1.1.byte hl hi))
    (fun _ _ _ hr i hi => (regions_ent hpre hS (entry_regions m0) hr).2 i hi |>.2) hpre.1

/-! ## Facts across the cuts -/

/-- The runtime at `σ1` in `d`: its invariant, its live blocks apart from its memory, which is
what it owned at the entry, was not data memory then or is the old block. -/
def RtAt (rt : Runtime) (σ0 : RtState) (size : Nat) (m0 : MachineData) (σ1 : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ RtTail σ0 σ1 m0.dmem d.dmem ∧
    ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a ∨ InRegions (old size m0) a

/-- Before `malloc`: the capacity is `0`, the size below `2^63`, the runtime's memory and the hole
as at the entry. -/
def MalP (rt : Runtime) (σ0 : RtState) (size : Nat) (m0 : MachineData)
    (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ reg m0 .rsi = 0 ∧ nbOf size m0 < 2 ^ 63 ∧ rt.Inv σ0 d.dmem ∧ GotSlots σ0 d.dmem ∧
    HoleKept m0 d

/-- After the allocator: the hole as at the entry; RAX (ghost 20) null and the live blocks
unchanged, or the new block. -/
def PostP (rt : Runtime) (σ0 : RtState) (S size : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ nbOf size m0 < 2 ^ 63 ∧ HoleKept m0 d ∧ ∃ σ1, RtAt rt σ0 size m0 σ1 d ∧
    ((g 20 = 0 ∧ σ1.live = σ0.live) ∨
      (g 20 ≠ 0 ∧ Handed S σ0 σ1 (InRegions (old size m0)) m0 d (g 20) (nbOf size m0) ∧
      BytesAt d.dmem (g 20)
        (bytesOf m0.dmem (hdr m0).ptr (min (size * (hdr m0).cap.toNat) (nbOf size m0))) ∧
      σ1.live = (g 20, nbOf size m0) :: (old size m0).foldl List.erase σ0.live))

/-- A byte the runtime owned, that was not data memory or that is the old block is not on the
stack. -/
theorem not_stack (hpre : FgPreFs rt S size σ0 m0) {a : BitVec 64}
    (h : σ0.own a ∨ Unm m0 a ∨ InRegions (old size m0) a)
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : False := by
  obtain ⟨hm, ho⟩ := stack_ok hpre h1 h2
  rcases h with h | h | ⟨r, hr, hin⟩
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact stack_not_old hpre h1 h2 r hr ((inRange_nat (old_noWrap hpre hr)).mp hin)

omit [Host] in
/-- Such a byte is not the function's. -/
theorem not_ent {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a ∨ InRegions (old size m0) a)
    (he : Ent σ0 S size m0 a) : False := by
  rcases h with h | h | h
  · exact he.2 (.inl h)
  · have := he.1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  · exact he.2 (.inr (.inr h))

/-- **A callee's stack**: entered with RSP 32 bytes below the entry's, its `Sr` bytes and return
address are the function's outer stack and frame. -/
theorem rtpre_callee (hpre : FgPreFs rt S size σ0 m0) (hS : Sr + 32 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 32) (hk : Kept m0.dmem d.dmem)
    (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) : RtPre rt Sr σ0 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, hla, -, -, hoff⟩ := hpre.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  have hin : ∀ a, scratchRet d Sr a → scratchRet m0 S a := fun a ha => by
    unfold scratchRet at ha ⊢
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 32 - BitVec.ofNat 64 Sr).toNat =
        (rspOf m0).toNat - 32 - Sr := by rw [rsp_sub (by omega), h32]
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨⟨by rw [hd, h32]; omega, by rw [hd, h32]; omega, fun i hi => ?_⟩, hinv,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun a ha ho => ?_, hgs,
    fun l hl i hi h => hoff l hl i hi (hin _ h)⟩
  · have := hk _ (hmap (S - 32 - Sr + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 32 - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 32 - Sr + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h32]; omega), rsp_sub (by omega), h32,
        toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · unfold scratchRet at ha
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 32 - BitVec.ofNat 64 Sr).toNat =
        (rspOf m0).toNat - 32 - Sr := by rw [rsp_sub (by omega), h32]
    rw [inRange_iff (by omega), h3] at ha
    exact (stack_ok hpre (a := a) (by omega) (by omega)).2 ho

/-- **The old block is off a callee's stack**: entered with RSP 32 bytes below the entry's, the
callee's `Sr` bytes and return address are in the function's stack, which the old block is apart
from. -/
theorem old_not_scratch (hpre : FgPreFs rt S size σ0 m0) (hS : Sr + 32 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 32) {r : Region} (hr : r ∈ old size m0) :
    ∀ i < r.2, ¬ scratchRet d Sr (r.1 + BitVec.ofNat 64 i) := by
  intro i hi ha
  have hS0 := hpre.2.1.1.1
  have h32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  unfold scratchRet at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 32 - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - 32 - Sr := by rw [rsp_sub (by omega), h32]
  rw [inRange_iff (by omega), h3] at ha
  have hoff := toNat_off (old_noWrap hpre hr) hi
  exact stack_not_old hpre (a := r.1 + BitVec.ofNat 64 i) (by omega) (by omega) r hr
    (by rw [hoff]; omega)

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hpre : FgPreFs rt S size σ0 m0) (hS : Sr + 32 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 32) {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S size m0 a := by
  have hS0 := hpre.2.1.1.1
  have h32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 32 - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - 32 - Sr := by rw [rsp_sub (by omega), h32]
  rw [inRange_iff (by omega), h3] at ha
  refine .inr (.inl ?_)
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A block an allocator handed out** to a callee entered 32 bytes below is one handed out to
the function. -/
theorem handed_up (hpre : FgPreFs rt S size σ0 m0) {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → InRegions (old size m0) a) {σ1 : RtState} {d1 d2 : MachineData}
    (hk1 : Kept m0.dmem d1.dmem) {q : BitVec 64} {n : Nat} (h : Handed Sr σ0 σ1 G d1 d2 q n) :
    Handed S σ0 σ1 (InRegions (old size m0)) m0 d2 q n := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨h1, h2, -⟩ := h.2.2 i hi
  have h1' : σ0.own (q + BitVec.ofNat 64 i) ∨ Unm m0 (q + BitVec.ofNat 64 i) ∨
      InRegions (old size m0) (q + BitVec.ofNat 64 i) :=
    h1.elim .inl fun h => h.elim (fun h => .inr (.inl (unm_of_kept hk1 h))) fun h => .inr (.inr (hG _ h))
  refine ⟨h1'.elim .inl fun h => h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)), h2,
    fun hs => ?_⟩
  have hS0 := hpre.2.1.1.1
  have hS1 := hpre.2.1.1.2.1
  unfold scratchRet at hs
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
  exact not_stack hpre h1' (by omega) (by omega)

/-- The ranges a cut's walk may write: in the frame's first 40 bytes, or in `out`. -/
def okq (q : Nat × Nat × Nat) : Bool := (q.1 == 0 && decide (q.2.2 ≤ 40)) || (q.1 == 1 && decide (q.2.2 ≤ 24))

/-- A byte a walk wrote is the function's. -/
theorem inLim_ent (hpre : FgPreFs rt S size σ0 m0) (hS : 32 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {a : BitVec 64} (h : InLim env L a) : Ent σ0 S size m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hsz : q.2.2 ≤ sz := by
    rw [he] at hb
    rcases q with ⟨_ | _ | r, lo, hi⟩ <;> dsimp only at hq' ⊢ <;> simp [okq] at hq' <;>
      simp [frameRs] at hb <;> omega
  obtain ⟨hnw, hent⟩ := regions_ent hpre hS he hb
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hent i hi

/-- A byte the walk wrote, in the frame's first 32 bytes or in `out`, is on the scratch stack or
in `out`. -/
theorem inLim_out (hS0 : S ≤ (rspOf m0).toNat) (hS : 32 ≤ S) (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hnwo : NoWrap (reg m0 .rdi) 24) {env : Env} (he : env.regions = frameRs m0)
    {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ 32)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    {a : BitVec 64} (h : InLim env L a) : scratch m0 S a ∨ InRange (reg m0 .rdi) 24 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have h32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    simp only at h1 h2
    rw [h32] at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr ?_
    rw [inRange_nat hnwo]
    simp only at h1 h2
    omega

/-- A byte the walk wrote, in the frame or in `out`, is on the stack, the return address
included, or in `out`. -/
theorem inLim_ret (hS0 : S ≤ (rspOf m0).toNat) (hS : 32 ≤ S) (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hnwo : NoWrap (reg m0 .rdi) 24) {env : Env} (he : env.regions = frameRs m0)
    {L : List (Nat × Nat × Nat)} (hL : L.all okq = true) {a : BitVec 64} (h : InLim env L a) :
    scratchRet m0 S a ∨ InRange (reg m0 .rdi) 24 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have h32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp [okq] at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    simp only at h1 h2
    rw [h32] at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr ?_
    rw [inRange_nat hnwo]
    simp only at h1 h2
    omega

/-- A byte a walk wrote is no byte of the runtime's GOT slots: the stack and `out` hold none. -/
theorem inLim_not_got (hpre : FgPreFs rt S size σ0 m0) (hS : 32 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env L (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi h
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩, -, -, -, hnwo, -, -, -, hga⟩ := id hpre
  rcases inLim_ret hS0 hS hS1 hnwo he hL h with h | h
  · exact hoff l hl i hi h
  · exact hga l hl i hi h

/-- The runtime's GOT slots across a walk's writes. -/
theorem gotSlots_write (hpre : FgPreFs rt S size σ0 m0) (hS : 32 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {σ : RtState} {d d' : DataMem} (hg : GotSlots σ d) (hso : SameOutside d d' (InLim env L)) :
    GotSlots σ d' :=
  ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hg hso (inLim_not_got hpre hS he hL)

/-- `RtAt` across writes to the function's bytes, none of the runtime's GOT slots. -/
theorem RtAt.frame {σ1 : RtState} {d d' : MachineData} (hrt : RtAt rt σ0 size m0 σ1 d)
    {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hW : ∀ a, W a → Ent σ0 S size m0 a)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W (gotAddr l + BitVec.ofNat 64 i)) :
    RtAt rt σ0 size m0 σ1 d' :=
  ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hw => not_ent (hrt.2.2.2 a ha) (hW a hw),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    RtTail.frame hrt.2.2.1 hso hgot, hrt.2.2.2⟩

/-- The function's return, its contract's. -/
def Done (rt : Runtime) (S size : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) :
    Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FgPostFs rt S size σ0 m0 st.data

/-- **A `ret` leaf**: the return, DF clear, the runtime at `σ1`, the frame as `RtPost` says; the
leaf wrote only the function's bytes. -/
theorem exit_rt (hpre : FgPreFs rt S size σ0 m0) (hS : 32 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 32 (Out σ0 S size m0) NoH c P g st (rtRel (Rls σ0 size m0))) (hreg : c.regions g = frameRs m0)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk 32 c.toCut S' (.var 16) lim = true)
    (hL : (c.dirty ++ lim).all
      (fun q => (q.1 == 0 && decide (q.2.2 ≤ 32)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    (hdf : st.data.df = false) {σ1 : RtState} (hrt : RtAt rt σ0 size m0 σ1 st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
      RtAt rt σ0 size m0 σ1 st'.data ∧
      RtPostRel rt S σ0 σ1 (fun a ↦ InRange (reg m0 .rdi) 24 a ∨ InRegions (old size m0) a)
        (InRegions (old size m0)) m0 st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (Ent σ0 S size m0) ∧ Kept st.data.dmem st'.data.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hokq : (c.dirty ++ lim).all okq = true := by
    rw [List.all_eq_true] at hL ⊢
    intro q hq
    have := hL q hq
    simp only [okq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
    omega
  have hwl : writesWithin S' lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hso := hm.sameOutside_within hA.wf hwl
  have hlimq : lim.all okq = true := by
    rw [List.all_eq_true] at hokq ⊢
    exact fun q hq => hokq q (List.mem_append_right _ hq)
  have hW : ∀ a, InLim (c.envAt k g st.data) lim a → Ent σ0 S size m0 a :=
    fun a h => inLim_ent hpre hS hreg hlimq h
  have hrt' := hrt.frame hso (hm.kept_ro hA.wf) hW (inLim_not_got hpre hS hreg hlimq)
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, -, -, -, hnwo, -⟩ := id hpre
  refine ⟨h1, h2, hm.df.trans hdf, hrt', ⟨saved_rt _ h3 fun _ h => h, hrt'.1, hrt'.2.1, h4.mono fun a h => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, hso.mono hW, hm.kept_ro hA.wf⟩
  · rcases h with h | h | h | h
    · rcases inLim_out hS0 hS hS1 hnwo hreg hL h with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (.inl h)))
    · exact h.elim
    · rcases h with h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
        omega
      · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

omit [Host] in
/-- The old block's bytes, unchanged by writes to the function's bytes. -/
theorem old_bytes {d : DataMem} {W : BitVec 64 → Prop} (hso : SameOutside m0.dmem d W)
    (hW : ∀ a, W a → Ent σ0 S size m0 a) (hcap : reg m0 .rsi ≠ 0) {n : Nat}
    (hn : n ≤ size * (reg m0 .rsi).toNat) :
    NativeRustcX64.bytesOf d (reg m0 .rdx) n = NativeRustcX64.bytesOf m0.dmem (reg m0 .rdx) n := by
  refine bytesOf_congr fun i hi => hso _ fun hw => (hW _ hw).2
    (.inr (.inr ⟨(reg m0 .rdx, size * (reg m0 .rsi).toNat), ?_, ?_⟩))
  · rw [old_of_ne hcap]; exact List.mem_singleton_self _
  · show InRange (reg m0 .rdx) (size * (reg m0 .rsi).toNat) _
    unfold InRange
    rw [add_ofNat_sub]
    omega

omit [Host] in
/-- The size, the new capacity. -/
theorem nb_eq {g : Nat → BitVec 64} (hf : Fixed m0 32 g) : nbOf 1 m0 = (g 2).toNat := by
  unfold nbOf; rw [Nat.one_mul, show g 2 = reg m0 .rcx from hf.regs .rcx]

/-- **The entry's walk**: a capacity of `2^63` or more returns the error; capacity `0` goes to
`mal`; else the call of `realloc`. -/
theorem entry_step (hp : NativeRustcX64.Placed code k) (hre : ReallocSpec rt Sr) (hS : Sr + 32 ≤ S)
    (hpre : FgPreFs rt S 1 σ0 m0) :
    Eventually (step1 Host.exe) (fun st' => Done rt S 1 σ0 m0 st' ∨
      (∃ g', At2 k m0 32 (Out σ0 S 1 m0) NoH mal (MalP rt σ0 1 m0) g' st') ∨
      (∃ g', At2 k m0 32 (Out σ0 S 1 m0) NoH postR (PostP rt σ0 S 1 m0) g' st' (rtRel (Rls σ0 1 m0))))
      ⟨m0, Host.addrOf k⟩ := by
  have hS32 : 32 ≤ S := by omega
  have hA := entry_at (k := k) hpre hS32
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have hb1 : (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  have hnb := nb_eq (g := g0 m0) hA.fixed
  have hg4 : g0 m0 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hg3 : g0 m0 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hcap : ∀ {b : Bool}, (cZero (.var 4)).eval (entry.envAt k (g0 m0) m0) = b →
      b = decide (reg m0 .rsi = 0) := fun h => by rw [cZero_spec h]; rw [← hg4]; rfl
  refine At2.walk hp hA (cuts := [25]) (jt := jumpTable code) wEntry
    ⟨trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, trivial⟩
  · -- capacity 0: `mal`
    intro st' ⟨hm, hc, hpc⟩
    have hb : nbOf 1 m0 < 2 ^ 63 := by rw [hnb]; exact cPos_spec hc.2.1
    have hc0 : reg m0 .rsi = 0 := of_decide_eq_true (hcap hc.1).symm
    have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 32)]) (by decide +kernel)
    have hinv : rt.Inv σ0 st'.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
      hso a fun h => (inLim_ent hpre hS32 hreg (by decide) h).2 (.inl ha)
    exact .done _ (.inr (.inl ⟨_, hA.next (B := mal) hm hpc (σ := []) (p := 4)
      (lim := [(0, 0, 32)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 0, 32)]) (fun _ _ => rfl)
        (by decide +kernel) (h.elim id False.elim)))
      ⟨hm.df.trans hA.p, hc0, hb, hinv,
        gotSlots_write hpre hS32 hreg (by decide) hpre.2.1.2.2.2.2.1 hso,
        HoleKept.of_sameOutside hso fun a h => (inLim_ent hpre hS32 hreg (by decide) h).1⟩⟩))
  · -- the call of `realloc`
    intro st1 ⟨hm, hc, hpc⟩
    have hb : nbOf 1 m0 < 2 ^ 63 := by rw [hnb]; exact cPos_spec hc.2.1
    have hc0 : reg m0 .rsi ≠ 0 := of_decide_eq_false (hcap hc.1).symm
    have hold := old_of_ne (size := 1) hc0
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 32 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := entry.envAt k (g0 m0) m0) (b := rspOf m0 - BitVec.ofNat 64 32)
        (n := 40) (by rw [hreg]; rfl)]
      exact BitVec.add_zero _
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 32)]) (by decide +kernel)
    have hW1 : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 32)] a → Ent σ0 S 1 m0 a :=
      fun a h => inLim_ent hpre hS32 hreg (by decide) h
    have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
      hso1 a fun h => (hW1 a h).2 (.inl ha)
    have hPc := rtpre_callee hpre hS hrsp hk1 hinv
      (gotSlots_write hpre hS32 hreg (by decide) hpre.2.1.2.2.2.2.1 hso1)
    have hrdi : reg st1.data .rdi = reg m0 .rdx := (hm.regs .rdi (.var 3) rfl).trans hg3
    have hrsi : (reg st1.data .rsi).toNat = nbOf 1 m0 := by
      show (st1.data.regs.get64 .rsi).toNat = _
      rw [hm.regs .rsi (.var 2) rfl, hnb]; rfl
    have hl := hpre.2.2.2.1 (reg m0 .rdx, 1 * (reg m0 .rsi).toNat) (by rw [hold]; simp)
    have hG : ∀ a, InRange (reg st1.data .rdi) (1 * (reg m0 .rsi).toNat) a →
        InRegions (old 1 m0) a := fun a h =>
      ⟨_, by rw [hold]; exact List.mem_singleton_self _, by rw [← hrdi]; exact h⟩
    refine Eventually.mono (At2.call hA.toRel hm hpc (hre σ0 (1 * (reg m0 .rsi).toNat))
      ⟨hPc, by rw [hrdi]; exact hl.1, by rw [hrdi]; exact fun i hi => hk1 _ (hl.2.1 i hi),
        by rw [hrdi]; exact hl.2.2,
        by rw [hrdi]; exact old_not_scratch hpre hS hrsp (r := (reg m0 .rdx, _)) (by rw [hold]; simp),
        by rw [hrsi]; exact hpre.2.2.1, hm.df.trans hA.p⟩ rfl (σ := [])
      (res := [(.rax, 20)]) (resM := []) (p := 4) (lim := [(0, 0, 32)]) (clim := []) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨
        InRange (reg st1.data .rdi) (1 * (reg m0 .rsi).toNat) a ∨
        (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inr (.inr ⟨_, h⟩)
    intro st2 ⟨⟨σ1, hcase, hhk⟩, hdf2⟩
    have hpost : RtPostFree rt Sr σ0 σ1 (InRange (reg st1.data .rdi) (1 * (reg m0 .rsi).toNat))
        st1.data st2.data := by
      rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩
      · exact (rtpost_mono h fun _ h => h.elim).give _
      · exact h
    refine ⟨CallEff.of_rt_free hpost (Kept.toRel hk1) (fun a h => .inl (.inl h))
        (fun a h => .inl (Or.elim h .inl fun h => .inr (.inr h)))
        (fun a h => .inl (scratch_out hpre hS hrsp h)) (fun a h => .inl (.inr (hG a h)))
        (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
      (fun c hc => by cases hc), fresh2_none (by decide : postR.rs.length ≤ 4),
      (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a h => .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) (h.elim id False.elim)), ?_⟩
    · have he := (regions_ent hpre hS32 hreg hr).2 i hi
      exact h.elim (fun h => he.2 (.inl h)) fun h => h.elim
        (fun h => he.2 (scratch_out hpre hS hrsp h)) fun h => he.2 (.inr (.inr (hG _ h)))
    · refine ⟨hdf2, hb, (HoleKept.of_sameOutside hso1 fun a h => (hW1 a h).1).trans hhk, σ1,
        ⟨hpost.2.1, hpost.2.2.1, hpost.tail, fun a ha => ?_⟩, ?_⟩
      · rcases hpost.2.2.2.2.1 a ha with h | h | h
        · exact .inl h
        · exact .inr (.inl (unm_of_kept hk1 h))
        · exact .inr (.inr (hG a h))
      show (reg st2.data .rax = 0 ∧ _) ∨ _
      rcases hcase with ⟨h0, -, hlv⟩ | ⟨h0, -, hH, -, hby, hlv⟩
      · exact .inl ⟨h0, hlv⟩
      · rw [hrsi] at hH hby hlv
        refine .inr ⟨h0, handed_up hpre hG hk1 hH, ?_, ?_⟩
        · rw [hrdi, old_bytes hso1 hW1 hc0 (Nat.min_le_left _ _)] at hby
          exact hby
        · rw [hlv, hrdi, hold]
          rfl
  · -- a capacity of `2^63` or more: the error
    intro st' ⟨hm, hc, hpc⟩
    obtain ⟨h1, h2, hdf', -, hpost, hso, -⟩ := exit_rt hpre hS32 hA.toRel hreg hm hpc
      (lim := [(0, 0, 32), (1, 0, 24)]) (by decide +kernel) (by decide +kernel) hA.p
      (σ1 := σ0) ⟨hpre.2.1.2.1, hpre.2.1.2.2.1, RtTail.refl hpre.2.1.2.2.2.2.1, fun a h => .inl h⟩
    have hw := word_at hm (r := 1) (off := 0) (v := .lit 1) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw
    exact .done _ (.inl ⟨h1, h2, hdf', σ0, hpost, fun a h => .inl h,
      .inl ⟨hw, rfl, HoleKept.of_sameOutside hso fun _ h => h.1⟩⟩)

/-- **The call of `malloc`**, capacity `0`. -/
theorem mal_step (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sr) (hS : Sr + 32 ≤ S)
    (hpre : FgPreFs rt S 1 σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 32 (Out σ0 S 1 m0) NoH mal (MalP rt σ0 1 m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 32 (Out σ0 S 1 m0) NoH postM (PostP rt σ0 S 1 m0) g' st' (rtRel (Rls σ0 1 m0)))
      st := by
  have hS32 : 32 ≤ S := by omega
  have hreg : (mal.envAt k g st.data).regions = frameRs m0 := mid_regions hA
  obtain ⟨hdf, hc0, hb, hinv0, hgs0, hh0⟩ := hA.p
  have hold := old_of_eq (size := 1) hc0
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wMal ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st1 ⟨hm, hc, hpc⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 32 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (mal.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := mal.envAt k g st.data) (b := rspOf m0 - BitVec.ofNat 64 32)
      (n := 40) (by rw [hreg]; rfl)]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 32)]) (by decide +kernel)
  have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hinv0 fun a ha =>
    hso1 a fun h => (inLim_ent hpre hS32 hreg (by decide) h).2 (.inl ha)
  have hPc := rtpre_callee hpre hS hrsp hk1 hinv (gotSlots_write hpre hS32 hreg (by decide) hgs0 hso1)
  have hrdi : (reg st1.data .rdi).toNat = nbOf 1 m0 := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi (.var 2) rfl, nb_eq hA.fixed]; rfl
  refine Eventually.mono (At2.call hA.toRel hm hpc (hmal σ0) ⟨hPc, by rw [hrdi]; exact hpre.2.2.1, hm.df.trans hdf⟩ rfl (σ := [])
    (res := [(.rax, 20)]) (resM := []) (p := 4) (lim := [(0, 0, 32)]) (clim := []) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  have hpost := hal.1
  have hh2 : HoleKept m0 st2.data := (hh0.trans (HoleKept.of_sameOutside hso1 fun a h =>
    hA.kept _ (inLim_ent hpre hS32 hreg (by decide) h).1)).trans hal.2.2
  refine ⟨CallEff.of_rt hpost (Kept.toRel hk1) (fun a h => .inl (.inl h))
      (fun a h => .inl (Or.elim h .inl fun h => .inr (.inr h)))
      (fun a h => .inl (scratch_out hpre hS hrsp h)) (fun a h => h.elim)
      (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi h => ?_),
    (fun c hc => by cases hc), fresh2_none (by decide : postM.rs.length ≤ 4),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) (h.elim id False.elim)), ?_⟩
  · have he := (regions_ent hpre hS32 hreg hr).2 i hi
    exact h.elim (fun h => he.2 (.inl h)) fun h => h.elim
      (fun h => he.2 (scratch_out hpre hS hrsp h)) fun h => h.elim
  · refine ⟨hdf2, hb, hh2, σ1, ⟨hpost.2.1, hpost.2.2.1, hpost.tail, fun a ha => ?_⟩, ?_⟩
    · rcases hpost.2.2.2.2.1 a ha with h | h | h
      · exact .inl h
      · exact .inr (.inl (unm_of_kept hk1 h))
      · exact h.elim
    show (reg st2.data .rax = 0 ∧ _) ∨ _
    rcases hal.2.1 with ⟨h0, hlv⟩ | ⟨h0, hH, -, hlv⟩
    · exact .inl ⟨h0, hlv⟩
    · rw [hrdi] at hH hlv
      refine .inr ⟨h0, handed_up hpre (G := fun _ => False) (fun _ h => h.elim) hk1 hH,
        fun i hi => ?_, ?_⟩
      · simp [hdr, hc0, NativeRustcX64.bytesOf] at hi
      · rw [hlv, hold]
        rfl

/-- **After the allocator, the return**: the error `1` when it failed, else `0` and the block. -/
theorem post_done (hpre : FgPreFs rt S 1 σ0 m0) (hS : 32 ≤ S) {i : Nat} {g : Nat → BitVec 64}
    {st st' : MachineState} {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 32 (Out σ0 S 1 m0) NoH (mid i 0 [(.rax, .var 20)]) (PostP rt σ0 S 1 m0) g st (rtRel (Rls σ0 1 m0)))
    (hm : Match ((mid i 0 [(.rax, .var 20)]).envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((mid i 0 [(.rax, .var 20)]).envAt k g st.data)))
    (hok : exitOk 32 (mid i 0 [(.rax, .var 20)]).toCut S' (.var 16) lim = true)
    (hL : ((mid i 0 [(.rax, .var 20)]).dirty ++ lim).all
      (fun q => (q.1 == 0 && decide (q.2.2 ≤ 32)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    (hw : (word st'.data.dmem (reg m0 .rdi) = 1#64 ∧ g 20 = 0) ∨
      (word st'.data.dmem (reg m0 .rdi) = 0#64 ∧ g 20 ≠ 0 ∧
        word st'.data.dmem (reg m0 .rdi + 8#64) = g 20)) :
    Done rt S 1 σ0 m0 st' := by
  obtain ⟨hdf, hb, hh, σ1, hrt, hcase⟩ := hA.p
  obtain ⟨h1, h2, hdf', hrt', hpost, hso, hk⟩ :=
    exit_rt hpre hS hA (mid_regions hA) hm hpc hok hL hdf hrt
  have hh' : HoleKept m0 st'.data := hh.trans (HoleKept.of_sameOutside hso fun a h =>
    hA.kept.getRt (fun hr => h.2 (Or.elim hr .inl fun h => .inr (.inr h))) h.1)
  refine ⟨h1, h2, hdf', σ1, hpost, fun a ha => ?_, ?_⟩
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  rcases hw with ⟨hw, h20⟩ | ⟨hw0, hq, hw8⟩
  · rcases hcase with ⟨-, hl⟩ | ⟨h0, -⟩
    · exact .inl ⟨hw, hl, hh'⟩
    · exact absurd h20 h0
  rcases hcase with ⟨h0, -⟩ | ⟨-, hH, hby, hl⟩
  · exact absurd h0 hq
  rw [hw8]
  have hbyte : ∀ j < nbOf 1 m0, ¬Ent σ0 S 1 m0 (g 20 + BitVec.ofNat 64 j) := fun j hj he =>
    not_ent (hH.2.2 j hj).1 he
  refine .inr ⟨hw0, hb, hq, ⟨fun j hj => hk _ (hH.1 j hj), hH.2.1, hH.2.2⟩,
    fun j hj => ?_, hl, hh'⟩
  have hj' : j < nbOf 1 m0 := by
    have := hj
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at this
    omega
  rw [hso _ (hbyte j hj')]
  exact hby j hj

/-- The leaves after an allocator: its null result's error, its block. -/
theorem post_leaf_err {i : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hm : Match ((mid i 0 [(.rax, .var 20)]).envAt k g st.data) S' st'.data)
    (hb1 : ((mid i 0 [(.rax, .var 20)]).envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24))
    (hz : (cZero (.var 20)).eval ((mid i 0 [(.rax, .var 20)]).envAt k g st.data) = true)
    (hw : ∀ t < 8, findWrite 1 (0 + t) S'.mem = some (.lit 1, t)) :
    word st'.data.dmem (reg m0 .rdi) = 1#64 ∧ g 20 = 0 := by
  have := word_at hm (r := 1) (off := 0) (v := .lit 1) hb1 (by decide) hw
  rw [BitVec.add_zero] at this
  exact ⟨this, of_decide_eq_true (cZero_spec hz).symm⟩

theorem post_leaf_ok {i : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hm : Match ((mid i 0 [(.rax, .var 20)]).envAt k g st.data) S' st'.data)
    (hb1 : ((mid i 0 [(.rax, .var 20)]).envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24))
    (hz : (cZero (.var 20)).eval ((mid i 0 [(.rax, .var 20)]).envAt k g st.data) = false)
    (hw0 : ∀ t < 8, findWrite 1 (0 + t) S'.mem = some (.lit 0, t))
    (hw8 : ∀ t < 8, findWrite 1 (8 + t) S'.mem = some (.var 20, t)) :
    word st'.data.dmem (reg m0 .rdi) = 0#64 ∧ g 20 ≠ 0 ∧
      word st'.data.dmem (reg m0 .rdi + 8#64) = g 20 := by
  have h0 := word_at hm (r := 1) (off := 0) (v := .lit 0) hb1 (by decide) hw0
  rw [BitVec.add_zero] at h0
  exact ⟨h0, of_decide_eq_false (cZero_spec hz).symm,
    word_at hm (r := 1) (off := 8) (v := .var 20) hb1 (by decide) hw8⟩

/-- **After `realloc`.** -/
theorem postR_step (hp : NativeRustcX64.Placed code k) (hS : 32 ≤ S) (hpre : FgPreFs rt S 1 σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 32 (Out σ0 S 1 m0) NoH postR (PostP rt σ0 S 1 m0) g st (rtRel (Rls σ0 1 m0))) :
    Eventually (step1 Host.exe) (Done rt S 1 σ0 m0) st := by
  have hreg : (postR.envAt k g st.data).regions = frameRs m0 := mid_regions hA
  have hb1 : (postR.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPostR ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (post_done hpre hS hA hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
      (by decide +kernel) (.inl (post_leaf_err hm hb1 hc.1 (by decide +kernel))))
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (post_done hpre hS hA hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
      (by decide +kernel) (.inr (post_leaf_ok hm hb1 hc.1 (by decide +kernel) (by decide +kernel))))

/-- **After `malloc`.** -/
theorem postM_step (hp : NativeRustcX64.Placed code k) (hS : 32 ≤ S) (hpre : FgPreFs rt S 1 σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 32 (Out σ0 S 1 m0) NoH postM (PostP rt σ0 S 1 m0) g st (rtRel (Rls σ0 1 m0))) :
    Eventually (step1 Host.exe) (Done rt S 1 σ0 m0) st := by
  have hreg : (postM.envAt k g st.data).regions = frameRs m0 := mid_regions hA
  have hb1 : (postM.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPostM ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have hz : (SBool.not (cZero (.var 20))).eval (postM.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, Bool.not_eq_true'] at hz
    exact .done _ (post_done hpre hS hA hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
      (by decide +kernel) (.inr (post_leaf_ok hm hb1 hz (by decide +kernel) (by decide +kernel))))
  · intro st' ⟨hm, hc, hpc⟩
    have hz : (SBool.not (cZero (.var 20))).eval (postM.envAt k g st.data) = false := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at hz
    exact .done _ (post_done hpre hS hA hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
      (by decide +kernel) (.inl (post_leaf_err hm hb1 hz (by decide +kernel))))

end

/-- **`finish_grow` of `fiat_shamir_prover` meets its contract** for bytes, given the
allocator's. -/
theorem fg_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 32 ≤ S) : FgSpecFs rt S 1 := by
  intro σ0 m0 hpre
  rw [show Kraken.label! fgSym = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step hp hre hS hpre) fun st h => ?_
  rcases h with h | ⟨g, h⟩ | ⟨g, h⟩
  · exact .done _ h
  · exact Eventually.bind (mal_step hp hmal hS hpre h) fun _ ⟨_, h'⟩ =>
      postM_step hp (by omega) hpre h'
  · exact postR_step hp (by omega) hpre h

end

end ProverAsm.Runtime.X64.FinishGrowFs
