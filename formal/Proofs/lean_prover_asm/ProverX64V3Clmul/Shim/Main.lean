module

public import ProverX64V3Clmul.Shim.Started
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap
public meta import ProverX64V3Clmul.Shim.Start

/-!
# `leanvm_prover_prove`: the entry

**`entry_spec`**: from its entry state (`EntryHyp`), with its callees' contracts (`Hyps`), the
entry reaches its end (`Final`): the return with `EntryPost` (`ProverAsm.Model.End`), its status,
the output's words and the buffer's bytes those `start`'s and `cpu::prove`'s results give, the
callee-saved registers kept and memory changed only in the output, the stack, the runtime's memory
and memory that was not data memory; or an allocation failure.

The walk, from cut to cut (`Shim/Cuts.lean`):

1. `entry` (`At2.entry2`, its regions `entry_wf`), the call of `start` (`entry_final`,
   `StartSpec`) to `started`;
2. `started`: `start`'s failure returns its status; its success makes the run (`run_of`) at
   `startOk` (`started_final`);
3. `startOk`: a bad rate or buffer to the second drop loop, else `callProve`
   (`startOk_final`);
4. `callProve`: `cpu::prove` (`CpuProveSpec`) to `afterProve` (`prove_final`);
5. past it (`post_final`): the proof's bytes copied (`Copy`), too long (`OkPath`) or an error's
   (`Dispatch`, `Targets`, `Exec`, `Heap`), each to a drop loop (`Loop1`, `Loop2`), the witness's
   buffer and the program dropped (`Done`, `Tail`), the return (`Exit`).
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

/-! ## The input's and the output's words in other memory -/

section Congr
variable {R : BitVec 64 → Prop} {d d' : DataMem}

theorem BytesIn.congr {a : BitVec 64} {bs : List UInt8} (h : BytesIn R d a bs)
    (hd : ∀ p, R p → d'.get? p = d.get? p) : BytesIn R d' a bs :=
  ⟨fun i hi ↦ (hd _ (h.2 i hi)).trans (h.1 i hi), h.2⟩

theorem NatAt.congr {a : BitVec 64} {n v : Nat} (h : NatAt R d a n v)
    (hd : ∀ p, R p → d'.get? p = d.get? p) : NatAt R d' a n v :=
  ⟨h.1, BytesIn.congr h.2 hd⟩

theorem WordsAt.congr {a : BitVec 64} {ws : List Nat} (h : WordsAt R d a ws)
    (hd : ∀ p, R p → d'.get? p = d.get? p) : WordsAt R d' a ws :=
  ⟨h.1, fun i hi ↦ NatAt.congr (h.2 i hi) hd⟩

theorem WordArea.congr {ptr count : Nat} {ws : List Nat} (h : WordArea R d ptr count ws)
    (hd : ∀ p, R p → d'.get? p = d.get? p) : WordArea R d' ptr count ws :=
  ⟨h.1, fun hc ↦ let ⟨h1, h2, h3⟩ := h.2 hc; ⟨h1, h2, WordsAt.congr h3 hd⟩⟩

theorem ByteArea.congr {ptr : Nat} {bs : List UInt8} (h : ByteArea R d ptr bs)
    (hd : ∀ p, R p → d'.get? p = d.get? p) : ByteArea R d' ptr bs :=
  ⟨h.1, fun hc ↦ let ⟨h1, h2, h3⟩ := h.2 hc; ⟨h1, h2, BytesIn.congr h3 hd⟩⟩

/-- **The input in memory that agrees on its areas.** -/
theorem InputAt.congr {inp : BitVec 64} {x : Input} (h : InputAt R d inp x)
    (hd : ∀ p, R p → d'.get? p = d.get? p) : InputAt R d' inp x := by
  obtain ⟨h1, h2, h3, A, pI, pH, pA, pNB, pNL, pS, pE, pV, henc, hw, hI, hH, hA, hNB, hNL, hS, hE,
    hV⟩ := h
  exact ⟨h1, h2, h3, A, pI, pH, pA, pNB, pNL, pS, pE, pV, henc, WordsAt.congr hw hd,
    WordArea.congr hI hd, WordArea.congr hH hd, WordArea.congr hA hd, ByteArea.congr hNB hd,
    WordArea.congr hNL hd, WordArea.congr hS hd, WordArea.congr hE hd, WordArea.congr hV hd⟩

/-- **The output in memory that keeps the data memory and agrees on its first two words.** -/
theorem OutputAt.congr {outp buf : BitVec 64} {cap : Nat} (h : OutputAt d outp buf cap 1)
    (hk : Kept d d') (hd : ∀ i < 16, d'.get? (outp + BitVec.ofNat 64 i) =
      d.get? (outp + BitVec.ofNat 64 i)) : OutputAt d' outp buf cap 1 := by
  obtain ⟨h1, h2, hw, hm, hb⟩ := h
  refine ⟨h1, h2, ⟨hw.1, fun i hi ↦ ⟨(hw.2 i hi).1, fun j hj ↦ ?_, (hw.2 i hi).2.2⟩⟩,
    fun i hi ↦ hk _ (hm i hi), fun hc ↦ ?_⟩
  · have hi2 : i < 2 := by simpa using hi
    have hj8 : j < 8 := by simpa [leBytes] using hj
    show d'.get? (outp + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = _
    rw [addr_add, hd _ (by omega), ← addr_add]
    exact (hw.2 i hi).2.1 j hj
  · obtain ⟨b1, b2, b3, b4⟩ := hb hc
    exact ⟨b1, b2, fun i hi ↦ hk _ (b3 i hi), b4⟩

end Congr

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop}

/-! ## The entry's regions -/

/-- The entry's ghosts. -/
abbrev gE (c : Ctx) [Kraken.Labels] : Nat → BitVec 64 := entryG c.m0 frameSize labs

theorem entry_regions [Kraken.Labels] :
    entry.regions (gE c) = [(c.base, frameSize + 8), (c.inp, 192), (c.outp, 32),
      (gotAddr "free", 8), (gotAddr "memcpy", 8), (c.jt, 20)] := rfl

/-- A range `n` bytes from `a` apart from the GOT slots is apart from slot `l`. -/
theorem apart_got {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n) (hg : GotApart a n)
    {l : Label}
    (hl : l ∈ runtimeSyms) (hnwg : NoWrap (gotAddr l) 8) : Apart a n (gotAddr l) 8 := by
  unfold Apart
  unfold NoWrap at hnw hnwg
  by_contra h
  by_cases hle : a.toNat ≤ (gotAddr l).toNat
  · apply hg l hl 0 (by decide)
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  · apply hg l hl (a.toNat - (gotAddr l).toNat) (by omega)
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega

/-- A range within the stack object is apart from what the stack object is apart from. -/
theorem apart_frame (he : EntryHyp c x R) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ frameSize + 8)
    {a : BitVec 64}
    {m : Nat} (hap : Apart (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) a m) :
    Apart (c.base + BitVec.ofNat 64 o) n a m := by
  have := he.rsp
  have hs := stack_toNat he
  have hb := Ctx.base_toNat he
  have hfs : frameSize = 912 := rfl
  unfold Apart at hap ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem Apart.symm' {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := Or.symm h

/-- **The entry's regions**: not wrapping, data memory, the writable ones apart from the others. -/
theorem entry_wf (he : EntryHyp c x R) :
    (entry.envAt c.k (gE c) c.m0).WFRo := by
  obtain ⟨⟨hsi, hso, hsj, -, hio, hij, -, hoj, -, -⟩, hnwS, hnwi, hnwo, hnwj, -⟩ := objs_apart he
  obtain ⟨-, -, -, -, ⟨hgs, -⟩, -⟩ := he.rt
  have hfree : "free" ∈ runtimeSyms := by decide
  have hmemcpy : "memcpy" ∈ runtimeSyms := by decide
  have hnwg1 := (hgs _ hfree).2.1
  have hnwg2 := (hgs _ hmemcpy).2.1
  have := he.rsp
  have hb := Ctx.base_toNat he
  have hfs : frameSize = 912 := rfl
  have hnwF : NoWrap c.base (frameSize + 8) := by unfold NoWrap; omega
  have hgS : GotApart (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) :=
    he.gotApart _ objs_stack
  have hgI : GotApart c.inp 192 := he.gotApart (c.inp, 192) (by simp [Ctx.objs])
  have hgO : GotApart c.outp 32 := he.gotApart (c.outp, 32) (by simp [Ctx.objs])
  have hF0 : ∀ {a m}, Apart (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) a m →
      Apart c.base (frameSize + 8) a m := fun h ↦ by
    have := apart_frame he (o := 0) (n := frameSize + 8) (by omega) (by omega) h
    simpa using this
  -- The writable regions (the frame, the input, the output) apart from every other.
  have hL : ∀ r r', r < 3 → r ≠ r' → r' < 6 →
      Apart ((entry.regions (gE c))[r]?.getD (0, 0)).1 ((entry.regions (gE c))[r]?.getD (0, 0)).2
        ((entry.regions (gE c))[r']?.getD (0, 0)).1 ((entry.regions (gE c))[r']?.getD (0, 0)).2 := by
    intro r r' hr hne hr'
    rw [entry_regions]
    interval_cases r <;> interval_cases r' <;> simp only [List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] <;> first
      | exact absurd rfl hne
      | exact hF0 hsi | exact hF0 hso | exact hF0 hsj
      | exact hF0 (apart_got (by omega) hnwS hgS hfree hnwg1)
      | exact hF0 (apart_got (by omega) hnwS hgS hmemcpy hnwg2)
      | exact Apart.symm' (hF0 hsi) | exact hio | exact hij
      | exact apart_got (by omega) hnwi hgI hfree hnwg1 | exact apart_got (by omega) hnwi hgI hmemcpy hnwg2
      | exact Apart.symm' (hF0 hso) | exact Apart.symm' hio | exact hoj
      | exact apart_got (by omega) hnwo hgO hfree hnwg1 | exact apart_got (by omega) hnwo hgO hmemcpy hnwg2
  have hreg : ∀ r b n, (entry.envAt c.k (gE c) c.m0).regions[r]? = some (b, n) →
      r < 6 ∧ (entry.regions (gE c))[r]?.getD (0, 0) = (b, n) := fun r b n h ↦ by
    have h' : (entry.regions (gE c))[r]? = some (b, n) := h
    refine ⟨?_, by rw [h']; rfl⟩
    rw [entry_regions] at h'
    by_contra hr
    rw [List.getElem?_eq_none (by simp; omega)] at h'
    cases h'
  refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hro hne h h' ↦ ?_⟩
  · obtain ⟨hr, he'⟩ := hreg r b n h
    rw [entry_regions] at he'
    interval_cases r <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Prod.mk.injEq] at he' <;> obtain ⟨rfl, rfl⟩ := he'
    · exact hnwF
    · exact hnwi
    · exact hnwo
    · exact hnwg1
    · exact hnwg2
    · exact hnwj
  · obtain ⟨hr, he'⟩ := hreg r b n h
    rw [entry_regions] at he'
    show (c.m0.dmem.get? _).isSome
    interval_cases r <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Prod.mk.injEq] at he' <;> obtain ⟨rfl, rfl⟩ := he'
    · exact (held_frame he hi).1
    · exact (held_inp he hi).1
    · exact (held_outp he hi).1
    · exact (held_got he hfree hi).1
    · exact (held_got he hmemcpy hi).1
    · exact (held_jt he hi).1
  · obtain ⟨hr, he1⟩ := hreg r b n h
    obtain ⟨hr', he2⟩ := hreg r' b' n' h'
    have hr3 : r < 3 := by
      by_contra h3
      apply hro
      show r ∈ [3, 4, 5]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have := hL r r' hr3 hne hr'
    rw [he1, he2] at this
    exact this

/-- The entry's regions miss the outer memory. -/
theorem entry_out (he : EntryHyp c x R) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entry.regions (gE c))[r]? = some (b, n) →
      ∀ i < n, ¬ c.Out (b + BitVec.ofNat 64 i) := by
  obtain ⟨⟨-, -, -, -, -, -, hib, -, hob, hjb⟩, -, hnwi, hnwo, hnwj, hnwb⟩ := objs_apart he
  have := he.rsp
  have hb := Ctx.base_toNat he
  have hfs : frameSize = 912 := rfl
  intro r b n h i hi hout
  rw [entry_regions] at h
  have hr : r < 6 := by
    by_contra hr
    rw [List.getElem?_eq_none (by simp; omega)] at h
    cases h
  have hheld : c.Held (b + BitVec.ofNat 64 i) ∧ ¬ InRange c.buf c.cap (b + BitVec.ofNat 64 i) := by
    interval_cases r <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact ⟨held_frame he hi, fun h ↦ (buf_apart he h).1 (inRange_of (by unfold NoWrap; omega) hi)⟩
    · exact ⟨held_inp he hi, not_inRange_of_apart hib hnwi hnwb hi⟩
    · exact ⟨held_outp he hi, not_inRange_of_apart hob hnwo hnwb hi⟩
    · exact ⟨held_got he (by decide) hi,
        he.gotApart (c.buf, c.cap) (by simp [Ctx.objs]) "free" (by decide) i hi⟩
    · exact ⟨held_got he (by decide) hi,
        he.gotApart (c.buf, c.cap) (by simp [Ctx.objs]) "memcpy" (by decide) i hi⟩
    · exact ⟨held_jt he hi, not_inRange_of_apart hjb hnwj hnwb hi⟩
  rcases hout with h1 | h1 | h1
  · exact hheld.1.2.1 h1
  · exact hheld.1.2.2 h1
  · exact hheld.2 h1

/-- The GOT slots' words at the entry. -/
theorem entry_words (he : EntryHyp c x R) :
    ∀ w ∈ gotW, ∀ i < w.n, c.m0.dmem.get? ((entry.envAt c.k (gE c) c.m0).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (entry.envAt c.k (gE c) c.m0)) i) := by
  obtain ⟨-, -, -, -, ⟨hgs, -⟩, -⟩ := he.rt
  have hslot : ∀ l ∈ runtimeSyms, ∀ i < 8, c.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.label! l).toBitVec i) := fun l hl i hi ↦ by
    obtain ⟨⟨hm, hv⟩, -, -⟩ := hgs l hl
    rw [byteOf_wordOf hm hi, hv]
    simp
  have hE : (entry.envAt c.k (gE c) c.m0).regions = entry.regions (gE c) := rfl
  intro w hw i hi
  simp only [gotW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · rw [Env.base_eq (b := gotAddr "free") (n := 8) (by rw [hE, entry_regions]; rfl), Nat.zero_add]
    exact hslot "free" (by decide) i hi
  · rw [Env.base_eq (b := gotAddr "memcpy") (n := 8) (by rw [hE, entry_regions]; rfl), Nat.zero_add]
    exact hslot "memcpy" (by decide) i hi

/-- **The entry**: the caller's state at the entry's address is at `entry`. -/
theorem entry_at (he : EntryHyp c x R) :
    At2 c.k c.m0 frameSize c.Out NoH entry (fun _ _ ↦ True) (gE c) ⟨c.m0, Host.addrOf c.k⟩ :=
  At2.entry2 (entry_wf he) (entry_words he) (entry_out he) trivial

/-! ## The call of `start` -/

/-- The output's words `start` writes, as the call's memory results (ghosts `66`, `67`). -/
def resS : List (Nat × Nat × Nat) := [(2, 16, 66), (2, 24, 67)]

omit [Host] in
/-- The fixed ghosts past `start`'s call: the entry's. -/
theorem gC_low [Kraken.Labels] (env : Env) (d : MachineData) {j : Nat} (hj : j < 18) :
    gC [] [] resS env d j = env.vars j := by
  interval_cases j <;> rfl

/-- A byte of `n` from the frame's offset `o` is a byte of the stack object. -/
theorem stack_of_frame (he : EntryHyp c x R) {o n : Nat} (hon : o + n ≤ frameSize + 8)
    {p : BitVec 64} (h : InRange (c.base + BitVec.ofNat 64 o) n p) :
    InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) p := by
  have := he.rsp
  have hs := stack_toNat he
  have hb := Ctx.base_toNat he
  have hfs : frameSize = 912 := rfl
  have hn : 0 < n := by
    unfold InRange at h
    omega
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

/-- **From the entry to `started`**: the call of `start` (`StartSpec`), or an allocation
failure. -/
theorem entry_final (G : Hyps PR C c x R) :
    Eventually (step1 Host.exe) (Final C c x) ⟨c.m0, Host.addrOf c.k⟩ := by
  have he := G.he
  have hA := (entry_at he).toRel (rel := rtRel c.σ₀.own)
  refine At2.walk G.hp hA wEntry ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hA0 : entry.rs[0]? = some (17, frameSize + 8) := rfl
  have hfs : frameSize = 912 := rfl
  have := he.rsp
  have hbt := Ctx.base_toNat he
  obtain ⟨hstk, hinv, hla, -, hgot, -⟩ := he.rt
  have hn0 : RtNow c c.σ₀ c.m0.dmem := ⟨hinv, hla, hgot, fun _ h ↦ .inl h⟩
  have hrt0 : Rt c [] c.m0.dmem c.m0.dmem := ⟨c.σ₀, hn0, List.nodup_nil, fun _ h ↦ by cases h⟩
  obtain ⟨-, hk1, hsame⟩ := leaf_rt he rfl hA hm (lim := [(0, 0, frameSize)]) (by heavy_decide)
    rfl hrt0
  have hb0 : (entry.envAt c.k (gE c) c.m0).regions[0]? = some (c.base, frameSize + 8) :=
    base0 hA0 hA.fixed c.m0 _
  -- The leaf writes the frame only.
  have hframe : ∀ p, ¬ InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) p →
      s1.data.dmem.get? p = c.m0.dmem.get? p := fun p hp ↦ hsame p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
    simp only [List.mem_singleton] at hq
    subst hq
    dsimp only at hb h1 h2
    rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hs := stack_toNat he
    exact hp (by rw [inRange_iff (by omega)]; omega)
  have hn1 : RtNow c c.σ₀ s1.data.dmem := hn0.frame (hm.kept_ro hA.wf) fun a hne ↦
    (steady_lim he rfl hA.fixed (lim := [(0, 0, frameSize)]) rfl
      (Classical.byContradiction fun h ↦ hne (hsame a h))).calm
  have hrsp1 : rspOf s1.data = c.base := by
    rw [show c.base = c.base + BitVec.ofNat 64 0 by simp]
    exact leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrdi : reg s1.data .rdi = c.res := leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrsi : reg s1.data .rsi = c.inp := by
    rw [show reg s1.data .rsi = _ from hm.regs .rsi (.ptr 1 0) (by heavy_decide)]
    show (entry.envAt c.k (gE c) c.m0).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (b := c.inp) (n := 192) (by rw [show (entry.envAt c.k (gE c) c.m0).regions =
      entry.regions (gE c) from rfl, entry_regions]; rfl)]
    simp
  have hb2 : (entry.envAt c.k (gE c) c.m0).base 2 = c.outp :=
    Env.base_eq (base2 rfl hA.fixed c.m0 _)
  have hrdx : reg s1.data .rdx = c.outp := by
    rw [show reg s1.data .rdx = _ from hm.regs .rdx (.ptr 2 0) (by heavy_decide)]
    show (entry.envAt c.k (gE c) c.m0).base 2 + BitVec.ofInt 64 0 = _
    rw [hb2]
    simp
  have hdf1 : s1.data.df = false := hm.df.trans he.df
  obtain ⟨⟨hsi, hso, -, -, -, -, -, -, -, -⟩, hnwS, hnwi, hnwo, -, -⟩ := objs_apart he
  have hres : ∀ p, InRange c.res 296 p →
      InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) p :=
    fun p h ↦ stack_of_frame he (o := 48) (n := 296) (by omega) h
  have hscr : ∀ p, scratchRet s1.data c.S p →
      InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) p := fun p h ↦ by
    unfold scratchRet at h
    rw [hrsp1] at h
    have hs := stack_toNat he
    rw [inRange_iff (by omega)] at h ⊢
    omega
  have hpre : StartPre c.rt c.S (fun _ ↦ False) c.σ₀ x R c.buf c.cap s1.data := by
    refine ⟨rtpre_of he hn1 hk1 hrsp1, hdf1, ?_, ?_, fun q hq ↦ ?_, ?_, ?_, ?_, fun p hp ↦ ?_, ?_,
      fun _ h ↦ h.elim⟩
    · rw [hrsi]
      exact InputAt.congr he.input fun p hp ↦ hframe p (he.areas p hp).2.2.1
    · rw [hrdx]
      refine OutputAt.congr he.output (hm.kept_ro hA.wf) fun i hi ↦ hframe _ ?_
      exact not_inRange_of_apart (Apart.symm' hso) hnwo hnwS (by omega)
    · rw [hrdi, hrdx] at hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact callerObj_frame he hn1 hk1 hrsp1 (o := 48) (n := 296) (by omega) (by omega)
          (by omega) _ (List.mem_singleton_self _)
      · refine ⟨fun i hi ↦ hk1.getRt (held_outp he hi).2.1 (held_outp he hi).1, he.noWrap (c.outp, 32) (by simp [Ctx.objs]),
          fun i hi ↦ ⟨fun h ↦ (held_outp he hi).not_fresh (hn1.2.2.2 _ h), fun h ↦ ?_⟩⟩
        exact not_inRange_of_apart (Apart.symm' hso) hnwo hnwS hi (hscr _ h)
    · rw [hrdi, hrdx]
      exact apart_frame he (o := 48) (n := 296) (by omega) (by omega) hso
    · -- The slot lies in the stack, apart from the GOT slots.
      rw [hrdi]
      exact fun l hl i hi h ↦ he.gotApart _ objs_stack l hl i hi (hres _ h)
    · rw [hrdx]
      exact he.gotApart (c.outp, 32) (by simp [Ctx.objs])
    · obtain ⟨h1, -, h3, h4⟩ := he.areas p hp
      rw [hrdi, hrdx]
      exact ⟨h4, fun h ↦ h3 (hscr p h), fun h ↦ h3 (hres p h), h1⟩
    · -- The read-only data: apart from the whole stack at the entry, kept by the frame's writes.
      rw [hrdi, hrdx]
      refine he.statics.frame hframe (fun p hp ↦ hscr p hp) fun o' ho' p hp ↦ ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
      rcases ho' with rfl | rfl
      · exact .inl (hres p hp)
      · exact .inr ⟨(c.outp, 32), by simp [Ctx.objs], hp⟩
  -- The call.
  have hfx' : ∀ d, Fixed c.m0 frameSize (gC [] [] resS (entry.envAt c.k (gE c) c.m0) d) :=
    fun d ↦ ⟨fun r ↦ (gC_low _ d (by cases r <;> decide)).trans (hA.fixed.regs r), hA.fixed.ret,
      hA.fixed.base⟩
  refine Eventually.bind (At2.callS (Stp := AtAllocFailure) (H' := NoH) hA hm hpc
    (Pc := StartPre c.rt c.S (fun _ ↦ False) c.σ₀ x R c.buf c.cap)
    (Qc := StartPostM PR c.rt c.S (fun _ ↦ False) c.σ₀ x)
    (G.hstart c.σ₀ x R c.buf c.cap) hpre rfl (σ := []) (res := []) (resM := resS) (p := 6)
    (lim := [(0, 0, frameSize)]) (clim := [(0, 48, 344), (2, 16, 32)]) (cp := [])
    (Rc := Rc c c.σ₀ (fun _ ↦ False) s1.data) (B := started) (P' := QStarted PR c x)
    (by heavy_decide) ?_) fun s2 h ↦ ?_
  · intro s2 hq
    obtain ⟨σ', ⟨hrp, hown'⟩, hdf2, hout2, hpost⟩ := hq
    rw [hrdi, hrdx] at hrp hpost
    rw [hrdx] at hout2
    have hn2 : RtNow c σ' s2.data.dmem := rtNow_post hrp hn1.2.2.2 hk1 fun a ha _ hns hsome ↦ by
      rcases hown' a ha with h | h
      · exact absurd h hns
      · rw [Option.isNone_iff_eq_none.mp h] at hsome
        cases hsome
    have hzero : ∀ o, (o = 16 ∨ o = 24) → WordAt (fun _ ↦ True) s2.data.dmem (at' c.outp o) 0 →
        word s2.data.dmem ((entry.envAt c.k (gE c) c.m0).base 2 + BitVec.ofNat 64 o) = 0#64 :=
      fun o _ hw ↦ by
        rw [hb2]
        have hmap : Mapped s2.data.dmem (c.outp + BitVec.ofNat 64 o) 8 := fun i hi ↦ by
          rw [hw.2.1 i (by simp [leBytes]; omega)]
          rfl
        rw [word_eq hmap, natAt_wordOf hw]
    refine ⟨callEff_rt he rfl rfl hA hrp hn1.2.2.2 hk1 hrsp1 (G := fun _ ↦ False)
        (fun a h ↦ .inl ?_) (fun _ h ↦ h.elim) (fun r' b n h6 hr' ↦ absurd (regions_lt hr') (by
          show ¬ r' < 6
          omega)),
      fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none (by decide),
      fun _ hq ↦ (List.not_mem_nil hq).elim,
      by rw [show started.bounds = [alignFactAt 0 344 16] from rfl]; exact align344 he rfl (hfx' _),
      fun a h ↦ .inl (covered_all (ex := exOf [] resS) (gC_gok _ _ _ _ _) (by heavy_decide)
        (h.elim id False.elim)),
      hdf2, hzero 16 (.inl rfl) hout2.1, hzero 24 (.inr rfl) hout2.2, c.σ₀, s1.data, σ', hn1,
      hk1, hn2, hpost⟩
    -- The call's writes: the slot and the output's `length` and `fault_pc`.
    rcases h with h | h | h
    · refine ⟨(0, 48, 344), by simp, c.base, frameSize + 8, hb0, ?_⟩
      unfold Ctx.res at h
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at h
      dsimp only
      constructor <;> omega
    · refine ⟨(2, 16, 32), by simp, c.outp, 32, base2 rfl hA.fixed c.m0 _, ?_⟩
      unfold NoWrap at hnwo
      rw [at', inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at h
      dsimp only
      constructor <;> omega
    · exact h.elim
  · rcases h with h | h
    · exact started_final G h
    · exact .done _ (.inr h)

/-- **`leanvm_prover_prove`'s machine proof**: from its entry state, with its callees'
contracts, the entry returns with `EntryPost` (`Final`) or reaches an allocation failure. -/
theorem entry_spec (G : Hyps PR C c x R) :
    Eventually (step1 Host.exe) (Final C c x) ⟨c.m0, Host.addrOf c.k⟩ :=
  entry_final G

end

end

end ProverX64V3Clmul.Shim
