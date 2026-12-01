module

public import X86.Pilot.AllocZeroed
public import X86.Pilot.Memcpy
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Rustc_rust_realloc_db82aac5
public meta import X86.Code.F.Rustc_rust_realloc_db82aac5
public meta import X86.Sym

/-!
# Pilot: `__rust_realloc`, the global allocator's `realloc`

`__rust_realloc(ptr, old, align, new)` (std's `System` allocator on Unix): `realloc(ptr, new)` when `align` is at most
16 and at most `new` (a tail jump after the pops), else `posix_memalign` with `max(align, 8)`, then on success `memcpy`
of `min(old, new)` bytes and `free(ptr)`, null on failure. The frame (`R`): the callees' return slot, `memptr`, four
pushes, the return address; the libc calls' stacks lie below it in the window `W`, `memcpy`'s red zone at `Z`.
-/

namespace X86.Pilot.Realloc

open X86.Sym X86.Code.F.Rustc_rust_realloc_db82aac5 X86.Alloc X86.AllocModel
open X86.Pilot.RustAlloc (flags al8 pow2_dvd not_fresh)
open X86.Pilot.AllocZeroed (okC okC_eval fresh_apart)

@[expose] public section

/-- The frame from the callees' return address up (region 0). -/
def SA : SState := init [56] [(.rsp, .ptr 0 48)]
def SB : SState := init [56] [(.rsp, .ptr 0 8), (.r12, .ptr 0 8)]
def SC : SState := init [56] [(.rsp, .ptr 0 8)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 32 SB
sym_walk wC := run code jumps [] 48 SC
sym_walk wD := run code jumps [] 50 SC

def kept2 : List Reg64 := [.rbp, .r13]

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 0 8) && wA.S0.reg .rdx == some (.reg .rcx) &&
    wA.S0.reg .rsi == some (.ite (.not (.cmp .ult .W64 (.reg .rdx) (.lit 9))) (.reg .rdx) (.lit 8)) &&
    wA.S0.reg .rsp == some (.ptr 0 0) && wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .r12 == some (.ptr 0 8) &&
    wA.S0.reg .r14 == some (.reg .rcx) && wA.S0.reg .r15 == some (.reg .rsi) &&
    kept2.all (fun q => wA.S0.reg q == some (.reg q)) && loadSym wA.S0.mem 0 8 8 == .lit 0 &&
    loadSym wA.S0.mem 0 16 8 == .reg .rbx && loadSym wA.S0.mem 0 24 8 == .reg .r12 &&
    loadSym wA.S0.mem 0 32 8 == .reg .r14 && loadSym wA.S0.mem 0 40 8 == .reg .r15 &&
    writesWithin wA.S0 [(0, 0, 48)] && wA.S0.regions == [56] &&
    wA.S1.reg .rdi == some (.reg .rdi) && wA.S1.reg .rsi == some (.reg .rcx) && wA.S1.reg .rsp == some (.ptr 0 48) &&
    wA.S1.reg .rbx == some (.reg .rbx) && wA.S1.reg .r12 == some (.reg .r12) && wA.S1.reg .r14 == some (.reg .r14) &&
    wA.S1.reg .r15 == some (.reg .r15) && kept2.all (fun q => wA.S1.reg q == some (.reg q)) &&
    writesWithin wA.S1 [(0, 8, 48)] && wA.S1.regions == [56]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rdi == some (.load 0 8 8) && wB.S0.reg .rsi == some (.reg .rbx) &&
    wB.S0.reg .rdx == some (.ite (.cmp .ult .W64 (.reg .r15) (.reg .r14)) (.reg .r15) (.reg .r14)) &&
    wB.S0.reg .rsp == some (.ptr 0 0) && wB.S0.reg .rbx == some (.reg .rbx) && wB.S0.reg .r12 == some (.load 0 8 8) &&
    wB.S0.reg .r15 == some (.reg .r15) && kept2.all (fun q => wB.S0.reg q == some (.reg q)) &&
    writesWithin wB.S0 [(0, 0, 8)] && wB.S0.regions == [56] &&
    wB.S1.reg .rax == some (.lit 0) && wB.S1.reg .rsp == some (.ptr 0 56) && wB.S1.reg .rbx == some (.load 0 16 8) &&
    wB.S1.reg .r12 == some (.load 0 24 8) && wB.S1.reg .r14 == some (.load 0 32 8) &&
    wB.S1.reg .r15 == some (.load 0 40 8) && kept2.all (fun q => wB.S1.reg q == some (.reg q)) &&
    wB.S1.mem == []) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rdi == some (.reg .rbx) && wC.S0.reg .rsp == some (.ptr 0 0) &&
    wC.S0.reg .rbx == some (.reg .rbx) && wC.S0.reg .r12 == some (.reg .r12) &&
    wC.S0.reg .r14 == some (.reg .r14) && wC.S0.reg .r15 == some (.reg .r15) &&
    kept2.all (fun q => wC.S0.reg q == some (.reg q)) && writesWithin wC.S0 [(0, 0, 8)] &&
    wC.S0.regions == [56]) = true := by decide +kernel

theorem wD_ok : (wD.S0.reg .rax == some (.reg .r12) && wD.S0.reg .rsp == some (.ptr 0 56) &&
    wD.S0.reg .rbx == some (.load 0 16 8) && wD.S0.reg .r12 == some (.load 0 24 8) &&
    wD.S0.reg .r14 == some (.load 0 32 8) && wD.S0.reg .r15 == some (.load 0 40 8) &&
    kept2.all (fun q => wD.S0.reg q == some (.reg q)) && wD.S0.mem == []) = true := by decide +kernel

theorem kept2_cs : ∀ r ∈ kept2, calleeSaved r = true := by
  intro r hr
  simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rfl

theorem cs_cases : ∀ r, calleeSaved r = true → r = .rbx ∨ r = .r12 ∨ r = .r14 ∨ r = .r15 ∨ r ∈ kept2 := by
  intro r h; cases r <;> simp_all [calleeSaved, kept2]

def ptrOf (m : MachineData) : BitVec 64 := reg m .rdi
def oldOf (m : MachineData) : Nat := (reg m .rsi).toNat
def alignOf (m : MachineData) : Nat := (reg m .rdx).toNat
def newOf (m : MachineData) : Nat := (reg m .rcx).toNat

section
variable [XHostV] [AllocModel]

/-- The libc calls' window, from `stack + 48` below the return address. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 48)
/-- The frame: the callees' return slot, `memptr`, the four pushes. -/
def R (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- `memcpy`'s red zone: 40 bytes below its return address. -/
def Z (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 88

/-- The precondition: `align` a power of two and `new` nonzero (`GlobalAlloc::realloc`'s contract); `ptr` a live
nonnull block of `old` nonzero bytes (a previous allocation's `Layout`), data memory, apart from the registry, the
window and `memcpy`'s red zone; the window (with the return address) and the red zone data memory, not wrapping, apart
from the registry; the stack aligned and DF clear, as at a call. -/
structure Pre (m : MachineData) : Prop where
  al2 : alignOf m = 2 ^ (alignOf m).log2
  nz : newOf m ≠ 0
  o0 : oldOf m ≠ 0
  pNZ : ptrOf m ≠ 0
  live : live m.dmem (ptrOf m) = some (oldOf m)
  pMap : Mapped m.dmem (ptrOf m) (oldOf m)
  pNw : NoWrap (ptrOf m) (oldOf m)
  pG : Apart (ptrOf m) (oldOf m) base size
  pW : Apart (ptrOf m) (oldOf m) (W m) (stack + 56)
  pZ : Apart (ptrOf m) (oldOf m) (Z m) 48
  sp : stack + 48 ≤ (rspOf m).toNat
  zLo : 88 ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W m) (stack + 56)
  wNw : NoWrap (W m) (stack + 56)
  wG : Apart (W m) (stack + 56) base size
  zMap : Mapped m.dmem (Z m) 48
  zNw : NoWrap (Z m) 48
  zG : Apart (Z m) 48 base size
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false

/-- The postcondition, `realloc`'s with `align` in place of 16: null with the registry unchanged and nothing freed;
else a block of `new` bytes at RAX aligned to `align`, holding the old block's first `min old new` bytes, its bytes
past the old block not data memory before, the old block's bytes past it no longer data memory, the registry's entry
moved; every byte outside the two blocks, the registry, the window and the red zone as it was; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (reg m' .rax = 0 → Same m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun q => InRange base size q ∨ InRange (W m) (stack + 48) q) ∧ Saved m m') ∧
  (reg m' .rax ≠ 0 →
    NoWrap (reg m' .rax) (newOf m) ∧ Mapped m'.dmem (reg m' .rax) (newOf m) ∧ Apart (reg m' .rax) (newOf m) base size ∧
    (reg m' .rax).toNat % alignOf m = 0 ∧
    (∀ i < min (oldOf m) (newOf m),
      m'.dmem.get? (reg m' .rax + BitVec.ofNat 64 i) = m.dmem.get? (ptrOf m + BitVec.ofNat 64 i)) ∧
    (∀ i < newOf m, ¬InRange (ptrOf m) (oldOf m) (reg m' .rax + BitVec.ofNat 64 i) →
      m.dmem.get? (reg m' .rax + BitVec.ofNat 64 i) = none) ∧
    (∀ i < oldOf m, ¬InRange (reg m' .rax) (newOf m) (ptrOf m + BitVec.ofNat 64 i) →
      m'.dmem.get? (ptrOf m + BitVec.ofNat 64 i) = none) ∧
    live m'.dmem (reg m' .rax) = some (newOf m) ∧
    (ptrOf m ≠ reg m' .rax → live m'.dmem (ptrOf m) = none) ∧
    (∀ q, q ≠ ptrOf m → q ≠ reg m' .rax → live m'.dmem q = live m.dmem q) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (ptrOf m) (oldOf m) q ∨ InRange (reg m' .rax) (newOf m) q ∨
      InRange base size q ∨ InRange (W m) (stack + 48) q ∨ InRange (Z m) 40 q) ∧
    SavedOut m m' (InRange (ptrOf m) (oldOf m)))

omit [XHostV] in
theorem nat_W {m : MachineData} (hpre : Pre m) :
    (W m).toNat = (rspOf m).toNat - (stack + 48) ∧ (R m).toNat = (rspOf m).toNat - 48 ∧
      (Z m).toNat = (rspOf m).toNat - 88 := by
  have h := hpre.sp
  have hz := hpre.zLo
  refine ⟨?_, ?_, ?_⟩
  · unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · unfold R; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · unfold Z; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

omit [XHostV] in
theorem r_eq (m : MachineData) : R m = W m + BitVec.ofNat 64 stack := by
  unfold R W
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

omit [XHostV] [AllocModel] in
theorem r48 (m : MachineData) : R m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

omit [XHostV] [AllocModel] in
theorem z_eq (m : MachineData) : R m - BitVec.ofNat 64 40 = Z m := by
  unfold R Z
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]

omit [XHostV] in
theorem w_of_r (m : MachineData) : R m - BitVec.ofNat 64 stack = W m := by
  rw [r_eq, BitVec.add_sub_cancel]

omit [XHostV] [AllocModel] in
/-- A byte not data memory after writes in data memory was not data memory before. -/
theorem none_back {d d' : DataMem} {Rg : BitVec 64 → Prop} (hmap : ∀ q, Rg q → (d.get? q).isSome)
    (hf : SameOutside d d' Rg) (hk : Kept d d') {q : BitVec 64} (hq : d'.get? q = none) : d.get? q = none := by
  by_cases h : Rg q
  · have := hk _ (hmap q h)
    rw [hq] at this
    exact absurd this (by decide)
  · rw [← hf q h]; exact hq

omit [XHostV] in
/-- The window's bytes are data memory. -/
theorem w_mapped {m : MachineData} (hpre : Pre m) : ∀ q, InRange (W m) (stack + 56) q → (m.dmem.get? q).isSome := by
  intro q h
  have hw := hpre.wNw
  unfold NoWrap at hw
  rw [inRange_iff hw] at h
  have hm := hpre.wMap (q.toNat - (W m).toNat) (by omega)
  rwa [show W m + BitVec.ofNat 64 (q.toNat - (W m).toNat) = q from by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at hm

omit [XHostV] in
/-- The registry is unchanged by writes outside it. -/
theorem live_keep {d d' : DataMem} {Rg : BitVec 64 → Prop} (hf : SameOutside d d' Rg)
    (hR : ∀ i < size, ¬Rg (base + BitVec.ofNat 64 i)) : ∀ q, live d' q = live d q := by
  intro q
  rw [live_congr fun i hi => hf _ (hR i hi)]

omit [XHostV] in
/-- The window's bytes are not in the registry. -/
theorem w_not_g {m : MachineData} (hpre : Pre m) : ∀ i < size, ¬InRange (W m) (stack + 56) (base + BitVec.ofNat 64 i) :=
  fun i hi => by
    have hn := hpre.wG.notIn hpre.wNw base_nw (n := stack + 56) (o := i) (w := 1) (j := 0) (Nat.le_refl _)
      (by omega) (by decide)
    rwa [BitVec.add_zero] at hn

omit [XHostV] [AllocModel] in
/-- Bytes copied by `memcpy`, byte for byte. -/
theorem get_of_bytesOf {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : bytesOf d' a' n = bytesOf d a n)
    (hm : Mapped d a n) (hm' : Mapped d' a' n) :
    ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  have e := congrArg (fun l => l[i]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at e
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (hm' i hi)
  rw [hb, hb'] at e ⊢
  simp only [Option.getD_some] at e
  rw [e]

/-- The walks' environment: the frame, region 0. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(R m, 56)] (fun _ => 0) (Host.addrOf (k + 32)).toBitVec

/-- **The `realloc` path**: a tail jump after the pops. -/
theorem realloc_path {k : Nat} (hrl : Spec (Labels.label "realloc") ReallocPre ReallocPost) {m : MachineData}
    (hpre : Pre m) {d1 : MachineData} (hmo : Match (EA k m) wA.S1 d1) (hal17 : alignOf m < 17) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data)
      ⟨d1, Labels.label "realloc"⟩ := by
  obtain ⟨hW, hR, hZ⟩ := nat_W hpre
  have hsp := hpre.sp
  have w0 := hpre.wNw
  unfold NoWrap at w0
  have hRm : Mapped m.dmem (R m) 56 := by rw [r_eq]; exact hpre.wMap.shift (by omega)
  have hRn : NoWrap (R m) 56 := by rw [r_eq]; exact hpre.wNw.shift (by omega) (by omega)
  have hwf : (EA k m).WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  ok_split wA_ok with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 hdi1 hsi1 hsp1 hbx1 h121 h141 h151 hk21
    hww1 hr1
  have hf1 : SameOutside m.dmem d1.dmem (InRange (R m + BitVec.ofNat 64 8) 40) :=
    hmo.sameOutside_range hwf hww1 (r := 0) (sz := 56) (lo := 8) (hi := 48) rfl (hRn.mono (by decide)) (by decide)
  have hfW : SameOutside m.dmem d1.dmem (InRange (W m) (stack + 48)) := hf1.mono fun q h => by
    rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact h.widen (by omega) (hpre.wNw.mono (by omega)) (by decide)
  have hk1 : Kept m.dmem d1.dmem := hmo.kept hwf
  have hsp1' : rspOf d1 = rspOf m := (hmo.regs .rsp _ hsp1).trans ((eval_ptr rfl 48).trans (r48 m))
  have hdi1' : reg d1 .rdi = ptrOf m := hmo.regs .rdi _ hdi1
  have hsi1' : reg d1 .rsi = reg m .rcx := hmo.regs .rsi _ hsi1
  have hwin : win d1 = W m + BitVec.ofNat 64 48 := by
    unfold win W
    rw [hsp1']
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hlive1 : ∀ q, live d1.dmem q = live m.dmem q :=
    live_keep hfW fun i hi h => w_not_g hpre i hi (h.mono (by omega))
  have pW := hpre.pW
  have wG := hpre.wG
  unfold Apart at pW wG
  have hpreR : ReallocPre d1 := by
    refine ⟨⟨?_, ?_, ?_, ?_, hmo.df.trans hpre.df⟩, ?_, .inr ⟨oldOf m, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hsp1']; omega
    · rw [hwin]; exact (hpre.wMap.shift (by omega)).of_kept hk1
    · rw [hwin]; exact hpre.wNw.shift (by omega) (by omega)
    · rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsi1']; intro h; exact hpre.nz (by unfold newOf; rw [h]; rfl)
    · rw [hdi1', hlive1]; exact hpre.live
    · rw [hdi1']; exact hpre.pMap.of_kept hk1
    · rw [hdi1']; exact hpre.pNw
    · rw [hdi1']; exact hpre.pG
    · rw [hdi1', hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hnot : ∀ i < 8, ¬InRange (R m + BitVec.ofNat 64 8) 40 (rspOf m + BitVec.ofNat 64 i) := by
    intro i hi h
    rw [← r48 m, BitVec.add_assoc, ← BitVec.ofNat_add,
      inRange_iff (hRn.shift (o := 8) (n' := 40) (by decide) (by decide)), toNat_add_ofNat (R m) 8 (by omega),
      toNat_add_ofNat (R m) (48 + i) (by omega)] at h
    omega
  have hret : retOf d1 = retOf m := by
    unfold retOf
    rw [hsp1', loadInt_congr fun i hi => hf1 _ (hnot i hi)]
  have hold : Alloc.oldOf d1 = oldOf m := by
    unfold Alloc.oldOf; rw [hdi1', hlive1, hpre.live]; rfl
  have hnew : (reg d1 .rsi).toNat = newOf m := by rw [hsi1']; rfl
  have hpk : ∀ i < oldOf m, d1.dmem.get? (ptrOf m + BitVec.ofNat 64 i) = m.dmem.get? (ptrOf m + BitVec.ofNat 64 i) :=
    fun i hi => hfW _ (by
      have hn := hpre.pW.symm.notIn hpre.wNw hpre.pNw (n := stack + 48) (o := i) (w := 1) (j := 0) (by omega)
        (by omega) (by decide)
      rwa [BitVec.add_zero] at hn)
  have hfr : ∀ q, InRange (win d1) stack q → InRange (W m) (stack + 48) q := fun q h => by
    rw [hwin] at h; exact h.widen0 (by omega) (hpre.wNw.mono (by omega))
  have hcs : ∀ r, calleeSaved r = true → reg d1 r = reg m r := fun r hr => by
    rcases cs_cases r hr with rfl | rfl | rfl | rfl | hmem
    · exact hmo.regs .rbx _ hbx1
    · exact hmo.regs .r12 _ h121
    · exact hmo.regs .r14 _ h141
    · exact hmo.regs .r15 _ h151
    · exact hmo.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk21 r hmem))
  refine Eventually.bind (hrl d1 hpreR) fun st2 ⟨hpc2, hsp2, hnull, hok2⟩ => .done _ ⟨?_, ?_, ?_, ?_⟩
  · rw [hpc2, hret]
  · rw [hsp2, hsp1']
  · intro h0
    obtain ⟨hsame, hfr2, hsv2⟩ := hnull h0
    refine ⟨fun q => by rw [hsame q, hlive1 q], (hfW.trans hfr2).mono fun q h => ?_,
      fun r hr => (hsv2.1 r hr).trans (hcs r hr), fun q hq => hsv2.2.1 q (fun h => h) (hk1 q hq),
      hsv2.2.2.trans (hmo.df)⟩
    rcases h with h | h | h | h
    · exact .inr h
    · exact h.elim
    · exact .inl h
    · exact .inr (hfr q h)
  · intro h0
    obtain ⟨hnw, hmp, hap, h16, hcp, hpast, hgone, hlv, hlvp, hlvq, hfr2, hsv2, -⟩ := hok2 h0
    rw [hnew] at hnw hmp hap hcp hpast hgone hlv hfr2
    rw [hold] at hcp hpast hgone hfr2 hsv2
    rw [hdi1'] at hcp hpast hgone hlvp hlvq hfr2 hsv2
    refine ⟨hnw, hmp, hap, ?_, fun i hi => (hcp i hi).trans (hpk i (by omega)), fun i hi hn => ?_, hgone, hlv,
      fun hne => hlvp hpre.pNZ hne, fun q h1 h2 => (hlvq q h1 h2).trans (hlive1 q),
      (hfW.trans hfr2).mono fun q h => ?_, fun r hr => (hsv2.1 r hr).trans (hcs r hr),
      fun q hq hm => hsv2.2.1 q hq (hk1 q hm), hsv2.2.2.trans hmo.df⟩
    · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (pow2_dvd (j := 4) hpre.al2 (by omega))
        (Nat.dvd_of_mod_eq_zero h16))
    · exact none_back (fun q h => w_mapped hpre q (h.mono (by omega))) hfW hk1 (hpast i hi hn)
    · rcases h with h | (h | h) | h | h
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl (hfr q h))))

/-- After `posix_memalign`, its effect stated over the entry machine. -/
structure AtB (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 32)
  rsp : rspOf st.data = R m + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = R m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = ptrOf m
  r14 : reg st.data .r14 = reg m .rcx
  r15 : reg st.data .r15 = reg m .rsi
  cs : ∀ r ∈ kept2, reg st.data r = reg m r
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem
  w16 : word st.data.dmem (R m + BitVec.ofNat 64 16) = reg m .rbx
  w24 : word st.data.dmem (R m + BitVec.ofNat 64 24) = reg m .r12
  w32 : word st.data.dmem (R m + BitVec.ofNat 64 32) = reg m .r14
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = reg m .r15
  w48 : word st.data.dmem (R m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
  ok : (reg st.data .rax).toNat % 2 ^ 32 = 0 → word st.data.dmem (R m + BitVec.ofNat 64 8) ≠ 0 ∧
    Fresh m.dmem st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 8)) (newOf m) ∧
    (word st.data.dmem (R m + BitVec.ofNat 64 8)).toNat % alignOf m = 0 ∧
    Adds m.dmem st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 8)) (newOf m) ∧
    SameOutside m.dmem st.data.dmem (fun q => InRange (word st.data.dmem (R m + BitVec.ofNat 64 8)) (newOf m) q ∨
      InRange base size q ∨ InRange (W m) (stack + 48) q)
  fail : (reg st.data .rax).toNat % 2 ^ 32 ≠ 0 → Same m.dmem st.data.dmem ∧
    SameOutside m.dmem st.data.dmem (fun q => InRange base size q ∨ InRange (W m) (stack + 48) q)

/-- **To `posix_memalign` and back.** -/
theorem toB {k : Nat} (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre PosixMemalignPost)
    {m : MachineData} (hpre : Pre m) (st1 : MachineState) (hm1' : Match (EA k m) wA.S0 st1.data)
    (hpc1 : Stop.Ok (EA k m) k st1 (.call "posix_memalign" 32)) :
    Eventually (stepX) (AtB k m) st1 := by
  obtain ⟨hW, hR, hZ⟩ := nat_W hpre
  have hsp := hpre.sp
  have w0 := hpre.wNw
  unfold NoWrap at w0
  have hRm : Mapped m.dmem (R m) 56 := by rw [r_eq]; exact hpre.wMap.shift (by omega)
  have hRn : NoWrap (R m) 56 := by rw [r_eq]; exact hpre.wNw.shift (by omega) (by omega)
  have hwf : (EA k m).WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have rW : ∀ q, InRange (R m) 48 q → InRange (W m) (stack + 48) q := fun q h => by
    rw [r_eq] at h; exact h.widen (by omega) (hpre.wNw.mono (by omega)) (by decide)
  ok_split wA_ok with hdi0 hdx0 hsi0 hsp0 hbx0 h120 h140 h150 hk20 hw8 hw16 hw24 hw32 hw40 hww0 hr0 b0 b1 b2 b3 b4
    b5 b6 b7 b8 b9
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R m) 48) := by
    have h := hm1'.sameOutside_range hwf hww0 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hRn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hfW : SameOutside m.dmem st1.data.dmem (InRange (W m) (stack + 48)) := hf1.mono rW
  have hk1 : Kept m.dmem st1.data.dmem := hm1'.kept hwf
  have hsp1' : rspOf st1.data = R m := (hm1'.regs .rsp _ hsp0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hdi1' : reg st1.data .rdi = R m + BitVec.ofNat 64 8 := (hm1'.regs .rdi _ hdi0).trans (eval_ptr rfl 8)
  have hdx1' : reg st1.data .rdx = reg m .rcx := hm1'.regs .rdx _ hdx0
  have hsi1' : (reg st1.data .rsi).toNat = if alignOf m < 9 then 8 else alignOf m := by
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [hm1'.regs .rsi _ hsi0]
    show (if (SBool.not (SBool.cmp .ult .W64 (.reg .rdx) (.lit 9))).eval (EA k m) then reg m .rdx
      else BitVec.ofNat 64 8).toNat = _
    have e : (SBool.not (SBool.cmp .ult .W64 (.reg .rdx) (.lit 9))).eval (EA k m) = !decide (alignOf m < 9) := by
      simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
      rfl
    rw [e]
    unfold alignOf
    by_cases h : (reg m .rdx).toNat < 9 <;> simp [h]
  have hwin1 : win st1.data = W m := by unfold win; rw [hsp1', w_of_r]
  have wG := hpre.wG
  unfold Apart at wG
  have hpreP : PosixMemalignPre st1.data := by
    refine ⟨⟨?_, ?_, ?_, ?_, hm1'.df.trans hpre.df⟩, ?_, ?_, ?_, ?_⟩
    · rw [hsp1']; omega
    · rw [hwin1]; exact (hpre.wMap.mono (by omega)).of_kept hk1
    · rw [hwin1]; exact hpre.wNw.mono (by omega)
    · rw [hwin1]; exact hpre.wG.mono (by omega) (Nat.le_refl _)
    · rw [hdi1']; exact (hRm.shift (by omega)).of_kept hk1
    · rw [hdi1']; exact hRn.shift (by omega) (by decide)
    · rw [hdi1', hwin1]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hdi1', r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold Apart
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  refine call_leaf hpc1 hpm hpreP fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hok0, hfail, hsv2⟩ := hQ
  rw [hdi1'] at hok0
  have hlive1 : ∀ q, live st1.data.dmem q = live m.dmem q :=
    live_keep hfW fun i hi h => w_not_g hpre i hi (h.mono (by omega))
  have hw1 : ∀ o, o + 8 ≤ 56 →
      word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval (EA k m) :=
    fun o ho => hm1'.word hwf (r := 0) (sz := 56) (by rw [hr0]; rfl) rfl ho
  have hst : ∀ o, 16 ≤ o → o + 8 ≤ 56 → ∀ r : BitVec 64 → Prop,
      SameOutside st1.data.dmem st2.data.dmem
        (fun q => r q ∨ InRange base size q ∨ InRange (win st1.data) stack q) →
      (∀ i < 8, ¬r (R m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) →
      word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st1.data.dmem (R m + BitVec.ofNat 64 o) := by
    intro o h1 h2 r hfr hr
    refine hfr.word fun i hi => ?_
    rintro (h | h | h)
    · exact hr i hi h
    · rw [r_eq, BitVec.add_assoc (W m), ← BitVec.ofNat_add] at h
      exact (hpre.wG.symm.notIn base_nw hpre.wNw (Nat.le_refl _) (by omega) hi) h
    · rw [hwin1, r_eq, BitVec.add_assoc (W m), ← BitVec.ofNat_add, inRange_iff (hpre.wNw.mono (by omega)),
        toNat_add_ofNat (W m + BitVec.ofNat 64 (stack + o)) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat (W m) (stack + o) (by omega)] at h
      omega
  have hret1 : word st1.data.dmem (R m + BitVec.ofNat 64 48) = word m.dmem (rspOf m) := by
    have hnot : ∀ i < 8, ¬InRange (R m) 48 (R m + BitVec.ofNat 64 48 + BitVec.ofNat 64 i) := by
      intro i hi h
      rw [inRange_iff (hRn.mono (by decide)),
        toNat_add_ofNat (R m + BitVec.ofNat 64 48) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat (R m) 48 (by omega)] at h
      omega
    rw [hf1.word hnot, r48]
  have mb : ∀ o, o < 56 → (st1.data.dmem.get? (R m + BitVec.ofNat 64 o)).isSome := fun o ho =>
    (hRm.of_kept hk1) o ho
  have surv : ∀ o, 16 ≤ o → o + 8 ≤ 56 → word st2.data.dmem (R m + BitVec.ofNat 64 o) =
      word st1.data.dmem (R m + BitVec.ofNat 64 o) := by
    intro o h1 h2
    by_cases hr : (reg st2.data .rax).toNat % 2 ^ 32 = 0
    · obtain ⟨_, hF, _, _, hfr⟩ := hok0 hr
      refine hst o h1 h2 _ hfr fun i hi h => ?_
      rcases h with h | h
      · rw [inRange_iff (hRn.shift (by omega) (by decide)), toNat_add_ofNat (R m) 8 (by omega),
          toNat_add_ofNat (R m + BitVec.ofNat 64 o) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat (R m) o (by omega)] at h
        omega
      · exact not_fresh hF (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact mb (o + i) (by omega)) h
    · exact hst o h1 h2 (fun _ => False) (hfail hr).2 fun _ _ h => h
  refine ⟨hpc2, hsp2.trans (by rw [hsp1']),
    (hsv2.1 .r12 rfl).trans ((hm1'.regs .r12 _ h120).trans (eval_ptr rfl 8)),
    (hsv2.1 .rbx rfl).trans (hm1'.regs .rbx _ hbx0), (hsv2.1 .r14 rfl).trans (hm1'.regs .r14 _ h140),
    (hsv2.1 .r15 rfl).trans (hm1'.regs .r15 _ h150),
    fun r hr => (hsv2.1 r (kept2_cs r hr)).trans (hm1'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk20 r hr))),
    hsv2.2.2.trans (hm1'.df), hk1.trans hsv2.2.1, ?_, ?_, ?_, ?_, ?_, fun hr => ?_, fun hr => ?_⟩
  · rw [surv 16 (by decide) (by decide), hw1 16 (by decide), hw16]; rfl
  · rw [surv 24 (by decide) (by decide), hw1 24 (by decide), hw24]; rfl
  · rw [surv 32 (by decide) (by decide), hw1 32 (by decide), hw32]; rfl
  · rw [surv 40 (by decide) (by decide), hw1 40 (by decide), hw40]; rfl
  · rw [surv 48 (by decide) (by decide), hret1]
  · obtain ⟨hp0, hF, hal, hadd, hfr⟩ := hok0 hr
    rw [hdx1'] at hF hadd hfr
    obtain ⟨hpw, h8, hdv⟩ := al8 hpre.al2
    have hWm : ∀ q, InRange (W m) (stack + 48) q → (m.dmem.get? q).isSome := fun q h =>
      w_mapped hpre q (h.mono (by omega))
    refine ⟨hp0, ⟨hF.1, fun i hi => none_back hWm hfW hk1 (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩, ?_,
      ⟨hadd.1, fun q hq => (hadd.2 q hq).trans (hlive1 q),
          (hlive1 _).symm.trans hadd.3⟩, (hfW.trans hfr).mono fun q h => ?_⟩
    · have := hal (hsi1' ▸ hpw) (hsi1' ▸ h8)
      rw [hsi1'] at this
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdv (Nat.dvd_of_mod_eq_zero this))
    · rcases h with h | ((h | h) | h | h)
      · exact .inr (.inr h)
      · exact .inr (.inr (rW q ((h.widen (by omega) (hRn.mono (by decide)) (by decide)))))
      · exact .inl h
      · exact .inr (.inl h)
      · rw [hwin1] at h; exact .inr (.inr (h.mono (by omega)))
  · obtain ⟨hsame, hfr⟩ := hfail hr
    refine ⟨fun q => by rw [hsame q, hlive1 q], (hfW.trans hfr).mono fun q h => ?_⟩
    rcases h with h | (h | h | h)
    · exact .inr h
    · exact h.elim
    · exact .inl h
    · rw [hwin1] at h; exact .inr (h.mono (by omega))

/-- After `memcpy`: the new block holds the old one's first `min old new` bytes. -/
structure AtC (k : Nat) (m : MachineData) (a : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 48)
  rsp : rspOf st.data = R m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = ptrOf m
  r12 : reg st.data .r12 = a
  cs : ∀ r ∈ kept2, reg st.data r = reg m r
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem
  w16 : word st.data.dmem (R m + BitVec.ofNat 64 16) = reg m .rbx
  w24 : word st.data.dmem (R m + BitVec.ofNat 64 24) = reg m .r12
  w32 : word st.data.dmem (R m + BitVec.ofNat 64 32) = reg m .r14
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = reg m .r15
  w48 : word st.data.dmem (R m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
  a0 : a ≠ 0
  fresh : Fresh m.dmem st.data.dmem a (newOf m)
  al : a.toNat % alignOf m = 0
  adds : Adds m.dmem st.data.dmem a (newOf m)
  copy : ∀ i < min (oldOf m) (newOf m), st.data.dmem.get? (a + BitVec.ofNat 64 i) =
    m.dmem.get? (ptrOf m + BitVec.ofNat 64 i)
  frame : SameOutside m.dmem st.data.dmem (fun q => InRange a (newOf m) q ∨ InRange base size q ∨
    InRange (W m) (stack + 48) q ∨ InRange (Z m) 40 q)

/-- `wB`'s environment. -/
abbrev EB (k : Nat) (m d : MachineData) : Env :=
  Env.ofMachine d [(R m, 56)] (fun _ => 0) (Host.addrOf (k + 48)).toBitVec

/-- **On success, `memcpy`.** -/
theorem cStep {k : Nat} (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData}
    (hpre : Pre m) (st2 : MachineState) (hB : AtB k m st2) (st3 : MachineState)
    (hm3 : Match (EB k m st2.data) wB.S0 st3.data)
    (hok : okC.eval (EB k m st2.data) = true) (hpc3 : Stop.Ok (EB k m st2.data) k st3 (.call "memcpy" 48)) :
    Eventually (stepX) (AtC k m (word st2.data.dmem (R m + BitVec.ofNat 64 8))) st3 := by
  obtain ⟨hW, hR, hZ⟩ := nat_W hpre
  have hsp := hpre.sp
  have w0 := hpre.wNw
  have hal := hpre.al
  unfold NoWrap at w0
  have hRn : NoWrap (R m) 56 := by rw [r_eq]; exact hpre.wNw.shift (by omega) (by omega)
  have hRm2 : Mapped st2.data.dmem (R m) 56 := (by rw [r_eq]; exact hpre.wMap.shift (by omega) :
    Mapped m.dmem (R m) 56).of_kept hB.kept
  have hwf2 : (EB k m st2.data).WF := Env.wf_of ⟨⟨hRm2, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hl8 : (EB k m st2.data).load 0 8 8 = word st2.data.dmem (R m + BitVec.ofNat 64 8) :=
    load_eq (r := 0) rfl hRm2 (by decide)
  rw [okC_eval, hl8] at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, Bool.not_not, beq_iff_eq] at hok
  obtain ⟨_, hr⟩ := hok
  obtain ⟨hp0, hF, hal2, hadd, hfr⟩ := hB.ok hr
  generalize ha : word st2.data.dmem (R m + BitVec.ofNat 64 8) = a at hp0 hF hal2 hadd hfr hl8 ⊢
  have hn0 : 0 < newOf m := Nat.pos_of_ne_zero hpre.nz
  have ho0 : 0 < oldOf m := Nat.pos_of_ne_zero hpre.o0
  ok_split wB_ok with hdi3 hsi3 hdx3 hsp3 hbx3 h123 h153 hk23 hww3 hr3 c0 c1 c2 c3 c4 c5 c6 c7
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (R m) 8) := by
    have h := hm3.sameOutside_range hwf2 hww3 (r := 0) (sz := 56) (lo := 0) (hi := 8) rfl (hRn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
  have hkm3 : Kept m.dmem st3.data.dmem := hB.kept.trans hk3
  have hsp3' : rspOf st3.data = R m := (hm3.regs .rsp _ hsp3).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hdst : Memcpy.dst st3.data = a := (hm3.regs .rdi _ hdi3).trans hl8
  have hsrc : Memcpy.src st3.data = ptrOf m := (hm3.regs .rsi _ hsi3).trans hB.rbx
  have hlen : Memcpy.len st3.data = min (oldOf m) (newOf m) := by
    show (st3.data.regs.get64 .rdx).toNat = _
    rw [hm3.regs .rdx _ hdx3]
    show (if (SBool.cmp .ult .W64 (.reg .r15) (.reg .r14)).eval (EB k m st2.data) then reg st2.data .r15
      else reg st2.data .r14).toNat = _
    have e : (SBool.cmp .ult .W64 (.reg .r15) (.reg .r14)).eval (EB k m st2.data) =
        decide ((reg st2.data .r15).toNat < (reg st2.data .r14).toNat) := by
      simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
      rfl
    rw [e, hB.r15, hB.r14]
    unfold oldOf newOf
    by_cases h : (reg m .rsi).toNat < (reg m .rcx).toNat <;> simp [h] <;> omega
  have hzone : Memcpy.zone st3.data = Z m := by unfold Memcpy.zone; rw [hsp3', z_eq]
  have hap : Apart a (newOf m) (ptrOf m) (oldOf m) := fresh_apart hF hn0 hpre.pMap ho0 hpre.pNw
  have haz : Apart a (newOf m) (Z m) 48 := fresh_apart hF hn0 hpre.zMap (by decide) hpre.zNw
  have hmin1 : min (oldOf m) (newOf m) ≤ newOf m := Nat.min_le_right _ _
  have hmin2 : min (oldOf m) (newOf m) ≤ oldOf m := Nat.min_le_left _ _
  have hpreM : Memcpy.Pre st3.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdst, hlen]; exact (hF.2.2.1.of_kept hk3).mono hmin1
    · rw [hdst, hlen]; exact hF.1.mono hmin1
    · rw [hsrc, hlen]; exact (hpre.pMap.of_kept hkm3).mono hmin2
    · rw [hsrc, hlen]; exact hpre.pNw.mono hmin2
    · rw [hdst, hsrc, hlen]; exact hap.mono hmin1 hmin2
    · rw [hzone]; exact hpre.zMap.of_kept hkm3
    · rw [hzone]; exact hpre.zNw
    · rw [hdst, hlen, hzone]; exact haz.mono hmin1 (Nat.le_refl _)
    · rw [hsrc, hlen, hzone]; exact hpre.pZ.mono hmin2 (Nat.le_refl _)
    · rw [hsp3', hR]; omega
    · exact hm3.df.trans (hB.df.trans hpre.df)
  have hlive3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q :=
    live_keep hf3 fun i hi h => w_not_g hpre i hi (by rw [r_eq] at h; exact h.widen (by omega) hpre.wNw (by decide))
  have pk3 : ∀ i < oldOf m, st3.data.dmem.get? (ptrOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (ptrOf m + BitVec.ofNat 64 i) := by
    intro i hi
    rw [hf3 _ fun h => ?_, hfr _ fun h => ?_]
    · rcases h with h | h | h
      · exact not_fresh hF (hpre.pMap i hi) h
      · have hn := hpre.pG.symm.notIn base_nw hpre.pNw (n := size) (o := i) (w := 1) (j := 0) (Nat.le_refl _)
          (by omega) (by decide)
        rw [BitVec.add_zero] at hn
        exact hn h
      · have hn := hpre.pW.symm.notIn hpre.wNw hpre.pNw (n := stack + 48) (o := i) (w := 1) (j := 0) (by omega)
          (by omega) (by decide)
        rw [BitVec.add_zero] at hn
        exact hn h
    · rw [r_eq] at h
      have hn := hpre.pW.symm.notIn hpre.wNw hpre.pNw (n := stack + 56) (o := i) (w := 1) (j := 0) (Nat.le_refl _)
        (by omega) (by decide)
      rw [BitVec.add_zero] at hn
      exact hn (h.widen (by omega) hpre.wNw (by decide))
  refine call_leaf hpc3 hmc hpreM fun st4 hpc4 hsp4 hQ => .done _ ?_
  obtain ⟨hbytes, _, hfr4, hsv4⟩ := hQ
  rw [hdst, hsrc, hlen] at hbytes
  rw [hdst, hlen, hzone] at hfr4
  have hk4 : Kept m.dmem st4.data.dmem := hkm3.trans hsv4.2.1
  have hlive4 : ∀ q, live st4.data.dmem q = live st3.data.dmem q :=
    live_keep hfr4 fun i hi h => by
      rcases h with h | h
      · have hn := hF.2.2.2.notIn hF.1 base_nw (n := min (oldOf m) (newOf m)) (o := i) (w := 1) (j := 0) hmin1
          (by omega)
          (by decide)
        rw [BitVec.add_zero] at hn
        exact hn h
      · have hn := hpre.zG.notIn hpre.zNw base_nw (n := 40) (o := i) (w := 1) (j := 0) (by decide) (by omega)
          (by decide)
        rw [BitVec.add_zero] at hn
        exact hn h
  have surv : ∀ o, 16 ≤ o → o + 8 ≤ 56 → word st4.data.dmem (R m + BitVec.ofNat 64 o) =
      word st2.data.dmem (R m + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [hfr4.word fun i hi h => ?_, hf3.word fun i hi h => ?_]
    · rw [inRange_iff (hRn.mono (by decide)),
        toNat_add_ofNat (R m + BitVec.ofNat 64 o) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat (R m) o (by omega)] at h
      omega
    · rcases h with h | h
      · exact not_fresh hF (by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hpre.wMap (stack + (o + i)) (by omega)) (h.mono hmin1)
      · have hz40 : NoWrap (Z m) 40 := hpre.zNw.mono (by decide)
        have hzl := hpre.zLo
        rw [inRange_iff hz40, hZ,
          toNat_add_ofNat (R m + BitVec.ofNat 64 o) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat (R m) o (by omega)] at h
        omega
  have hlA : ∀ q, live st4.data.dmem q = live st2.data.dmem q := fun q => (hlive4 q).trans (hlive3 q)
  subst ha
  refine ⟨hpc4, hsp4.trans (by rw [hsp3']), (hsv4.1 .rbx rfl).trans ((hm3.regs .rbx _ hbx3).trans hB.rbx),
    (hsv4.1 .r12 rfl).trans ((hm3.regs .r12 _ h123).trans hl8),
    fun r hr => (hsv4.1 r (kept2_cs r hr)).trans ((hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk23 r hr))).trans
      (hB.cs r hr)), hsv4.2.2.trans (hm3.df.trans hB.df), hk4,
    by rw [surv 16 (by decide) (by decide)]; exact hB.w16, by rw [surv 24 (by decide) (by decide)]; exact hB.w24,
    by rw [surv 32 (by decide) (by decide)]; exact hB.w32, by rw [surv 40 (by decide) (by decide)]; exact hB.w40,
    by rw [surv 48 (by decide) (by decide)]; exact hB.w48, hp0,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hk3.trans hsv4.2.1), hF.2.2.2⟩, hal2,
    ⟨(hlA _).trans hadd.1, fun q hq => (hlA q).trans (hadd.2 q hq), hadd.3⟩, fun i hi => ?_, ?_⟩
  · rw [get_of_bytesOf hbytes ((hpre.pMap.of_kept hkm3).mono hmin2)
      ((hF.2.2.1.of_kept (hk3.trans hsv4.2.1)).mono hmin1) i hi,
      pk3 i (by omega)]
  · refine ((hfr.trans hf3).trans hfr4).mono fun q h => ?_
    rcases h with ((h | h | h) | h) | (h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · rw [r_eq] at h
      exact .inr (.inr (.inl (h.widen (by omega) (hpre.wNw.mono (by omega)) (by decide))))
    · exact .inl (h.mono hmin1)
    · exact .inr (.inr (.inr h))

/-- **After `memcpy`: `free` of the old block, then the return.** -/
theorem fromC {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {a : BitVec 64} (st4 : MachineState) (hC : AtC k m a st4) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data)
      st4 := by
  obtain ⟨hW, hR, hZ⟩ := nat_W hpre
  have hsp := hpre.sp
  have w0 := hpre.wNw
  unfold NoWrap at w0
  have hRn : NoWrap (R m) 56 := by rw [r_eq]; exact hpre.wNw.shift (by omega) (by omega)
  have hRm : Mapped m.dmem (R m) 56 := by rw [r_eq]; exact hpre.wMap.shift (by omega)
  have hn0 : 0 < newOf m := Nat.pos_of_ne_zero hpre.nz
  have ho0 : 0 < oldOf m := Nat.pos_of_ne_zero hpre.o0
  let EC := Env.ofMachine st4.data [(R m, 56)] (fun _ => 0) (Host.addrOf (k + 50)).toBitVec
  have hRm4 : Mapped st4.data.dmem (R m) 56 := hRm.of_kept hC.kept
  have hwf4 : EC.WF := Env.wf_of ⟨⟨hRm4, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm4 : Match EC SC st4.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hC.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wC_ok with hdi5 hsp5 hbx5 h125 h145 h155 hk25 hww5 hr5
  refine walk_then hp wC hwf4 (by walk_ret) hC.pc hm4 ⟨fun st5 ⟨hm5, _, hpc5⟩ => ?_, trivial⟩
  have hf5 : SameOutside st4.data.dmem st5.data.dmem (InRange (R m) 8) := by
    have h := hm5.sameOutside_range hwf4 hww5 (r := 0) (sz := 56) (lo := 0) (hi := 8) rfl (hRn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk5 : Kept st4.data.dmem st5.data.dmem := hm5.kept hwf4
  have hkm5 : Kept m.dmem st5.data.dmem := hC.kept.trans hk5
  have hsp5' : rspOf st5.data = R m := (hm5.regs .rsp _ hsp5).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hdi5' : reg st5.data .rdi = ptrOf m := (hm5.regs .rdi _ hdi5).trans hC.rbx
  have hwin5 : win st5.data = W m := by unfold win; rw [hsp5', w_of_r]
  have hRW : ∀ q, InRange (R m) 8 q → InRange (W m) (stack + 48) q := fun q h => by
    rw [r_eq] at h; exact h.widen (by omega) (hpre.wNw.mono (by omega)) (by decide)
  have hlive5 : ∀ q, live st5.data.dmem q = live st4.data.dmem q :=
    live_keep hf5 fun i hi h => w_not_g hpre i hi ((hRW _ h).mono (by omega))
  have hpa : ptrOf m ≠ a := fun h => by
    have := hC.fresh.2.1 0 hn0
    rw [← h, BitVec.add_zero] at this
    have hm0 := hpre.pMap 0 ho0
    rw [BitVec.add_zero, this] at hm0
    exact absurd hm0 (by decide)
  have hlp : live st5.data.dmem (ptrOf m) = some (oldOf m) := by
    rw [hlive5, hC.adds.2 _ hpa]; exact hpre.live
  have wG := hpre.wG
  have pW := hpre.pW
  unfold Apart at wG pW
  have hpreF : FreePre st5.data := by
    refine ⟨⟨?_, ?_, ?_, ?_, hm5.df.trans (hC.df.trans hpre.df)⟩, .inr ⟨oldOf m, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hsp5']; omega
    · rw [hwin5]; exact (hpre.wMap.mono (by omega)).of_kept hkm5
    · rw [hwin5]; exact hpre.wNw.mono (by omega)
    · rw [hwin5]; exact hpre.wG.mono (by omega) (Nat.le_refl _)
    · rw [hdi5']; exact hlp
    · rw [hdi5']; exact hpre.pMap.of_kept hkm5
    · rw [hdi5']; exact hpre.pNw
    · rw [hdi5']; exact hpre.pG
    · rw [hdi5', hwin5]; exact hpre.pW.mono (Nat.le_refl _) (by omega)
  refine call_leaf hpc5 hfree hpreF fun st6 hpc6 hsp6 hQ => ?_
  obtain ⟨-, hlb⟩ := hQ
  rw [hdi5'] at hlb
  obtain ⟨hgone, hlnone, hlkeep, hfr6, hsv6⟩ := hlb (oldOf m) hlp hpre.pNZ
  unfold AFrame at hfr6
  rw [hwin5] at hfr6
  have hap : Apart a (newOf m) (ptrOf m) (oldOf m) := fresh_apart hC.fresh hn0 hpre.pMap ho0 hpre.pNw
  have hnotP : ∀ i < newOf m, ¬InRange (ptrOf m) (oldOf m) (a + BitVec.ofNat 64 i) := fun i hi => by
    have hn := hap.symm.notIn hpre.pNw hC.fresh.1 (n := oldOf m) (o := i) (w := 1) (j := 0) (Nat.le_refl _)
      (by omega) (by decide)
    rwa [BitVec.add_zero] at hn
  have hRm6 : Mapped st6.data.dmem (R m) 56 := fun i hi => hsv6.2.1 _ (fun h => by
    have hn := hpre.pW.notIn hpre.pNw hpre.wNw (n := oldOf m) (o := stack + i) (w := 1) (j := 0) (Nat.le_refl _)
      (by omega) (by decide)
    rw [BitVec.add_zero] at hn
    rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact hn h) (hRm.of_kept hkm5 i hi)
  let ED := Env.ofMachine st6.data [(R m, 56)] (fun _ => 0) 0
  have hwf6 : ED.WF := Env.wf_of ⟨⟨hRm6, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hsp6' : rspOf st6.data = R m + BitVec.ofNat 64 8 := hsp6.trans (by rw [hsp5'])
  have hm6 : Match ED SC st6.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp6'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have surv : ∀ o, 16 ≤ o → o + 8 ≤ 56 → word st6.data.dmem (R m + BitVec.ofNat 64 o) =
      word st4.data.dmem (R m + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [hfr6.word fun i hi h => ?_, hf5.word fun i hi h => ?_]
    · rw [inRange_iff (hRn.mono (by decide)),
        toNat_add_ofNat (R m + BitVec.ofNat 64 o) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat (R m) o (by omega)] at h
      omega
    · have e : R m + BitVec.ofNat 64 o + BitVec.ofNat 64 i = W m + BitVec.ofNat 64 (stack + o) + BitVec.ofNat 64 i := by
        rw [r_eq, BitVec.add_assoc (W m), ← BitVec.ofNat_add]
      rw [e] at h
      rcases h with h | h | h
      · exact (hpre.pW.notIn hpre.pNw hpre.wNw (Nat.le_refl _) (by omega) hi) h
      · exact (hpre.wG.symm.notIn base_nw hpre.wNw (Nat.le_refl _) (by omega) hi) h
      · rw [inRange_iff (hpre.wNw.mono (by omega)),
          toNat_add_ofNat (W m + BitVec.ofNat 64 (stack + o)) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat (W m) (stack + o) (by omega)] at h
        omega
  have hlK6 : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval ED = word st6.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hRm6 ho
  ok_split wD_ok with hax7 hsp7 hbx7 h127 h147 h157 hk27 hm7
  refine walk_then hp wD hwf6 (by walk_ret) hpc6 hm6 ⟨fun st7 ⟨hm7', _, hpc7⟩ => .done _ ?_, trivial⟩
  have hd7 : st7.data.dmem = st6.data.dmem := Match.dmem_eq hm7' hwf6 hm7
  have hax : reg st7.data .rax = a := by
    rw [show reg st7.data .rax = _ from hm7'.regs .rax _ hax7]
    show reg st6.data .r12 = _
    exact (hsv6.1 .r12 rfl).trans ((hm5.regs .r12 _ h125).trans hC.r12)
  have hlive6 : ∀ q, q ≠ ptrOf m → live st6.data.dmem q = live st4.data.dmem q := fun q hq =>
    (hlkeep q hq).trans (hlive5 q)
  have hfa : ∀ i < newOf m,
      st6.data.dmem.get? (a + BitVec.ofNat 64 i) = st4.data.dmem.get? (a + BitVec.ofNat 64 i) := by
    intro i hi
    have hWm : ∀ j < stack + 56, (m.dmem.get? (W m + BitVec.ofNat 64 j)).isSome := hpre.wMap
    rw [hfr6 _ fun h => ?_, hf5 _ fun h => ?_]
    · exact not_fresh hC.fresh (by
        rw [inRange_iff (hRn.mono (n' := 8) (by decide))] at h
        have hq := hRm (((a + BitVec.ofNat 64 i).toNat - (R m).toNat)) (by omega)
        rwa [show R m + BitVec.ofNat 64 ((a + BitVec.ofNat 64 i).toNat - (R m).toNat) = a + BitVec.ofNat 64 i from by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at hq) (by
        rw [inRange_iff hC.fresh.1, toNat_add_ofNat _ _ (by have := hC.fresh.1; unfold NoWrap at this; omega)]
        omega)
    · rcases h with h | h | h
      · exact hnotP i hi h
      · have hn := hC.fresh.2.2.2.symm.notIn base_nw hC.fresh.1 (n := size) (o := i) (w := 1) (j := 0)
          (Nat.le_refl _) (by omega) (by decide)
        rw [BitVec.add_zero] at hn
        exact hn h
      · exact not_fresh hC.fresh (by
          rw [inRange_iff (hpre.wNw.mono (n' := stack) (by omega))] at h
          have hq := hWm (((a + BitVec.ofNat 64 i).toNat - (W m).toNat)) (by omega)
          rwa [show W m + BitVec.ofNat 64 ((a + BitVec.ofNat 64 i).toNat - (W m).toNat) = a + BitVec.ofNat 64 i from by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at hq) (by
          rw [inRange_iff hC.fresh.1, toNat_add_ofNat _ _ (by have := hC.fresh.1; unfold NoWrap at this; omega)]
          omega)
  have hpc7' : st7.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval ED) := hpc7
  refine ⟨by rw [hpc7', hlK6 48 (by decide), surv 48 (by decide) (by decide), hC.w48]; rfl, ?_,
    fun h => absurd (hax.symm.trans h) hC.a0, fun _ => ?_⟩
  · rw [show rspOf st7.data = _ from hm7'.regs .rsp _ hsp7]
    refine (eval_ptr (env := ED) (r := 0) (sz := 56) rfl 56).trans ?_
    rw [← r48 m, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hax, hd7]
  refine ⟨hC.fresh.1, fun i hi => hsv6.2.1 _ (hnotP i hi) (hk5 _ (hC.fresh.2.2.1 i hi)), hC.fresh.2.2.2, hC.al,
    fun i hi => (hfa i (by omega)).trans (hC.copy i hi), fun i hi _ => hC.fresh.2.1 i hi,
    fun i hi _ => hgone i hi, ?_, fun _ => hlnone, fun q h1 h2 => (hlive6 q h1).trans (hC.adds.2 q h2), ?_,
    fun r hr => ?_, fun q hq hm => by rw [hd7]; exact hsv6.2.1 q hq (hk5 q (hC.kept q hm)),
    hm7'.df.trans (hsv6.2.2.trans (hm5.df.trans hC.df))⟩
  · rw [hlive6 _ hpa.symm]; exact hC.adds.1
  · refine ((hC.frame.trans hf5).trans hfr6).mono fun q h => ?_
    rcases h with ((h | h | h | h) | h) | (h | h | h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inr (.inr (.inl (hRW q h))))
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl (h.mono (by omega)))))
  · rcases cs_cases r hr with rfl | rfl | rfl | rfl | hmem
    · exact (show reg st7.data .rbx = _ from hm7'.regs .rbx _ hbx7).trans
        (by rw [hlK6 16 (by decide), surv 16 (by decide) (by decide), hC.w16])
    · exact (show reg st7.data .r12 = _ from hm7'.regs .r12 _ h127).trans
        (by rw [hlK6 24 (by decide), surv 24 (by decide) (by decide), hC.w24])
    · exact (show reg st7.data .r14 = _ from hm7'.regs .r14 _ h147).trans
        (by rw [hlK6 32 (by decide), surv 32 (by decide) (by decide), hC.w32])
    · exact (show reg st7.data .r15 = _ from hm7'.regs .r15 _ h157).trans
        (by rw [hlK6 40 (by decide), surv 40 (by decide) (by decide), hC.w40])
    · exact (hm7'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk27 r hmem))).trans ((hsv6.1 r (kept2_cs r hmem)).trans
        ((hm5.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk25 r hmem))).trans (hC.cs r hmem)))

/-- After `posix_memalign`: on success `memcpy`, `free` and the return; else null. -/
theorem fromB {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre m) (st2 : MachineState)
    (hB : AtB k m st2) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data)
      st2 := by
  obtain ⟨hW, hR, hZ⟩ := nat_W hpre
  have hsp := hpre.sp
  have w0 := hpre.wNw
  unfold NoWrap at w0
  have hRn : NoWrap (R m) 56 := by rw [r_eq]; exact hpre.wNw.shift (by omega) (by omega)
  have hRm2 : Mapped st2.data.dmem (R m) 56 := (by rw [r_eq]; exact hpre.wMap.shift (by omega) :
    Mapped m.dmem (R m) 56).of_kept hB.kept
  have hwf2 : (EB k m st2.data).WF := Env.wf_of ⟨⟨hRm2, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm2 : Match (EB k m st2.data) SB st2.data :=
    match_ofMachine ⟨rfl, trivial⟩
      ⟨hB.rsp.trans (eval_ptr rfl 8).symm, hB.r12.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl8 : (EB k m st2.data).load 0 8 8 = word st2.data.dmem (R m + BitVec.ofNat 64 8) :=
    load_eq (r := 0) rfl hRm2 (by decide)
  have hlK2 : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval (EB k m st2.data) =
      word st2.data.dmem (R m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hRm2 ho
  ok_split wB_ok with c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 hax6 hsp6 hbx6 h126 h146 h156 hk26 hm6
  refine walk_then hp wB hwf2 (by walk_ret) hB.pc hm2 ⟨fun st3 ⟨hm3, hc3, hpc3⟩ =>
    Eventually.bind (cStep hmc hpre st2 hB st3 hm3 hc3.1 hpc3) fun st4 hC => fromC hp hfree hpre st4 hC,
    fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ ?_, trivial⟩
  have hno : okC.eval (EB k m st2.data) = false := hc3.1
  rw [okC_eval, hl8] at hno
  have hr : (reg st2.data .rax).toNat % 2 ^ 32 ≠ 0 := by
    intro hr0
    have h1 := (hB.ok hr0).1
    have h2 : (reg st2.data .rax).toNat % 2 ^ 32 = 0 := hr0
    simp only [show ((EB k m st2.data).regs .rax) = reg st2.data .rax from rfl, h2, beq_self_eq_true,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.not_eq_false', beq_iff_eq] at hno
    exact h1 hno
  obtain ⟨hsame, hfr⟩ := hB.fail hr
  have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 hm6
  have hpc3' : st3.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval (EB k m st2.data)) := hpc3
  have hax0 : reg st3.data .rax = 0 := (hm3.regs .rax _ hax6).trans rfl
  refine ⟨by rw [hpc3', hlK2 48 (by decide), hB.w48]; rfl, ?_,
    fun _ => ⟨fun q => by rw [hd3]; exact hsame q, hd3 ▸ hfr, fun r hr' => ?_, hd3 ▸ hB.kept, hm3.df.trans hB.df⟩,
    fun h => absurd hax0 h⟩
  · rw [show rspOf st3.data = _ from hm3.regs .rsp _ hsp6]
    refine (eval_ptr (env := EB k m st2.data) (r := 0) (sz := 56) rfl 56).trans ?_
    rw [← r48 m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rcases cs_cases r hr' with rfl | rfl | rfl | rfl | hmem
    · rw [hm3.regs .rbx _ hbx6, hlK2 16 (by decide), hB.w16]
    · rw [hm3.regs .r12 _ h126, hlK2 24 (by decide), hB.w24]
    · rw [hm3.regs .r14 _ h146, hlK2 32 (by decide), hB.w32]
    · rw [hm3.regs .r15 _ h156, hlK2 40 (by decide), hB.w40]
    · exact (hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk26 r hmem))).trans (hB.cs r hmem)

/-- **The contract**: placed anywhere, `__rust_realloc` returns null with the old block kept, or the reallocated
block aligned to `align`. -/
theorem spec {k : Nat} (hp : Placed code k) (hrl : Spec (Labels.label "realloc") ReallocPre ReallocPost)
    (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre PosixMemalignPost)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hW, hR, hZ⟩ := nat_W hpre
  have hsp := hpre.sp
  have w0 := hpre.wNw
  unfold NoWrap at w0
  have hRm : Mapped m.dmem (R m) 56 := by rw [r_eq]; exact hpre.wMap.shift (by omega)
  have hRn : NoWrap (R m) 56 := by rw [r_eq]; exact hpre.wNw.shift (by omega) (by omega)
  have hwf : (EA k m).WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (EA k m) SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (r48 m)).symm, trivial⟩ trivial trivial trivial
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ =>
    Eventually.bind (toB hpm hpre st1 hm1 hpc1) fun st2 hB => fromB hp hmc hfree hpre st2 hB,
    fun ⟨d1, pc1⟩ ⟨hmo, hco, hpco⟩ => ?_, trivial⟩
  have hal17 : alignOf m < 17 := by
    have h : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (reg m .rax)
        (if (SBool.cmp .ult .W64 (.reg .rdx) (.lit 17)).eval (EA k m) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
        (BinOp.apply .merge .W8 (reg m .rcx) (if (SBool.not (SBool.cmp .ult .W64 (.reg .rcx) (.reg .rdx))).eval
          (EA k m) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = false := hco.1
    rw [flags] at h
    simp only [Bool.not_eq_false', Bool.and_eq_true] at h
    have h1 := h.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h1
    exact h1
  simp only [Stop.Ok] at hpco
  subst hpco
  exact realloc_path hrl hpre hmo hal17

end

end

end X86.Pilot.Realloc
