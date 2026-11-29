module

public import X86.Pilot.FinishGrow
public import X86.Pilot.MallocKit

/-!
# `finish_grow`'s copies that call libc directly: the shared part

`finish_grow(out, cap, ptr, new_cap)` with the element's size `e` and alignment `al` constants of the copy
(`Finish_grow`: 1 and 1, `Finish_grow_3`: 16 and 8), the allocator inlined: `realloc(ptr, e * new_cap)` when `cap` is
nonzero, `malloc(e * new_cap)` otherwise, `Err(CapacityOverflow)` (tag 1, then 0) for an invalid layout. The libc
contracts are taken with nonnull results (`MallocKit.NonNull`), so a valid layout gives `Ok` (tag 0) with the old
block moved (`Post`).

The frame (region 1, from 32 below RSP): the callee's return slot, three pushes (RBX, R14, R15), the return address;
libc's stack lies below it, the window `W`. `out` is region 0. Each copy's walks end at a cut before each call, at the
call, and back from it; this module carries the facts between them (`AtCall`, `Outcome`, `AtB`) and gives the
postcondition from a leaf (`finish`, `overflow`).
-/

namespace X86.Pilot.FinishGrow1

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GrowKit

@[expose] public section

/-- `out` (region 0) and the frame (region 1). -/
def SA : SState := init [24, 40] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 32)]
/-- Before a call, the pushes done. -/
def SC : SState := init [24, 40] [(.rsp, .ptr 1 8)]
/-- Back from a call. -/
def SB : SState := init [24, 40] [(.rbx, .ptr 0 0), (.r15, .lit 1), (.rsp, .ptr 1 8)]

def pops : List (Reg64 × Nat) := [(.rbx, 8), (.r14, 16), (.r15, 24)]
def regs10 : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .rbx, .rbp, .r12, .r13, .r14, .r15]

/-- At a call's cut: the pushes, the callee-saved registers' new values, R14 the size `v`. -/
def cutOk (v : Sym) (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 1 8) && S.reg .rbx == some (.ptr 0 0) && S.reg .r15 == some (.lit 1) &&
    S.reg .r14 == some v && S.reg .rbp == some (.reg .rbp) && S.reg .r12 == some (.reg .r12) &&
    S.reg .r13 == some (.reg .r13) && loadSym S.mem 1 8 8 == .reg .rbx && loadSym S.mem 1 16 8 == .reg .r14 &&
    loadSym S.mem 1 24 8 == .reg .r15 && writesWithin S [(1, 8, 32)] && S.regions == [24, 40]

/-- A call: the return address pushed, nothing else. -/
def callOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 1 0) && regs10.all (fun q => S.reg q == some (.reg q)) && writesWithin S [(1, 0, 8)] &&
    S.regions == [24, 40]

/-- Back with `Ok`: the block written, the pushes popped. -/
def backOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 1 40) && popsOk S 1 pops && loadSym S.mem 0 0 8 == .lit 0 &&
    loadSym S.mem 0 8 8 == .reg .rax && loadSym S.mem 0 16 8 == .reg .r14 && writesWithin S [(0, 0, 24)] &&
    S.regions == [24, 40]

/-- `Err(CapacityOverflow)` at once. -/
def ovOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 1 40) && csOk S && loadSym S.mem 0 0 8 == .lit 1 && loadSym S.mem 0 8 8 == .lit 0 &&
    writesWithin S [(0, 0, 16), (1, 8, 32)] && S.regions == [24, 40]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def capOf (m : MachineData) : Nat := (reg m .rsi).toNat
def ptrOf (m : MachineData) : BitVec 64 := reg m .rdx
def ncOf (m : MachineData) : Nat := (reg m .rcx).toNat
/-- The new size. -/
def nsz (e : Nat) (m : MachineData) : Nat := e * ncOf m
/-- The old block's size, zero for none. -/
def osz (e : Nat) (m : MachineData) : Nat := if capOf m = 0 then 0 else capOf m * e
/-- The new layout valid: its size at most `isize::MAX - (al - 1)`. -/
def fits (e al : Nat) (m : MachineData) : Prop := nsz e m ≤ 2 ^ 63 - al
/-- The frame: the callee's return slot, three pushes, the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 32

theorem f40 (m : MachineData) : F m + BitVec.ofNat 64 40 = rspOf m + 8#64 := by
  unfold F
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem f32 (m : MachineData) : F m + BitVec.ofNat 64 32 = rspOf m := BitVec.sub_add_cancel _ _

theorem backOk_spec {S : SState} (h : backOk S = true) :
    S.reg .rsp = some (.ptr 1 40) ∧ popsOk S 1 pops = true ∧ loadSym S.mem 0 0 8 = .lit 0 ∧
      loadSym S.mem 0 8 8 = .reg .rax ∧ loadSym S.mem 0 16 8 = .reg .r14 ∧ writesWithin S [(0, 0, 24)] = true ∧
      S.regions = [24, 40] := by
  simp only [backOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem cutOk_spec {v : Sym} {S : SState} (h : cutOk v S = true) :
    S.reg .rsp = some (.ptr 1 8) ∧ S.reg .rbx = some (.ptr 0 0) ∧ S.reg .r15 = some (.lit 1) ∧
      S.reg .r14 = some v ∧ S.reg .rbp = some (.reg .rbp) ∧ S.reg .r12 = some (.reg .r12) ∧
      S.reg .r13 = some (.reg .r13) ∧ (∀ p ∈ pops, loadSym S.mem 1 p.2 8 = .reg p.1) ∧
      writesWithin S [(1, 8, 32)] = true ∧ S.regions = [24, 40] := by
  simp only [cutOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ :=
    h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun p hp => ?_, h11, h12⟩
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

theorem callOk_spec {S : SState} (h : callOk S = true) :
    S.reg .rsp = some (.ptr 1 0) ∧ (∀ q ∈ regs10, S.reg q = some (.reg q)) ∧
      writesWithin S [(1, 0, 8)] = true ∧ S.regions = [24, 40] := by
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, fun q hq => beq_iff_eq.mp (List.all_eq_true.mp h2 q hq), h3, h4⟩

/-- The walks' environment at the entry. -/
abbrev EA (m : MachineData) : Env := Env.ofMachine m [(outOf m, 24), (F m, 40)] (fun _ => 0) 0

section
variable [AllocModel]

/-- The window: libc's stack, the frame, the return address; `stack + 32` bytes below RSP. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 32)

/-- The precondition: `new_cap` nonzero (the callers', as `realloc` needs a nonzero size); `out`'s 24 bytes and the
window (with the return address) data memory, not wrapping, apart from each other and the registry; the old block,
when `cap` is nonzero, live with `cap * e` bytes, data memory, apart from the registry, the window and `out`; DF
clear, as at a call. -/
structure Pre (e : Nat) (m : MachineData) : Prop where
  c0 : ncOf m ≠ 0
  sp : stack + 32 ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W m) (stack + 40)
  wNw : NoWrap (W m) (stack + 40)
  wG : Apart (W m) (stack + 40) base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oG : Apart (outOf m) 24 base size
  oW : Apart (outOf m) 24 (W m) (stack + 40)
  own : capOf m ≠ 0 → ptrOf m ≠ 0 ∧ live m.dmem (ptrOf m) = some (capOf m * e) ∧
    Mapped m.dmem (ptrOf m) (capOf m * e) ∧ NoWrap (ptrOf m) (capOf m * e) ∧
    Apart (ptrOf m) (capOf m * e) base size ∧ Apart (ptrOf m) (capOf m * e) (W m) (stack + 40) ∧
    Apart (ptrOf m) (capOf m * e) (outOf m) 24
  df : m.df = false

/-- The postcondition: an invalid layout gives `Err(CapacityOverflow)`; a valid one `Ok` with the size at 16 and the
old block moved to the pointer at 8 (`Moved`), aligned to `al`; every byte outside `out`, the blocks, the registry and
the window as it was; the callee-saved registers kept, every data byte outside the old block still data memory. -/
def Post (e al : Nat) (m m' : MachineData) : Prop :=
  (¬fits e al m → word m'.dmem (outOf m) = 1 ∧ word m'.dmem (outOf m + BitVec.ofNat 64 8) = 0 ∧
    Same m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 16 q ∨ InRange (W m) (stack + 32) q)) ∧
  (fits e al m → word m'.dmem (outOf m) = 0 ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nsz e m) ∧
    Moved m.dmem m'.dmem (ptrOf m) (osz e m) (word m'.dmem (outOf m + BitVec.ofNat 64 8)) (nsz e m) al ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (ptrOf m) (osz e m) q ∨
      InRange (word m'.dmem (outOf m + BitVec.ofNat 64 8)) (nsz e m) q ∨ InRange base size q ∨
      InRange (W m) (stack + 32) q)) ∧
  SavedOut m m' (InRange (ptrOf m) (osz e m))

theorem geo {e : Nat} {m : MachineData} (hpre : Pre e m) :
    (W m).toNat = (rspOf m).toNat - (stack + 32) ∧ (F m).toNat = (rspOf m).toNat - 32 ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.sp
  have hw := hpre.wNw
  unfold NoWrap at hw
  have e1 : (W m).toNat = (rspOf m).toNat - (stack + 32) := by
    unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega
  refine ⟨e1, ?_, by omega⟩
  unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega

/-! ## Back from a call -/

/-- Back from a call: the frame's words, `out` and the frame data memory. -/
structure AtB (m d : MachineData) : Prop where
  sp : rspOf d = F m + BitVec.ofNat 64 8
  bx : reg d .rbx = outOf m
  r15 : reg d .r15 = BitVec.ofNat 64 1
  bp : reg d .rbp = reg m .rbp
  r12 : reg d .r12 = reg m .r12
  r13 : reg d .r13 = reg m .r13
  wds : ∀ p ∈ pops, word d.dmem (F m + BitVec.ofNat 64 p.2) = reg m p.1
  ret : word d.dmem (F m + BitVec.ofNat 64 32) = word m.dmem (rspOf m)
  fMap : Mapped d.dmem (F m) 40
  fNw : NoWrap (F m) 40
  oMap : Mapped d.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oF : Apart (outOf m) 24 (F m) 40

omit [AllocModel] in
/-- The back walk's environment is well formed. -/
theorem AtB.wf [Labels] {m d : MachineData} (h : AtB m d) {ret : BitVec 64} :
    (Env.ofMachine d [(outOf m, 24), (F m, 40)] (fun _ => 0) ret).WF :=
  Env.wf_of ⟨⟨h.oMap, h.oNw⟩, ⟨h.fMap, h.fNw⟩, trivial⟩ (by simp [h.oF])

omit [AllocModel] in
/-- The back walk starts matching. -/
theorem AtB.matchB [Labels] {m d : MachineData} (h : AtB m d) {ret : BitVec 64} :
    Match (Env.ofMachine d [(outOf m, 24), (F m, 40)] (fun _ => 0) ret) SB d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.bx.trans (ptr0 rfl).symm, h.r15, h.sp.trans (eval_ptr rfl 8).symm,
    trivial⟩ trivial trivial trivial

omit [AllocModel] in
/-- **The `Ok` leaf of a walk back**: the return, the block written from RAX and R14. -/
theorem leafB [Host] {m : MachineData} {st st' : MachineState} (h : AtB m st.data) {S : SState} {ret : BitVec 64}
    (hok : backOk S = true) (hm : Match (Env.ofMachine st.data [(outOf m, 24), (F m, 40)] (fun _ => 0) ret) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval
      (Env.ofMachine st.data [(outOf m, 24), (F m, 40)] (fun _ => 0) ret))) :
    st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧ st'.data.df = st.data.df ∧
      SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 24) ∧
      Kept st.data.dmem st'.data.dmem ∧ word st'.data.dmem (outOf m + BitVec.ofNat 64 16) = reg st.data .r14 ∧
      word st'.data.dmem (outOf m) = 0 ∧ word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = reg st.data .rax := by
  have hwf := h.wf (ret := ret)
  obtain ⟨hsp, hpops, h0, h8, h16, hww, hr⟩ := backOk_spec hok
  have hw : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine st.data [(outOf m, 24), (F m, 40)] (fun _ => 0) ret) :=
    fun o ho => hm.word hwf (r := 0) (sz := 24) (by rw [hr]; rfl) rfl ho
  refine ⟨exit_ret (r := 1) (o := 32) rfl h.fMap (by decide) h.ret hpc,
    exit_rsp hm (r := 1) (k := 40) rfl hsp (f40 m),
    exit_saved hm (r := 1) rfl h.fMap hpops (fun p hp => ⟨?_, h.wds p hp⟩) ?_, hm.df, ?_, hm.kept hwf, ?_, ?_, ?_⟩
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · intro q hq hn
    have hq' : q = .rbp ∨ q = .r12 ∨ q = .r13 ∨ q ∈ pops.map Prod.fst := by
      cases q <;> simp_all [calleeSaved, pops]
    rcases hq' with rfl | rfl | rfl | h'
    · exact h.bp
    · exact h.r12
    · exact h.r13
    · exact (hn h').elim
  · have e := hm.sameOutside_range hwf hww (r := 0) (sz := 24) (lo := 0) (hi := 24) rfl h.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at e
    exact e
  · rw [hw 16 (by decide), h16]; rfl
  · have e := hw 0 (by decide)
    simp only [BitVec.add_zero] at e
    rw [e, h0]; rfl
  · rw [hw 8 (by decide), h8]; rfl

/-! ## After a call -/

/-- What the allocator call did, from `d1` to `d2`: the old block moved to a nonnull block at RAX; its other writes in
the registry and libc's stack. -/
def Outcome (e al : Nat) (m d1 d2 : MachineData) : Prop :=
  reg d2 .rax ≠ 0 ∧ Moved d1.dmem d2.dmem (ptrOf m) (osz e m) (reg d2 .rax) (nsz e m) al ∧
    SameOutside d1.dmem d2.dmem (fun q => InRange (ptrOf m) (osz e m) q ∨ InRange (reg d2 .rax) (nsz e m) q ∨
      InRange base size q ∨ InRange (W m) stack q) ∧
    (∀ q, ¬InRange (ptrOf m) (osz e m) q → (d1.dmem.get? q).isSome → (d2.dmem.get? q).isSome)

/-- At a callee's entry: the walks' registers and pushes, their writes in the frame. -/
structure AtCall (e : Nat) (m d : MachineData) : Prop where
  sp : rspOf d = F m
  bx : reg d .rbx = outOf m
  r15 : reg d .r15 = BitVec.ofNat 64 1
  r14 : reg d .r14 = BitVec.ofNat 64 (nsz e m)
  bp : reg d .rbp = reg m .rbp
  r12 : reg d .r12 = reg m .r12
  r13 : reg d .r13 = reg m .r13
  wds : ∀ p ∈ pops, word d.dmem (F m + BitVec.ofNat 64 p.2) = reg m p.1
  fr : SameOutside m.dmem d.dmem (InRange (F m) 32)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- The old block misses the window, `out` and the registry. -/
theorem not_old {e : Nat} {m : MachineData} (hpre : Pre e m) {q : BitVec 64}
    (hq : InRange (W m) (stack + 40) q ∨ InRange (outOf m) 24 q ∨ InRange base size q) :
    ¬InRange (ptrOf m) (osz e m) q := by
  unfold osz
  split
  · exact Nat.not_lt_zero _
  · rename_i hc
    obtain ⟨-, -, -, hnw, hg, hw, ho⟩ := hpre.own hc
    have w0 := hpre.wNw; have o0 := hpre.oNw; have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap Apart at *
    rcases hq with h | h | h <;> revert h <;> range_omega

/-- A byte of the frame's top or `out`. -/
def Top (m : MachineData) (q : BitVec 64) : Prop := InRange (F m + BitVec.ofNat 64 8) 32 q ∨ InRange (outOf m) 24 q

theorem win_mapped {e : Nat} {m : MachineData} (hpre : Pre e m) {q : BitVec 64} (h : InRange (W m) (stack + 40) q) :
    (m.dmem.get? q).isSome := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  rw [inRange_iff w0] at h
  have := hpre.wMap (q.toNat - (W m).toNat) (by omega)
  rwa [show W m + BitVec.ofNat 64 (q.toNat - (W m).toNat) = q from by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

theorem top_win {e : Nat} {m : MachineData} (hpre : Pre e m) {q : BitVec 64} (hq : Top m q) :
    InRange (W m) (stack + 40) q ∨ InRange (outOf m) 24 q := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  rcases hq with h | h
  · left
    have w0 := hpre.wNw
    unfold NoWrap at w0
    revert h; range_omega
  · exact .inr h

theorem top_mapped {e : Nat} {m : MachineData} (hpre : Pre e m) {q : BitVec 64} (hq : Top m q) :
    (m.dmem.get? q).isSome := by
  rcases top_win hpre hq with h | h
  · exact win_mapped hpre h
  · have o0 := hpre.oNw
    unfold NoWrap at o0
    rw [inRange_iff o0] at h
    have := hpre.oMap (q.toNat - (outOf m).toNat) (by omega)
    rwa [show outOf m + BitVec.ofNat 64 (q.toNat - (outOf m).toNat) = q from by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

/-- The top misses the registry and libc's stack. -/
theorem top_out {e : Nat} {m : MachineData} (hpre : Pre e m) {q : BitVec 64} (hq : Top m q) :
    ¬InRange base size q ∧ ¬InRange (W m) stack q := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have o0 := hpre.oNw; have b0 := base_nw (self := ‹AllocModel›)
  have g := hpre.wG; have og := hpre.oG; have ow := hpre.oW
  unfold NoWrap Apart at *
  rcases hq with h | h <;> revert h <;> range_omega

/-- **The top survives the call.** -/
theorem top_keep {e al : Nat} {m d1 d2 : MachineData} (hpre : Pre e m) (hA : AtCall e m d1)
    (ho : Outcome e al m d1 d2) {q : BitVec 64} (hq : Top m q) :
    d2.dmem.get? q = d1.dmem.get? q ∧ (d2.dmem.get? q).isSome := by
  have hs1 : (d1.dmem.get? q).isSome := hA.kept _ (top_mapped hpre hq)
  obtain ⟨hb, hw⟩ := top_out hpre hq
  have hold : ¬InRange (ptrOf m) (osz e m) q := not_old hpre ((top_win hpre hq).elim .inl (.inr ∘ .inl))
  obtain ⟨-, hmv, hf, hk⟩ := ho
  have hn := hmv.not_new hs1 hold
  exact ⟨hf q (fun h => h.elim hold fun h => h.elim hn fun h => h.elim hb hw), hk _ hold hs1⟩

theorem atB_of {e al : Nat} {m d1 d2 : MachineData} (hpre : Pre e m) (hA : AtCall e m d1)
    (ho : Outcome e al m d1 d2) (hcs : ∀ r, calleeSaved r = true → reg d2 r = reg d1 r)
    (hsp : rspOf d2 = rspOf d1 + 8#64) : AtB m d2 := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have ow := hpre.oW
  unfold NoWrap at w0
  unfold Apart at ow
  have hFn : NoWrap (F m) 40 := by unfold NoWrap; omega
  have hk := fun q hq => top_keep hpre hA ho (q := q) hq
  have hmapF : Mapped d2.dmem (F m) 40 := by
    intro i hi
    rcases Nat.lt_or_ge i 8 with h8 | h8
    · -- The callee's return slot: data memory before, not in the old block.
      have hq : InRange (W m) (stack + 40) (F m + BitVec.ofNat 64 i) := by range_omega
      exact ho.2.2.2 _ (not_old hpre (.inl hq)) (hA.kept _ (win_mapped hpre hq))
    · exact (hk _ (.inl (by range_omega))).2
  refine ⟨hsp.trans (by rw [hA.sp]), (hcs .rbx rfl).trans hA.bx, (hcs .r15 rfl).trans hA.r15,
    (hcs .rbp rfl).trans hA.bp, (hcs .r12 rfl).trans hA.r12, (hcs .r13 rfl).trans hA.r13, fun p hp => ?_, ?_, hmapF,
    hFn, fun i hi => (hk _ (.inr (inRange_add hpre.oNw hi))).2, hpre.oNw, ?_⟩
  · have hp' : 8 ≤ p.2 ∧ p.2 ≤ 24 := by
      simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    rw [word_congr fun i hi => (hk _ (.inl (by range_omega))).1]
    exact hA.wds p hp
  · rw [word_congr fun i hi => (hk _ (.inl (by range_omega))).1,
      hA.fr.word fun i hi h => by revert h; range_omega, f32]
  · unfold Apart; omega

theorem old_byte {e : Nat} {m : MachineData} (hpre : Pre e m) {i : Nat} (hi : i < osz e m) :
    InRange (ptrOf m) (osz e m) (ptrOf m + BitVec.ofNat 64 i) := by
  unfold osz at hi ⊢
  split
  · rename_i hc; simp only [hc, ↓reduceIte] at hi; exact absurd hi (Nat.not_lt_zero _)
  · rename_i hc
    simp only [hc, ↓reduceIte] at hi
    exact inRange_add (hpre.own hc).2.2.2.1 hi

/-- **The postcondition from the `Ok` leaf** after the call. -/
theorem finish {e al : Nat} {m d1 d2 d3 : MachineData} (hpre : Pre e m) (hfit : fits e al m) (hA : AtCall e m d1)
    (ho : Outcome e al m d1 d2) (hcs : ∀ r, calleeSaved r = true → reg d2 r = reg d1 r) (hdf : d2.df = d1.df)
    (hcs3 : ∀ r, calleeSaved r = true → reg d3 r = reg m r) (hdf3 : d3.df = d2.df)
    (hfr3 : SameOutside d2.dmem d3.dmem (InRange (outOf m) 24)) (hk3 : Kept d2.dmem d3.dmem)
    (h16 : word d3.dmem (outOf m + BitVec.ofNat 64 16) = reg d2 .r14) (h0 : word d3.dmem (outOf m) = 0)
    (h8 : word d3.dmem (outOf m + BitVec.ofNat 64 8) = reg d2 .rax) : Post e al m d3 := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have o0 := hpre.oNw; have b0 := base_nw (self := ‹AllocModel›)
  have g := hpre.wG; have og := hpre.oG; have ow := hpre.oW
  unfold NoWrap at w0 o0 b0
  unfold Apart at g og ow
  have hl1 : ∀ q, live d1.dmem q = live m.dmem q := live_of_same hA.fr fun i hi h => by revert h; range_omega
  have hl3 : ∀ q, live d3.dmem q = live d2.dmem q := live_of_same hfr3 fun i hi h => by revert h; range_omega
  have hF32 : ∀ q, InRange (F m) 32 q → InRange (W m) (stack + 32) q := fun q h => by revert h; range_omega
  have hF32' : ∀ q, InRange (F m) 32 q → InRange (W m) (stack + 40) q := fun q h => (hF32 q h).mono (by omega)
  have hWs : ∀ q, InRange (W m) stack q → InRange (W m) (stack + 32) q := fun q h => h.mono (by omega)
  have hmv := ho.2.1
  have hf2 := ho.2.2.1
  have hk2 := ho.2.2.2
  refine ⟨fun h => absurd hfit h, fun _ => ⟨h0, h16.trans ((hcs .r14 rfl).trans hA.r14), ?_, ?_⟩,
    ⟨hcs3, fun q hq hs => hk3 q (hk2 q hq (hA.kept q hs)), hdf3.trans (hdf.trans hA.df)⟩⟩
  · rw [h8]
    exact (hmv.pre hA.fr (fun q h => win_mapped hpre (hF32' q h)) hA.kept hl1
      fun i hi h => not_old hpre (.inl (hF32' _ h)) (old_byte hpre hi)).post hfr3
      (fun q h => ⟨top_mapped hpre (.inr h), not_old hpre (.inr (.inl h))⟩)
      (fun q h => (top_keep hpre hA ho (.inr h)).2) hk3 hl3
  · rw [h8]
    refine ((hA.fr.trans hf2).trans hfr3).mono fun q h => ?_
    rcases h with (h | h | h | h | h) | h
    · exact .inr (.inr (.inr (.inr (hF32 q h))))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (hWs q h))))
    · exact .inl h

/-! ## The walks to the calls -/

theorem frame_ok {e : Nat} {m : MachineData} (hpre : Pre e m) : Mapped m.dmem (F m) 40 ∧ NoWrap (F m) 40 ∧
    Apart (outOf m) 24 (F m) 40 ∧ (∀ q, InRange (F m) 40 q → InRange (W m) (stack + 40) q) := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have ow := hpre.oW
  unfold NoWrap at w0
  unfold Apart at ow
  obtain ⟨h1, h2⟩ := part_ok hpre.wMap hpre.wNw (Kept.refl _) (b := F m) (n := 40) (by omega) (by omega)
  exact ⟨h1, h2, by unfold Apart; omega, fun q h => by revert h; range_omega⟩

theorem wfA {e : Nat} {m : MachineData} (hpre : Pre e m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (vars : Nat → BitVec 64) (ret : BitVec 64) : (Env.ofMachine d [(outOf m, 24), (F m, 40)] vars ret).WF := by
  obtain ⟨h1, h2, h3, -⟩ := frame_ok hpre
  exact Env.wf_of ⟨⟨hpre.oMap.of_kept hk, hpre.oNw⟩, ⟨h1.of_kept hk, h2⟩, trivial⟩ (by simp [h3])

omit [AllocModel] in
/-- The entry's state matches `SA`. -/
theorem matchA [Labels] (m : MachineData) : Match (EA m) SA m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(ptr0 rfl).symm, ((eval_ptr rfl 32).trans (f32 m)).symm, trivial⟩
    trivial trivial trivial

/-- **The walk from a cut to its call**, and the facts at the callee's entry. -/
theorem toCall [Host] {c : List Directive} {jt : List (Nat × Nat)} {k i e : Nat} (hp : Placed c k) {m : MachineData}
    (hpre : Pre e m) {v : Sym} (hv : v.eval (EA m) = BitVec.ofNat 64 (nsz e m)) {S : SState} (hcut : cutOk v S = true)
    {st : MachineState} (hm : Match (EA m) S st.data) (hpc : st.pc = Host.addrOf (k + i)) {l : Label} {S' : SState}
    (hw : run c jt [] i SC = some [⟨[], S', .call l (i + 1)⟩]) (hS' : callOk S' = true) {R : MachineState → Prop}
    (cont : ∀ st1 : MachineState, st1.pc = Labels.label l ∧ retOf st1.data = Host.addrOf (k + (i + 1)) →
      AtCall e m st1.data → (∀ q ∈ regs10, reg st1.data q = reg st.data q) →
      Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  obtain ⟨hFm, hFn, hoF, hFW⟩ := frame_ok hpre
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := cutOk_spec hcut
  obtain ⟨d1, d2, d3, d4⟩ := callOk_spec hS'
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) 0
  have hk : Kept m.dmem st.data.dmem := hm.kept hwf
  have hfr : SameOutside m.dmem st.data.dmem (InRange (F m + BitVec.ofNat 64 8) 24) :=
    hm.sameOutside_range hwf c9 (r := 1) (sz := 40) (lo := 8) (hi := 32) rfl (hFn.mono (by decide)) (by decide)
  have hwfC := wfA hpre hk (fun _ => 0) (Host.addrOf (k + (i + 1))).toBitVec
  have hsp : reg st.data .rsp = F m + BitVec.ofNat 64 8 := (hm.regs .rsp _ c1).trans (eval_ptr rfl 8)
  have hmC : Match (Env.ofMachine st.data [(outOf m, 24), (F m, 40)] (fun _ => 0)
      (Host.addrOf (k + (i + 1))).toBitVec) SC st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  refine walk_then hp hw hwfC (by walk_ret) hpc hmC ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwfC
  have hfr1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) := by
    have e := hm1.sameOutside_range hwfC d3 (r := 1) (sz := 40) (lo := 0) (hi := 8) rfl (hFn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at e
    exact e
  have hr : ∀ q ∈ regs10, reg st1.data q = reg st.data q := fun q hq => hm1.regs q _ (d2 q hq)
  have hwd : ∀ p ∈ pops, word st1.data.dmem (F m + BitVec.ofNat 64 p.2) = reg m p.1 := by
    intro p hp
    have hp' : 8 ≤ p.2 ∧ p.2 ≤ 24 := by
      simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    rw [hfr1.word fun j hj h => by unfold NoWrap at hFn; revert h; range_omega,
      hm.word hwf (r := 1) (o := p.2) (sz := 40) (by rw [c10]; rfl) rfl (by omega), c8 p hp]
    rfl
  refine cont st1 hpc1 ⟨(hm1.regs .rsp _ d1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (hr .rbx (by simp [regs10])).trans ((hm.regs .rbx _ c2).trans (ptr0 rfl)),
    (hr .r15 (by simp [regs10])).trans (hm.regs .r15 _ c3),
    (hr .r14 (by simp [regs10])).trans ((hm.regs .r14 _ c4).trans hv),
    (hr .rbp (by simp [regs10])).trans (hm.regs .rbp _ c5),
    (hr .r12 (by simp [regs10])).trans (hm.regs .r12 _ c6),
    (hr .r13 (by simp [regs10])).trans (hm.regs .r13 _ c7), hwd, ?_,
    hk.trans hk1, hm1.df.trans hm.df⟩ hr
  refine (hfr.trans hfr1).mono fun q h => ?_
  unfold NoWrap at hFn
  rcases h with h | h <;> revert h <;> range_omega

/-! ## The calls -/

omit [AllocModel] in
/-- A size `fits` bounds. -/
theorem nsz_lt {e al : Nat} {m : MachineData} (hfit : fits e al m) : nsz e m < 2 ^ 64 := by
  unfold fits at hfit
  have : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  omega

/-- libc's window at a callee's entry is `W`. -/
theorem win_eq {e : Nat} {m d : MachineData} (hpre : Pre e m) (hA : AtCall e m d) : win d = W m := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  apply BitVec.eq_of_toNat_eq
  unfold win
  rw [hA.sp, toNat_below (by omega), hF, hW]
  omega

theorem base_of {e : Nat} {m d : MachineData} (hpre : Pre e m) (hA : AtCall e m d) : Base d := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have hw := win_eq hpre hA
  refine ⟨by rw [hA.sp, hF]; omega, ?_, ?_, ?_, hA.df.trans hpre.df⟩
  · rw [hw]; exact (hpre.wMap.mono (by omega)).of_kept hA.kept
  · rw [hw]; exact hpre.wNw.mono (by omega)
  · rw [hw]; exact hpre.wG.mono (by omega) (Nat.le_refl _)

/-- **`malloc` with no old block**: its precondition, and its nonnull result as an `Outcome`. -/
theorem mallocStep {e al : Nat} (hal : 16 % al = 0) {m d1 d2 : MachineData} (hpre : Pre e m)
    (hc0 : capOf m = 0) (hA : AtCall e m d1) (hdi : (reg d1 .rdi).toNat = nsz e m) :
    MallocPre d1 ∧ (MallocKit.NonNull MallocPost d1 d2 → Outcome e al m d1 d2 ∧
      (∀ r, calleeSaved r = true → reg d2 r = reg d1 r) ∧ d2.df = d1.df) := by
  refine ⟨base_of hpre hA, fun ⟨⟨_, hok, hsv⟩, h0⟩ => ?_⟩
  obtain ⟨hF', h16, hA', hf⟩ := hok h0
  unfold AFrame at hf
  rw [hdi] at hF' hA' hf
  have ho0 : osz e m = 0 := by simp [osz, hc0]
  have hw := win_eq hpre hA
  rw [hw] at hf
  unfold Outcome
  rw [ho0]
  refine ⟨⟨h0, moved_of_fresh h0 hF' (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal)
    (Nat.dvd_of_mod_eq_zero h16))) hA', hf.mono fun q h => h.elim (.inr ∘ .inl) fun h =>
      h.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr), fun q _ hq => hsv.2.1 q hq⟩, hsv.1, hsv.2.2⟩

/-- **`realloc` of the old block**: its precondition, and its nonnull result as an `Outcome`. -/
theorem reallocStep {e al : Nat} (hal : 16 % al = 0) {m d1 d2 : MachineData} (hpre : Pre e m)
    (he : e ≠ 0) (hc0 : capOf m ≠ 0) (hA : AtCall e m d1) (hdi : reg d1 .rdi = ptrOf m)
    (hsi : (reg d1 .rsi).toNat = nsz e m) :
    ReallocPre d1 ∧ (MallocKit.NonNull ReallocPost d1 d2 → Outcome e al m d1 d2 ∧
      (∀ r, calleeSaved r = true → reg d2 r = reg d1 r) ∧ d2.df = d1.df) := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw
  unfold NoWrap at w0
  obtain ⟨hp0, hlive, hmap, hnw, hg, hwa, -⟩ := hpre.own hc0
  have hw := win_eq hpre hA
  have hl1 : ∀ q, live d1.dmem q = live m.dmem q := live_of_same hA.fr fun i hi h => by
    have b0 := base_nw (self := ‹AllocModel›)
    have g := hpre.wG
    unfold NoWrap at b0
    unfold Apart at g
    revert h; range_omega
  have hn0 : nsz e m ≠ 0 := Nat.mul_ne_zero he hpre.c0
  have ho : osz e m = capOf m * e := by simp [osz, hc0]
  have hold : Alloc.oldOf d1 = capOf m * e := by unfold Alloc.oldOf; rw [hdi, hl1, hlive]; rfl
  refine ⟨⟨base_of hpre hA, fun h => hn0 (by rw [← hsi, h]; rfl), .inr ⟨capOf m * e, ?_, ?_, ?_, ?_, ?_⟩⟩,
    fun ⟨⟨hnull, hok⟩, h0⟩ => ?_⟩
  · rw [hdi, hl1]; exact hlive
  · rw [hdi]; exact hmap.of_kept hA.kept
  · rw [hdi]; exact hnw
  · rw [hdi]; exact hg
  · rw [hdi, hw]; exact hwa.mono (Nat.le_refl _) (by omega)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := hok h0
  unfold AFrame at n11
  rw [hsi] at n1 n2 n3 n5 n6 n7 n8 n11
  rw [hold] at n5 n6 n7 n11 n12
  rw [hdi] at n5 n6 n7 n9 n10 n11 n12
  rw [hw] at n11
  unfold Outcome
  rw [ho]
  refine ⟨⟨h0, ⟨h0, n1, n2, n3, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal)
    (Nat.dvd_of_mod_eq_zero n4)), n5, n6, n7, n8, fun _ => n9 hp0,
    fun q hq hq' => n10 q (hq (Nat.mul_ne_zero hc0 he)) hq'⟩, n11.mono fun q h => ?_, n12.2.1⟩, n12.1, n12.2.2⟩
  rcases h with (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **The postcondition from the overflow leaf**, the walk from the entry. -/
theorem overflow [Host] {e al : Nat} {m : MachineData} (hpre : Pre e m) (hnf : ¬fits e al m) {S : SState}
    {st : MachineState} {ret : BitVec 64} (hok : ovOk S = true)
    (hm : Match (Env.ofMachine m [(outOf m, 24), (F m, 40)] (fun _ => 0) ret) S st.data)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval
      (Env.ofMachine m [(outOf m, 24), (F m, 40)] (fun _ => 0) ret))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post e al m st.data := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have o0 := hpre.oNw; have b0 := base_nw (self := ‹AllocModel›)
  have g := hpre.wG; have og := hpre.oG; have ow := hpre.oW
  unfold NoWrap at w0 o0 b0
  unfold Apart at g og ow
  obtain ⟨hFm, -, -, -⟩ := frame_ok hpre
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) ret
  simp only [ovOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hsp3, hcs3⟩, hl30⟩, hl38⟩, hww3⟩, hr3⟩ := hok
  have hw : ∀ o, o + 8 ≤ 24 → word st.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine m [(outOf m, 24), (F m, 40)] (fun _ => 0) ret) :=
    fun o ho => hm.word hwf (r := 0) (sz := 24) (by rw [hr3]; rfl) rfl ho
  have hfr : SameOutside m.dmem st.data.dmem (fun q => InRange (outOf m) 16 q ∨ InRange (W m) (stack + 32) q) := by
    refine (hm.sameOutside_within hwf hww3).mono fun q hq => ?_
    obtain ⟨p, hp', b, sz, hb, h1, h2⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> dsimp only at h1 h2
    · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      left; rw [inRange_iff (by omega)]; omega
    · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      right; rw [inRange_iff (by omega)]; omega
  refine ⟨exit_ret (r := 1) (o := 32) rfl hFm (by decide) (by rw [f32]) hpc,
    exit_rsp hm (r := 1) (k := 40) rfl hsp3 (f40 m), fun _ => ⟨?_, ?_, ?_, hfr⟩, fun h => absurd h hnf,
    ⟨hm.calleeSaved hcs3, fun q _ hs => hm.kept hwf q hs, hm.df⟩⟩
  · have e := hw 0 (by decide)
    simp only [BitVec.add_zero] at e
    rw [e, hl30]; rfl
  · rw [hw 8 (by decide), hl38]; rfl
  · exact live_of_same hfr fun i hi h => by revert h; range_omega

end

end

end X86.Pilot.FinishGrow1
