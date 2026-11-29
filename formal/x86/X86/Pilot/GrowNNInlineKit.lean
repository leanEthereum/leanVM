module

public import X86.Pilot.FinishGrow1Kit
public import X86.Pilot.GrowAmortized

/-!
# A growth with `grow_amortized` inlined, calling `finish_grow` for libc: the shared part

`Grow_one_4` (`RawVec<u8>::grow_one`) and `Reserve_do_reserve_and_handle_2` (16-byte elements aligned to 8) compute
the new capacity `nc m` themselves, call a copy of `finish_grow` that calls libc directly (`FinishGrow1Kit`) with the
result at RSP, then trap (`ud2`) on `Err`, else write the header `(cap, ptr)` at `self`. Its contract taken with
`Ok` for a valid layout, the trap is excluded by the precondition's `fit` and the contract is `Spec`.

The frame (region 1, from 48 below RSP): the callee's return slot, the result (24 bytes at 8), two pushes (RBX at 32,
R14 at 40), the return address; the callee's stack lies below it in the window `W`. `self` is region 0.
-/

namespace X86.Pilot.GrowNNInline

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GrowKit

@[expose] public section

/-- `self` (region 0) and the frame (region 1). -/
def SA : SState := init [16, 56] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 48)]
/-- Back from the call. -/
def SB : SState := init [16, 56] [(.rbx, .ptr 0 0), (.rsp, .ptr 1 8)]

def pops : List (Reg64 × Nat) := [(.rbx, 32), (.r14, 40)]

/-- At the call: `finish_grow(rsp, cap, ptr, v)`, R14 the new capacity `v`, the pushes and the return address. -/
def callOk (v : Sym) (S : SState) : Bool :=
  S.reg .rdi == some (.ptr 1 8) && S.reg .rsi == some (.load 0 0 8) && S.reg .rdx == some (.load 0 8 8) &&
    S.reg .rcx == some v && S.reg .rsp == some (.ptr 1 0) && S.reg .rbx == some (.ptr 0 0) &&
    S.reg .r14 == some v && S.reg .rbp == some (.reg .rbp) && S.reg .r12 == some (.reg .r12) &&
    S.reg .r13 == some (.reg .r13) && S.reg .r15 == some (.reg .r15) && loadSym S.mem 1 32 8 == .reg .rbx &&
    loadSym S.mem 1 40 8 == .reg .r14 && writesWithin S [(1, 0, 48)] && S.regions == [16, 56]

/-- Back with `Ok`: the header written, the pushes popped. -/
def backOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 1 56) && popsOk S 1 pops && loadSym S.mem 0 0 8 == .reg .r14 &&
    loadSym S.mem 0 8 8 == .load 1 16 8 && writesWithin S [(0, 0, 16)] && S.regions == [16, 56]

/-- The result's tag 1: `Err`. -/
def trapC : SBool := .cmp .eq .W32 (.load 1 8 4) (.lit 1)

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def capOf (m : MachineData) : Nat := (word m.dmem (selfOf m)).toNat
def ptrOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 8)
/-- The current block's size, zero for none. -/
def osz (e : Nat) (m : MachineData) : Nat := if capOf m = 0 then 0 else capOf m * e
/-- The frame's base. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48

theorem b56 (m : MachineData) : B m + BitVec.ofNat 64 56 = rspOf m + 8#64 := by
  unfold B
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem b48 (m : MachineData) : B m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

section
variable [AllocModel]

/-- The window: the callee's stack and the frame; `stack + 80` bytes below RSP, then the return address. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 80)

/-- The precondition: the current layout below `2 ^ 63` bytes, the new one valid (`nc m * e` at most
`isize::MAX - (al - 1)`, the capacity overflow Rust traps on); `self`'s header and the window data memory, not
wrapping, apart from each other and the registry; the current block owned when `cap` is nonzero; DF clear. -/
structure Pre (e al : Nat) (nc : MachineData → Nat) (m : MachineData) : Prop where
  capOk : capOf m * e < 2 ^ 63
  fit : nc m * e ≤ 2 ^ 63 - al
  sp : stack + 80 ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W m) (stack + 88)
  wNw : NoWrap (W m) (stack + 88)
  wG : Apart (W m) (stack + 88) base size
  sMap : Mapped m.dmem (selfOf m) 16
  sNw : NoWrap (selfOf m) 16
  sG : Apart (selfOf m) 16 base size
  sW : Apart (selfOf m) 16 (W m) (stack + 88)
  own : capOf m ≠ 0 → ptrOf m ≠ 0 ∧ live m.dmem (ptrOf m) = some (capOf m * e) ∧
    Mapped m.dmem (ptrOf m) (capOf m * e) ∧ NoWrap (ptrOf m) (capOf m * e) ∧
    Apart (ptrOf m) (capOf m * e) base size ∧ Apart (ptrOf m) (capOf m * e) (W m) (stack + 88) ∧
    Apart (ptrOf m) (capOf m * e) (selfOf m) 16
  df : m.df = false

/-- The postcondition: the header's capacity `nc m`, its block the old one moved, aligned to `al`; every byte outside
`self`, the blocks, the registry and the window as it was; the callee-saved registers kept, every data byte outside
the old block still data memory. -/
def Post (e al : Nat) (nc : MachineData → Nat) (m m' : MachineData) : Prop :=
  word m'.dmem (selfOf m) = BitVec.ofNat 64 (nc m) ∧
  Moved m.dmem m'.dmem (ptrOf m) (osz e m) (word m'.dmem (selfOf m + BitVec.ofNat 64 8)) (nc m * e) al ∧
  SameOutside m.dmem m'.dmem (fun q => InRange (selfOf m) 16 q ∨ InRange (ptrOf m) (osz e m) q ∨
    InRange (word m'.dmem (selfOf m + BitVec.ofNat 64 8)) (nc m * e) q ∨ InRange base size q ∨
    InRange (W m) (stack + 80) q) ∧
  SavedOut m m' (InRange (ptrOf m) (osz e m))

variable {e al : Nat} {nc : MachineData → Nat}

theorem geo {m : MachineData} (hpre : Pre e al nc m) :
    (W m).toNat = (rspOf m).toNat - (stack + 80) ∧ (B m).toNat = (rspOf m).toNat - 48 ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.sp
  have hw := hpre.wNw
  unfold NoWrap at hw
  have e1 : (W m).toNat = (rspOf m).toNat - (stack + 80) := by
    unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega
  refine ⟨e1, ?_, by omega⟩
  unfold B; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega

/-- The old block misses the window, `self` and the registry. -/
theorem not_old {m : MachineData} (hpre : Pre e al nc m) {q : BitVec 64}
    (hq : InRange (W m) (stack + 88) q ∨ InRange (selfOf m) 16 q ∨ InRange base size q) :
    ¬InRange (ptrOf m) (osz e m) q := by
  unfold osz
  split
  · exact Nat.not_lt_zero _
  · rename_i hc
    obtain ⟨-, -, -, hnw, hg, hw, ho⟩ := hpre.own hc
    have w0 := hpre.wNw; have o0 := hpre.sNw; have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap Apart at *
    rcases hq with h | h | h <;> revert h <;> range_omega

theorem old_byte {m : MachineData} (hpre : Pre e al nc m) {i : Nat} (hi : i < osz e m) :
    InRange (ptrOf m) (osz e m) (ptrOf m + BitVec.ofNat 64 i) := by
  unfold osz at hi ⊢
  split
  · rename_i hc; simp only [hc, ↓reduceIte] at hi; exact absurd hi (Nat.not_lt_zero _)
  · rename_i hc
    simp only [hc, ↓reduceIte] at hi
    exact inRange_add (hpre.own hc).2.2.2.1 hi

theorem win_mapped {m : MachineData} (hpre : Pre e al nc m) {q : BitVec 64}
    (h : InRange (W m) (stack + 88) q ∨ InRange (selfOf m) 16 q) : (m.dmem.get? q).isSome := by
  rcases h with h | h
  · have w0 := hpre.wNw
    unfold NoWrap at w0
    rw [inRange_iff w0] at h
    have := hpre.wMap (q.toNat - (W m).toNat) (by omega)
    rwa [show W m + BitVec.ofNat 64 (q.toNat - (W m).toNat) = q from by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  · have w0 := hpre.sNw
    unfold NoWrap at w0
    rw [inRange_iff w0] at h
    have := hpre.sMap (q.toNat - (selfOf m).toNat) (by omega)
    rwa [show selfOf m + BitVec.ofNat 64 (q.toNat - (selfOf m).toNat) = q from by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

theorem frame_ok {m : MachineData} (hpre : Pre e al nc m) : Mapped m.dmem (B m) 56 ∧ NoWrap (B m) 56 ∧
    Apart (selfOf m) 16 (B m) 56 ∧ (∀ q, InRange (B m) 56 q → InRange (W m) (stack + 88) q) := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have sw := hpre.sW
  unfold NoWrap at w0
  unfold Apart at sw
  obtain ⟨h1, h2⟩ := part_ok hpre.wMap hpre.wNw (Kept.refl _) (b := B m) (n := 56) (by omega) (by omega)
  exact ⟨h1, h2, by unfold Apart; omega, fun q h => by revert h; range_omega⟩

theorem wfA {m : MachineData} (hpre : Pre e al nc m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (vars : Nat → BitVec 64) (ret : BitVec 64) : (Env.ofMachine d [(selfOf m, 16), (B m, 56)] vars ret).WF := by
  obtain ⟨h1, h2, h3, -⟩ := frame_ok hpre
  exact Env.wf_of ⟨⟨hpre.sMap.of_kept hk, hpre.sNw⟩, ⟨h1.of_kept hk, h2⟩, trivial⟩ (by simp [h3])

omit [AllocModel] in
theorem matchA [Labels] (m : MachineData) (ret : BitVec 64) :
    Match (Env.ofMachine m [(selfOf m, 16), (B m, 56)] (fun _ => 0) ret) SA m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(ptr0 rfl).symm, ((eval_ptr rfl 48).trans (b48 m)).symm, trivial⟩
    trivial trivial trivial

/-! ## To the call -/

/-- At `finish_grow`'s entry: the walk's registers and pushes, its writes in the frame, its arguments. -/
structure AtCall (nc : MachineData → Nat) (m d : MachineData) : Prop where
  sp : rspOf d = B m
  bx : reg d .rbx = selfOf m
  r14 : reg d .r14 = BitVec.ofNat 64 (nc m)
  bp : reg d .rbp = reg m .rbp
  r12 : reg d .r12 = reg m .r12
  r13 : reg d .r13 = reg m .r13
  r15 : reg d .r15 = reg m .r15
  wds : ∀ p ∈ pops, word d.dmem (B m + BitVec.ofNat 64 p.2) = reg m p.1
  fr : SameOutside m.dmem d.dmem (InRange (B m) 48)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df
  out : FinishGrow1.outOf d = B m + BitVec.ofNat 64 8
  cap : FinishGrow1.capOf d = capOf m
  ptr : FinishGrow1.ptrOf d = ptrOf m
  nc : FinishGrow1.ncOf d = nc m

/-- **The walk's call leaf**: the facts at `finish_grow`'s entry. -/
theorem atCall [Labels] {m : MachineData} (hpre : Pre e al nc m) {ret : BitVec 64} {v : Sym} {S : SState}
    (hS : callOk v S = true) (hnc : nc m < 2 ^ 64)
    (hv : v.eval (Env.ofMachine m [(selfOf m, 16), (B m, 56)] (fun _ => 0) ret) = BitVec.ofNat 64 (nc m))
    {d : MachineData} (hm : Match (Env.ofMachine m [(selfOf m, 16), (B m, 56)] (fun _ => 0) ret) S d) :
    AtCall nc m d := by
  obtain ⟨hFm, hFn, hsF, hFW⟩ := frame_ok hpre
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) ret
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hcx⟩, hsp⟩, hbx⟩, hr14⟩, hbp⟩, hr12⟩, hr13⟩, hr15⟩,
    hl32⟩, hl40⟩, hww⟩, hrg⟩ := hS
  have hfr : SameOutside m.dmem d.dmem (InRange (B m) 48) := by
    have e1 := hm.sameOutside_range hwf hww (r := 1) (sz := 56) (lo := 0) (hi := 48) rfl (hFn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at e1
    exact e1
  have hl0 := load_eq (m := m) (R := [(selfOf m, 16), (B m, 56)]) (vars := fun _ => 0) (ret := ret) (r := 0)
    (off := 0) rfl hpre.sMap (by decide)
  have hl8 := load_eq (m := m) (R := [(selfOf m, 16), (B m, 56)]) (vars := fun _ => 0) (ret := ret) (r := 0)
    (off := 8) rfl hpre.sMap (by decide)
  rw [BitVec.add_zero] at hl0
  have hw : ∀ o, o + 8 ≤ 56 → word d.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym S.mem 1 o 8).eval (Env.ofMachine m [(selfOf m, 16), (B m, 56)] (fun _ => 0) ret) :=
    fun o ho => hm.word hwf (r := 1) (sz := 56) (by rw [hrg]; rfl) rfl ho
  refine ⟨(hm.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (hm.regs .rbx _ hbx).trans (ptr0 rfl),
    (hm.regs .r14 _ hr14).trans hv, hm.regs .rbp _ hbp, hm.regs .r12 _ hr12, hm.regs .r13 _ hr13, hm.regs .r15 _ hr15,
    fun p hp => ?_, hfr, hm.kept hwf, hm.df, (hm.regs .rdi _ hdi).trans (eval_ptr rfl 8),
    by unfold FinishGrow1.capOf; rw [show reg d .rsi = _ from hm.regs .rsi _ hsi, show (Sym.load 0 0 8).eval _ = _
      from hl0]; rfl,
    (hm.regs .rdx _ hdx).trans hl8, by unfold FinishGrow1.ncOf; rw [show reg d .rcx = _ from hm.regs .rcx _ hcx, hv,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc]⟩
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [hw 32 (by decide), hl32]; rfl
  · rw [hw 40 (by decide), hl40]; rfl

theorem fgW {m d : MachineData} (hpre : Pre e al nc m) (hA : AtCall nc m d) : FinishGrow1.W d = W m := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  apply BitVec.eq_of_toNat_eq
  unfold FinishGrow1.W
  rw [hA.sp, toNat_below (by omega), hF, hW]
  omega

omit [AllocModel] in
theorem fgOsz {m d : MachineData} (hA : AtCall nc m d) : FinishGrow1.osz e d = osz e m := by
  unfold FinishGrow1.osz osz; rw [hA.cap]

omit [AllocModel] in
theorem fgNsz {m d : MachineData} (hA : AtCall nc m d) : FinishGrow1.nsz e d = nc m * e := by
  unfold FinishGrow1.nsz; rw [hA.nc, Nat.mul_comm]

/-- `finish_grow`'s precondition at its entry, `nc m` nonzero. -/
theorem fgPre {m d : MachineData} (hpre : Pre e al nc m) (hnc : nc m ≠ 0) (hA : AtCall nc m d) :
    FinishGrow1.Pre e d := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have g := hpre.wG; have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 b0
  unfold Apart at g
  have hWd := fgW hpre hA
  have hl : ∀ q, live d.dmem q = live m.dmem q := live_of_same hA.fr fun i hi h => by revert h; range_omega
  obtain ⟨hom, hon⟩ := part_ok hpre.wMap hpre.wNw hA.kept (b := B m + BitVec.ofNat 64 8) (n := 24)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hb8 : (B m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 40 := by
    rw [toNat_add_ofNat _ _ (by omega), hF]; omega
  refine ⟨by rw [hA.nc]; exact hnc, by rw [hA.sp, hF]; omega,
    by rw [hWd]; exact (hpre.wMap.mono (by omega)).of_kept hA.kept, by rw [hWd]; exact hpre.wNw.mono (by omega),
    by rw [hWd]; exact hpre.wG.mono (by omega) (Nat.le_refl _), by rw [hA.out]; exact hom, by rw [hA.out]; exact hon,
    by rw [hA.out]; unfold Apart; omega, by rw [hA.out, hWd]; unfold Apart; omega, fun hc => ?_,
    hA.df.trans hpre.df⟩
  rw [hA.cap] at hc
  rw [hA.cap, hA.ptr, hWd, hA.out]
  obtain ⟨hp0, hlive, hmap, hnw, hg, hw, -⟩ := hpre.own hc
  unfold Apart at hw
  exact ⟨hp0, by rw [hl]; exact hlive, hmap.of_kept hA.kept, hnw, hg, by unfold Apart; omega,
    by unfold Apart; omega⟩

/-! ## Back from the call -/

omit [AllocModel] in
/-- A word that is 0 has its low four bytes 0. -/
theorem wordN0 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) (h : word d a = 0) : wordN d a 4 = 0 :=
  GrowAmortized.wordN4 hm (v := 0) (by decide) h

/-- **After `finish_grow`**, which gave `Ok`: the walk back (its trap leaf excluded by the tag), then the
postcondition. -/
theorem fromB [Host] {c : List Directive} {jt : List (Nat × Nat)} {k i j : Nat} (hp : Placed c k) {S0 S1 : SState}
    (hw : run c jt [] i SB =
      some [⟨[(trapC, true)], S0, .stuck j⟩, ⟨[(trapC, false)], S1, .ret (.load 1 48 8)⟩])
    (hok : backOk S1 = true) {m d1 : MachineData} {st2 : MachineState} (hpre : Pre e al nc m)
    (hA : AtCall nc m d1) (hQ : FinishGrow1.Post e al d1 st2.data) (hsp2 : rspOf st2.data = rspOf d1 + 8#64)
    (hpc2 : st2.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post e al nc m st.data) st2 := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  obtain ⟨hFm, hFn, hsF, hFW⟩ := frame_ok hpre
  have w0 := hpre.wNw; have g := hpre.wG; have b0 := base_nw (self := ‹AllocModel›); have s0 := hpre.sNw
  have sg := hpre.sG; have sw := hpre.sW
  unfold NoWrap at w0 b0 s0
  unfold Apart at g sg sw
  have hWd := fgW hpre hA
  have hfit : FinishGrow1.fits e al d1 := by unfold FinishGrow1.fits; rw [fgNsz hA]; exact hpre.fit
  obtain ⟨-, hf, hsv⟩ := hQ
  obtain ⟨h0, h16, hmv, hso⟩ := hf hfit
  rw [hA.out] at h0 h16 hmv hso
  rw [hA.ptr, fgOsz hA, fgNsz hA] at hmv hso
  rw [hWd] at hso
  rw [hA.ptr, fgOsz hA] at hsv
  have e16 : B m + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = B m + BitVec.ofNat 64 16 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e16] at hmv hso
  -- What `finish_grow` keeps.
  have hd1 : ∀ q, InRange (W m) (stack + 88) q ∨ InRange (selfOf m) 16 q → (d1.dmem.get? q).isSome :=
    fun q h => hA.kept _ (win_mapped hpre h)
  have hmap2 : ∀ q, InRange (W m) (stack + 88) q ∨ InRange (selfOf m) 16 q → (st2.data.dmem.get? q).isSome :=
    fun q h => hsv.2.1 q (not_old hpre (h.elim .inl (.inr ∘ .inl))) (hd1 q h)
  have hkeep : ∀ q, InRange (B m + BitVec.ofNat 64 32) 24 q ∨ InRange (selfOf m) 16 q →
      st2.data.dmem.get? q = d1.dmem.get? q := by
    intro q hq
    have hwin : InRange (W m) (stack + 88) q ∨ InRange (selfOf m) 16 q :=
      hq.elim (fun h => .inl (by revert h; range_omega)) .inr
    have hold := not_old hpre (hwin.elim .inl (.inr ∘ .inl))
    have hout : ¬InRange (B m + BitVec.ofNat 64 8) 24 q := by rcases hq with h | h <;> revert h <;> range_omega
    have hb : ¬InRange base size q := by rcases hq with h | h <;> revert h <;> range_omega
    have hw : ¬InRange (W m) (stack + 32) q := by rcases hq with h | h <;> revert h <;> range_omega
    have hn := hmv.not_new (hd1 q hwin) hold
    exact hso q fun h => h.elim hout fun h => h.elim hold fun h => h.elim hn fun h => h.elim hb hw
  have hfm2 : Mapped st2.data.dmem (B m) 56 := fun i hi => hmap2 _ (.inl (hFW _ (inRange_add hFn hi)))
  have hsm2 : Mapped st2.data.dmem (selfOf m) 16 := fun i hi => hmap2 _ (.inr (inRange_add hpre.sNw hi))
  have hwf : (Env.ofMachine st2.data [(selfOf m, 16), (B m, 56)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨hsm2, hpre.sNw⟩, ⟨hfm2, hFn⟩, trivial⟩ (by simp [hsF])
  have hmB : Match (Env.ofMachine st2.data [(selfOf m, 16), (B m, 56)] (fun _ => 0) 0) SB st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((hsv.1 .rbx rfl).trans hA.bx).trans (ptr0 rfl).symm,
      (hsp2.trans (by rw [hA.sp])).trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl1 : ∀ q, live d1.dmem q = live m.dmem q := live_of_same hA.fr fun i hi h => by revert h; range_omega
  have hB48 : ∀ q, InRange (B m) 48 q → InRange (W m) (stack + 80) q := fun q h => by revert h; range_omega
  refine walk_then hp hw hwf (by walk_ret) hpc2 hmB ⟨fun st3 ⟨_, hc3, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  · have hc : trapC.eval (Env.ofMachine st2.data [(selfOf m, 16), (B m, 56)] (fun _ => 0) 0) = true := hc3.1
    have hl : (Sym.load 1 8 4).eval (Env.ofMachine st2.data [(selfOf m, 16), (B m, 56)] (fun _ => 0) 0) =
        wordN st2.data.dmem (B m + BitVec.ofNat 64 8) 4 :=
      load_eqN (r := 1) rfl hfm2 (by decide)
    have hz := wordN0 (hfm2.shift (by decide)) h0
    have e1 : CmpOp.apply .eq .W32 ((Sym.load 1 8 4).eval
      (Env.ofMachine st2.data [(selfOf m, 16), (B m, 56)] (fun _ => 0) 0)) (BitVec.ofNat 64 1) = true := hc
    rw [hl, hz] at e1
    exact absurd e1 (by decide)
  simp only [backOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hsp3, hpops⟩, hl0⟩, hl8⟩, hww⟩, hrg⟩ := hok
  have hw3 : ∀ o, o + 8 ≤ 16 → word st3.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      (loadSym S1.mem 0 o 8).eval (Env.ofMachine st2.data [(selfOf m, 16), (B m, 56)] (fun _ => 0) 0) :=
    fun o ho => hm3.word hwf (r := 0) (sz := 16) (by rw [hrg]; rfl) rfl ho
  have hfr3 : SameOutside st2.data.dmem st3.data.dmem (InRange (selfOf m) 16) := by
    have e1 := hm3.sameOutside_range hwf hww (r := 0) (sz := 16) (lo := 0) (hi := 16) rfl hpre.sNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at e1
    exact e1
  have hk3 := hm3.kept hwf
  have hl3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_of_same hfr3 fun i hi h => by
    revert h; range_omega
  have hp8 : word st3.data.dmem (selfOf m + BitVec.ofNat 64 8) = word st2.data.dmem (B m + BitVec.ofNat 64 16) := by
    rw [hw3 8 (by decide), hl8]; exact load_eq (r := 1) rfl hfm2 (by decide)
  have hFn0 := hFn
  unfold NoWrap at hFn0
  refine ⟨exit_ret (r := 1) (o := 48) rfl hfm2 (by decide) ?_ hpc3, exit_rsp hm3 (r := 1) (k := 56) rfl hsp3 (b56 m),
    ?_, ?_, ?_, ⟨exit_saved hm3 (r := 1) rfl hfm2 hpops (fun p hp => ⟨?_, ?_⟩) ?_, fun q hq hs => ?_, ?_⟩⟩
  · rw [word_congr fun i hi => hkeep _ (.inl (by range_omega)),
      hA.fr.word fun i hi h => by revert h; range_omega, b48]
  · have e1 := hw3 0 (by decide)
    simp only [BitVec.add_zero] at e1
    rw [e1, hl0]
    exact (hsv.1 .r14 rfl).trans hA.r14
  · rw [hp8]
    exact (hmv.pre hA.fr (fun q h => win_mapped hpre (.inl (hFW q (h.mono (by omega))))) hA.kept hl1
      fun i hi h => not_old hpre (.inl (hFW _ (h.mono (by omega)))) (old_byte hpre hi)).post hfr3
      (fun q h => ⟨win_mapped hpre (.inr h), not_old hpre (.inr (.inl h))⟩) (fun q h => hmap2 q (.inr h)) hk3 hl3
  · rw [hp8]
    refine ((hA.fr.trans hso).trans hfr3).mono fun q h => ?_
    rcases h with (h | h | h | h | h | h) | h
    · exact .inr (.inr (.inr (.inr (hB48 q h))))
    · exact .inr (.inr (.inr (.inr (by revert h; range_omega))))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (h.mono (by omega)))))
    · exact .inl h
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · have hp' : 32 ≤ p.2 ∧ p.2 ≤ 40 := by
      simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide
    rw [word_congr fun i hi => hkeep _ (.inl (by range_omega))]
    exact hA.wds p hp
  · intro q hq hn
    have hq' : q = .rbp ∨ q = .r12 ∨ q = .r13 ∨ q = .r15 ∨ q ∈ pops.map Prod.fst := by
      cases q <;> simp_all [calleeSaved, pops]
    rcases hq' with rfl | rfl | rfl | rfl | h'
    · exact (hsv.1 .rbp rfl).trans hA.bp
    · exact (hsv.1 .r12 rfl).trans hA.r12
    · exact (hsv.1 .r13 rfl).trans hA.r13
    · exact (hsv.1 .r15 rfl).trans hA.r15
    · exact (hn h').elim
  · exact hk3 q (hsv.2.1 q hq (hA.kept q hs))
  · exact hm3.df.trans (hsv.2.2.trans hA.df)

end

end

end X86.Pilot.GrowNNInline
