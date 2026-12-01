module

public import X86.Pilot.GrowAmortized
public import X86.Code.F.Grow_one_62a63721
public meta import X86.Code.F.Grow_one_62a63721
public meta import X86.Sym

/-!
# Pilot: `RawVec::grow_one`, every copy

`grow_one(self)` for `Vec<T>` (`T`'s alignment `a` and size `e` constants of the copy): `grow_amortized(self, cap, 1,
a, e)`, then `handle_error` (a `ud2`) unless it returns `Ok`. A trap is no return, so the contract is `SpecTrap`: the
machine returns with the postcondition, or stops at the copy's `ud2`; the allocator may fail, so no precondition
excludes the trap. One lemma (`spec`) over any copy: its walk to the call decided against `callOk a e`, its walk back
equal to the reference copy's.
-/

namespace X86.Pilot.GrowOne

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GrowKit

@[expose] public section

/-- **A contract that may trap**: from `entry`, in any state with `P`, the machine returns as `Spec` says with `Q`, or
reaches the `ud2` at `trap`. -/
def SpecTrap [XHostV] (entry trap : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (stepX)
    (fun st => (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ st.pc = trap) ⟨m, entry⟩

/-- The reference copy. -/
abbrev rc := X86.Code.F.Grow_one_62a63721.code
abbrev rj := X86.Code.F.Grow_one_62a63721.jumps

/-- `self` (region 0) and the frame (region 1, from 16 below RSP): the callee's return slot, the push, the return
address. -/
def SA : SState := init [16, 24] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 16)]
/-- Back from the call. -/
def SB : SState := init [16, 24] [(.rsp, .ptr 1 8)]

sym_walk wB := run rc rj [] 7 SB

theorem wB_ok : (wB.S1.reg .rsp == some (.ptr 1 24) && csOk wB.S1 && wB.S1.mem == []) = true := by decide +kernel

/-- The call's state: `grow_amortized(self, cap, 1, a, e)`, the push and the return address written. -/
def callOk (a e : Nat) (S : SState) : Bool :=
  S.reg .rdi == some (.ptr 0 0) && S.reg .rsi == some (.load 0 0 8) && S.reg .rdx == some (.lit 1) &&
    S.reg .rcx == some (.lit a) && S.reg .r8 == some (.lit e) && S.reg .rsp == some (.ptr 1 0) && csOk S &&
    writesWithin S [(1, 0, 16)] && S.regions == [16, 24]

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def capOf (m : MachineData) : Nat := (word m.dmem (selfOf m)).toNat
def ptrOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 8)
/-- The current block's size, zero for none. -/
def osz (e : Nat) (m : MachineData) : Nat := if capOf m = 0 then 0 else capOf m * e
/-- The new capacity. -/
def newCap (e : Nat) (m : MachineData) : Nat := max (GrowAmortized.minNZ e) (max (2 * capOf m) (capOf m + 1))
/-- The frame. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 16

section
variable [AllocModel]

/-- The window: the callee's stack and the frame; `stack + 216` bytes below RSP, then the return address. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 216)

/-- The precondition: the current layout below `2 ^ 63` bytes; `self`'s header and the window data memory, not
wrapping, apart from each other and the registry; the current block owned when `cap` is nonzero; the stack aligned
and DF clear, as at a call. -/
structure Pre (e : Nat) (m : MachineData) : Prop where
  capOk : capOf m * e < 2 ^ 63
  sp : stack + 216 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) (stack + 224)
  wNw : NoWrap (W m) (stack + 224)
  wG : Apart (W m) (stack + 224) base size
  sMap : Mapped m.dmem (selfOf m) 16
  sNw : NoWrap (selfOf m) 16
  sG : Apart (selfOf m) 16 base size
  sW : Apart (selfOf m) 16 (W m) (stack + 224)
  own : capOf m ≠ 0 → ptrOf m ≠ 0 ∧ live m.dmem (ptrOf m) = some (capOf m * e) ∧
    Mapped m.dmem (ptrOf m) (capOf m * e) ∧ NoWrap (ptrOf m) (capOf m * e) ∧
    Apart (ptrOf m) (capOf m * e) base size ∧ Apart (ptrOf m) (capOf m * e) (W m) (stack + 224) ∧
    Apart (ptrOf m) (capOf m * e) (selfOf m) 16
  df : m.df = false

/-- The postcondition: the header's capacity the new one, its block the old one moved, aligned to `a`; every byte
outside `self`, the blocks, the registry and the window as it was; the callee-saved registers kept, every data byte
outside the old block still data memory. -/
def Post (a e : Nat) (m m' : MachineData) : Prop :=
  word m'.dmem (selfOf m) = BitVec.ofNat 64 (newCap e m) ∧
  Moved m.dmem m'.dmem (ptrOf m) (osz e m) (word m'.dmem (selfOf m + BitVec.ofNat 64 8)) (newCap e m * e) a ∧
  SameOutside m.dmem m'.dmem (fun q => InRange (selfOf m) 16 q ∨ InRange (ptrOf m) (osz e m) q ∨
    InRange (word m'.dmem (selfOf m + BitVec.ofNat 64 8)) (newCap e m * e) q ∨ InRange base size q ∨
    InRange (W m) (stack + 216) q) ∧
  SavedOut m m' (InRange (ptrOf m) (osz e m))

theorem geo {e : Nat} {m : MachineData} (hpre : Pre e m) :
    (W m).toNat = (rspOf m).toNat - (stack + 216) ∧ (F m).toNat = (rspOf m).toNat - 16 ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.sp
  have hw := hpre.wNw
  unfold NoWrap at hw
  have e1 : (W m).toNat = (rspOf m).toNat - (stack + 216) := by
    unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega
  refine ⟨e1, ?_, by omega⟩
  unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega

omit [AllocModel] in
theorem f24 (m : MachineData) : F m + BitVec.ofNat 64 24 = rspOf m + 8#64 := by
  unfold F
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [AllocModel] in
theorem f16 (m : MachineData) : F m + BitVec.ofNat 64 16 = rspOf m := BitVec.sub_add_cancel _ _

/-- **The contract**: placed anywhere, a copy whose walk to the call is `callOk a e` and whose walk back is the
reference copy's returns with `grow_one`'s result, or stops at its `ud2`. -/
theorem spec [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} {l : Label} {a e : Nat} {S : SState}
    (hp : Placed c k) (ha : a = 2 ^ a.log2) (ha64 : a < 2 ^ 64) (he : e ≠ 0) (he64 : e < 2 ^ 64)
    (hA : run c jt [] 0 SA = some [⟨[], S, .call l 7⟩]) (hS : callOk a e S = true)
    (hB : run c jt [] 7 SB = run rc rj [] 7 SB)
    (hga : Spec (Labels.label l) GrowAmortized.Pre GrowAmortized.Post) :
    SpecTrap (Host.addrOf k) (Host.addrOf (k + 12)) (Pre e) (Post a e) := by
  intro m hpre
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp; have hal0 := hpre.al
  have w0 := hpre.wNw; have g := hpre.wG; have b0 := base_nw (self := ‹AllocModel›); have s0 := hpre.sNw
  have sg := hpre.sG; have sw := hpre.sW
  unfold NoWrap at w0 b0 s0
  unfold Apart at g sg sw
  obtain ⟨hFm, hFn⟩ := part_ok hpre.wMap hpre.wNw (Kept.refl _) (b := F m) (n := 24) (by omega) (by omega)
  have hsF : Apart (selfOf m) 16 (F m) 24 := by unfold Apart; omega
  have hwf : (Env.ofMachine m [(selfOf m, 16), (F m, 24)] (fun _ => 0) (Host.addrOf (k + 7)).toBitVec).WF :=
    Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hFm, hFn⟩, trivial⟩ (by simp [hsF])
  have hm : Match (Env.ofMachine m [(selfOf m, 16), (F m, 24)] (fun _ => 0) (Host.addrOf (k + 7)).toBitVec) SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(ptr0 rfl).symm, ((eval_ptr rfl 16).trans (f16 m)).symm, trivial⟩
      trivial trivial trivial
  have hS' := hS
  unfold callOk at hS'
  ok_split hS' with hdi hsi hdx hcx hr8 hsp hcs hww hrg
  refine walk_then hp hA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hfr1 : SameOutside m.dmem st1.data.dmem (InRange (F m) 16) := by
    have e1 := hm1.sameOutside_range hwf hww (r := 1) (sz := 24) (lo := 0) (hi := 16) rfl (hFn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at e1
    exact e1
  have hself : ∀ q, InRange (selfOf m) 16 q → st1.data.dmem.get? q = m.dmem.get? q := fun q h =>
    hfr1 q fun h' => by revert h h'; range_omega
  have hsp1 : rspOf st1.data = F m := (hm1.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hdi1 : reg st1.data .rdi = selfOf m := (hm1.regs .rdi _ hdi).trans (ptr0 rfl)
  have hw0 : word st1.data.dmem (selfOf m) = word m.dmem (selfOf m) := word_congr fun i hi => by
    rw [← BitVec.add_zero (selfOf m)]
    exact hself _ (by rw [BitVec.add_zero]; exact inRange_add hpre.sNw (by omega))
  have hw8 : word st1.data.dmem (selfOf m + BitVec.ofNat 64 8) = word m.dmem (selfOf m + BitVec.ofNat 64 8) :=
    word_congr fun i hi => hself _ (by range_omega)
  have hsi1 : reg st1.data .rsi = word m.dmem (selfOf m) := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi]
    have e1 := load_eq (m := m) (R := [(selfOf m, 16), (F m, 24)]) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + 7)).toBitVec) (r := 0) (off := 0) rfl hpre.sMap (by decide)
    rw [BitVec.add_zero] at e1
    exact e1
  -- `grow_amortized`'s accessors at its entry.
  have hGs : GrowAmortized.selfOf st1.data = selfOf m := hdi1
  have hGc : GrowAmortized.capOf st1.data = capOf m := by
    show (word st1.data.dmem (reg st1.data .rdi)).toNat = _; rw [hdi1, hw0]; rfl
  have hGp : GrowAmortized.ptrOf st1.data = ptrOf m := by
    show word st1.data.dmem (reg st1.data .rdi + BitVec.ofNat 64 8) = _; rw [hdi1, hw8]; rfl
  have hGl : GrowAmortized.lenOf st1.data = capOf m := by
    show (reg st1.data .rsi).toNat = _; rw [hsi1]; rfl
  have hGa : GrowAmortized.addOf st1.data = 1 := by
    show (reg st1.data .rdx).toNat = _; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  have hGal : GrowAmortized.alignOf st1.data = a := by
    show (reg st1.data .rcx).toNat = _; rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ hcx]
    exact Nat.mod_eq_of_lt ha64
  have hGe : GrowAmortized.elemOf st1.data = e := by
    show (reg st1.data .r8).toNat = _; rw [show reg st1.data .r8 = _ from hm1.regs .r8 _ hr8]
    exact Nat.mod_eq_of_lt he64
  have hGW : GrowAmortized.W st1.data = W m := by
    apply BitVec.eq_of_toNat_eq
    unfold GrowAmortized.W
    rw [hsp1, toNat_below (by omega), hF, hW]
    omega
  have hGo : GrowAmortized.osz st1.data = osz e m := by
    unfold GrowAmortized.osz osz; rw [hGc, hGe]
  have hGn : GrowAmortized.newCap st1.data = newCap e m := by
    unfold GrowAmortized.newCap newCap; rw [hGe, hGc, hGl, hGa]
  have hl1 : ∀ q, live st1.data.dmem q = live m.dmem q := live_of_same hfr1 fun i hi h => by revert h; range_omega
  have hpreG : GrowAmortized.Pre st1.data := by
    refine ⟨by rw [hGal]; exact ha, by rw [hGe]; exact he, by rw [hGc, hGe]; exact hpre.capOk,
      by rw [hsp1, hF]; omega, by rw [hsp1, hF]; omega, by rw [hGW]; exact (hpre.wMap.mono (by omega)).of_kept hk1,
      by rw [hGW]; exact hpre.wNw.mono (by omega), by rw [hGW]; exact hpre.wG.mono (by omega) (Nat.le_refl _),
      by rw [hGs]; exact hpre.sMap.of_kept hk1, by rw [hGs]; exact hpre.sNw, by rw [hGs]; exact hpre.sG,
      by rw [hGs, hGW]; exact hpre.sW.mono (Nat.le_refl _) (by omega), fun hc => ?_, hm1.df.trans hpre.df⟩
    rw [hGc] at hc
    rw [hGc, hGp, hGe, hGW, hGs]
    obtain ⟨hp0, hlive, hmap, hnw, hg, hw, hs⟩ := hpre.own hc
    exact ⟨hp0, by rw [hl1]; exact hlive, hmap.of_kept hk1, hnw, hg, hw.mono (Nat.le_refl _) (by omega), hs⟩
  refine call_leaf hpc1 hga hpreG fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hok, -, hsv⟩ := hQ
  rw [hGs, hGn, hGp, hGo, hGe, hGal, hGW, hGl, hGa] at hok
  rw [hGp, hGo] at hsv
  -- The walk back.
  have hold : ∀ q, InRange (F m) 24 q → ¬InRange (ptrOf m) (osz e m) q := by
    intro q hq
    unfold osz
    split
    · exact Nat.not_lt_zero _
    · rename_i hc
      obtain ⟨-, -, -, hnw, -, hw, -⟩ := hpre.own hc
      unfold NoWrap at hnw
      unfold Apart at hw
      revert hq; range_omega
  have hFm2 : Mapped st2.data.dmem (F m) 24 := fun i hi =>
    hsv.2.1 _ (hold _ (inRange_add hFn hi)) (hk1 _ (hFm i hi))
  have hwfB : (Env.ofMachine st2.data [(selfOf m, 16), (F m, 24)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨fun i hi => hsv.2.1 _ (by
      unfold osz; split
      · exact Nat.not_lt_zero _
      · rename_i hc
        obtain ⟨-, -, -, hnw, -, -, hs⟩ := hpre.own hc
        unfold NoWrap at hnw; unfold Apart at hs
        range_omega) (hk1 _ (hpre.sMap i hi)), hpre.sNw⟩, ⟨hFm2, hFn⟩, trivial⟩ (by simp [hsF])
  have hmB : Match (Env.ofMachine st2.data [(selfOf m, 16), (F m, 24)] (fun _ => 0) 0) SB st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(hsp2.trans (by rw [hsp1])).trans (eval_ptr rfl 8).symm, trivial⟩
      trivial trivial trivial
  ok_split wB_ok with sp3 cs3 mm3
  refine walk_then hp (hB.trans wB) hwfB (by walk_ret) hpc2 hmB ⟨fun st3 ⟨_, _, hpc3⟩ => .done _ (.inr hpc3),
    fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ (.inl ?_), trivial⟩
  have hc : (SBool.not (.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval
      (Env.ofMachine st2.data [(selfOf m, 16), (F m, 24)] (fun _ => 0) 0) = false := hc3.1
  have hax : reg st2.data .rax = BitVec.allOnes 64 := by
    have e1 : (!(CmpOp.apply .eq .W64 (reg st2.data .rax) (BitVec.ofNat 64 18446744073709551615))) = false := hc
    simp only [CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at e1
    exact e1
  obtain ⟨-, hs0, hmv, hso⟩ := hok hax
  have hd3 := Match.dmem_eq hm3 hwfB mm3
  -- The return address survives the callee.
  have hret : word st2.data.dmem (F m + BitVec.ofNat 64 16) = word m.dmem (rspOf m) := by
    rw [← f16 m]
    refine (word_congr fun i hi => ?_).trans (word_congr fun i hi => hfr1 _ fun h => by revert h; range_omega)
    have hq : InRange (F m) 24 (F m + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) := by range_omega
    have hs1 : (st1.data.dmem.get? (F m + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)).isSome := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk1 _ (hFm _ (by omega))
    refine hso _ fun h => ?_
    rcases h with h | h | h | h | h
    · revert h; range_omega
    · exact hold _ hq h
    · exact hmv.not_new hs1 (hold _ hq) h
    · revert h; range_omega
    · revert h; range_omega
  refine ⟨exit_ret (r := 1) (o := 16) rfl hFm2 (by decide) hret hpc3,
    exit_rsp hm3 (r := 1) (k := 24) rfl sp3 (f24 m), ?_, ?_, ?_, ⟨fun r hr => ?_, fun q hq hs => ?_, ?_⟩⟩
  · rw [hd3]; exact hs0
  · rw [hd3]
    exact hmv.pre hfr1 (fun q h => by
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hFm ((q - F m).toNat) (h.mono (by omega)))
        rw [show F m + BitVec.ofNat 64 (q - F m).toNat = q by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at hy
        rw [hy]; rfl) hk1 hl1
      fun i hi h => hold _ (h.mono (by omega)) (by
        unfold osz at hi ⊢
        split
        · rename_i hc; simp only [hc, ↓reduceIte] at hi; exact absurd hi (Nat.not_lt_zero _)
        · rename_i hc; simp only [hc, ↓reduceIte] at hi; exact inRange_add (hpre.own hc).2.2.2.1 hi)
  · rw [hd3]
    refine (hfr1.trans hso).mono fun q h => ?_
    rcases h with h | h | h | h | h | h
    · exact .inr (.inr (.inr (.inr (by revert h; range_omega))))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (h.mono (by omega)))))
  · rw [show reg st3.data r = _ from hm3.calleeSaved cs3 r hr]
    exact (hsv.1 r hr).trans (hm1.calleeSaved hcs r hr)
  · rw [hd3]; exact hsv.2.1 q hq (hk1 q hs)
  · exact hm3.df.trans (hsv.2.2.trans (hm1.df.trans rfl))

end

end

end X86.Pilot.GrowOne
