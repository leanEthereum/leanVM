module

public import X86.Pilot.FieldAxpy
public import X86.Cfg.SpecWExec
public import X86.Cfg.SpecWKit
public import X86.Cfg.SpecWTail
public meta import X86.Code.F.X86_mul_b93ad682
public meta import X86.Code.F.Field_axpy_9a733bc7
public meta import X86.Sym
public meta import X86.Pilot.FieldAxpy

/-!
# `field::mul` and `field::axpy`, every step's writes confined

`field::mul` writes nothing (its block's writes decided by `run_nil`). `field::axpy`'s `Wt m`, what `Post` frames:
`y` and the stack below the return address; the prologue writes the saves (`covE`), the call its return address
(`covH`), each update element `i` of `y` (`covU`).
-/

namespace X86.Pilot.FieldMul

open X86.Sym X86.Model X86.Code.F.X86_mul_b93ad682

@[expose] public section

/-- The block writes nothing. -/
theorem run_nil : (exec b0 S0).map (fun p => writesWithin p.1 []) = some true := by decide +kernel

theorem mem_nil_of_ww {S : SState} (h : writesWithin S [] = true) : S.mem = [] := by
  unfold writesWithin at h
  cases hS : S.mem with
  | nil => rfl
  | cons w ws => rw [hS] at h; simp at h

/-- `field::mul` writes nothing. -/
abbrev Wt (_ : MachineData) : BitVec 64 → Prop := fun _ => False

section
variable [XHostV]

/-- **The contract**: placed anywhere, `lanes::x86::mul` returns the product. -/
theorem specWX {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  obtain ⟨hmT, hnT, haT, hmS, hnS, hTS⟩ := hpre
  let R : List (BitVec 64 × Nat) := [(tableAddr, 16), (rspOf m, 8)]
  have hwf : (Env.ofMachine m R).WF :=
    Env.wf_of ⟨⟨hmT, hnT⟩, ⟨hmS, hnS⟩, trivial⟩ (by simp [R, List.pairwise_cons, hTS])
  have hm0 : Match (Env.ofMachine m R) (init [16, 8] [(.rsp, .ptr 1 0)] [(".LCPI.X86_mul_b93ad682.0", 0)]) m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm.trans rfl, trivial⟩ ⟨rfl, trivial⟩ trivial
      trivial
  have hm : Match (Env.ofMachine m R) S0 m := hm0.withAlign (r := 0) haT
  have hk := hp.block b0_in_code (List.cons_ne_nil _ _)
  have hg : gOf (Env.ofMachine m R) = word128 m.dmem tableAddr := by
    unfold gOf word128
    rw [load_eq (r := 0) rfl hmT (by decide), load_eq (r := 0) rfl hmT (by decide), BitVec.add_zero]
  have hw := run_nil
  rw [run, Option.map_some, Option.some.injEq] at hw
  refine exec_thenW hk run hwf (fun l h => by cases h) (written_cov hw nofun) hm
    fun st hm' hpc => .done _ ⟨?_, ?_, ?_⟩
  · -- `ret` to the address at RSP.
    simp only [PcOk, Sym.eval] at hpc
    rw [hpc, load_eq (r := 1) rfl hmS (by decide), BitVec.add_zero]
    rfl
  · exact (hm'.regs .rsp _ rfl).trans rfl
  · have hd : st.data.dmem = m.dmem := Match.dmem_eq hm' hwf (mem_nil_of_ww hw)
    refine ⟨?_, ?_, hd, fun r hr => ?_, fun p h => by rw [hd]; exact h, hm'.df⟩
    · rw [prod, ← hg]
      exact (hm'.regs .rax _ rfl).trans (run_rax run rfl)
    · rw [prod, ← hg]
      exact (hm'.regs .rdx _ rfl).trans (run_rdx run rfl)
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr <;> exact (hm'.regs _ _ rfl).trans rfl

/-- **The contract** at `field::mul`, a tail jump to `lanes::x86::mul`, both placed anywhere. -/
theorem specW {k k' : Nat} (hp : Placed X86.Code.F.Field_mul_34eb0621.code k) (hx : Placed code k') :
    SpecW (Host.addrOf k) Pre Wt Post := by
  have hs := specWX hx
  rw [← Nat.add_zero k', ← hx.label entry_at] at hs
  have hk := hp.1
  rw [show X86.Code.F.Field_mul_34eb0621.code = (.label X86.Code.F.Field_mul_34eb0621.sym : Directive) ::
    Sym.jmpD sym :: [] from rfl] at hk
  exact Sym.SpecW.of_tail hk hs

end

end

end X86.Pilot.FieldMul

namespace X86.Pilot.FieldAxpy

open X86.Sym X86.Model X86.Code.F.Field_axpy_9a733bc7
open X86.Pilot.FieldMul (tableAddr)

@[expose] public section

sym_walk entryL := run code jumps cuts 0 SE
sym_walk headL := run code jumps cuts 20 SL
sym_walk updateL := run code jumps cuts 26 SA
sym_walk restoreL := run code jumps cuts 31 SX

theorem entryL_w : allWithin (run code jumps cuts 0 SE) [(0, 0, 56)] = true := by decide +kernel
theorem headL_w : allWithin (run code jumps cuts 20 SL) [(1, 0, 8)] = true := by decide +kernel
theorem updateL_w : allWithin (run code jumps cuts 26 SA) [(0, 0, 16)] = true := by decide +kernel
theorem restoreL_nil : allWithin (run code jumps cuts 31 SX) [] = true := by decide +kernel

section
variable [XHostV]

/-- What every step may write: `y`, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (y m) (16 * n m) p ∨ InRange (F m) 64 p

theorem covE {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (F m + BitVec.ofNat 64 8).toNat + 0 ≤ q.toNat →
      q.toNat < (F m + BitVec.ofNat 64 8).toNat + 56 → Wt m q := by
  have f0 := hpre.fNw
  unfold NoWrap at f0
  have e : (F m + BitVec.ofNat 64 8).toNat = (F m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

theorem covH {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (F m).toNat + 0 ≤ q.toNat → q.toNat < (F m).toNat + 8 → Wt m q := by
  have f0 := hpre.fNw
  unfold NoWrap at f0
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

theorem covU {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < n m) :
    ∀ q : BitVec 64, (yAt m i).toNat + 0 ≤ q.toNat → q.toNat < (yAt m i).toNat + 16 → Wt m q := by
  have y0 := hpre.yNw
  unfold NoWrap at y0
  have hl : 16 * i + 16 ≤ 16 * n m := by omega
  have e : (yAt m i).toNat = (y m).toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  exact fun q h1 h2 => .inl (inRange_of_nat (by omega) (by omega) (by omega))

/-- **The entry**: the saves made, the machine reaches the loop's head with nothing done, or the exit when `y` is
empty. -/
theorem entry_stepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => Head k m 0 st ∨ AtExit k m st) ⟨m, Host.addrOf k⟩ := by
  let R : List (BitVec 64 × Nat) := [(F m + BitVec.ofNat 64 8, 56)]
  have hmapE : Mapped m.dmem (F m + BitVec.ofNat 64 8) 56 := hpre.fMap.shift (by omega)
  have hnwE : NoWrap (F m + BitVec.ofNat 64 8) 56 := hpre.fNw.shift (by omega) (by omega)
  have hwf : (Env.ofMachine m R).WF := Env.wf_of ⟨⟨hmapE, hnwE⟩, trivial⟩ (by simp [R])
  have hm : Match (Env.ofMachine m R) SE m := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf m = F m + BitVec.ofNat 64 8 + BitVec.ofInt 64 56
    rw [BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofInt 64 56 = BitVec.ofNat 64 64 by decide, F_add_64]
  have hrsp : ∀ (S : SState) (d : MachineData), Match (Env.ofMachine m R) S d → S.reg .rsp = some (.ptr 0 0) →
      rspOf d = F m + BitVec.ofNat 64 8 := fun S d hm h => (hm.regs .rsp _ h).trans (BitVec.add_zero _)
  refine walk_thenW hp entryL hwf (by walk_ret)

    (allWithin_box (r := 0) (lo := 0) (hi := 56) entryL entryL_w rfl (by decide) (covE hpre)) rfl hm
      ⟨?_, ?_, ?_, trivial⟩
  · -- The lengths differ: the panic, unreachable.
    rintro st ⟨-, hc, -⟩
    walk_conds at hc
    exact absurd hpre.len.symm hc
  · -- `y` empty: to the exit.
    rintro st ⟨hm2, hc, hpc⟩
    walk_conds at hc
    have hn : n m = 0 := by simp [n, reg, BitVec.and_self ▸ hc.1]
    exact .done _ (.inr ⟨hpc, hrsp _ _ hm2 rfl, hn ▸ body_entry hpre hwf hm2 rfl (by decide) (by decide)⟩)
  · rintro st ⟨hm3, hc, hpc⟩
    walk_conds at hc
    rw [BitVec.and_self] at hc
    have hs := hpre.size
    refine .done _ (.inl ⟨hpc, Nat.pos_of_ne_zero fun h => hc.1 (BitVec.eq_of_toNat_eq (by simpa [n, reg] using h)),
      (hm3.regs .rbp _ rfl).trans rfl, (hm3.regs .r12 _ rfl).trans ?_, (hm3.regs .r13 _ rfl).trans rfl,
      (hm3.regs .rbx _ rfl).trans rfl, (hm3.regs .r14 _ rfl).trans rfl, (hm3.regs .r15 _ rfl).trans rfl,
      hrsp _ _ hm3 rfl, body_entry hpre hwf hm3 rfl (by decide) (by decide)⟩)
    simp only [n, reg] at hs
    simp only [Sym.eval, BinOp.apply, Env.ofMachine_regs, shiftCount, low, ext]
    apply BitVec.eq_of_toNat_eq
    simp [Width.bits, shiftMask, Nat.shiftLeft_eq, n, reg]
    omega

/-- **The exit**: the saved registers restored, the machine returns. -/
theorem exit_stepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : AtExit k m st) :
    Eventually (wstep (Wt m))
      (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st := by
  obtain ⟨hpc, hsp, hb⟩ := hA
  obtain ⟨d, pc⟩ := st
  simp only at hpc hsp
  let R : List (BitVec 64 × Nat) := [(F m + BitVec.ofNat 64 8, 64)]
  have hmapX : Mapped d.dmem (F m + BitVec.ofNat 64 8) 64 := (hpre.fMap.shift (by omega)).of_kept hb.kept
  have hnwX : NoWrap (F m + BitVec.ofNat 64 8) 64 := hpre.fNw.shift (by omega) (by omega)
  have hwf : (Env.ofMachine d R).WF := Env.wf_of ⟨⟨hmapX, hnwX⟩, trivial⟩ (by simp [R])
  have hm : Match (Env.ofMachine d R) SX d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hload : ∀ o, o + 8 ≤ 64 → (Env.ofMachine d R).load 0 o 8 = word d.dmem (F m + BitVec.ofNat 64 (8 + o)) :=
    fun o ho => by rw [load_eq rfl hmapX ho, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsave : ∀ p ∈ slots, (Env.ofMachine d R).load 0 (p.2 - 8) 8 = reg m p.1 := fun p hp => by
    have h8 : 8 ≤ p.2 ∧ p.2 - 8 + 8 ≤ 64 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hload _ h8.2, Nat.add_sub_cancel' h8.1]
    exact hb.saves p hp
  refine walk_thenW hp restoreL hwf (by walk_ret)
    (allWithin_cov restoreL restoreL_nil nofun) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨?_, ?_, ?_⟩, trivial⟩
  · simp only [Stop.Ok, Sym.eval] at hpc'
    rw [hpc', hload 56 (by omega), show F m + BitVec.ofNat 64 (8 + 56) = F m + BitVec.ofNat 64 (64 + 0) from rfl,
      hb.frame.word fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]
        exact ret_outside hpre hi _ (Nat.le_refl _),
      Nat.add_zero, F_add_64]
    rfl
  · refine (hm'.regs .rsp _ rfl).trans ?_
    show F m + BitVec.ofNat 64 8 + BitVec.ofInt 64 64 = rspOf m + 8#64
    rw [BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofInt 64 64 = BitVec.ofNat 64 64 + 8#64 by decide,
      ← BitVec.add_assoc, F_add_64]
  · have hd : st'.data.dmem = d.dmem := Match.dmem_eq hm' hwf rfl
    refine ⟨fun j hj => hd ▸ hb.done j hj, fun p hp => (congrArg (·.get? p) hd).trans (hb.frame p hp),
      fun r hr => ?_, fun p h => hd ▸ hb.kept p h, hm'.df.trans hb.df⟩
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm'.regs .rbx _ rfl).trans (hsave (.rbx, 16) (by simp [slots]))
    · exact (hm'.regs .rbp _ rfl).trans (hsave (.rbp, 56) (by simp [slots]))
    · exact (hm'.regs .r12 _ rfl).trans (hsave (.r12, 24) (by simp [slots]))
    · exact (hm'.regs .r13 _ rfl).trans (hsave (.r13, 32) (by simp [slots]))
    · exact (hm'.regs .r14 _ rfl).trans (hsave (.r14, 40) (by simp [slots]))
    · exact (hm'.regs .r15 _ rfl).trans (hsave (.r15, 48) (by simp [slots]))

/-- **One iteration**: from the loop's head with `i` elements done, `y[i] += mul(a, x[i])`, the call to
`field::mul` by its contract, and the machine at the head with `i + 1` done or, the last, at the exit. -/
theorem loop_stepW {k k' k'' : Nat} (hp : Placed code k) (hmul : Placed X86.Code.F.Field_mul_34eb0621.code k')
    (hmx : Placed X86.Code.F.X86_mul_b93ad682.code k'') {m : MachineData} (hpre : Pre m) (i : Nat) (st : MachineState)
    (hH : Head k m i st) :
    Eventually (wstep (Wt m)) (fun st' => AtExit k m st' ∨ Head k m (i + 1) st') st := by
  obtain ⟨y0, x0, t0, F0, hyx, hyF, hxF, htF, hty, htx⟩ := hpre.nat
  have hi := hH.lt
  have hB := hH.body
  -- The headL: `x[i]` loaded, `mul(a, x[i])` called.
  let RL : List (BitVec 64 × Nat) := [(xAt m i, 16), (F m, 8)]
  let EL := Env.ofMachine st.data RL (fun _ => 0) (Host.addrOf (k + 26)).toBitVec
  have hmapX : Mapped st.data.dmem (xAt m i) 16 := (hpre.xMap.shift (by omega)).of_kept hB.kept
  have hnwX : NoWrap (xAt m i) 16 := hpre.xNw.shift (by omega) (by omega)
  have hwf : EL.WF := Env.wf_of ⟨⟨hmapX, hnwX⟩, ⟨(hpre.fMap.mono (by omega)).of_kept hB.kept,
    hpre.fNw.mono (by omega)⟩, trivial⟩ (by simp [EL, RL, List.pairwise_cons, xAt]; range_omega)
  have hm : Match EL SL st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (congrArg (F m + ·) (by decide)), trivial⟩ trivial
      trivial ⟨?_, trivial⟩
    show st.data.regs.get64 .rbx + st.data.regs.get64 .rbp = xAt m i + BitVec.ofInt 64 0
    rw [show st.data.regs.get64 .rbx = _ from hH.rbx, show st.data.regs.get64 .rbp = _ from hH.rbp,
      show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    rfl
  refine walk_thenW hp headL hwf (by walk_ret)
    (allWithin_box (r := 1) (lo := 0) (hi := 8) headL headL_w rfl (by decide) (covH hpre)) hH.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hspec := FieldMul.specW hmul hmx
  rw [← Nat.add_zero k', ← hmul.label X86.Code.F.Field_mul_34eb0621.entry_at] at hspec
  have hrsp1 : rspOf st1.data = F m := (hm1.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hk1 : Kept m.dmem st1.data.dmem := hB.kept.trans (hm1.kept hwf)
  refine call_leafW hpc1 hspec ⟨hpre.tMap.of_kept hk1, hpre.tNw, hpre.tAl,
    hrsp1 ▸ (hpre.fMap.mono (by omega)).of_kept hk1, hrsp1 ▸ hpre.fNw.mono (by omega),
    hrsp1 ▸ hpre.tF.mono (Nat.le_refl _) (by omega)⟩ (fun _ h => h.elim) fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hrax, hrdx, hdm2, hsv2⟩ := hQ
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) :=
    hm1.sameOutside_one hwf (r := 1) (by decide) rfl
  have hprod : FieldMul.prod st1.data = mulF128 (word128 m.dmem tableAddr) (aV m) (word128 m.dmem (xAt m i)) := by
    have hG : word128 st1.data.dmem tableAddr = word128 m.dmem tableAddr :=
      (hf1.word128 fun t ht => by range_omega).trans (hB.frame.word128 fun t ht => by range_omega)
    have hA : FieldMul.a st1.data = aV m := by
      unfold FieldMul.a aV
      rw [show reg st1.data .rsi = _ from (hm1.regs .rsi _ rfl).trans hH.r14,
        show reg st1.data .rdi = _ from (hm1.regs .rdi _ rfl).trans hH.r15]
    have hX : FieldMul.b st1.data = word128 m.dmem (xAt m i) := by
      unfold FieldMul.b
      rw [show reg st1.data .rcx = _ from (hm1.regs .rcx _ rfl).trans (load_eq rfl hmapX (by decide)),
        show reg st1.data .rdx = _ from (hm1.regs .rdx _ rfl).trans (load_eq rfl hmapX (by decide)),
        BitVec.add_zero]
      exact hB.frame.word128 fun t ht => by unfold xAt; range_omega
    rw [FieldMul.prod, hG, hA, hX]
  -- Back from the call: `y[i] ^= the product`.
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hkeep : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r → reg st2.data r = reg st.data r
    :=
    fun r hr h => (hsv2.1 r hr).trans h
  have h13 : reg st2.data .r13 = y m := (hkeep .r13 rfl (hm1.regs .r13 _ rfl)).trans hH.r13
  have hbp : reg st2.data .rbp = BitVec.ofNat 64 (16 * i) := (hkeep .rbp rfl (hm1.regs .rbp _ rfl)).trans hH.rbp
  have h12 : reg st2.data .r12 = BitVec.ofNat 64 (16 * n m) := (hkeep .r12 rfl (hm1.regs .r12 _ rfl)).trans hH.r12
  have hbx : reg st2.data .rbx = x m := (hkeep .rbx rfl (hm1.regs .rbx _ rfl)).trans hH.rbx
  have h14 : reg st2.data .r14 = reg m .rcx := (hkeep .r14 rfl (hm1.regs .r14 _ rfl)).trans hH.r14
  have h15 : reg st2.data .r15 = reg m .rdx := (hkeep .r15 rfl (hm1.regs .r15 _ rfl)).trans hH.r15
  have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 8 := by rw [hsp2, hrsp1]
  let RA : List (BitVec 64 × Nat) := [(yAt m i, 16)]
  have hmapY : Mapped st2.data.dmem (yAt m i) 16 := (hpre.yMap.shift (by omega)).of_kept hk2
  have hwfA : (Env.ofMachine st2.data RA).WF :=
    Env.wf_of ⟨⟨hmapY, hpre.yNw.shift (by omega) (by omega)⟩, trivial⟩ (by simp [RA])
  have hmA : Match (Env.ofMachine st2.data RA) SA st2.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show st2.data.regs.get64 .r13 + st2.data.regs.get64 .rbp = yAt m i + BitVec.ofInt 64 0
    rw [show st2.data.regs.get64 .r13 = _ from h13, show st2.data.regs.get64 .rbp = _ from hbp,
      show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    rfl
  have hbody : ∀ st3 : MachineState, Match (Env.ofMachine st2.data RA) updateL.S0 st3.data → Body m (i + 1) st3.data :=
      fun st3 hm3 => by
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (yAt m i) 16) :=
      hm3.sameOutside_one hwfA (r := 0) (by decide) rfl
    -- The memory before the updateL, from `m`'s.
    have hpast : ∀ a : BitVec 64, ¬InRange (F m) 8 a → ¬(InRange (y m) (16 * i) a ∨ InRange (F m) 64 a) →
        st2.data.dmem.get? a = m.dmem.get? a := fun a h1 h2 => by
      rw [hdm2]
      exact (hf1 a h1).trans (hB.frame a h2)
    have hy0 : (Env.ofMachine st2.data RA).load 0 0 8 = word m.dmem (yAt m i) := by
      rw [load_eq rfl hmapY (by decide), BitVec.add_zero]
      exact word_congr fun t ht => hpast _ (by unfold yAt; range_omega) (by unfold yAt; range_omega)
    have hy8 : (Env.ofMachine st2.data RA).load 0 8 8 = word m.dmem (yAt m i + BitVec.ofNat 64 8) := by
      rw [load_eq rfl hmapY (by decide)]
      exact word_congr fun t ht => hpast _ (by unfold yAt; range_omega) (by unfold yAt; range_omega)
    have hnew : word128 st3.data.dmem (yAt m i) = out m i := by
      have h0 : word st3.data.dmem (yAt m i + BitVec.ofNat 64 0) =
          (Sym.bin .xor .W64 (.load 0 0 8) (.reg .rax)).eval (Env.ofMachine st2.data RA) :=
        hm3.word hwfA (r := 0) (o := 0) (sz := 16) rfl rfl (by decide)
      have h8 : word st3.data.dmem (yAt m i + BitVec.ofNat 64 8) =
          (Sym.bin .xor .W64 (.load 0 8 8) (.reg .rdx)).eval (Env.ofMachine st2.data RA) :=
        hm3.word hwfA (r := 0) (o := 8) (sz := 16) rfl rfl (by decide)
      rw [BitVec.add_zero] at h0
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at h0 h8
      unfold word128 out
      rw [h0, h8, hy0, hy8, show st2.data.regs.get64 .rax = _ from hrax, show st2.data.regs.get64 .rdx = _ from hrdx,
        hprod, append_xor]
      rfl
    exact {
      saves := fun q hq => by
        have h16 : 16 ≤ q.2 ∧ q.2 ≤ 56 := by
          simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf3.word fun t ht => by unfold yAt; range_omega, hdm2, hf1.word fun t ht => by range_omega]
        exact hB.saves q hq
      done := fun j hj => by
        by_cases hji : j < i
        · rw [hf3.word128 fun t ht => by unfold yAt; range_omega, hdm2,
            hf1.word128 fun t ht => by unfold yAt; range_omega]
          exact hB.done j hji
        · obtain rfl : j = i := by omega
          exact hnew
      frame := fun q hq => by
        have h3 : ¬InRange (yAt m i) 16 q := fun h =>
          hq (.inl (InRange.widen h (by omega) (hpre.yNw.mono (by omega)) (by omega)))
        have h1 : ¬InRange (F m) 8 q := fun h => hq (.inr (h.mono (by omega)))
        have h0 : ¬(InRange (y m) (16 * i) q ∨ InRange (F m) 64 q) := fun h =>
          hq (h.elim (fun h => .inl (h.mono (by omega))) .inr)
        rw [hf3 q h3, hdm2, hf1 q h1, hB.frame q h0]
      kept := hk2.trans (hm3.kept hwfA)
      df := hm3.df.trans (hsv2.2.2.trans (hm1.df.trans hB.df)) }
  have hsum : BitVec.ofNat 64 16 + BitVec.ofNat 64 (16 * i) = BitVec.ofNat 64 (16 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.add_comm, toNat_add_ofNat _ _ (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hiff : BitVec.ofNat 64 (16 * n m) = BitVec.ofNat 64 (16 * (i + 1)) ↔ i + 1 = n m := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  refine walk_thenW hp updateL hwfA (by walk_ret)

    (allWithin_box (r := 0) (lo := 0) (hi := 16) updateL updateL_w rfl (by decide) (covU hpre hi)) hpc2 hmA
      ⟨fun st3 ⟨hm3, hc, hpc3⟩ => .done _ (.inr ⟨hpc3, ?_, ?_,
    (hm3.regs .r12 _ rfl).trans h12, (hm3.regs .r13 _ rfl).trans h13, (hm3.regs .rbx _ rfl).trans hbx,
    (hm3.regs .r14 _ rfl).trans h14, (hm3.regs .r15 _ rfl).trans h15, (hm3.regs .rsp _ rfl).trans hsp2',
    hbody st3 hm3⟩), fun st3 ⟨hm3, hc, hpc3⟩ => .done _ (.inl ⟨hpc3, (hm3.regs .rsp _ rfl).trans hsp2', ?_⟩), trivial⟩
  · walk_conds at hc
    rw [show st2.data.regs.get64 .r12 = _ from h12, show st2.data.regs.get64 .rbp = _ from hbp, hsum, hiff] at hc
    omega
  · refine (hm3.regs .rbp _ rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show st2.data.regs.get64 .rbp = _ from hbp, hsum]
  · walk_conds at hc
    rw [show st2.data.regs.get64 .r12 = _ from h12, show st2.data.regs.get64 .rbp = _ from hbp, hsum, hiff] at hc
    exact hc ▸ hbody st3 hm3

/-- **The contract**: placed anywhere, `field::mul` placed anywhere, `field::axpy` returns with
`y[j] += mul(a, x[j])` for each `j`, the rest of memory as it was but its stack, the callee-saved registers kept. -/
theorem specW {k k' k'' : Nat} (hp : Placed code k) (hmul : Placed X86.Code.F.Field_mul_34eb0621.code k')
    (hmx : Placed X86.Code.F.X86_mul_b93ad682.code k'') : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entry_stepW hp hpre) fun st h => ?_
  rcases h with hH | hA
  · refine Eventually.bindW
      (Sym.loop (tr := wstep (Wt m)) (Q := AtExit k m) (fun j st => ∃ i, i + j = n m ∧ Head k m i st)
        (fun j st ⟨i, hij, hH⟩ => Eventually.monoW (loop_stepW hp hmul hmx hpre i st hH) fun st' h =>
          h.elim .inl fun hH' => .inr ⟨j - 1, by have := hH.lt; omega, i + 1, by have := hH.lt; omega, hH'⟩)
        (n := n m) ⟨0, by omega, hH⟩) (exit_stepW hp hpre)
  · exact exit_stepW hp hpre st hA

end

end

end X86.Pilot.FieldAxpy
