module

public import ProverAsm.Witness.X64.Tramp.Fc.Fixed
public import Elf.X64.Sym.Cfg.Rt

/-!
# `from_committed`'s trampoline: its calls of `calloc`

The task loop allocates three blocks of `102400` bytes (the inputs, the state, `u`), each by
`calloc(102400, 1)` through its GOT slot, from a cut with the head's regions to the cut after the
call. `calloc_call` is that step once: `calloc`'s precondition from the cut (the callee's stack
below the frame, the runtime now), its effect a `CallEff` (`CallEff.of_rt`), and after it the
runtime now with the new block on top of the trampoline's (`RtNow.calloc`), or the failure.

The block is no region of the cuts: its bytes were the runtime's or unmapped at the entry
(`RtNow`'s last clause), so the cut proof's frame allows writes to it as it allows writes to the
outer memory.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A callee's stack and return address below the frame region** are on the claim's stack. -/
theorem Ok.calleeRet (hx : Ok x) {m : MachineData} (hrsp : rspOf m = x.fr - 8#64) {p : BitVec 64}
    (hp : scratchRet m x.S' p) : scratchRet x.m0 x.S p := by
  obtain ⟨-, h2, -, h4⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have hb := hx.big
  have hlt : x.rsp0.toNat < 2 ^ 64 := x.rsp0.isLt
  have hA : (x.fr - 8#64 - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - 8 - x.S' := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hpl := p.isLt
  unfold scratchRet InRange at hp ⊢
  rw [hrsp, BitVec.toNat_sub, hA] at hp
  show (p - x.lo).toNat < x.S + 8
  rw [BitVec.toNat_sub, hlo]
  simp only [Ctx.rsp0] at *
  omega

/-- **`calloc`'s precondition** from the frame: RSP at the frame region's base, the runtime now at
`σ`. -/
theorem Ok.rtPre (hx : Ok x) {m : MachineData} (hrsp : rspOf m = x.fr - 8#64)
    (hk : KeptOff x.σ0.own x.m0.dmem m.dmem) {σ : RtState} (hrt : RtAt x.rt σ m.dmem)
    (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) : RtPre x.rt x.S' σ m := by
  obtain ⟨-, h2, -, h4⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have hR : (rspOf m).toNat = x.fr.toNat - 8 := by
    rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have notOwn : ∀ p, scratchRet m x.S' p → ¬ σ.own p := fun p hp ho ↦ by
    have hs := hx.calleeRet hrsp hp
    rcases hown p ho with h | h
    · exact (hx.stackOff hs).1 h
    · exact (hx.stackOff hs).2.1 h
  refine ⟨⟨by omega, by simp only [Ctx.rsp0] at *; omega, fun i hi ↦ ?_⟩, hrt.1, hrt.2.1, notOwn,
    hrt.2.2, fun l hl i hi hs ↦ hx.gotOffStack hl hi (hx.calleeRet hrsp hs) rfl⟩
  have key : ∀ {p}, scratchRet x.m0 x.S p → (m.dmem.get? p).isSome := fun hs ↦ hk _ (hx.stackOff hs).1 (hx.stackMapped hs)
  refine key (hx.calleeRet hrsp ?_)
  unfold scratchRet InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- The ghosts after a call with the one register result `(.rax, j)`: RAX after it, the others
as before. -/
theorem gC_rax {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {j i : Nat} :
    gC σ [(.rax, j)] [] env d i = if i = j then d.regs.get64 .rax else (sv σ i).eval env := by
  unfold gC
  by_cases h : i = j
  · subst h; simp
  · simp only [List.find?, show (j == i) = false from by simp [Ne.symm h], h, ↓reduceIte]

/-- **The aliases and the frame's bound of a cut from the head on**, from the ghosts' meanings: its
first nine regions the head's, its aliases the closure's (`baseAliases`) and `al`, which hold. -/
theorem base_aliases_bounds (hx : Ok x) {B : Cut2} (hrs : B.rs.take 9 = rs9)
    {al : List (Sym × Nat × Int)} (hal : B.aliases = baseAliases ++ al)
    (hbd : B.bounds = [frameAlign]) {g : Nat → BitVec 64} (hb : BaseG x g) {d : MachineData}
    (hal' : ∀ q ∈ al, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    (∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) =
      (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
    (∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2) := by
  obtain ⟨⟨f20, f21⟩, f26, -, -, -, -⟩ := hb
  have base : ∀ r, r < 9 → (B.envAt k g d).base r = g (rs9[r]!).1 := fun r hr ↦ by
    show (((B.regions g)[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 9) hr, hrs]
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hal, List.mem_append] at hq
    rcases hq with hq | hq
    · simp only [baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · rw [base 5 (by decide)]; show g 26 = g 21; rw [f26, f21]
      · rw [base 6 (by decide)]; rfl
      · rw [base 7 (by decide)]; rfl
      · rw [base 8 (by decide)]; rfl
    · exact hal' q hq
  · rw [hbd, List.mem_singleton] at hq
    subst hq
    show (((B.envAt k g d).base 4 + BitVec.ofInt 64 8) &&& BitVec.ofNat 64 31).toNat < 1
    rw [base 4 (by decide), show (rs9[4]!).1 = 20 from rfl, f20,
      show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel, BitVec.toNat_and,
      show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := hx.fr_toNat.1
    omega

/-- What a call of `calloc(102400, 1)` leaves: RAX `0` and the runtime as before, or RAX a block of
`102400` zeros, data memory that does not wrap, now the trampoline's newest; memory changed only in
the runtime's, the unmapped at the entry and the callee's stack; the direction flag clear. -/
def CallocRes [Kraken.Labels] (x : Ctx) (bs : List (BitVec 64 × Nat)) (m1 m2 : MachineData) : Prop :=
  ((reg m2 .rax = 0 ∧ x.RtNow bs m2.dmem) ∨
    (reg m2 .rax ≠ 0 ∧ Mapped m2.dmem (reg m2 .rax) 102400 ∧ NoWrap (reg m2 .rax) 102400 ∧
      BytesAt m2.dmem (reg m2 .rax) (List.replicate 102400 0) ∧
      x.RtNow ((reg m2 .rax, 102400) :: bs) m2.dmem)) ∧
  SameOutside m1.dmem m2.dmem (fun a ↦ x.σ0.own a ∨ Unm x.m0 a ∨ scratch m1 x.S' a) ∧
  KeptOff (fun a ↦ x.σ0.own a ∨ Unm x.m0 a) m1.dmem m2.dmem ∧ m2.df = false

/-- **A call of `calloc(102400, 1)`** from a cut `A` with the head's regions, at the call leaf of a
walk (`hm`, `hpc`), to the cut `B` after it with RAX the ghost `j`: given the runtime now at the
call with the trampoline's blocks `bs`, `B`'s facts follow from what the call leaves. -/
theorem calloc_call (hx : Ok x) (hcal : CallocSpec x.rt x.S') {A B : Cut2} {σc : List (Nat × Sym)}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k x.m0 48 x.Out H A P g st (rtRel x.σ0.own))
    (hArs : A.rs = rs9) (hAl : A.labels = labs) (hb : BaseG x g) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "calloc" B.i))
    (hrsp : rspOf st1.data = x.fr - 8#64) (hrdi : reg st1.data .rdi = 102400#64)
    (hrsi : reg st1.data .rsi = 1#64) {bs : List (BitVec 64 × Nat)}
    (hrt : x.RtNow bs st1.data.dmem) (hdf : st1.data.df = false) {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σc [(.rax, j)] [] A B 9 S lim [] [] = true) (hBrs : B.rs = rs9)
    (hBal : B.aliases = baseAliases ++ []) (hBbd : B.bounds = [frameAlign])
    (hj : 28 < j) (hσ : ∀ i ≤ 28, σc.lookup i = none)
    (hcov : ∀ (d : MachineData) a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) a ∨ H g a →
      InLim (B.envAt k (gC σc [(.rax, j)] [] (A.envAt k g st.data) d) d) B.dirty a ∨
        H' (gC σc [(.rax, j)] [] (A.envAt k g st.data) d) a ∨ x.Out a ∨ Unm x.m0 a)
    (hP : ∀ st2 : MachineState, CallocRes x bs st1.data st2.data →
      P' (gC σc [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k x.m0 48 x.Out H' B P' (gC σc [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2 (rtRel x.σ0.own)) st1 := by
  obtain ⟨σ, hrtσ, htls, hlive, hown, hborn, hhole, hthr⟩ := hrt
  have hkr := hA.kept.trans (hm.kept_ro hA.wf)
  have hk0 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem := hkr.off
  have hcell : ∀ i < x.T, ∀ p, InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p →
      ¬ scratch st1.data x.S' p := fun i hi p hp hs ↦
    (hx.offStack p (hx.callee_out hrsp hs).1).2.2 i hi (.inl hp)
  have fixA : ∀ r b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      FixedByte x (b + BitVec.ofNat 64 i) := fun r b n hr i hi ↦
    regions_fixed hx hA hArs hAl hb hr hi
  refine At2.call hA hm hpc (σ := σc) (hcal σ) ⟨hx.rtPre hrsp hk0 hrtσ hown, by rw [hrdi, hrsi]; decide, hdf⟩ rfl
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨ (fun _ ↦ False) a ∨
      (st1.data.dmem.get? a).isNone) hok fun st2 ⟨hq, hdf2⟩ ↦ ?_
  obtain ⟨σ', hpost, hres⟩ := RtNow.calloc hx.tls htls hlive hown hthr hborn hk0 hhole hcell hq
  have hce := CallEff.of_rt (E := A.envAt k g st.data) (Out := x.Out) (B := B)
    (g' := gC σc [(.rax, j)] [] (A.envAt k g st.data) st2.data) (p := 9) (clim := [])
    hpost hkr hown (fun _ h ↦ .inl (.inr h)) (fun a h ↦ .inl (.inl (hx.callee_out hrsp h).2))
    (fun _ h ↦ h.elim) (fun r b n hr i hi ↦ hk0 _ (hx.fixed_off (fixA r b n hr i hi)).1 (hx.fixed_off (fixA r b n hr i hi)).2.2.2)
    (fun r b n hr i hi h ↦ by
      have hf := fixA r b n hr i hi
      rcases h with h | h | h
      · rcases hown _ h with h' | h'
        · exact (hx.fixed_off hf).1 h'
        · exact (hx.fixed_off hf).2.1 h'
      · exact hx.fixed_callee hf hrsp h
      · exact h)
  have e : ∀ i, i ≤ 28 → gC σc [(.rax, j)] [] (A.envAt k g st.data) st2.data i = g i :=
    fun i hi ↦ by
      simp only [gC_rax, show i ≠ j by omega, ↓reduceIte, sv, hσ i hi, Option.getD_none]
      rfl
  have hb' : BaseG x (gC σc [(.rax, j)] [] (A.envAt k g st.data) st2.data) := by
    obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hb
    exact ⟨⟨(e 20 (by omega)).trans f20, (e 21 (by omega)).trans f21⟩, (e 26 (by omega)).trans f26,
      (e 22 (by omega)).trans f22, (e 23 (by omega)).trans f23, (e 24 (by omega)).trans f24,
      (e 28 (by omega)).trans f28⟩
  have hab := base_aliases_bounds (k := k) (d := st2.data) hx (by rw [hBrs]; rfl) hBal hBbd hb'
    (fun q hq ↦ by cases hq)
  have hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = 102400 := by
    rw [hrdi, hrsi]; rfl
  have hfr : Fresh2 x.m0 st2.data x.Out B (gC σc [(.rax, j)] [] (A.envAt k g st.data) st2.data) 9 :=
    fresh2_none (by rw [hBrs]; decide)
  refine ⟨hce, (fun c hc ↦ absurd hc List.not_mem_nil), hfr, hab.1, hab.2,
    hcov st2.data, hP st2 ⟨?_, ?_, fun p hn hp ↦
      hpost.1.2 p (fun h ↦ h.elim (fun h ↦ hn (hown p h)) False.elim) hp, hdf2⟩⟩
  · simp only [hn] at hres
    rcases hres with ⟨h0, hr⟩ | ⟨hne, hh, -, hz, hr⟩
    · exact .inl ⟨h0, hr⟩
    · exact .inr ⟨hne, hh.1, hh.2.1, hz, hr⟩
  · refine hpost.2.2.2.1.mono fun a h ↦ ?_
    rcases h with h | h | h | h
    · exact (hown a h).elim .inl fun h ↦ .inr (.inl h)
    · exact .inr (.inr h)
    · exact h.elim
    · exact (own_or_unm hk0 h).elim .inl fun h ↦ .inr (.inl h)

end

end

end ProverAsm.Witness.X64.Tramp.Fc
