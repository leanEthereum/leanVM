module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Call

/-!
# `quicksort`'s small sort: its facts

The small sort sorts `xs` (`n = xs.length` words, `2 ≤ n ≤ 32`) through the scratch: it presorts
`p` words of each half (`p` is `8`, `4` or `1`) into the scratch's words `0` and `n / 2`, inserts the
rest of each half, then merges the two halves back into `v`. The scratch's words from the `o`th
hold `ys` (`Piece o ys`); the halves' pieces hold the `keySort` of windows of `xs` (`W xs o m`).

`SF` holds at every cut of the small sort: the closure's regions, `v` holding `xs` and its address
and length in ghosts 22 and 23. `kcall` takes a call from a cut of the presort (the regions `rs0`,
no born region) to the next.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- `m` words of `xs` from the `o`th. -/
abbrev W (xs : List Nat) (o m : Nat) : List Nat := (xs.drop o).take m

/-- The scratch's words from the `o`th hold `ys`. -/
def Piece (m0 d : MachineData) (o : Nat) (ys : List Nat) : Prop :=
  UsizesAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 (8 * o)) ys

/-- The small sort's facts: the closure's regions, `v` holding `xs`, `v` and `n` in ghosts 22 and
23, `2 ≤ n ≤ 32`. -/
def SF [Kraken.Labels] (m0 : MachineData) (xs : List Nat) (e c : BitVec 64) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Clo m0 e c g ∧ g 22 = reg m0 .rdi ∧ g 23 = reg m0 .rsi ∧ 2 ≤ xs.length ∧ xs.length ≤ 32 ∧
    UsizesAt d.dmem (reg m0 .rdi) xs

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_add (a b : Sym) : (add64 a b).eval E = a.eval E + b.eval E := by
  simp [add64, Sym.eval, BinOp.apply, low, ext]

theorem ev_mul8 (a : Sym) : (mul8 a).eval E = a.eval E * BitVec.ofNat 64 8 := by
  simp [mul8, Sym.eval, BinOp.apply, low, ext]

theorem ev_half {n : Nat} (h : E.vars 23 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    half.eval E = BitVec.ofNat 64 (n / 2) := by
  show BinOp.apply .shr .W64 (E.vars 23) (BitVec.ofNat 64 1) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_ofNat]
  rw [h, show (BitVec.setWidth 8 1#64).toNat &&& 63 = 1 by decide, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

end

theorem ofNat_mul8' (x : Nat) : BitVec.ofNat 64 x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x) :=
  Sort4.ofNat_mul8 x

section
variable [Host] {rt : Runtime} {S S' L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- RSI's value at the entry: `n`. -/
theorem rsi_eq (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    reg m0 .rsi = BitVec.ofNat 64 xs.length := by
  rw [← (pre_parts hpre).2.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The scratch's and `v`'s words across a call -/

/-- **`usize`s of `v` or the scratch across a call** whose writes `G` miss them. -/
theorem vs_keep (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d1 d2 : MachineData} (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 128)
    (hk : KeptRel (rtRel σ.own) m0.dmem d1.dmem) {G : BitVec 64 → Prop}
    (hso : SameOutside d1.dmem d2.dmem
      (fun a => σ.own a ∨ scratch d1 S' a ∨ G a ∨ (d1.dmem.get? a).isNone))
    {b : BitVec 64} {ys : List Nat} (hys : UsizesAt d1.dmem b ys)
    (hvs : ∀ i < 8 * ys.length, VS m0 (b + BitVec.ofNat 64 i))
    (hG : ∀ i < 8 * ys.length, ¬G (b + BitVec.ofNat 64 i)) : UsizesAt d2.dmem b ys :=
  StackOffsets.UsizesAt.of_eq hys fun i hi => hso _ fun h => by
    have hv := hvs i hi
    rcases h with h | h | h | h
    · exact (VS.ok hpre hv).1 h
    · exact (VS.ok hpre hv).2.1 (callee_scratch hpre hS' hd h).2.2
    · exact hG i hi h
    · have := hk.getRt (VS.ok hpre hv).1 (VS.mapped hpre hv)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

/-- The scratch's words `[o, o + m)` are its bytes. -/
theorem piece_s (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {o m : Nat}
    (h : o + m ≤ (reg m0 .rcx).toNat) {i : Nat} (hi : i < 8 * m) :
    InRange (reg m0 .rdx) (8 * (reg m0 .rcx).toNat)
      (reg m0 .rdx + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 i) := by
  have hnw := (s_region hpre).1.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw, addr_add, toNat_add_ofNat _ _ (by omega)]
  omega

theorem piece_vs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {o m : Nat}
    (h : o + m ≤ (reg m0 .rcx).toNat) {i : Nat} (hi : i < 8 * m) :
    VS m0 (reg m0 .rdx + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 i) :=
  .inr (piece_s hpre h hi)

/-- `v`'s words are its bytes. -/
theorem v_vs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {i : Nat} (hi : i < 8 * xs.length) :
    VS m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  have hnw := (v_region hpre).1.1
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  unfold NoWrap at hnw
  refine .inl ?_
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of the scratch's words `[o, o + m)` is not in the scratch's words `[o', o' + m')` when the
two are apart. -/
theorem piece_apart (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {o m o' m' : Nat}
    (hm' : 0 < m') (h : o + m ≤ (reg m0 .rcx).toNat) (h' : o' + m' ≤ (reg m0 .rcx).toNat)
    (hap : o + m ≤ o' ∨ o' + m' ≤ o) {i : Nat} (hi : i < 8 * m) :
    ¬InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * o')) (8 * m')
      (reg m0 .rdx + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 i) := by
  have hnw := (s_region hpre).1.1
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), addr_add,
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of `v` is not in the scratch's words. -/
theorem v_not_piece (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {o' m' : Nat}
    (hm' : 0 < m') (h' : o' + m' ≤ (reg m0 .rcx).toNat) {i : Nat} (hi : i < 8 * xs.length) :
    ¬InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * o')) (8 * m') (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨hall, hpw⟩ := rsAll_ok hpre
  have hnwv := (v_region hpre).1.1
  have hnws := (s_region hpre).1.1
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hap : Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hpw (a' := (reg m0 .rdx, _)) (by simp)
  unfold NoWrap at hnwv hnws
  unfold Apart at hap
  rw [hn] at hnwv
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## Born regions in `v` and the scratch -/

/-- **A born region of `v`'s words `[j, j + m)`.** -/
theorem v_born (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {r j m : Nat}
    (hro : r ∉ B.ro) (hb : r ∈ B.born) (hm : 0 < m) (h : j + m ≤ xs.length) :
    RegionOk σ S m0 B r (reg m0 .rdi + BitVec.ofNat 64 (8 * j)) (8 * m) := by
  have hnw := (v_region hpre).1.1
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  unfold NoWrap at hnw
  rw [hn] at hnw
  refine .inr (.inr ⟨hro, hb, by omega, ?_, fun i hi => ?_⟩)
  · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [addr_add]; exact v_vs hpre (by omega)

/-- **A born region of the scratch's words `[j, j + m)`.** -/
theorem s_born (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {r j m : Nat}
    (hro : r ∉ B.ro) (hb : r ∈ B.born) (hm : 0 < m) (h : j + m ≤ (reg m0 .rcx).toNat) :
    RegionOk σ S m0 B r (reg m0 .rdx + BitVec.ofNat 64 (8 * j)) (8 * m) := by
  have hnw := (s_region hpre).1.1
  unfold NoWrap at hnw
  refine .inr (.inr ⟨hro, hb, by omega, ?_, fun i hi => piece_vs hpre h hi⟩)
  unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega

/-- Two ranges of `v`'s words, apart. -/
theorem vv_apart (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {j m j' m' : Nat}
    (h : j + m ≤ xs.length) (h' : j' + m' ≤ xs.length) (hm : 0 < m) (hm' : 0 < m')
    (hd : j + m ≤ j' ∨ j' + m' ≤ j) :
    Apart (reg m0 .rdi + BitVec.ofNat 64 (8 * j)) (8 * m) (reg m0 .rdi + BitVec.ofNat 64 (8 * j'))
      (8 * m') := by
  have hnw := (v_region hpre).1.1
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  unfold NoWrap at hnw
  rw [hn] at hnw
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- Two ranges of the scratch's words, apart. -/
theorem ss_apart (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {j m j' m' : Nat}
    (h : j + m ≤ (reg m0 .rcx).toNat) (h' : j' + m' ≤ (reg m0 .rcx).toNat) (hm : 0 < m)
    (hm' : 0 < m') (hd : j + m ≤ j' ∨ j' + m' ≤ j) :
    Apart (reg m0 .rdx + BitVec.ofNat 64 (8 * j)) (8 * m) (reg m0 .rdx + BitVec.ofNat 64 (8 * j'))
      (8 * m') := by
  have hnw := (s_region hpre).1.1
  unfold NoWrap at hnw
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- A range of `v`'s words and one of the scratch's, apart. -/
theorem vs_apart (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {j m j' m' : Nat}
    (h : j + m ≤ xs.length) (h' : j' + m' ≤ (reg m0 .rcx).toNat) (hm : 0 < m) (hm' : 0 < m') :
    Apart (reg m0 .rdi + BitVec.ofNat 64 (8 * j)) (8 * m) (reg m0 .rdx + BitVec.ofNat 64 (8 * j'))
      (8 * m') := by
  obtain ⟨hall, hpw⟩ := rsAll_ok hpre
  have hnwv := (v_region hpre).1.1
  have hnws := (s_region hpre).1.1
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hap : Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hpw (a' := (reg m0 .rdx, _)) (by simp)
  unfold NoWrap at hnwv hnws
  unfold Apart at hap ⊢
  rw [hn] at hnwv
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## A call of the presort -/

/-- **A call from a cut of the presort to the next**, both with the regions `rs0` and no born
region; the edge's ghosts `σ'` keep the closure's. -/
theorem kcall (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) (hS' : S' + 128 ≤ S)
    {A B : Cut2} (hAs : A.rs = rs0) (hAb : A.born = []) (hAd : A.dirty = [(0, 0, 128)])
    (hBs : B.rs = rs0) (hBro : B.ro = ro0) (hBb : B.born = []) (hBd : B.dirty = [(0, 0, 128)])
    (hBa : B.aliases = clos2) (hBbd : B.bounds = []) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data) (hi : B.i = i) {σ' : List (Nat × Sym)}
    (hok : callOk2 σ' [] [] A B 5 Sy (writable A) [] [] = true)
    (hclo : Clo m0 e c (gOf σ' (A.envAt k g st.data)))
    {G : BitVec 64 → Prop} (hG : ∀ a, G a → VS m0 a)
    (hQc : ∀ d2, Qc st1.data d2 → RtPost rt S' σ σ G st1.data d2 ∧ d2.df = false)
    (hQ' : ∀ d2, Qc st1.data d2 → Keeps σ S m0 d2.dmem →
      SameOutside st1.data.dmem d2.dmem
        (fun a => σ.own a ∨ scratch st1.data S' a ∨ G a ∨ (st1.data.dmem.get? a).isNone) →
      Q' (gOf σ' (A.envAt k g st.data)) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') g' st2 (rtRel σ.own)) ∨ Stp st2) st1 := by
  have hcA : FrameCut A := ⟨by rw [hAs]; rfl, fun q hq => by rw [hAd] at hq; simpa using hq⟩
  have hcB : FrameCut B := ⟨by rw [hBs]; rfl, fun q hq => by rw [hBd] at hq; simpa using hq⟩
  have e17 := base17 hA
  obtain ⟨-, hfx⟩ := ww_of_callOk2 hok
  have e17' : gOf σ' (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [← e17]
    show (sv σ' 17).eval _ = _
    rw [fixed_sv hfx (by decide)]
    rfl
  have hrsp' : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [base_of (B := A) (j := 17) (n := 136) (by rw [hAs]; rfl), e17]
    exact BitVec.add_zero _
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := B) hBs (by rw [hBro]; decide) hBb e17' hclo
  exact call_at hpre hS hS' hA hcA hcB (by rw [hBd]; simp) hBbd hm hrsp' hpc hspec hPc hi hok hG
    (fun r b n _ hb => by rw [hAb] at hb; cases hb) (fun a ⟨_, hq, _⟩ => by cases hq) hQc hreg hba
    (fun d2 hk2 => by rw [hBa]; exact clos2_al hpre (by rw [hBs]; rfl) e17' hclo hk2) hQ'

/-! ## The conditions on `n` -/

omit [Host] in
theorem ult_nat {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 m) = decide (n < m) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm]

omit [Host] in
theorem eq_nat {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 m) = decide (n = m) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : n = m
  · subst h; simp
  · have : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 m := fun he => h (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at this)
    simp [h, this]

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
