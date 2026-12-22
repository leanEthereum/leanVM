module

public import ProverAsm.Bus.X64.Sort.IpnRange.Walks
public import ProverAsm.Bus.X64.Sort.IpnKey.Scan
public import ProverAsm.Bus.X64.Sort.Rev16

/-!
# `ipnsort<Range<usize>>`: a run over the whole slice

`fin_step`: a non-descending run returns, the slice sorted as it is; a strictly descending one starts the reverse.
`rv_step`: the reverse swaps the elements `2j`, `2j + 1` with `n - 1 - 2j`, `n - 2 - 2j` (`swap_leaf`), up to
`c = 2 ⌊n / 4⌋`; then it returns, or swaps `c` with `n - 1 - c` when `n mod 4 ≥ 2` (`tl_step`) and returns, the slice
the reversed run, sorted.
-/

namespace ProverAsm.Bus.X64.Sort.IpnRange

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Bus.Closure10Closure2Closure0

set_option Elab.async false

@[expose] public section

/-- An element: `Range<usize>`, `(start, end)`. -/
abbrev T := Nat × Nat

section
variable (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData)

/-- The reverse after `2j` swaps, `2j + 2 ≤ c = 2 ⌊n / 4⌋`: RAX `v + 16 n` (ghost 23), R10 `2j` (24), RCX `c` (28);
the elements `2j`, `2j + 1` (26, RDX at the second, 29) and `n - 2 - 2j`, `n - 1 - 2j` (27, R9 at the second, 30). -/
def PRv (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ Desc elem xs xs.length ∧ ∃ j, 2 * j + 2 ≤ 2 * (xs.length / 4) ∧
    ElemsAt PairAt 16 d.dmem (reg m0 .rdi) (revK xs (2 * j)) ∧ g 24 = BitVec.ofNat 64 (2 * j) ∧
    g 23 = reg m0 .rdi + BitVec.ofNat 64 (16 * xs.length) ∧ g 28 = BitVec.ofNat 64 (2 * (xs.length / 4)) ∧
    g 26 = reg m0 .rdi + BitVec.ofNat 64 (16 * (2 * j)) ∧
    g 27 = reg m0 .rdi + BitVec.ofNat 64 (16 * (xs.length - 2 * j - 2)) ∧
    g 29 = reg m0 .rdi + BitVec.ofNat 64 (16 * (2 * j) + 16) ∧
    g 30 = reg m0 .rdi + BitVec.ofNat 64 (16 * (xs.length - 2 * j - 2) + 16)

/-- The last swap, `n mod 4 ≥ 2`, after `c = 2 ⌊n / 4⌋` swaps: R10 `c` (ghost 25), R8 `c - 2` (24), RAX `v + 16 n`
(23); the elements `c` (26) and `n - 1 - c` (27). -/
def PTl (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ Desc elem xs xs.length ∧ 2 ≤ xs.length % 4 ∧
    ElemsAt PairAt 16 d.dmem (reg m0 .rdi) (revK xs (2 * (xs.length / 4))) ∧
    g 25 = BitVec.ofNat 64 (2 * (xs.length / 4)) ∧ g 24 = BitVec.ofNat 64 (2 * (xs.length / 4) - 2) ∧
    g 23 = reg m0 .rdi + BitVec.ofNat 64 (16 * xs.length) ∧
    g 26 = reg m0 .rdi + BitVec.ofNat 64 (16 * (2 * (xs.length / 4))) ∧
    g 27 = reg m0 .rdi + BitVec.ofNat 64 (16 * (xs.length - 2 * (xs.length / 4) - 1))

end

theorem le_trans' : ∀ a b c : T, elem.Le a b → elem.Le b c → elem.Le a c := fun _ _ _ h1 h2 => Nat.le_trans h1 h2

theorem ev_add' (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- An offset moved down by `c`, adding `2^64 - c`. -/
theorem add_neg_lit (v : BitVec 64) {a c L : Nat} (hL : L + c = 2 ^ 64) (hc : c ≤ a) :
    v + BitVec.ofNat 64 a + BitVec.ofNat 64 L = v + BitVec.ofNat 64 (a - c) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- An offset moved up by `c`. -/
theorem add_lit (v : BitVec 64) (a c : Nat) :
    v + BitVec.ofNat 64 a + BitVec.ofNat 64 c = v + BitVec.ofNat 64 (a + c) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [Kraken.Labels] {E : Env}

/-- `v + 16 n`, as the code computes it. -/
theorem ev_endS {v : BitVec 64} {n : Nat} (h5 : E.vars 5 = v) (h4 : E.vars 4 = BitVec.ofNat 64 n)
    (hn : 16 * n < 2 ^ 64) : endS.eval E = v + BitVec.ofNat 64 (16 * n) := by
  show BinOp.apply .add .W64 (E.vars 5) (BinOp.apply .shl .W64 (E.vars 4) (BitVec.ofNat 64 4)) = _
  rw [h5, h4, shl4, ev_add', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- The slice's length bound, elements of `16` bytes. -/
theorem len59 (hpre : Pre elem rt S σ xs m0) : xs.length < 2 ^ 59 := by
  have := hpre.2.2.2.2.2.1; omega

/-- **A leaf at a cut of two element regions**: at `B`, regions `1` and `2` the bytes `[o1, o1 + s)` and
`[o2, o2 + s)` of the slice. -/
theorem to_two (hpre : Pre elem rt S σ xs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP 16 k S xs m0 A P g st) (hd : A.dirty = [(0, 0, 0)])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ' A B 1 Sy lim = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InRange (reg m0 .rdi) (16 * xs.length) a)
    {o1 o2 s : Nat} (hs : 0 < s) (ho : o1 + s ≤ o2) (ho2 : o2 + s ≤ 16 * xs.length)
    (hrs : B.regions (gOf σ' (A.envAt k g st.data)) =
      [(g 17, 8), (reg m0 .rdi + BitVec.ofNat 64 o1, s), (reg m0 .rdi + BitVec.ofNat 64 o2, s)])
    (hborn : B.born = []) (hbd : B.bounds = [])
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : Q (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP 16 k S xs m0 B Q (gOf σ' (A.envAt k g st.data)) st' := by
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hv : NoWrap (reg m0 .rdi) (16 * xs.length) := by unfold NoWrap; have := slice_end hpre; omega
  refine hA.next hm hpc hok
    (fresh hpre (Nat.zero_le S) (slice_area hpre) hk (by rw [hrs, base17 hA]; rfl) hborn
      (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ => ?_))
    hal (fun q hq => by rw [hbd] at hq; cases hq)
    (fun a h => h.elim (fun h => .inr (by
      rcases inLim_append.mp h with h | h
      · exact absurd h (noLim (by rw [hd]; decide))
      · exact hlim a h)) .inr) hP
  · rw [hrs] at hb
    match r, hb with
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨hs, _, List.mem_singleton_self _, o1, by omega, rfl⟩
    | 2, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨hs, _, List.mem_singleton_self _, o2, by omega, rfl⟩
  · rw [hrs] at hb hb2
    have ha : Apart (reg m0 .rdi + BitVec.ofNat 64 o1) s (reg m0 .rdi + BitVec.ofNat 64 o2) s := by
      unfold Apart; unfold NoWrap at hv
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    match r, r2, hb, hb2 with
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, 2, _, _ => exact absurd rfl hne
    | 1, 2, hb, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb hb2
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := And.intro hb hb2
      exact ha
    | 2, 1, hb, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb hb2
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := And.intro hb hb2
      unfold Apart at ha ⊢; omega

/-- `rv`'s aliases, from its facts' ghosts. -/
theorem rv_alias (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {d : MachineData} {j : Nat}
    (hj : 2 * j + 2 ≤ 2 * (xs.length / 4)) (h24 : g 24 = BitVec.ofNat 64 (2 * j))
    (h23 : g 23 = reg m0 .rdi + BitVec.ofNat 64 (16 * xs.length))
    (h26 : g 26 = reg m0 .rdi + BitVec.ofNat 64 (16 * (2 * j)))
    (h27 : g 27 = reg m0 .rdi + BitVec.ofNat 64 (16 * (xs.length - 2 * j - 2)))
    (h29 : g 29 = reg m0 .rdi + BitVec.ofNat 64 (16 * (2 * j) + 16))
    (h30 : g 30 = reg m0 .rdi + BitVec.ofNat 64 (16 * (xs.length - 2 * j - 2) + 16)) :
    ∀ q ∈ rv.aliases, q.1.eval (rv.envAt k g d) = (rv.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb1 : (rv.envAt k g d).base 1 = g 26 := rfl
  have hb2 : (rv.envAt k g d).base 2 = g 27 := rfl
  have e16 : BitVec.ofInt 64 16 = BitVec.ofNat 64 16 := rfl
  intro q hq
  simp only [rv, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show g 29 = _
    rw [hb1, h29, h26, e16, BitVec.add_assoc, ← BitVec.ofNat_add]
  · show g 30 = _
    rw [hb2, h30, h27, e16, BitVec.add_assoc, ← BitVec.ofNat_add]
  · show BinOp.apply .add .W64 (g 23) (BinOp.apply .shl .W64 (BinOp.apply .xor .W64 (g 24)
      (BitVec.ofNat 64 1152921504606846974)) (BitVec.ofNat 64 4)) = _
    rw [hb2, h23, h24, h27, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact fourth_eq _ _ _ (by omega) (slice_end hpre)

/-- `tl`'s aliases, from its facts' ghosts. -/
theorem tl_alias (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {d : MachineData} {c : Nat}
    (hc : 2 ≤ c) (hcn : c + 1 ≤ xs.length) (h5 : g 5 = reg m0 .rdi) (h25 : g 25 = BitVec.ofNat 64 c)
    (h24 : g 24 = BitVec.ofNat 64 (c - 2)) (h23 : g 23 = reg m0 .rdi + BitVec.ofNat 64 (16 * xs.length))
    (h26 : g 26 = reg m0 .rdi + BitVec.ofNat 64 (16 * c))
    (h27 : g 27 = reg m0 .rdi + BitVec.ofNat 64 (16 * (xs.length - 1 - c))) :
    ∀ q ∈ tl.aliases, q.1.eval (tl.envAt k g d) = (tl.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb1 : (tl.envAt k g d).base 1 = g 26 := rfl
  have hb2 : (tl.envAt k g d).base 2 = g 27 := rfl
  have hlb := slice_end hpre
  intro q hq
  simp only [tl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (g 5) (BinOp.apply .shl .W64 (g 25) (BitVec.ofNat 64 4)) = _
    rw [hb1, h26, h25, h5, shl4, ev_add', show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · show BinOp.apply .add .W64 (g 23) (BinOp.apply .shl .W64 (BinOp.apply .sub .W64
      (BitVec.ofNat 64 18446744073709551613) (g 24)) (BitVec.ofNat 64 4)) = _
    rw [hb2, h23, h24, h27, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact tl2_eq _ _ _ hc hcn hlb

/-- **A leaf at `rv`.** -/
theorem to_rv (hpre : Pre elem rt S σ xs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP 16 k S xs m0 A P g st) (hd : A.dirty = [(0, 0, 0)])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + rv.i))
    {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ' A rv 1 Sy lim = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InRange (reg m0 .rdi) (16 * xs.length) a)
    (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17)
    (hP : PRv rt σ xs m0 (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP 16 k S xs m0 rv (PRv rt σ xs m0) (gOf σ' (A.envAt k g st.data)) st' := by
  obtain ⟨-, -, -, j, hj, -, h24, h23, -, h26, h27, h29, h30⟩ := id hP
  exact to_two hpre hA hd hm hpc hok hlim (o1 := 16 * (2 * j)) (o2 := 16 * (xs.length - 2 * j - 2)) (s := 32)
    (by decide) (by omega) (by omega) (by show [(_, 8), (_, 32), (_, 32)] = _; rw [h17, h26, h27]) rfl rfl
    (rv_alias hpre hj h24 h23 h26 h27 h29 h30) hP

/-- **A leaf at `tl`.** -/
theorem to_tl (hpre : Pre elem rt S σ xs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP 16 k S xs m0 A P g st) (hd : A.dirty = [(0, 0, 0)])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + tl.i))
    {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ' A tl 1 Sy lim = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InRange (reg m0 .rdi) (16 * xs.length) a)
    (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17) (h5 : gOf σ' (A.envAt k g st.data) 5 = reg m0 .rdi)
    (hP : PTl rt σ xs m0 (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP 16 k S xs m0 tl (PTl rt σ xs m0) (gOf σ' (A.envAt k g st.data)) st' := by
  obtain ⟨-, -, -, h4, -, h25, h24, h23, h26, h27⟩ := id hP
  have hn := hpre.2.2.2.1
  exact to_two hpre hA hd hm hpc hok hlim (o1 := 16 * (2 * (xs.length / 4)))
    (o2 := 16 * (xs.length - 2 * (xs.length / 4) - 1)) (s := 16) (by decide) (by omega) (by omega)
    (by show [(_, 8), (_, 16), (_, 16)] = _; rw [h17, h26, h27]) rfl rfl
    (tl_alias hpre (by omega) (by omega) h5 h25 h24 h23 h26
      (by rw [h27, show xs.length - 2 * (xs.length / 4) - 1 = xs.length - 1 - 2 * (xs.length / 4) by omega])) hP

/-- **From `fin`**: a non-descending run returns; a strictly descending one starts the reverse. -/
theorem fin_step (hp : Placed code k) (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP 16 k S xs m0 fin (PFin elem rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneP elem rt S σ xs m0 st' ∨
      ∃ g', AtP 16 k S xs m0 rv (PRv rt σ xs m0) g' st') st := by
  obtain ⟨hb, h18, h19, hdesc, -⟩ := hA.p
  have hv := hb.2.2
  have hn := hpre.2.2.2.1
  have hlb := slice_end hpre
  have h59 := len59 hpre
  have k0 := kb_toNat hv (show 0 < xs.length by omega)
  have k1 := kb_toNat hv (show 1 < xs.length by omega)
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have e4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wFin ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (fin_ret hpre hA hm hpc okFinRet wwFin0 hc.1))
  · have hc1 : (SBool.not (.cmp .ult .W64 (.var 19) (.var 18))).eval (fin.envAt k g st.data) = false := hc.1
    simp only [ev_not, ev_ult, ev_var, Coarsen.envAt_vars, h18, h19, k0, k1, Bool.not_eq_false',
      decide_eq_true_eq] at hc1
    have hb' := base_leaf hpre hA rfl hb hm wwFin1
    let E := fin.envAt k g st.data
    have hend : endS.eval E = reg m0 .rdi + BitVec.ofNat 64 (16 * xs.length) := ev_endS e5 e4 (by omega)
    refine .done _ (.inr ⟨_, to_rv hpre hA rfl hm hpc okFinRv (fun a h => absurd h (noLim (by decide))) rfl
      ⟨hb'.1, hb'.2.1, hdesc hc1, 0, by omega, by rw [Nat.mul_zero, revK_zero]; exact hb'.2.2, rfl, hend, ?_, ?_,
        ?_, ?_, ?_⟩⟩)
    · show BinOp.apply .and .W64 (BitVec.ofNat 64 288230376151711742)
        (BinOp.apply .shr .W64 (g 4) (BitVec.ofNat 64 1)) = _
      rw [e4]; exact cnt_eq _ h59
    · show g 5 = _
      rw [e5]; exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (endS.eval E) = _
      rw [hend, ev_add', BitVec.add_comm, add_neg_lit _ (c := 32) (by decide) (by omega)]
      congr 2; omega
    · show BinOp.apply .add .W64 (g 5) (BitVec.ofNat 64 16) = _
      rw [ev_add', e5]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (endS.eval E) = _
      rw [hend, ev_add', BitVec.add_comm, add_neg_lit _ (c := 16) (by decide) (by omega)]
      congr 2; omega

/-- A swap's frame: the runtime's invariant kept, the bytes written in the slice. -/
theorem swap_inv (hpre : Pre elem rt S σ xs m0) {E : Env} {d : DataMem} {lim : List (Nat × Nat × Nat)}
    (hinv : rt.Inv σ E.mem0) (hso : SameOutside E.mem0 d (InLim E lim))
    (hlim : ∀ a, InLim E lim a → InRange (reg m0 .rdi) (16 * xs.length) a) : rt.Inv σ d :=
  rt.inv_frame σ _ _ hinv fun a ho => hso a fun ha => by
    obtain ⟨i, hi, rfl⟩ := inRange_elim' (hlim a ha)
    exact slice_not_own hpre hi ho

/-- The reverse returns, the slice the reversed run. -/
theorem rev_done (hpre : Pre elem rt S σ xs m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP 16 k S xs m0 c P g st) (hrs0 : c.rs[0]? = some (17, 8))
    (hd : c.dirty = [(0, 0, 0)]) {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk 0 c.toCut Sy (.var 16) lim = true)
    (hlim : ∀ a, InLim (c.envAt k g st.data) lim a → InRange (reg m0 .rdi) (16 * xs.length) a)
    (hdf : st'.data.df = false) (hinv : rt.Inv σ st'.data.dmem) (hdesc : Desc elem xs xs.length)
    (hv : ElemsAt PairAt 16 st'.data.dmem (reg m0 .rdi) xs.reverse) : DoneP elem rt S σ xs m0 st' := by
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  exact .inl ⟨e1, e2, post_of hpre (Nat.zero_le S) hA hrs0 (by rw [hd]; rfl) hlim e3 hdf
    (hA.kept.trans (hm.kept_ro hA.wf)) e4 hinv hv (List.reverse_perm _)
    (pairwise_reverse_of_adj (Lt := fun a b : T => a.1 < b.1) (Le := elem.Le) (fun h => Nat.le_of_lt h) le_trans'
      hdesc)⟩

/-- Where a step of the reverse goes: the return, the next step, or the last swap. -/
def RvNext (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) (g : Nat → BitVec 64)
    (st' : MachineState) : Prop :=
  DoneP elem rt S σ xs m0 st' ∨
    (∃ g', AtP 16 k S xs m0 rv (PRv rt σ xs m0) g' st' ∧ (g 24).toNat < (g' 24).toNat) ∨
    ∃ g', AtP 16 k S xs m0 tl (PTl rt σ xs m0) g' st'

/-- **A step of the reverse**: two swaps, then the next step, the return, or the last swap. -/
theorem rv_step (hp : Placed code k) (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP 16 k S xs m0 rv (PRv rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (RvNext k S rt σ xs m0 g) st := by
  obtain ⟨hdf, hinv0, hdesc, j, hj, hv, h24, h23, h28, h26, h27, h29, h30⟩ := hA.p
  have hlb := slice_end hpre
  have h59 := len59 hpre
  have hn := hpre.2.2.2.1
  have e4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
  have hmap : Mapped st.data.dmem (reg m0 .rdi) (16 * xs.length) := by
    have := elems_mapped (K := elem) hv; rwa [revK_length] at this
  -- the two swaps, on any leaf
  have sw : ∀ {Sy : SState} {st' : MachineState}, Match (rv.envAt k g st.data) Sy st'.data →
      writesWithin Sy (swapLim 16 2) = true → swapOk 16 2 Sy.mem = true →
      rt.Inv σ st'.data.dmem ∧ ElemsAt PairAt 16 st'.data.dmem (reg m0 .rdi) (revK xs (2 * j + 2)) ∧
      ∀ a, InLim (rv.envAt k g st.data) (swapLim 16 2) a → InRange (reg m0 .rdi) (16 * xs.length) a :=
    fun hm hw hok => by
      have hso := hm.sameOutside_within hA.wf hw
      obtain ⟨hv', hlim⟩ := swap_leaf (by decide) pairAt_moves hm.mem hso hok (k := 2 * j) (by omega) hlb
        (by show some (g 26, 32) = _; rw [h26]) (by show some (g 27, 32) = _; rw [h27]) hmap hv
      exact ⟨swap_inv hpre hinv0 hso hlim, hv', hlim⟩
  have hend : ∀ b : Bool, (SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.var 24) (.lit 2))).eval
      (rv.envAt k g st.data) = b → (b ↔ 2 * (xs.length / 4) = 2 * j + 2) := fun b h => by
    simp only [ev_eq, ev_add, ev_var, ev_lit, Coarsen.envAt_vars, h28, h24, ← BitVec.ofNat_add] at h
    rw [← h, decide_eq_true_iff, ofNat_inj (by omega) (by omega)]
  have htest : ∀ b : Bool, (SBool.cmp .eq .W8 (.bin .and .W8 (.var 4) (.lit 2)) (.lit 0)).eval
      (rv.envAt k g st.data) = b → (b ↔ xs.length % 4 < 2) := fun b h => by
    have : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 4) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 0) = b := h
    rw [e4, test2_eq] at this
    rw [← this, decide_eq_true_iff]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wRv ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next step
    have hc1 : (SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.var 24) (.lit 2))).eval (rv.envAt k g st.data) =
        false := by have := hc.1; simpa using this
    have hne := (hend false hc1).not.mp (by simp)
    obtain ⟨hinv, hv', hlim⟩ := sw hm wwRv0 swRv0
    let E := rv.envAt k g st.data
    have e24 : gOf σ3 E 24 = BitVec.ofNat 64 (2 * (j + 1)) := by
      show BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 2) = _
      rw [ev_add', h24, ← BitVec.ofNat_add, Nat.mul_succ]
    refine .done _ (.inr (.inl ⟨_, to_rv hpre hA rfl hm hpc okRvRv hlim rfl
      ⟨(Coarsen.df_leaf hm).trans hdf, hinv, hdesc, j + 1, by omega, by rw [show 2 * (j + 1) = 2 * j + 2 by omega]; exact hv',
        e24, h23, h28, ?_, ?_, ?_, ?_⟩, ?_⟩))
    · show BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 32) = _
      rw [ev_add', h26, add_lit]; congr 2
    · show BinOp.apply .add .W64 (g 27) (BitVec.ofNat 64 18446744073709551584) = _
      rw [ev_add', h27, add_neg_lit _ (c := 32) (by decide) (by omega)]; congr 2; omega
    · show BinOp.apply .add .W64 (g 29) (BitVec.ofNat 64 32) = _
      rw [ev_add', h29, add_lit]; congr 2
    · show BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 18446744073709551584) = _
      rw [ev_add', h30, add_neg_lit _ (c := 32) (by decide) (by omega)]; congr 2; omega
    · rw [e24, h24, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · -- the return, `n mod 4 < 2`
    have ht := (htest true hc.1).mp rfl
    have he := (hend true (by have := hc.2.1; simpa using this)).mp rfl
    obtain ⟨hinv, hv', hlim⟩ := sw hm wwRv1 swRv1
    rw [show 2 * j + 2 = xs.length / 2 by omega, revK_half] at hv'
    exact .done _ (.inl (rev_done hpre hA rfl rfl hm hpc okRvRet hlim ((Coarsen.df_leaf hm).trans hdf) hinv hdesc
      hv'))
  · -- the last swap
    have ht := (htest false hc.1).not.mp (by simp)
    have he := (hend true (by have := hc.2.1; simpa using this)).mp rfl
    obtain ⟨hinv, hv', hlim⟩ := sw hm wwRv2 swRv2
    let E := rv.envAt k g st.data
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    refine .done _ (.inr (.inr ⟨_, to_tl hpre hA rfl hm hpc okRvTl hlim rfl h5
      ⟨(Coarsen.df_leaf hm).trans hdf, hinv, hdesc, by omega, by rw [he]; exact hv', ?_, ?_, h23, ?_, ?_⟩⟩))
    · show BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 2) = _
      rw [ev_add', h24, ← BitVec.ofNat_add, he]
    · show g 24 = _
      rw [h24]; congr 1; omega
    · show BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 32) = _
      rw [ev_add', h26, add_lit]; congr 2; omega
    · show BinOp.apply .add .W64 (g 27) (BitVec.ofNat 64 18446744073709551600) = _
      rw [ev_add', h27, add_neg_lit _ (c := 16) (by decide) (by omega)]; congr 2; omega

/-- **The last swap**, and the return, the slice reversed. -/
theorem tl_step (hp : Placed code k) (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP 16 k S xs m0 tl (PTl rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (DoneP elem rt S σ xs m0) st := by
  obtain ⟨hdf, hinv0, hdesc, h4, hv, -, -, -, h26, h27⟩ := hA.p
  have hlb := slice_end hpre
  have hn := hpre.2.2.2.1
  have hmap : Mapped st.data.dmem (reg m0 .rdi) (16 * xs.length) := by
    have := elems_mapped (K := elem) hv; rwa [revK_length] at this
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wTl ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hso := hm.sameOutside_within hA.wf wwTl
  obtain ⟨hv', hlim⟩ := swap_leaf (by decide) pairAt_moves hm.mem hso swTl (k := 2 * (xs.length / 4)) (by omega) hlb
    (by show some (g 26, 16) = _; rw [h26, Nat.mul_one]) (by show some (g 27, 16) = _; rw [h27, Nat.mul_one])
    hmap hv
  rw [show 2 * (xs.length / 4) + 1 = xs.length / 2 by omega, revK_half] at hv'
  exact .done _ (rev_done hpre hA rfl rfl hm hpc okTlRet hlim ((Coarsen.df_leaf hm).trans hdf)
    (swap_inv hpre hinv0 hso hlim) hdesc hv')

end

end

end ProverAsm.Bus.X64.Sort.IpnRange
