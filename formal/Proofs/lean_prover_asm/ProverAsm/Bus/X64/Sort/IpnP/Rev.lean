module

public import ProverAsm.Bus.X64.Sort.IpnP.Walks
public import ProverAsm.Bus.X64.Sort.IpnKey.Scan

/-!
# `ipnsort<(usize, Placement)>`: a run over the whole slice

`fin_step`: a non-descending run returns, the slice sorted as it is; a strictly descending one starts the reverse.
`rv_step`: the reverse swaps the elements `k` and `n - 1 - k` (`swap_mem`), and returns after `n / 2` swaps, the slice
the reversed run, sorted.
-/

namespace ProverAsm.Bus.X64.Sort.IpnP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure0

set_option Elab.async false

@[expose] public section

/-- An element: `(usize, (variables, index))`. -/
abbrev T := Nat × Nat × Nat

section
variable (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData)

/-- The reverse after `k` swaps: the offsets `24 k` (ghost 24), `24 (n - 1 - k)` (25), `24 (n / 2)` (23). -/
def PRv (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ Desc elem xs xs.length ∧ ∃ k, k < xs.length / 2 ∧
    ElemsAt TripleAt 24 d.dmem (reg m0 .rdi) (revK xs k) ∧ g 24 = BitVec.ofNat 64 (24 * k) ∧
    g 25 = BitVec.ofNat 64 (24 * (xs.length - 1 - k)) ∧ g 23 = BitVec.ofNat 64 (24 * (xs.length / 2)) ∧
    g 26 = reg m0 .rdi + BitVec.ofNat 64 (24 * k) ∧ g 27 = reg m0 .rdi + BitVec.ofNat 64 (24 * (xs.length - 1 - k))

end

theorem and_m8 (a : Nat) (h : a < 2 ^ 64) : a &&& (2 ^ 64 - 8) = 8 * (a / 8) := by
  have e1 : 8 * (a / 8) = (a >>> 3) <<< 3 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have e2 : (2 ^ 64 - 8 : Nat) = (2 ^ 61 - 1) <<< 3 := by decide
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : 3 ≤ i
  · simp only [hi, decide_true, Bool.true_and]
    by_cases h2 : i - 3 < 61
    · simp [h2, show 3 + (i - 3) = i by omega]
    · have : a.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h2, show 3 + (i - 3) = i by omega, this]
  · simp [hi]

section
variable [Kraken.Labels] {E : Env}

/-- The reverse's end offset. -/
theorem ev_endS {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : 24 * n < 2 ^ 64) :
    endS.eval E = BitVec.ofNat 64 (24 * (n / 2)) := by
  show BinOp.apply .add .W64 (BinOp.apply .and .W64 (BinOp.apply .mul .W64 (E.vars 4) (BitVec.ofNat 64 4))
    (BitVec.ofNat 64 18446744073709551608)) (BinOp.apply .mul .W64 (BinOp.apply .and .W64
      (BinOp.apply .mul .W64 (E.vars 4) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709551608))
      (BitVec.ofNat 64 2)) = _
  simp only [BinOp.apply, low_W64, ext_W64, h4]
  apply BitVec.eq_of_toNat_eq
  have h4n : (BitVec.ofNat 64 n * BitVec.ofNat 64 4).toNat = 4 * n := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hand : (BitVec.ofNat 64 n * BitVec.ofNat 64 4 &&& BitVec.ofNat 64 18446744073709551608).toNat = 8 * (n / 2) := by
    rw [BitVec.toNat_and, h4n, BitVec.toNat_ofNat, show 18446744073709551608 % 2 ^ 64 = 2 ^ 64 - 8 by decide,
      and_m8 _ (by omega)]
    omega
  rw [BitVec.toNat_add, BitVec.toNat_mul, hand, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  omega

/-- The last element's offset. -/
theorem ev_lastS {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : 24 * n < 2 ^ 64) (h1 : 1 ≤ n) :
    lastS.eval E = BitVec.ofNat 64 (24 * (n - 1)) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.vars 4)
    (BinOp.apply .mul .W64 (E.vars 4) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 18446744073709551592) = _
  simp only [BinOp.apply, low_W64, ext_W64, h4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

end

theorem le_trans' : ∀ a b c : T, elem.Le a b → elem.Le b c → elem.Le a c := fun _ _ _ h1 h2 => Nat.le_trans h1 h2

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **A leaf at `rv`**, its two elements' regions new. -/
theorem to_rv (hpre : Pre elem rt S σ xs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP elem k S xs m0 A P g st) (hd : A.dirty = [(0, 0, 0)])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + rv.i))
    {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ' A rv 1 Sy lim = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InRange (reg m0 .rdi) (24 * xs.length) a)
    (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17) (h5 : gOf σ' (A.envAt k g st.data) 5 = reg m0 .rdi)
    (hP : PRv rt σ xs m0 (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP elem k S xs m0 rv (PRv rt σ xs m0) (gOf σ' (A.envAt k g st.data)) st' := by
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, -, -, j, hj, -, h24, h25, -, h26, h27⟩ := id hP
  have hrs : rv.regions (gOf σ' (A.envAt k g st.data)) =
      [(g 17, 8), (reg m0 .rdi + BitVec.ofNat 64 (24 * j), 24),
        (reg m0 .rdi + BitVec.ofNat 64 (24 * (xs.length - 1 - j)), 24)] := by
    show [(_, 8), (_, 24), (_, 24)] = _
    rw [h17, h26, h27]
  have hlb : 24 * xs.length < 2 ^ 64 := len_bound hpre
  have hv : NoWrap (reg m0 .rdi) (24 * xs.length) := by unfold NoWrap; have := slice_end hpre; omega
  refine hA.next hm hpc hok
    (fresh hpre (Nat.zero_le S) (slice_area hpre) hk (by rw [hrs, base17 hA]; rfl) rfl
      (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ => ?_))
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inr (by
      rcases inLim_append.mp h with h | h
      · exact absurd h (noLim (by rw [hd]; decide))
      · exact hlim a h)) .inr) hP
  · rw [hrs] at hb
    match r, hb with
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by decide, _, List.mem_singleton_self _, 24 * j, by omega, rfl⟩
    | 2, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by decide, _, List.mem_singleton_self _, 24 * (xs.length - 1 - j), by omega, rfl⟩
  · rw [hrs] at hb hb2
    have ha : ∀ {o o' : Nat}, o + 24 ≤ o' → o' + 24 ≤ 24 * xs.length →
        Apart (reg m0 .rdi + BitVec.ofNat 64 o) 24 (reg m0 .rdi + BitVec.ofNat 64 o') 24 := fun h1 h2 => by
      unfold Apart; unfold NoWrap at hv
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    match r, r2, hb, hb2 with
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, 2, _, _ => exact absurd rfl hne
    | 1, 2, hb, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb hb2
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := And.intro hb hb2
      exact ha (by omega) (by omega)
    | 2, 1, hb, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb hb2
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := And.intro hb hb2
      have := ha (o := 24 * j) (o' := 24 * (xs.length - 1 - j)) (by omega) (by omega)
      unfold Apart at this ⊢; omega
  · simp only [rv, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hb1 : (rv.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).regions[1]? =
        some (reg m0 .rdi + BitVec.ofNat 64 (24 * j), 24) := by
      show (rv.regions _)[1]? = _; rw [hrs]; rfl
    have hb2 : (rv.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).regions[2]? =
        some (reg m0 .rdi + BitVec.ofNat 64 (24 * (xs.length - 1 - j)), 24) := by
      show (rv.regions _)[2]? = _; rw [hrs]; rfl
    rcases hq with rfl | rfl
    · show gOf σ' _ 5 + gOf σ' _ 24 = _
      rw [Env.base_eq hb1, h5, h24, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show gOf σ' _ 5 + gOf σ' _ 25 = _
      rw [Env.base_eq hb2, h5, h25, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **From `fin`**: a non-descending run returns; a strictly descending one is reversed. -/
theorem fin_step (hp : Placed code k) (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP elem k S xs m0 fin (PFin elem rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneP elem rt S σ xs m0 st' ∨
      ∃ g', AtP elem k S xs m0 rv (PRv rt σ xs m0) g' st') st := by
  obtain ⟨hb, h18, h19, hdesc, -⟩ := hA.p
  have hv := hb.2.2
  have hn := hpre.2.2.2.1
  have hlb : 24 * xs.length < 2 ^ 64 := len_bound hpre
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
    have hd : Desc elem xs xs.length := hdesc hc1
    let E := fin.envAt k g st.data
    have hend : endS.eval E = BitVec.ofNat 64 (24 * (xs.length / 2)) := ev_endS e4 hlb
    have hlast : lastS.eval E = BitVec.ofNat 64 (24 * (xs.length - 1)) := ev_lastS e4 hlb (by omega)
    refine .done _ (.inr ⟨_, to_rv hpre hA rfl hm hpc okFinRv (fun a h => absurd h (noLim (by decide))) rfl e5
      ⟨hb'.1, hb'.2.1, hd, 0, by omega, by rw [revK_zero]; exact hb'.2.2, rfl, ?_, hend, ?_, ?_⟩⟩)
    · show lastS.eval E = _; rw [hlast, Nat.sub_zero]
    · show BinOp.apply .add .W64 (g 5) (BitVec.ofNat 64 0) = _
      simp only [BinOp.apply, low_W64, ext_W64, e5]
    · show BinOp.apply .add .W64 (g 5) (lastS.eval E) = _
      simp only [BinOp.apply, low_W64, ext_W64, e5, hlast, Nat.sub_zero]

/-- The two swapped elements' bytes, and the slice's others, after a swap leaf. -/
theorem swap_mem (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtP elem k S xs m0 rv (PRv rt σ xs m0) g st) {Sy : SState}
    (hm : Match (rv.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy swapLim = true)
    (hsw : (List.range 24).all (fun t => findWrite 1 t Sy.mem == some (.load 2 (8 * (t / 8)) 8, t % 8) &&
      findWrite 2 t Sy.mem == some (.load 1 (8 * (t / 8)) 8, t % 8)) = true) :
    ∃ j, j < xs.length / 2 ∧ g 24 = BitVec.ofNat 64 (24 * j) ∧ g 23 = BitVec.ofNat 64 (24 * (xs.length / 2)) ∧
      g 25 = BitVec.ofNat 64 (24 * (xs.length - 1 - j)) ∧ g 26 = reg m0 .rdi + BitVec.ofNat 64 (24 * j) ∧
      g 27 = reg m0 .rdi + BitVec.ofNat 64 (24 * (xs.length - 1 - j)) ∧
      rt.Inv σ st'.data.dmem ∧ ElemsAt TripleAt 24 st'.data.dmem (reg m0 .rdi) (revK xs (j + 1)) ∧
      (∀ a, InLim (rv.envAt k g st.data) swapLim a → InRange (reg m0 .rdi) (24 * xs.length) a) := by
  obtain ⟨-, hinv, -, j, hj, hv, h24, h25, h23, h26, h27⟩ := hA.p
  have hlb : 24 * xs.length < 2 ^ 64 := len_bound hpre
  have hnw : (reg m0 .rdi).toNat + 24 * xs.length < 2 ^ 64 := slice_end hpre
  let E := rv.envAt k g st.data
  have hb1 : E.regions[1]? = some (reg m0 .rdi + BitVec.ofNat 64 (24 * j), 24) := by
    show some (g 26, 24) = _; rw [h26]
  have hb2 : E.regions[2]? = some (reg m0 .rdi + BitVec.ofNat 64 (24 * (xs.length - 1 - j)), 24) := by
    show some (g 27, 24) = _; rw [h27]
  have ad : ∀ o, o ≤ 24 * xs.length → (reg m0 .rdi + BitVec.ofNat 64 o).toNat = (reg m0 .rdi).toNat + o :=
    fun o ho => toNat_add_ofNat _ _ (by omega)
  -- the bytes the leaf may write
  have hin : ∀ a, InLim E swapLim a → (∃ t < 24, a = reg m0 .rdi + BitVec.ofNat 64 (24 * j + t)) ∨
      ∃ t < 24, a = reg m0 .rdi + BitVec.ofNat 64 (24 * (xs.length - 1 - j) + t) := fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    simp only [swapLim, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      obtain ⟨t, ht, rfl⟩ := addr_of_range (by omega) h2
      exact .inl ⟨t, ht, by rw [addr_add]⟩
    · rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      obtain ⟨t, ht, rfl⟩ := addr_of_range (by omega) h2
      exact .inr ⟨t, ht, by rw [addr_add]⟩
  have hlim : ∀ a, InLim E swapLim a → InRange (reg m0 .rdi) (24 * xs.length) a := fun a ha => by
    rw [inRange_iff (by omega)]
    rcases hin a ha with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> rw [ad _ (by omega)] <;> omega
  have hso := hm.sameOutside_within hA.wf hw
  have hmap := elems_mapped (K := elem) hv
  rw [revK_length] at hmap
  have hsome : ∀ o < 24 * xs.length, ∀ u, st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 o) =
      some ((st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 o)).getD u) := fun o ho u => by
    have := hmap o ho
    revert this; cases st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 o) <;> simp
  -- a swapped byte: the other element's
  have hx : ∀ {r r' : Nat} {o o' : Nat}, E.regions[r]? = some (reg m0 .rdi + BitVec.ofNat 64 o, 24) →
      E.regions[r']? = some (reg m0 .rdi + BitVec.ofNat 64 o', 24) → o' + 24 ≤ 24 * xs.length →
      (∀ t < 24, findWrite r t Sy.mem = some (.load r' (8 * (t / 8)) 8, t % 8)) →
      ∀ t < 24, st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (o + t)) =
        st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (o' + t)) := fun {r r'} {o o'} hr hr' ho' hf t ht => by
    rw [← addr_add, hm.mem _ _ 24 hr t ht]
    unfold memByte
    rw [hf t ht]
    dsimp only
    rw [ev_load, byteOf_load (by omega) (by decide), Env.base_eq hr', addr_add,
      show o' + (8 * (t / 8) + t % 8) = o' + t by omega]
    exact (hsome _ (by omega) 0).symm
  have hf1 : ∀ t < 24, findWrite 1 t Sy.mem = some (.load 2 (8 * (t / 8)) 8, t % 8) := fun t ht => by
    have := List.all_eq_true.mp hsw t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  have hf2 : ∀ t < 24, findWrite 2 t Sy.mem = some (.load 1 (8 * (t / 8)) 8, t % 8) := fun t ht => by
    have := List.all_eq_true.mp hsw t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hlen : (revK xs j).length = xs.length := revK_length _ _
  have hswap := ElemsAt.swap tripleAt_moves (i := j) (j := xs.length - 1 - j) (by rw [hlen]; omega)
    (by rw [hlen]; omega) hv (hx hb1 hb2 (by omega) hf1) (hx hb2 hb1 (by omega) hf2)
    (fun r hr hrj hrk t ht => hso _ fun ha => by
      rw [hlen] at hr
      rcases hin _ ha with ⟨t', ht', he⟩ | ⟨t', ht', he⟩ <;>
      · have := congrArg BitVec.toNat he
        rw [ad _ (by omega), ad _ (by omega)] at this
        have : r * 24 + t = 24 * r + t := by omega
        rcases Nat.lt_or_ge r j with h | h
        · omega
        · rcases Nat.lt_or_ge r (xs.length - 1 - j) with h' | h' <;> omega)
  rw [getElem_revK, getElem_revK, Sym.ite_neg (by omega), Sym.ite_neg (by omega), ← revK_succ xs hj] at hswap
  refine ⟨j, hj, h24, h23, h25, h26, h27, rt.inv_frame σ _ _ hinv fun a ho => hso a fun ha => ?_, hswap, hlim⟩
  obtain ⟨i, hi, rfl⟩ := inRange_elim' (hlim a ha)
  exact slice_not_own hpre hi ho

/-- **A swap of the reverse**: the next swap, or the return, the slice reversed. -/
theorem rv_step (hp : Placed code k) (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP elem k S xs m0 rv (PRv rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneP elem rt S σ xs m0 st' ∨
      ∃ g', AtP elem k S xs m0 rv (PRv rt σ xs m0) g' st' ∧ (g 24).toNat < (g' 24).toNat) st := by
  have hlb : 24 * xs.length < 2 ^ 64 := len_bound hpre
  have hdesc := hA.p.2.2.1
  have hdf := hA.p.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wRv ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨j, hj, h24, h23, h25, h26, h27, hinv, hv, hlim⟩ := swap_mem hpre hA hm wwRv0 swapW0
    have hc1 : (SBool.not (.cmp .eq .W64 (.var 23) (.bin .add .W64 (.lit 24) (.var 24)))).eval
        (rv.envAt k g st.data) = true := hc.1
    simp only [ev_not, ev_eq, ev_add, ev_var, ev_lit, Coarsen.envAt_vars, h23, h24, Bool.not_eq_true',
      decide_eq_false_iff_not, ← BitVec.ofNat_add] at hc1
    rw [ofNat_inj (by omega) (by omega)] at hc1
    have e24 : gOf σ3 (rv.envAt k g st.data) 24 = BitVec.ofNat 64 (24 * (j + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 24) = _
      simp only [BinOp.apply, low_W64, ext_W64, h24, ← BitVec.ofNat_add]; congr 1; omega
    have e25 : gOf σ3 (rv.envAt k g st.data) 25 = BitVec.ofNat 64 (24 * (xs.length - 1 - (j + 1))) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (g 25) = _
      simp only [BinOp.apply, low_W64, ext_W64, h25]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    refine .done _ (.inr ⟨_, to_rv hpre hA rfl hm hpc okRvRv hlim rfl (hA.fixed.regs .rdi)
      ⟨(Coarsen.df_leaf hm).trans hdf, hinv, hdesc, j + 1, by omega, hv, e24, e25, h23, ?_, ?_⟩, ?_⟩)
    · show BinOp.apply .add .W64 (g 5) (gOf σ3 (rv.envAt k g st.data) 24) = _
      rw [e24, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]; simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 (g 5) (gOf σ3 (rv.envAt k g st.data) 25) = _
      rw [e25, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]; simp only [BinOp.apply, low_W64, ext_W64]
    · rw [e24, h24, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · obtain ⟨j, hj, h24, h23, -, -, -, hinv, hv, hlim⟩ := swap_mem hpre hA hm wwRv1 swapW1
    have hc1 : (SBool.not (.cmp .eq .W64 (.var 23) (.bin .add .W64 (.lit 24) (.var 24)))).eval
        (rv.envAt k g st.data) = false := hc.1
    simp only [ev_not, ev_eq, ev_add, ev_var, ev_lit, Coarsen.envAt_vars, h23, h24, Bool.not_eq_false',
      decide_eq_true_eq, ← BitVec.ofNat_add] at hc1
    rw [ofNat_inj (by omega) (by omega)] at hc1
    rw [show j + 1 = xs.length / 2 by omega, revK_half] at hv
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc okRvRet
    exact .done _ (.inl (.inl ⟨e1, e2, post_of hpre (Nat.zero_le S) hA rfl rfl hlim e3 ((Coarsen.df_leaf hm).trans hdf)
      (hA.kept.trans (hm.kept_ro hA.wf)) e4 hinv hv (List.reverse_perm _)
      (pairwise_reverse_of_adj (fun h => Nat.le_of_lt h) le_trans' hdesc)⟩))

end

end

end ProverAsm.Bus.X64.Sort.IpnP
