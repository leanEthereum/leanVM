module

public import ProverAsm.Bus.X64.Sort.InsUU.Head

/-!
# `insertion_sort_shift_left<(usize, usize)>`: the inner loop

`i_step`: `v[p - 1]` copied to `p`, the hole one place left (`holeAt_shift`); at `p = 1` the insert at `0`, else the
compare. `k_step`: `tmp` below `v[h - 1]`, the next copy; else the insert at `h`.
-/

namespace ProverAsm.Bus.X64.Sort.InsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverX64V3Clmul.Std.UsizeUsizeLt4

set_option Elab.async false

@[expose] public section

sym_walk wI := run code (jumpTable code) cuts i.i i.S

sym_walk wK := run code (jumpTable code) cuts k.i k.S

/-- The edge from `i` to `t`: the hole at `0`. -/
def σIT : List (Nat × Sym) := [(26, .var 5)]

/-- The edge from `i` to `k`: `v[p - 2]`'s address. -/
def σIK : List (Nat × Sym) :=
  [(27, .bin .add .W64 (.bin .add .W64 (.var 5) (.var 24)) (.lit 18446744073709551584))]

/-- The edge from `k` to `i`: the hole one place left. -/
def σKI : List (Nat × Sym) := [(24, .bin .add .W64 (.lit 18446744073709551600) (.var 24)), (25, .var 27)]

/-- The edge from `k` to `t`: the hole at `h`. -/
def σKT : List (Nat × Sym) :=
  [(26, .bin .add .W64 (.var 5) (.bin .add .W64 (.lit 18446744073709551600) (.var 24)))]

theorem off32 (b : BitVec 64) {x : Nat} (hx : 32 ≤ x) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 18446744073709551584 = b + BitVec.ofNat 64 (x - 32) := by
  rw [show x = (x - 32) + 32 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 32 + BitVec.ofNat 64 18446744073709551584 = 0#64 by decide, BitVec.add_zero,
    Nat.add_sub_cancel]

theorem sub16 {x : Nat} (hx : 16 ≤ x) :
    BitVec.ofNat 64 18446744073709551600 + BitVec.ofNat 64 x = BitVec.ofNat 64 (x - 16) := by
  rw [show x = (x - 16) + 16 by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.add_comm (BitVec.ofNat 64 18446744073709551600), BitVec.add_assoc,
    show BitVec.ofNat 64 18446744073709551600 + BitVec.ofNat 64 16 = 0#64 by decide, BitVec.add_zero,
    Nat.add_sub_cancel]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The inner loop's copy**: the hole one place left; the insert at `0`, or the compare. -/
theorem i_step (hp : Placed code k) (hpre : Pre rt S σ xs m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 xs.length) InsUU.i (PI rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 0 (Out S m0) (Hs m0 xs.length) t (PT rt σ xs m0) g' st' ∧ g' 20 = g 20) ∨
      ∃ g', At2 k m0 0 (Out S m0) (Hs m0 xs.length) InsUU.k (PK rt σ xs m0) g' st' ∧
        g' 20 = g 20 ∧ g' 24 = g 24) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, p, y, hIn, h24, h25, hv⟩ := hA.p
  obtain ⟨⟨hi1, hin, h20, h21, hlen, hdrop, hperm, hsort⟩, hp1, hpi, hT, hbig⟩ := hIn
  have hend := slice_end hpre
  have hlenH : (holeAt L p i y).length = xs.length := by rw [holeAt_length hpi (by omega), hlen]
  have hb1 : (InsUU.i.envAt k g st.data).regions[1]? =
      some (reg m0 .rdi + BitVec.ofNat 64 (16 * (p - 1)), 32) := by
    show some (g 25, 32) = _; rw [h25]
  -- the copy: `L[p - 1]` at `p`, the hole now at `p - 1`
  obtain ⟨l0, l1⟩ := pair_loads (j := 0) hb1 hv (by rw [hlenH]; omega)
  simp only [Nat.reduceMul, Nat.add_zero, Nat.zero_add] at l0 l1
  have hget : (holeAt L p i y).getD (p - 1) default = L.getD (p - 1) default :=
    holeAt_get_lt (by omega) hpi (by omega)
  have hLp := pair_lt hv (r := p - 1) (by rw [hlenH]; omega)
  rw [hget] at l0 l1 hLp
  have hcopy : ∀ (st' : MachineState) (Sy : SState), Match (InsUU.i.envAt k g st.data) Sy st'.data →
      writesWithin Sy [(1, 16, 16 + 16)] = true →
      (∀ t < 8, findWrite 1 (16 + t) Sy.mem = some (.load 1 0 8, t)) →
      (∀ t < 8, findWrite 1 (16 + 8 + t) Sy.mem = some (.load 1 8 8, t)) →
      rt.Inv σ st'.data.dmem ∧
        ElemsAt PairAt 16 st'.data.dmem (reg m0 .rdi) (holeAt L (p - 1) i (L.getD (p - 1) default)) := by
    intro st' Sy hm hw hw1 hw2
    obtain ⟨hinv', hv'⟩ := pair_store (q := p) hpre hA hb1 (by omega) (by omega) (by rw [hlenH]; omega) hlenH hm hw
      hw1 hw2 hinv hv
    simp only [Sym.eval] at hv'
    rw [l0, l1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLp.1, Nat.mod_eq_of_lt hLp.2,
      Prod.mk.eta, holeAt_set hpi (by omega), holeAt_shift (by omega) hpi (by omega)] at hv'
    exact ⟨hinv', hv'⟩
  have hcond : (SBool.cmp .eq .W64 (.var 24) (.lit 16)).eval (InsUU.i.envAt k g st.data) = decide (p = 1) := by
    simp only [SBool.eval, Sym.eval, Coarsen.eq64, Coarsen.envAt_vars, h24]
    by_cases hp1' : p = 1
    · subst hp1'; simp
    · rw [decide_eq_false hp1']
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wI ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `p = 1`: the insert at `0`
    obtain ⟨hinv', hv'⟩ := hcopy st' _ hm (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hp1' : p = 1 := by have := hc.1; dsimp only at this; rw [hcond] at this; simpa using this
    subst hp1'
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e26 : gOf σIT (InsUU.i.envAt k g st.data) 26 = reg m0 .rdi := hA.fixed.regs .rdi
    refine .done _ (.inl ⟨_, hA.next (B := t) hm hpc (σ := σIT) (p := 1) (lim := [(1, 16, 32)])
      (by decide +kernel)
      (fresh hpre (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σIT) (ex := []) (B := t) (r := 1)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb1
        (Hb := Hs m0 xs.length (gOf σIT (InsUU.i.envAt k g st.data)))
        (slice_heap hpre (by omega) _) h) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, 0, L.getD 0 default,
        ⟨hi1, hin, h20, h21, hlen, hdrop, hperm, hsort⟩, by omega, hT, by rw [e26]; simp, hv',
        fun h => absurd h (by decide), fun r h1 h2 => hbig r (by omega) h2⟩, rfl⟩)
    · have hr2 := regions_lt (B := t.toCut) hb
      have : r = 1 := by simp [t] at hr2; omega
      subst this
      have hb' : (some (gOf σIT (InsUU.i.envAt k g st.data) 26, 16) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e26, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, 0, by omega,
        by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
    · have h1 := regions_lt (B := t.toCut) hb
      have h2 := regions_lt (B := t.toCut) hb2
      simp [t] at h1 h2
      omega
    · simp only [t, List.mem_singleton] at hq
      subst hq
      show gOf σIT (InsUU.i.envAt k g st.data) 26 = gOf σIT (InsUU.i.envAt k g st.data) 26 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- `p ≥ 2`: the compare with `v[p - 2]`
    obtain ⟨hinv', hv'⟩ := hcopy st' _ hm (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hp2 : 2 ≤ p := by
      have := hc.1; dsimp only at this; rw [hcond] at this
      have : p ≠ 1 := by simpa using this
      omega
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e27 : gOf σIK (InsUU.i.envAt k g st.data) 27 = reg m0 .rdi + BitVec.ofNat 64 (16 * (p - 1 - 1)) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 5) (g 24)) (BitVec.ofNat 64 18446744073709551584) = _
      rw [Coarsen.add64, Coarsen.add64, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi, h24,
        off32 _ (by omega)]
      congr 2; omega
    refine .done _ (.inr ⟨_, hA.next (B := InsUU.k) hm hpc (σ := σIK) (p := 1) (lim := [(1, 16, 32)])
      (by decide +kernel)
      (fresh hpre (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σIK) (ex := []) (B := InsUU.k) (r := 1)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb1
        (Hb := Hs m0 xs.length (gOf σIK (InsUU.i.envAt k g st.data)))
        (slice_heap hpre (by omega) _) h) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, p - 1,
        by rw [show p - 1 + 1 = p by omega]; exact ⟨⟨hi1, hin, h20, h21, hlen, hdrop, hperm, hsort⟩, hp1, hpi, hT, hbig⟩,
        by omega, by rw [show p - 1 + 1 = p by omega]; exact h24, e27, hv'⟩, rfl, rfl⟩)
    · have hr2 := regions_lt (B := InsUU.k.toCut) hb
      have : r = 1 := by simp [InsUU.k] at hr2; omega
      subst this
      have hb' : (some (gOf σIK (InsUU.i.envAt k g st.data) 27, 32) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e27, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, _, by omega, rfl⟩
    · have h1 := regions_lt (B := InsUU.k.toCut) hb
      have h2 := regions_lt (B := InsUU.k.toCut) hb2
      simp [InsUU.k] at h1 h2
      omega
    · simp only [InsUU.k, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g 5) (g 24) = gOf σIK (InsUU.i.envAt k g st.data) 27 + BitVec.ofInt 64 32
      rw [e27, Coarsen.add64, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi, h24,
        show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, addr_add]
      congr 2; omega

/-- **The inner compare**: `tmp` below `v[h - 1]`, the next copy; else the insert at `h`. -/
theorem k_step (hp : Placed code k) (hpre : Pre rt S σ xs m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 xs.length) InsUU.k (PK rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 0 (Out S m0) (Hs m0 xs.length) InsUU.i (PI rt σ xs m0) g' st' ∧
        g' 20 = g 20 ∧ (g' 24).toNat + 16 = (g 24).toNat) ∨
      ∃ g', At2 k m0 0 (Out S m0) (Hs m0 xs.length) t (PT rt σ xs m0) g' st' ∧ g' 20 = g 20) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, q, hIn, hq1, h24, h27, hv⟩ := hA.p
  obtain ⟨⟨hi1, hin, h20, h21, hlen, hdrop, hperm, hsort⟩, -, hqi, hT, hbig⟩ := hIn
  have hend := slice_end hpre
  have hlenH : (holeAt L q i (L.getD q default)).length = xs.length := by
    rw [holeAt_length (by omega) (by omega), hlen]
  have hb1 : (InsUU.k.envAt k g st.data).regions[1]? =
      some (reg m0 .rdi + BitVec.ofNat 64 (16 * (q - 1)), 32) := by
    show some (g 27, 32) = _; rw [h27]
  obtain ⟨l0, l1⟩ := pair_loads (j := 0) hb1 hv (by rw [hlenH]; omega)
  simp only [Nat.reduceMul, Nat.add_zero, Nat.zero_add] at l0 l1
  have hget : (holeAt L q i (L.getD q default)).getD (q - 1) default = L.getD (q - 1) default :=
    holeAt_get_lt (by omega) (by omega) (by omega)
  have hLp := pair_lt hv (r := q - 1) (by rw [hlenH]; omega)
  rw [hget] at l0 l1 hLp
  have hLi : (L.getD i default).1 < 2 ^ 64 ∧ (L.getD i default).2 < 2 ^ 64 := by
    rw [← hT.1, ← hT.2]; exact ⟨(g 22).isLt, (g 23).isLt⟩
  have hcond := condK (env := InsUU.k.envAt k g st.data) (a0 := .var 22) (a1 := .var 23) (b0 := .load 1 0 8)
    (b1 := .load 1 8 8) hLi hLp (eq_ofNat_of hLi.1 hT.1) (eq_ofNat_of hLi.2 hT.2) l0 l1
  simp only [lessF] at hcond
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below: the next copy, the hole at `q`
    have hw : writesWithin wK.S0 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr hpre (Nat.zero_le S) pairAt_local hA rfl hm hw (by decide) hinv hlenH hv
    have hl : ¬LexLe (L.getD (q - 1) default) (L.getD i default) := by
      have := hc.1; dsimp only at this; rw [hcond] at this; simpa using this
    have hle := (lexLe_total (L.getD i default) (L.getD (q - 1) default)).resolve_right hl
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e24 : gOf σKI (InsUU.k.envAt k g st.data) 24 = BitVec.ofNat 64 (16 * q) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (g 24) = _
      rw [Coarsen.add64, h24, sub16 (by omega), show 16 * (q + 1) - 16 = 16 * q by omega]
    have e25 : gOf σKI (InsUU.k.envAt k g st.data) 25 = reg m0 .rdi + BitVec.ofNat 64 (16 * (q - 1)) := h27
    refine .done _ (.inl ⟨_, hA.next (B := InsUU.i) hm hpc (σ := σKI) (p := 1) (lim := []) (by decide +kernel)
      (fresh hpre (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, q, L.getD q default,
        ⟨⟨hi1, hin, h20, h21, hlen, hdrop, hperm, hsort⟩, hq1, by omega, hT, fun r h1 h2 => by
          rcases Nat.lt_or_eq_of_le h1 with h1 | h1
          · exact hbig r (by omega) h2
          · rw [← h1]; exact hle⟩,
        e24, e25, hv'⟩, rfl, ?_⟩)
    · have hr2 := regions_lt (B := InsUU.i.toCut) hb
      have : r = 1 := by simp [InsUU.i] at hr2; omega
      subst this
      have hb' : (some (gOf σKI (InsUU.k.envAt k g st.data) 25, 32) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e25, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, _, by omega, rfl⟩
    · have h1 := regions_lt (B := InsUU.i.toCut) hb
      have h2 := regions_lt (B := InsUU.i.toCut) hb2
      simp [InsUU.i] at h1 h2
      omega
    · simp only [InsUU.i, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g 5) (gOf σKI (InsUU.k.envAt k g st.data) 24) =
        gOf σKI (InsUU.k.envAt k g st.data) 25 + BitVec.ofInt 64 16
      rw [e24, e25, Coarsen.add64, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi,
        show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add]
      congr 2; omega
    · rw [e24, h24, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  · -- not below: the insert at `q`
    have hw : writesWithin wK.S1 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr hpre (Nat.zero_le S) pairAt_local hA rfl hm hw (by decide) hinv hlenH hv
    have hn : LexLe (L.getD (q - 1) default) (L.getD i default) := by
      have := hc.1; dsimp only at this; rw [hcond] at this; simpa using this
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e26 : gOf σKT (InsUU.k.envAt k g st.data) 26 = reg m0 .rdi + BitVec.ofNat 64 (16 * q) := by
      show BinOp.apply .add .W64 (g 5) (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (g 24)) = _
      rw [Coarsen.add64, Coarsen.add64, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi, h24,
        sub16 (by omega), show 16 * (q + 1) - 16 = 16 * q by omega]
    refine .done _ (.inr ⟨_, hA.next (B := t) hm hpc (σ := σKT) (p := 1) (lim := []) (by decide +kernel)
      (fresh hpre (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, q, L.getD q default,
        ⟨hi1, hin, h20, h21, hlen, hdrop, hperm, hsort⟩, by omega, hT, e26, hv',
        fun _ => hn, fun r h1 h2 => hbig r (by omega) h2⟩, rfl⟩)
    · have hr2 := regions_lt (B := t.toCut) hb
      have : r = 1 := by simp [t] at hr2; omega
      subst this
      have hb' : (some (gOf σKT (InsUU.k.envAt k g st.data) 26, 16) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e26, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, _, by omega, rfl⟩
    · have h1 := regions_lt (B := t.toCut) hb
      have h2 := regions_lt (B := t.toCut) hb2
      simp [t] at h1 h2
      omega
    · simp only [t, List.mem_singleton] at hq
      subst hq
      show gOf σKT (InsUU.k.envAt k g st.data) 26 = gOf σKT (InsUU.k.envAt k g st.data) 26 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

end

end ProverAsm.Bus.X64.Sort.InsUU
