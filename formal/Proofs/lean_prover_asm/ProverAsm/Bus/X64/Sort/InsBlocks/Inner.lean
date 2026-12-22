module

public import ProverAsm.Bus.X64.Sort.InsBlocks.Cmp

/-!
# `insertion_sort_shift_left<&LeafBlock>`: the inner loop

`i_step`: `v[p - 1]` stored at `p`, the hole one place left (`holeAt_shift`); at `p = 1` the insert at `0`, else the
read. `k_step`: `v[h - 1]` and `tmp`'s key, then `v[h - 1]`'s `offset` as a new region. `j_step`: `tmp`'s key below
it, the next store; else the insert at `h`.
-/

namespace ProverAsm.Bus.X64.Sort.InsBlocks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure03

set_option Elab.async false

@[expose] public section

sym_walk wI := run code (jumpTable code) cuts i.i i.S

sym_walk wK := run code (jumpTable code) cuts k.i k.S

sym_walk wJ := run code (jumpTable code) cuts j.i j.S

/-- The edge from `i` to `t`: the hole at `0`. -/
def σIT : List (Nat × Sym) := [(29, .var 5)]

/-- The edge from `i` to `k`: `v[p - 2]`'s address, `tmp`'s `offset`'s. -/
def σIK : List (Nat × Sym) :=
  [(30, .bin .add .W64 (.bin .add .W64 (.var 5) (.var 26)) (.lit 18446744073709551600)),
    (24, .bin .add .W64 (.var 22) (.lit 32))]

/-- The edge from `k` to `j`: the position one left, `v[h - 1]`, `tmp`'s key, `v[h - 1]`'s `offset`'s address. -/
def σKJ : List (Nat × Sym) :=
  [(26, .bin .add .W64 (.lit 18446744073709551608) (.var 26)), (27, .load 1 0 8), (31, .load 2 0 8),
    (25, .bin .add .W64 (.load 1 0 8) (.lit 32))]

/-- The edge from `j` to `i`: the store at `h`. -/
def σJI : List (Nat × Sym) := [(28, .bin .add .W64 (.var 5) (.var 26))]

/-- The edge from `j` to `t`: the hole at `h`. -/
def σJT : List (Nat × Sym) := [(29, .bin .add .W64 (.var 5) (.var 26))]

theorem off16 (b : BitVec 64) {x : Nat} (hx : 16 ≤ x) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 18446744073709551600 = b + BitVec.ofNat 64 (x - 16) := by
  rw [show x = (x - 16) + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 16 + BitVec.ofNat 64 18446744073709551600 = 0#64 by decide, BitVec.add_zero,
    Nat.add_sub_cancel]

theorem sub8 {x : Nat} (hx : 8 ≤ x) :
    BitVec.ofNat 64 18446744073709551608 + BitVec.ofNat 64 x = BitVec.ofNat 64 (x - 8) := by
  rw [show x = (x - 8) + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.add_comm (BitVec.ofNat 64 18446744073709551608), BitVec.add_assoc,
    show BitVec.ofNat 64 18446744073709551608 + BitVec.ofNat 64 8 = 0#64 by decide, BitVec.add_zero,
    Nat.add_sub_cancel]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {ps : List Nat} {key : Nat → Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The inner loop's store**: the hole one place left; the insert at `0`, or the next read. -/
theorem i_step (hp : Placed code k) (hpre : Pre rt S σ ps key m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 ps.length) i (PI rt σ ps key m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 0 (Out S m0) (Hs m0 ps.length) t (PT rt σ ps key m0) g' st' ∧ g' 19 = g 19) ∨
      ∃ g', At2 k m0 0 (Out S m0) (Hs m0 ps.length) InsBlocks.k (PK rt σ ps key m0) g' st' ∧
        g' 19 = g 19 ∧ g' 26 = g 26) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, p, y, hIn, h26, hv, h27, h28⟩ := hA.p
  obtain ⟨⟨hi1, hin, h19, h20, h21, hlen, hdrop, hperm, hsort⟩, hp1, hpi, h22, hbig⟩ := hIn
  have hend := slice_end (sortPre hpre)
  have hlenH : (holeAt L p i y).length = ps.length := by rw [holeAt_length hpi (by omega), hlen]
  have hb1 : (InsBlocks.i.envAt k g st.data).regions[1]? = some (reg m0 .rdi + BitVec.ofNat 64 (8 * p), 8) := by
    show some (g 28, 8) = _; rw [h28]
  -- the store: `L[p - 1]` at `p`, the hole now at `p - 1`
  have hshift : (holeAt L p i y).set p (g 27).toNat = holeAt L (p - 1) i (L.getD (p - 1) 0) := by
    rw [holeAt_set hpi (by omega), h27, holeAt_shift0 (by omega) hpi (by omega)]
  have hcond : (SBool.cmp .eq .W64 (.var 26) (.lit 8)).eval (InsBlocks.i.envAt k g st.data) = decide (p = 1) := by
    simp only [SBool.eval, Sym.eval, Coarsen.eq64, Coarsen.envAt_vars, h26]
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
    obtain ⟨hinv', hv'⟩ := leaf_store hpre hA hb1 (by rw [holeAt_length hpi (by omega)]; omega)
      hlenH hm (by decide +kernel) (v := 27) (by decide +kernel) hinv hv
    rw [hshift] at hv'
    have hp1' : p = 1 := by have := hc.1; dsimp only at this; rw [hcond] at this; simpa using this
    subst hp1'
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e29 : gOf σIT (InsBlocks.i.envAt k g st.data) 29 = reg m0 .rdi := hA.fixed.regs .rdi
    refine .done _ (.inl ⟨_, hA.next (B := t) hm hpc (σ := σIT) (p := 1) (lim := [(1, 0, 8)])
      (by decide +kernel)
      (fresh (sortPre hpre) (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σIT) (ex := []) (B := t) (r := 1)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb1
        (Hb := Hs m0 ps.length (gOf σIT (InsBlocks.i.envAt k g st.data)))
        (slice_blk hpre (by omega) _) h) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, 0, L.getD 0 0,
        ⟨hi1, hin, h19, h20, h21, hlen, hdrop, hperm, hsort⟩, by omega, hv', h22,
        by rw [e29]; simp, fun h => absurd h (by decide), fun r h1 h2 => hbig r (by omega) h2⟩, rfl⟩)
    · have hr2 := regions_lt (B := t.toCut) hb
      have : r = 1 := by simp [t] at hr2; omega
      subst this
      have hb' : (some (gOf σIT (InsBlocks.i.envAt k g st.data) 29, 8) : Option (BitVec 64 × Nat)) =
        some (b, n) := hb
      rw [e29, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, 0, by omega,
        by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
    · have h1 := regions_lt (B := t.toCut) hb
      have h2 := regions_lt (B := t.toCut) hb2
      simp [t] at h1 h2
      omega
    · simp only [t, List.mem_singleton] at hq
      subst hq
      show gOf σIT (InsBlocks.i.envAt k g st.data) 29 = gOf σIT (InsBlocks.i.envAt k g st.data) 29 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- `p ≥ 2`: the read of `v[p - 2]`
    obtain ⟨hinv', hv'⟩ := leaf_store hpre hA hb1 (by rw [holeAt_length hpi (by omega)]; omega)
      hlenH hm (by decide +kernel) (v := 27) (by decide +kernel) hinv hv
    rw [hshift] at hv'
    have hp2 : 2 ≤ p := by
      have := hc.1; dsimp only at this; rw [hcond] at this
      have : p ≠ 1 := by simpa using this
      omega
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hmi := mem_of_outer hdrop hperm (r := i) (by omega)
    have hLi : L.getD i 0 < 2 ^ 64 := by rw [← h22]; exact (g 22).isLt
    have e30 : gOf σIK (InsBlocks.i.envAt k g st.data) 30 = reg m0 .rdi + BitVec.ofNat 64 (8 * (p - 2)) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 5) (g 26)) (BitVec.ofNat 64 18446744073709551600) = _
      rw [Coarsen.add64, Coarsen.add64, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi, h26,
        off16 _ (by omega)]
      congr 2; omega
    have e24 : gOf σIK (InsBlocks.i.envAt k g st.data) 24 = off (BitVec.ofNat 64 (L.getD i 0)) 32 := by
      show BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 32) = _
      rw [Coarsen.add64, eq_ofNat_of hLi h22]
    refine .done _ (.inr ⟨_, hA.next (B := InsBlocks.k) hm hpc (σ := σIK) (p := 1) (lim := [(1, 0, 8)])
      (by decide +kernel)
      (fresh (sortPre hpre) (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σIK) (ex := []) (B := InsBlocks.k) (r := 1)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb1
        (Hb := Hs m0 ps.length (gOf σIK (InsBlocks.i.envAt k g st.data)))
        (slice_blk hpre (by omega) _) h) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, p - 1,
        ⟨⟨hi1, hin, h19, h20, h21, hlen, hdrop, hperm, hsort⟩, by omega, by omega, h22,
          fun r h1 h2 => hbig r (by omega) h2⟩, by omega, by rw [show p - 1 + 1 = p by omega]; exact h26,
        hv', by rw [e30]; congr 2, ?_⟩, rfl, rfl⟩)
    · have hr3 := regions_lt (B := InsBlocks.k.toCut) hb
      have : r = 1 ∨ r = 2 := by simp [InsBlocks.k] at hr3; omega
      rcases this with rfl | rfl
      · have hb' : (some (gOf σIK (InsBlocks.i.envAt k g st.data) 30, 8) : Option (BitVec 64 × Nat)) =
          some (b, n) := hb
        rw [e30, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact ⟨by decide, _, List.mem_cons_self, _, by omega, rfl⟩
      · have hb' : (some (gOf σIK (InsBlocks.i.envAt k g st.data) 24, 8) : Option (BitVec 64 × Nat)) =
          some (b, n) := hb
        rw [e24, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        refine ⟨by decide, (off (BitVec.ofNat 64 (L.getD i 0)) 32, 8), ?_, 0, le_rfl,
          by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
        simp only [areas, List.mem_cons, List.mem_map]
        exact .inr ⟨_, hmi, rfl⟩
    · have h1 := regions_lt (B := InsBlocks.k.toCut) hb
      have h2 := regions_lt (B := InsBlocks.k.toCut) hb2
      simp [InsBlocks.k] at h1 h2 hro
      omega
    · simp only [InsBlocks.k, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (g 5) (g 26) = gOf σIK (InsBlocks.i.envAt k g st.data) 30 + BitVec.ofInt 64 16
        rw [e30, Coarsen.add64, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi, h26,
          show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add]
        congr 2; omega
      · show g 22 = gOf σIK (InsBlocks.i.envAt k g st.data) 24 + BitVec.ofInt 64 (-32)
        rw [e24, ← eq_ofNat_of hLi h22]
        exact off32_back _
    · show gOf σIK (InsBlocks.i.envAt k g st.data) 24 = off (g 22) 32
      rw [e24, ← eq_ofNat_of hLi h22]

/-- **The inner loop's read**: `v[h - 1]` and `tmp`'s key, then `v[h - 1]`'s `offset`. -/
theorem k_step (hp : Placed code k) (hpre : Pre rt S σ ps key m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 ps.length) InsBlocks.k (PK rt σ ps key m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 0 (Out S m0) (Hs m0 ps.length) j (PJ rt σ ps key m0) g' st' ∧
        g' 19 = g 19 ∧ (g' 26).toNat + 8 = (g 26).toNat) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, q, hIn, hq1, h26, hv, h30, h24⟩ := hA.p
  have hIn' := hIn
  obtain ⟨⟨hi1, hin, h19, h20, h21, hlen, hdrop, hperm, hsort⟩, -, hqi, h22, hbig⟩ := hIn
  have hend := slice_end (sortPre hpre)
  have hlenH : (holeAt L q i (L.getD q 0)).length = ps.length := by
    rw [holeAt_length (by omega) (by omega), hlen]
  have hget : (holeAt L q i (L.getD q 0)).getD (q - 1) 0 = L.getD (q - 1) 0 :=
    holeAt_get_lt0 (by omega) (by omega) (by omega)
  have hb1 : (InsBlocks.k.envAt k g st.data).regions[1]? = some (g 30, 8) := rfl
  have hl1 : (InsBlocks.k.envAt k g st.data).load 1 0 8 = BitVec.ofNat 64 (L.getD (q - 1) 0) := by
    refine Coarsen.load_usize hb1 ?_
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h30, ← hget, getD0 (by omega)]
    exact hv (q - 1) (by omega)
  have hLp : L.getD (q - 1) 0 < 2 ^ 64 := by
    have := (hv (q - 1) (by omega)).1
    rwa [← getD0 (by omega), hget] at this
  have hLi : L.getD i 0 < 2 ^ 64 := by rw [← h22]; exact (g 22).isLt
  have hmi := mem_of_outer hdrop hperm (r := i) (by omega)
  have hmp := mem_of_outer hdrop hperm (r := q - 1) (by omega)
  have hl2 : (InsBlocks.k.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 (key (L.getD i 0)) :=
    key_load hpre hA rfl hmi (by show some (g 24, 8) = _; rw [h24, eq_ofNat_of hLi h22])
  have hki := (key_at hpre hA rfl hmi).1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hw : writesWithin wK.S0 [] = true := by decide +kernel
  obtain ⟨hinv', hv'⟩ := leaf_fr (sortPre hpre) (Nat.zero_le S) usizeAt_local hA rfl hm hw (by decide) hinv
    hlenH hv
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e26 : gOf σKJ (InsBlocks.k.envAt k g st.data) 26 = BitVec.ofNat 64 (8 * q) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (g 26) = _
    rw [Coarsen.add64, h26, sub8 (by omega), show 8 * (q + 1) - 8 = 8 * q by omega]
  have e25 : gOf σKJ (InsBlocks.k.envAt k g st.data) 25 = off (BitVec.ofNat 64 (L.getD (q - 1) 0)) 32 := by
    show BinOp.apply .add .W64 ((InsBlocks.k.envAt k g st.data).load 1 0 8) (BitVec.ofNat 64 32) = _
    rw [Coarsen.add64, hl1]
  refine .done _ ⟨_, hA.next (B := j) hm hpc (σ := σKJ) (p := 1) (lim := []) (by decide +kernel)
    (fresh (sortPre hpre) (Nat.zero_le S) (areas_ok hpre) hk
      (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
      (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, q, hIn', hq1, e26, hv',
      ofNat_toNat_of hLp hl1, ?_, ofNat_toNat_of hki hl2⟩, rfl, ?_⟩
  · have hr2 := regions_lt (B := j.toCut) hb
    have : r = 1 := by simp [j] at hr2; omega
    subst this
    have hb' : (some (gOf σKJ (InsBlocks.k.envAt k g st.data) 25, 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    rw [e25, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨by decide, (off (BitVec.ofNat 64 (L.getD (q - 1) 0)) 32, 8), ?_, 0, le_rfl,
      by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
    simp only [areas, List.mem_cons, List.mem_map]
    exact .inr ⟨_, hmp, rfl⟩
  · have h1 := regions_lt (B := j.toCut) hb
    have h2 := regions_lt (B := j.toCut) hb2
    simp [j] at h1 h2
    omega
  · simp only [j, List.mem_singleton] at hq
    subst hq
    show (InsBlocks.k.envAt k g st.data).load 1 0 8 = gOf σKJ (InsBlocks.k.envAt k g st.data) 25 + BitVec.ofInt 64 (-32)
    rw [e25, hl1]
    exact off32_back _
  · show gOf σKJ (InsBlocks.k.envAt k g st.data) 25 = off ((InsBlocks.k.envAt k g st.data).load 1 0 8) 32
    rw [e25, hl1]
  · rw [e26, h26, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- **The inner compare**: `tmp`'s key below `v[h - 1]`'s, the next store; else the insert at `h`. -/
theorem j_step (hp : Placed code k) (hpre : Pre rt S σ ps key m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 ps.length) j (PJ rt σ ps key m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 0 (Out S m0) (Hs m0 ps.length) InsBlocks.i (PI rt σ ps key m0) g' st' ∧
        g' 19 = g 19 ∧ g' 26 = g 26) ∨
      ∃ g', At2 k m0 0 (Out S m0) (Hs m0 ps.length) t (PT rt σ ps key m0) g' st' ∧ g' 19 = g 19) st := by
  obtain ⟨⟨hdf, hinv, h18⟩, i, L, q, hIn, hq1, h26, hv, h27, h25, h31⟩ := hA.p
  obtain ⟨⟨hi1, hin, h19, h20, h21, hlen, hdrop, hperm, hsort⟩, -, hqi, h22, hbig⟩ := hIn
  have hend := slice_end (sortPre hpre)
  have hlenH : (holeAt L q i (L.getD q 0)).length = ps.length := by
    rw [holeAt_length (by omega) (by omega), hlen]
  have hLp : L.getD (q - 1) 0 < 2 ^ 64 := by rw [← h27]; exact (g 27).isLt
  have hmp := mem_of_outer hdrop hperm (r := q - 1) (by omega)
  have hmi := mem_of_outer hdrop hperm (r := i) (by omega)
  have hl1 : (j.envAt k g st.data).load 1 0 8 = BitVec.ofNat 64 (key (L.getD (q - 1) 0)) :=
    key_load hpre hA rfl hmp (by show some (g 25, 8) = _; rw [h25, eq_ofNat_of hLp h27])
  have hkp := (key_at hpre hA rfl hmp).1
  have hki := (key_at hpre hA rfl hmi).1
  have hcond : (SBool.cmp .ult .W64 (.var 31) (.load 1 0 8)).eval (j.envAt k g st.data) =
      decide (key (L.getD i 0) < key (L.getD (q - 1) 0)) := by
    simp only [SBool.eval, Sym.eval, Coarsen.ult64, Coarsen.envAt_vars, h31]
    rw [hl1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkp]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wJ ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below: the store at `q`
    have hw : writesWithin wJ.S0 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr (sortPre hpre) (Nat.zero_le S) usizeAt_local hA rfl hm hw (by decide) hinv
      hlenH hv
    have hl : key (L.getD i 0) < key (L.getD (q - 1) 0) := by
      have := hc.1; dsimp only at this; rw [hcond] at this; simpa using this
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e28 : gOf σJI (j.envAt k g st.data) 28 = reg m0 .rdi + BitVec.ofNat 64 (8 * q) := by
      show BinOp.apply .add .W64 (g 5) (g 26) = _
      rw [Coarsen.add64, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi, h26]
    refine .done _ (.inl ⟨_, hA.next (B := InsBlocks.i) hm hpc (σ := σJI) (p := 1) (lim := []) (by decide +kernel)
      (fresh (sortPre hpre) (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, q, L.getD q 0,
        ⟨⟨hi1, hin, h19, h20, h21, hlen, hdrop, hperm, hsort⟩, hq1, by omega, h22, fun r h1 h2 => by
          rcases Nat.lt_or_eq_of_le h1 with h1 | h1
          · exact hbig r (by omega) h2
          · rw [← h1]; exact hl⟩,
        h26, hv', h27, e28⟩, rfl, rfl⟩)
    · have hr2 := regions_lt (B := InsBlocks.i.toCut) hb
      have : r = 1 := by simp [InsBlocks.i] at hr2; omega
      subst this
      have hb' : (some (gOf σJI (j.envAt k g st.data) 28, 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      rw [e28, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, _, by omega, rfl⟩
    · have h1 := regions_lt (B := InsBlocks.i.toCut) hb
      have h2 := regions_lt (B := InsBlocks.i.toCut) hb2
      simp [InsBlocks.i] at h1 h2
      omega
    · simp only [InsBlocks.i, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g 5) (g 26) = gOf σJI (j.envAt k g st.data) 28 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
  · -- not below: the insert at `q`
    have hw : writesWithin wJ.S1 [] = true := by decide +kernel
    obtain ⟨hinv', hv'⟩ := leaf_fr (sortPre hpre) (Nat.zero_le S) usizeAt_local hA rfl hm hw (by decide) hinv
      hlenH hv
    have hn : ¬key (L.getD i 0) < key (L.getD (q - 1) 0) := by
      have := hc.1; dsimp only at this; rw [hcond] at this; simpa using this
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e29 : gOf σJT (j.envAt k g st.data) 29 = reg m0 .rdi + BitVec.ofNat 64 (8 * q) := by
      show BinOp.apply .add .W64 (g 5) (g 26) = _
      rw [Coarsen.add64, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi, h26]
    refine .done _ (.inr ⟨_, hA.next (B := t) hm hpc (σ := σJT) (p := 1) (lim := []) (by decide +kernel)
      (fresh (sortPre hpre) (Nat.zero_le S) (areas_ok hpre) hk
        (show some (g 17, 8) = _ by rw [base17 hA]) rfl (fun r b n hr hb => ?_)
        (fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv', h18⟩, i, L, q, L.getD q 0,
        ⟨hi1, hin, h19, h20, h21, hlen, hdrop, hperm, hsort⟩, by omega, hv', h22, e29,
        fun _ => by omega, fun r h1 h2 => hbig r (by omega) h2⟩, rfl⟩)
    · have hr2 := regions_lt (B := t.toCut) hb
      have : r = 1 := by simp [t] at hr2; omega
      subst this
      have hb' : (some (gOf σJT (j.envAt k g st.data) 29, 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      rw [e29, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, _, List.mem_cons_self, _, by omega, rfl⟩
    · have h1 := regions_lt (B := t.toCut) hb
      have h2 := regions_lt (B := t.toCut) hb2
      simp [t] at h1 h2
      omega
    · simp only [t, List.mem_singleton] at hq
      subst hq
      show gOf σJT (j.envAt k g st.data) 29 = gOf σJT (j.envAt k g st.data) 29 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

end

end ProverAsm.Bus.X64.Sort.InsBlocks
