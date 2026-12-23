module

public import ProverAsm.Layout.FillJob.Jump.RowStepsKit

/-!
# `JUMP`'s row loop: its head

The edges into the loop's head `cR` (from `c0`, the first row; from `cZ8` and `cM8`, the row after) give its new
regions 10 and 11, row `j`'s chunk header and the row, by their keys (`keysOk`): `enter_cR`. The keys' values
(`eval_keyChunk`, `eval_keyRow`) are `Rows::get`'s addresses of row `32 t + j` (`RowsAt.get`).
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff FrameAt)

@[expose] public section

/-! ## The keys' values -/

/-- An 8-byte load of a `usize`. -/
theorem load8_of_usizeAt [Kraken.Labels] {env : Env} {r o n : Nat}
    (h : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 o) n) : env.load r o 8 = BitVec.ofNat 64 n :=
  load8_of_bytes fun u hu => by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ProverAsm.Bus.X64.bytes_of_usizeAt h u hu

theorem shr14 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 14) = BitVec.ofNat 64 (x.toNat / 2 ^ 14) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext_W64, low_W64, shiftCount, shiftMask, BitVec.toNat_ofNat]
  rw [show (low .W8 (BitVec.ofNat 64 14)).toNat &&& 63 = 14 by decide]
  show (x >>> (14 : Nat)).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

theorem and16383 (x : BitVec 64) :
    BinOp.apply .and .W32 x (BitVec.ofNat 64 16383) = BitVec.ofNat 64 (x.toNat % 2 ^ 14) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 16383 % 2 ^ 64 % 2 ^ 32 = 2 ^ 14 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 14 ∣ 2 ^ 32)]

/-- `3 y` times `8`, as `leaq (y,y,2)` then a scaled index compute it. -/
theorem tri8 (n : Nat) : BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) =
    BitVec.ofNat 64 (24 * n) := by
  simp only [BinOp.apply, ext_W64, low_W64]
  rw [show (24 * n : Nat) = (n + n * 2) * 8 by ring, BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_mul]

theorem keyChunk_eq : keyChunk = .bin .add .W64 (.load 2 8 8) (.bin .mul .W64 (.bin .add .W64 hiS
    (.bin .mul .W64 hiS (.lit 2))) (.lit 8)) := by decide

theorem keyRow_eq : keyRow = .bin .add .W64 (.load 10 8 8) (.bin .mul .W64 (.bin .add .W64 loS
    (.bin .mul .W64 loS (.lit 2))) (.lit 8)) := by decide

/-- **The chunk header's key**: the chunks' buffer plus `24 (i / 2^14)`, `i` the row `27` plus `32 t` (`213`). -/
theorem eval_keyChunk [Kraken.Labels] (env : Env) :
    keyChunk.eval env = env.load 2 8 8 + BitVec.ofNat 64 (24 * ((env.vars 27 + env.vars 213).toNat / 2 ^ 14)) := by
  rw [keyChunk_eq]
  simp only [Sym.eval, hiS, rowS, eval_mkBin, BinOp.apply, ext_W64, low_W64]
  rw [← tri8]
  simp only [BinOp.apply, ext_W64, low_W64, ← shr14]

/-- **The row's key**: the chunk's buffer (region 10's word at `8`) plus `24 (i mod 2^14)`. -/
theorem eval_keyRow [Kraken.Labels] (env : Env) :
    keyRow.eval env = env.load 10 8 8 + BitVec.ofNat 64 (24 * ((env.vars 27 + env.vars 213).toNat % 2 ^ 14)) := by
  rw [keyRow_eq]
  simp only [Sym.eval, loS, rowS, eval_mkBin, BinOp.apply, ext_W64, low_W64]
  rw [← tri8]
  simp only [BinOp.apply, ext_W64, low_W64, ← and16383]


/-- `keyChunk` under `σ`: its value at the ghosts `σ` gives. -/
theorem eval_subst_keyChunk [Kraken.Labels] (σ : List (Nat × Sym)) (E : Env) :
    (subst σ (absLd cR 10 keyChunk)).eval E = keyChunk.eval { E with vars := gOf σ E } := by
  rw [show absLd cR 10 keyChunk = keyChunk by decide, keyChunk_eq]
  rfl

/-- `keyRow` under `σ`, its load of the new region 10 at its address (`absLd`). -/
theorem eval_subst_keyRow [Kraken.Labels] (σ : List (Nat × Sym)) (E : Env) :
    (subst σ (absLd cR 10 keyRow)).eval E = E.load 0 (8 + (gOf σ E 32 - gOf σ E 17).toNat) 8 +
      BitVec.ofNat 64 (24 * ((gOf σ E 27 + gOf σ E 213).toNat % 2 ^ 14)) := by
  rw [show absLd cR 10 keyRow = .bin .add .W64 (.loadx 0 8 (.bin .sub .W64 (.var 32) (.var 17)) 8)
    (.bin .mul .W64 (.bin .add .W64 (.bin .and .W32 (.bin .add .W64 (.var 27) (.var 213)) (.lit 16383))
      (.bin .mul .W64 (.bin .and .W32 (.bin .add .W64 (.var 27) (.var 213)) (.lit 16383)) (.lit 2))) (.lit 8)) by
    decide]
  rw [← tri8]
  simp only [subst, Sym.eval, gOf, sv, BinOp.apply, ext_W64, low_W64, ← and16383]

/-! ## The rows -/

/-- A `Jrow` in memory restricted to `R`: in memory, its 24 bytes `R`'s. -/
theorem JrowAt.of_restrictTo {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64}
    {r : ProverAsm.Model.Witness.Tables.Jrow} (h : JrowAt (restrictTo d R) a r) :
    JrowAt d a r ∧ ∀ u < 24, R (a + BitVec.ofNat 64 u) := by
  obtain ⟨h0, h4, h8, h12, h16, h20⟩ := h
  have hR : ∀ o (v : Nat), U32At (restrictTo d R) (off a o) v → ∀ w < 4, R (a + BitVec.ofNat 64 (o + w)) :=
    fun o v h w hw => by
      have := (WordAt.of_restrictTo h).2 w hw
      rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have h0' : U32At (restrictTo d R) (off a 0) r.pc := by
    rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0
  refine ⟨⟨(WordAt.of_restrictTo h0).1, (WordAt.of_restrictTo h4).1, (WordAt.of_restrictTo h8).1,
    (WordAt.of_restrictTo h12).1, (WordAt.of_restrictTo h16).1, (WordAt.of_restrictTo h20).1⟩, fun u hu => ?_⟩
  have hw : u % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [show u = 4 * (u / 4) + u % 4 by omega]
  have hq : u / 4 < 6 := by omega
  generalize u / 4 = q at hq
  generalize u % 4 = w at hw
  interval_cases q
  · exact hR 0 _ h0' w hw
  · exact hR 4 _ h4 w hw
  · exact hR 8 _ h8 w hw
  · exact hR 12 _ h12 w hw
  · exact hR 16 _ h16 w hw
  · exact hR 20 _ h20 w hw

section
variable [Host] {k : Nat} {J : Job}

/-- **Row `j` of the block** (`Rows::get` of row `i = 32 t + j`): the chunks' buffer `cp` (the word at `8` of the
rows' `Vec`), chunk `i / 2^14`'s 24-byte `Vec` with its buffer `p` at `8`, the row's 24 bytes at entry
`i mod 2^14`, all bytes the claims read, not wrapping. -/
theorem row_at (hJ : Start J) {j : Nat} (hj : j < J.len) :
    J.t * runRows + j < 2 ^ 64 ∧ ∃ cp p : BitVec 64,
      UsizeAt J.m0.dmem (off (off J.y.ta 128) 8) cp.toNat ∧
      NoWrap (off cp (24 * ((J.t * runRows + j) / 2 ^ 14))) 24 ∧
      (∀ u < 24, J.a.reads (off cp (24 * ((J.t * runRows + j) / 2 ^ 14)) + BitVec.ofNat 64 u)) ∧
      UsizeAt J.m0.dmem (off (off cp (24 * ((J.t * runRows + j) / 2 ^ 14))) 8) p.toNat ∧
      NoWrap (off p (24 * ((J.t * runRows + j) % 2 ^ 14))) 24 ∧
      (∀ u < 24, J.a.reads (off p (24 * ((J.t * runRows + j) % 2 ^ 14)) + BitVec.ofNat 64 u)) ∧
      JrowAt J.m0.dmem (off p (24 * ((J.t * runRows + j) % 2 ^ 14))) (J.r j) := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  have hlt : J.t * runRows + j < J.a.trace.jump.size := by
    have := hj; simp only [Job.len, blen] at this; omega
  obtain ⟨-, hsz, cp, nc, ⟨-, -, hcp, -⟩, hr⟩ := rowsAt_reads hpre.2.1
  obtain ⟨-, hnw1, p, len, hv, -, hnw2, hrow⟩ := hr _ hlt
  obtain ⟨-, -, hp, -⟩ := id hv
  obtain ⟨hrow, hrr⟩ := JrowAt.of_restrictTo hrow
  have hrj : J.r j = J.a.trace.jump[J.t * runRows + j] := by
    show Array.getD J.a.trace.jump (J.t * runRows + j) default = _
    unfold Array.getD
    exact dite_eq_left_of_eq_true (eq_true hlt)
  rw [hrj]
  exact ⟨Nat.lt_trans hlt hsz.1, cp, p, (UsizeAt.of_restrictTo hcp).1, hnw1, fun u hu => vec_mem hv hu,
    (UsizeAt.of_restrictTo hp).1, hnw2, hrr, hrow⟩

/-- `32 t`, the block's first row, in the frame's slot `104(%rsp)`: ghost 213 at the start. -/
theorem startG_213 (hJ : Start J) : startG J.y J.m0 213 = BitVec.ofNat 64 (runRows * J.t) := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  simp only [startG, show ¬ 213 < 18 by decide, show 200 ≤ 213 by decide, ↓reduceIte]
  rw [show 8 * (213 - 200) = 104 from rfl, hpre.1.2.2.2.2.2.2.2.1.2]


omit [Host] in
theorem sv_of_keysOk {σ : List (Nat × Sym)} (h : keysOk σ = true) :
    sv σ 32 = subst σ (absLd cR 10 keyChunk) ∧ sv σ 33 = subst σ (absLd cR 10 keyRow) := by
  simp only [keysOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- **Entering the loop's head at row `j`**: a leaf of a cut `A` (the frame, the rows and `TABLES` its regions 0, 2
and 5, its dirty ranges none or `dirtyAll`) at `cR` under `σ`, which gives the row's chunk header and the row by
their keys (`keysOk`); the bytes the claims read the start's before and after the leaf. -/
theorem enter_cR (hJ : Start J) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) (h0 : A.rs[0]? = some (17, frameSize + 8))
    (h2 : A.rs[2]? = some (19, 24)) (h5 : A.rs[5]? = some (22, 56)) (hd : A.dirty = [] ∨ A.dirty = dirtyAll)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + cR.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A cR 10 S dirtyAll = true) (hkp : keepOk σ = true)
    (hkey : keysOk σ = true) (hrd : ∀ p, Rd J p → st.data.dmem.get? p = J.m0.dmem.get? p)
    (hrd' : ∀ p, Rd J p → st'.data.dmem.get? p = J.m0.dmem.get? p) {j : Nat}
    (hC : Common J (gOf σ (A.envAt k g st.data)) st'.data)
    (h27 : gOf σ (A.envAt k g st.data) 27 = BitVec.ofNat 64 j) (hj : j < J.len)
    (h220 : gOf σ (A.envAt k g st.data) 220 = BitVec.ofNat 64 J.len)
    (h225 : gOf σ (A.envAt k g st.data) 225 = BitVec.ofNat 64 J.len)
    (hbuf : J.BufIs st'.data (fwd J.a J.t j)) (h28 : gOf σ (A.envAt k g st.data) 28 = J.accW j) :
    At2 k J.m0 8 J.Out H0 cR (RAt J) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  obtain ⟨hi64, cp, p, hcp, hnw1, hr1, hp, hnw2, hr2, hrow⟩ := row_at hJ hj
  have hkg := hC.2.2
  have e17 : gOf σ (A.envAt k g st.data) 17 = Fragment.fragBase J.m0 :=
    (gOf_keep hkp (by decide)).trans (Fragment.base17 hA)
  have e19 : gOf σ (A.envAt k g st.data) 19 = off J.y.ta 128 := hkg 19 (by decide)
  have e22 : gOf σ (A.envAt k g st.data) 22 = addrOf gPowTablesLabel := hkg 22 (by decide)
  have e213 : gOf σ (A.envAt k g st.data) 213 = BitVec.ofNat 64 (runRows * J.t) :=
    (hkg 213 (by decide)).trans (startG_213 hJ)
  have ei : (gOf σ (A.envAt k g st.data) 27 + gOf σ (A.envAt k g st.data) 213).toNat = J.t * runRows + j := by
    rw [h27, e213, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.add_comm, Nat.mul_comm]
    exact Nat.mod_eq_of_lt hi64
  -- the rows' `Vec`'s buffer word, at `st` and `st'`
  have hcpRd : ∀ u < 8, Rd J (off (off J.y.ta 128) 8 + BitVec.ofNat 64 u) := fun u hu => by
    have := rows_reads hpre.2.1 (i := 8 + u) (by omega)
    exact .inr (by rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] )
  have hpRd : ∀ u < 8, Rd J (off (off cp (24 * ((J.t * runRows + j) / 2 ^ 14))) 8 + BitVec.ofNat 64 u) :=
    fun u hu => .inr (by have := hr1 (8 + u) (by omega); rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add])
  -- the new regions' bases
  have e32 : gOf σ (A.envAt k g st.data) 32 = off cp (24 * ((J.t * runRows + j) / 2 ^ 14)) := by
    show (sv σ 32).eval _ = _
    rw [(sv_of_keysOk hkey).1, eval_subst_keyChunk, eval_keyChunk]
    show (A.envAt k g st.data).load 2 8 8 + _ = _
    rw [load8_of_usizeAt (n := cp.toNat) ?_, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show _ + BitVec.ofNat 64 (24 * ((gOf σ _ 27 + gOf σ _ 213).toNat / 2 ^ 14)) = _
      rw [ei]
    · rw [base_envAt h2, ← gOf_keep hkp (c := A) (kk := k) (g := g) (d := st.data) (show 19 ∈ 17 :: keepG by decide), e19]
      exact usizeAt_agree hcp fun u hu => hrd _ (hcpRd u hu)
  have e33 : gOf σ (A.envAt k g st.data) 33 = off p (24 * ((J.t * runRows + j) % 2 ^ 14)) := by
    show (sv σ 33).eval _ = _
    rw [(sv_of_keysOk hkey).2, eval_subst_keyRow, ei]
    congr 1
    rw [load8_of_usizeAt (n := p.toNat) ?_, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have ha : ∀ a b : BitVec 64, a + BitVec.ofNat 64 (8 + (b - a).toNat) = off b 8 := fun a b => by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (BitVec.ofNat 64 8),
        ← BitVec.add_assoc, BitVec.add_comm a, BitVec.sub_add_cancel]
    rw [base_envAt h0, ← gOf_keep hkp (c := A) (kk := k) (g := g) (d := st.data) (show 17 ∈ 17 :: keepG by decide),
      ha, e32]
    exact usizeAt_agree hp fun u hu => hrd _ (hpRd u hu)
  have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  refine hA.next hm hpc hok ?_ ?_ ?_ (fun a h => .inl ?_) ⟨j, ⟨hC, ?_, hj, h220, h225, hbuf, ?_, ?_⟩, h28⟩
  · -- regions 10 and 11, new
    refine fresh_new ⟨rfl, rfl, rfl, by decide, by decide⟩ (by decide) fun r hr x n hx => ?_
    have hr' : r = 10 ∨ r = 11 := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      have : cR.rs.length = 12 := rfl
      omega
    rcases hr' with rfl | rfl
    · obtain ⟨rfl, rfl⟩ : x = 32 ∧ n = 24 := by
        have : cR.rs[10]? = some (32, 24) := rfl
        rw [this, Option.some.injEq, Prod.mk.injEq] at hx
        exact ⟨hx.1.symm, hx.2.symm⟩
      obtain ⟨hmp, ha0, ha5, hout⟩ := new_reads hJ hk' (n := 24) (by decide) hnw1 fun u hu => .inr (hr1 u hu)
      rw [e17, e22, e32]
      exact ⟨by decide, hmp, hnw1, ha0, ha5, fun _ => hout, fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl⟩ : x = 33 ∧ n = 24 := by
        have : cR.rs[11]? = some (33, 24) := rfl
        rw [this, Option.some.injEq, Prod.mk.injEq] at hx
        exact ⟨hx.1.symm, hx.2.symm⟩
      obtain ⟨hmp, ha0, ha5, hout⟩ := new_reads hJ hk' (n := 24) (by decide) hnw2 fun u hu => .inr (hr2 u hu)
      rw [e17, e22, e33]
      exact ⟨by decide, hmp, hnw2, ha0, ha5, fun _ => hout, fun h => absurd h (by decide)⟩
  · -- the keys
    intro q hq
    simp only [show cR.aliases = [(keyChunk, 10, 0), (keyRow, 11, 0)] from rfl, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    have hb2 : (cR.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 2 = off J.y.ta 128 := by
      rw [base_envAt (show cR.rs[2]? = some (19, 24) from rfl), e19]
    rcases hq with rfl | rfl
    · rw [base_envAt (show cR.rs[10]? = some (32, 24) from rfl), e32, eval_keyChunk]
      show _ + BitVec.ofNat 64 (24 * ((gOf σ _ 27 + gOf σ _ 213).toNat / 2 ^ 14)) = _
      rw [ei, load8_of_usizeAt (n := cp.toNat) (by rw [hb2]; exact usizeAt_agree hcp fun u hu => hrd' _ (hcpRd u hu)),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (BitVec.add_zero _).symm
    · rw [base_envAt (show cR.rs[11]? = some (33, 24) from rfl), e33, eval_keyRow]
      show _ + BitVec.ofNat 64 (24 * ((gOf σ _ 27 + gOf σ _ 213).toNat % 2 ^ 14)) = _
      rw [ei, load8_of_usizeAt (n := p.toNat) (by
          rw [base_envAt (show cR.rs[10]? = some (32, 24) from rfl), e32]
          exact usizeAt_agree hp fun u hu => hrd' _ (hpRd u hu)),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (BitVec.add_zero _).symm
  · -- the row below `32`
    intro q hq
    simp only [show cR.bounds = [(.var 27, 32)] from rfl, List.mem_singleton] at hq
    subst hq
    show (gOf σ _ 27).toNat < 32
    have := blen_le J.a J.t
    simp only [Job.len, runRows] at hj this
    rw [h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · -- the dirty ranges: the frame and `TABLES`, as at `A`
    rcases h with h | h
    · rw [inLim_append] at h
      have h' : InLim (A.envAt k g st.data) dirtyAll a := by
        rcases h with h | h
        · rcases hd with hd | hd
          · rw [hd] at h; obtain ⟨q, hq, -⟩ := h; cases hq
          · rwa [hd] at h
        · exact h
      show InLim _ dirtyAll a
      refine inLim_same (fun q hq => ?_) (inLim_append.mpr (.inl h'))
      simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show (cR.regions _)[0]? = (A.regions g)[0]?
        rw [Cut.regions_get, Cut.regions_get, show cR.rs[0]? = some (17, frameSize + 8) from rfl, h0,
          Option.map_some, Option.map_some, gOf_keep hkp (by decide)]
      · show (cR.regions _)[5]? = (A.regions g)[5]?
        rw [Cut.regions_get, Cut.regions_get, show cR.rs[5]? = some (22, 56) from rfl, h5, Option.map_some,
          Option.map_some, gOf_keep hkp (by decide)]
    · exact h.elim
  · rw [h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := blen_le J.a J.t; simp only [Job.len, runRows] at hj this; omega)]
  · rw [e33]; exact hrow
  · rw [e33]; exact hr2


/-! ## The head's step -/

omit [Host] in
theorem rowCut_cR : RowCut cR := ⟨rfl, rfl, rfl, by decide, by decide⟩
omit [Host] in
theorem rowCut_cO : RowCut cO := ⟨rfl, rfl, rfl, by decide, by decide⟩

omit [Host] in
/-- A word of 4 bytes is below `2^64`. -/
theorem wordOf4_lt (d : DataMem) (a : BitVec 64) : wordOf d a 4 < 2 ^ 64 := by
  unfold wordOf
  have h := fun i => UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 i)).getD 0)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- **The program** (`Vec<Op>`, the closure's copy at `cs`): its buffer `pb` (the word at `cs`), its length at
`cs + 8`, the 16 bytes bytes the claims read, `Op` `i` at `pb + 48 i`. -/
theorem prog_at (hJ : Start J) : ∃ pb : BitVec 64, BitVec.ofNat 64 (wordOf J.m0.dmem J.y.cs 8) = pb ∧
    UsizeAt J.m0.dmem J.y.cs pb.toNat ∧ UsizeAt J.m0.dmem (off J.y.cs 8) J.a.prog.size ∧
    (∀ i < 16, Rd J (J.y.cs + BitVec.ofNat 64 i)) ∧
    ∀ i (h : i < J.a.prog.size), OpAt (restrictTo J.m0.dmem J.a.reads) (off pb (48 * i)) J.a.prog[i] := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  have hinv := hpre.2.1
  obtain ⟨-, -, -, -, ⟨pb, hpb, hsz, hops⟩, -⟩ := FillInv.ctxAt_reads hinv
  have hcp : ∀ i < 16, J.m0.dmem.get? (off J.y.cs i) = J.m0.dmem.get? (off J.y.ctx (56 + i)) :=
    hinv.1.2.2.2.2.2.2.2.2.1.2.2.2.2.1
  obtain ⟨hpb', -⟩ := UsizeAt.of_restrictTo hpb
  obtain ⟨hsz', -⟩ := UsizeAt.of_restrictTo hsz
  have hu : UsizeAt J.m0.dmem J.y.cs pb.toNat := ⟨hpb'.1, fun i hi => by
    have hi8 : i < 8 := by rwa [length_wordBytes8] at hi
    rw [show J.y.cs + BitVec.ofNat 64 i = off J.y.cs i from rfl, hcp i (by omega),
      show off J.y.ctx (56 + i) = off J.y.ctx 56 + BitVec.ofNat 64 i from (off_off _ _ _).symm]
    exact hpb'.2 i hi⟩
  refine ⟨pb, by rw [wordOf_usizeAt hu, BitVec.ofNat_toNat, BitVec.setWidth_eq], hu, ⟨hsz'.1, fun i hi => ?_⟩,
    fun i hi => .inl ⟨(J.y.cs, 16), List.mem_append_left _ (by simp [fillEnvRegions, fillClosureRegions]), ?_⟩,
    hops⟩
  · have hi8 : i < 8 := by rwa [length_wordBytes8] at hi
    rw [off_off, show J.y.cs + BitVec.ofNat 64 (8 + i) = off J.y.cs (8 + i) from rfl, hcp (8 + i) (by omega),
      show off J.y.ctx (56 + (8 + i)) = off J.y.ctx 64 + BitVec.ofNat 64 i by
        rw [off_off, show 56 + (8 + i) = 64 + i by omega]]
    exact hsz'.2 i hi
  · exact inRange_off J.y.cs hi

omit [Host] in
/-- `3 x` shifted by `4`: `48 x`. -/
theorem tri_shl4 (n : Nat) : BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) =
    BitVec.ofNat 64 (48 * n) := by
  simp only [BinOp.apply, ext_W64, low_W64, shiftCount, shiftMask]
  rw [show (low .W8 (BitVec.ofNat 64 4)).toNat &&& 63 = 4 by decide, BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 by decide, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
    ← BitVec.ofNat_mul, show (n + n * 2) * 16 = 48 * n by ring]

omit [Host] in
/-- **The `Op`'s key**: the program's buffer plus `48 pc`. -/
theorem eval_keyOp [Kraken.Labels] {env : Env} {pb : BitVec 64} {pc : Nat} (h3 : env.load 3 0 8 = pb)
    (h11 : env.load 11 0 4 = BitVec.ofNat 64 pc) : keyOp.eval env = pb + BitVec.ofNat 64 (48 * pc) := by
  simp only [keyOp, triS, eval_mkAdd64, eval_mkBin, Sym.eval, h3, h11, tri_shl4]
  simp only [BinOp.apply, ext_W64, low_W64, BitVec.mul_one]

omit [Host] in
theorem eval_dx [Kraken.Labels] {env : Env} {pc : Nat} (h11 : env.load 11 0 4 = BitVec.ofNat 64 pc) :
    (mkBin .shl .W64 (triS (.load 11 0 4)) (.lit 4)).eval env = BitVec.ofNat 64 (48 * pc) := by
  simp only [triS, eval_mkBin, Sym.eval, h11, tri_shl4]

/-- **The head's loads** in an environment whose bytes the claims read are the start's, its region 3 the program's
copy and region 11 row `j`: the program's buffer and length, the row's `pc`. -/
theorem env_loads (hJ : Start J) {env : Env} (hmem : ∀ p, Rd J p → env.mem0.get? p = J.m0.dmem.get? p)
    (hb3 : env.base 3 = J.y.cs) {a : BitVec 64} (hb11 : env.base 11 = a) {j : Nat} (hrow : JrowAt J.m0.dmem a (J.r j))
    (hrr : ∀ u < 24, J.a.reads (a + BitVec.ofNat 64 u)) :
    env.load 3 0 8 = BitVec.ofNat 64 (wordOf J.m0.dmem J.y.cs 8) ∧
      env.load 3 8 8 = BitVec.ofNat 64 J.a.prog.size ∧ env.load 11 0 4 = BitVec.ofNat 64 (J.r j).pc := by
  obtain ⟨pb, hpb, hu, hsz, hrd, -⟩ := prog_at hJ
  refine ⟨(load8_of_usizeAt (n := pb.toNat) ?_).trans (by rw [← hpb, BitVec.ofNat_toNat, BitVec.setWidth_eq]),
    load8_of_usizeAt ?_, LibcWitness.load4_of_wordAt ?_⟩
  · rw [hb3, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact usizeAt_agree hu fun i hi => hmem _ (hrd i (by omega))
  · rw [hb3]
    exact usizeAt_agree hsz fun i hi => by
      rw [off_off]; exact hmem _ (hrd (8 + i) (by omega))
  · rw [hb11, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact wordAt_agree hrow.1 fun i hi => hmem _ (.inr (hrr i (by omega)))

omit [Host] in
theorem al_cR : cR.S.aliases.lookup keyRow = some (11, 0) := by decide

/-- **`cR`'s step**: past the row's chunk, entry and `pc` checks (else `panic_bounds_check`), to `cO`. -/
theorem step_cR (hp : Placed code k) (hJ : Start J) : StepOk k J 1 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cR (RAt J) g st at hA
  obtain ⟨j, hB, h28⟩ := hA.p
  have h22 : g 22 = addrOf gPowTablesLabel := hB.1.2.2 22 (by decide)
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h20 : g 20 = J.y.cs := hB.1.2.2 20 (by decide)
  obtain ⟨pb, hpb, -, hsz, -, hops⟩ := prog_at hJ
  have hpc64 : (J.r j).pc < 2 ^ 64 := hB.2.2.2.2.2.2.1.1.2 ▸ wordOf4_lt _ _
  obtain ⟨h3, h3s, h11⟩ := env_loads hJ (env := cR.envAt k g st.data) (fun p h => reads_same hJ rowCut_cR hA h22 h)
    (by rw [base_envAt (show cR.rs[3]? = some (20, 16) from rfl), h20])
    (base_envAt (show cR.rs[11]? = some (33, 24) from rfl) k g st.data) hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2
  rw [hpb] at h3
  have hrsp := rsp_wR
  simp only [Bool.and_eq_true, beq_iff_eq] at hrsp
  refine hA.walk hp wR ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl => ?_, fun st' hl => ?_,
    fun st' hl => ?_, fun st' hl => ?_, trivial⟩
  · exact (stop_leaf hp hA rfl hl.1 hrsp.1.1 (.inl rfl) hl.2.2).mono fun _ h => .inl (.inr h)
  · exact (stop_leaf hp hA rfl hl.1 hrsp.1.2 (.inl rfl) hl.2.2).mono fun _ h => .inl (.inr h)
  · exact (stop_leaf hp hA rfl hl.1 hrsp.2 (.inl rfl) hl.2.2).mono fun _ h => .inl (.inr h)
  obtain ⟨hm, ⟨hc1, -⟩, hpc⟩ := hl
  -- the row's `pc` below the program's length
  have hlt : (J.r j).pc < J.a.prog.size := by
    simp only [SBool.eval, Sym.eval, h3s, h11, CmpOp.apply, low_W64, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      ne_eq] at hc1
    obtain ⟨h1, h2⟩ := hc1
    rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz.1, Nat.mod_eq_of_lt hpc64,
      decide_eq_false_iff_not] at h1
    rcases Nat.lt_or_ge (J.r j).pc J.a.prog.size with h | h
    · exact h
    · exact absurd (by rw [show J.a.prog.size = (J.r j).pc by omega]) h2
  obtain ⟨hmap, hnw, -⟩ := hops _ hlt
  set E := cR.envAt k g st.data
  set σ := mkσ edgeCap [] cR cO wR.S3
  have hkp : keepOk σ = true := keepOk_of kp_cR_cO (by decide)
  have ek := fun x (hx : x ∈ [27, 28, 32, 33, 220, 225] ++ 17 :: keepG) =>
    gOf_svKeep kp_cR_cO hx (c := cR) (kk := k) (g := g) (d := st.data)
  have hkey : keyOp.eval E = pb + BitVec.ofNat 64 (48 * (J.r j).pc) := eval_keyOp h3 h11
  have e34 : gOf σ E 34 = pb + BitVec.ofNat 64 (48 * (J.r j).pc) :=
    (gOf_svIs sv_cR_cO (x := 34) (e := keyOp) (by decide)).trans hkey
  have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hwf := writesWithin_widen wb_cR_cO le_rfl (show bufOff + 8 ≤ frameSize + 8 by decide)
  have hrd : ∀ u < 48, Rd J (pb + BitVec.ofNat 64 (48 * (J.r j).pc) + BitVec.ofNat 64 u) := fun u hu =>
    .inr (mem_of_restrictTo (hmap u hu))
  have hB' := rowBase_leaf hJ rowCut_cR hA hm wb_cR_cO hkp (svKeep_of kp_cR_cO (by decide)) hB
  -- the loads at `cO`
  have e20 : gOf σ E 20 = J.y.cs := (ek 20 (by decide)).trans h20
  obtain ⟨h3', -, h11'⟩ := env_loads hJ (env := cO.envAt k (gOf σ E) st'.data)
    (fun p h => rd_leaf hJ rowCut_cR hA hm hwf h22 h)
    (by rw [base_envAt (show cO.rs[3]? = some (20, 16) from rfl), e20])
    (base_envAt (show cO.rs[11]? = some (33, 24) from rfl) k _ st'.data) hB'.2.2.2.2.2.2.1 hB'.2.2.2.2.2.2.2
  rw [hpb] at h3'
  have hb12 : (cO.envAt k (gOf σ E) st'.data).base 12 = gOf σ E 34 :=
    base_envAt (show cO.rs[12]? = some (34, 48) from rfl) k _ st'.data
  refine .done _ (.inr ⟨56, gOf σ E, ?_, mu_lt_row (n := 1) (by decide) (.inl (by decide)) (by decide)
    (.inr rfl) (ek 27 (by decide)) (by decide) (by decide)⟩)
  refine row_next rowCut_cR rowCut_cO hA hm hpc edge_cR_cO_3 hkp ?_ ?_ ?_
    ⟨j, hB', by rw [ek 28 (by decide)]; exact h28, hlt, by rw [e34, ← hpb]; rfl⟩
  · refine fresh_new rowCut_cO (by decide) fun r hr x n hx => ?_
    have hr12 : r = 12 := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      have : cO.rs.length = 13 := rfl
      omega
    subst hr12
    obtain ⟨rfl, rfl⟩ : x = 34 ∧ n = 48 := by
      have : cO.rs[12]? = some (34, 48) := rfl
      rw [this, Option.some.injEq, Prod.mk.injEq] at hx
      exact ⟨hx.1.symm, hx.2.symm⟩
    obtain ⟨hmp, ha0, ha5, hout⟩ := new_reads hJ hk' (n := 48) (by decide) hnw hrd
    rw [(gOf_keep hkp (by decide)).trans h17, (gOf_keep hkp (by decide)).trans h22, e34]
    exact ⟨by decide, hmp, hnw, ha0, ha5, fun _ => hout, fun h => absurd h (by decide)⟩
  · intro q hq
    simp only [show cO.aliases = [(keyOp, 12, 0), (.var 100, 12, 0), (mkAdd64 (.var 101) (.var 102), 12, 0),
      (.var 106, 11, 0)] from rfl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact alias_new (show cO.rs[12]? = some (34, 48) from rfl) (by rw [eval_keyOp h3' h11', e34])
    · exact alias_new (show cO.rs[12]? = some (34, 48) from rfl)
        (by rw [eval_var_envAt, gOf_svIs sv_cR_cO (x := 100) (e := keyOp) (by decide), hkey, e34])
    · refine alias_new (show cO.rs[12]? = some (34, 48) from rfl) ?_
      rw [eval_mkAdd64, eval_var_envAt, eval_var_envAt, gOf_svIs sv_cR_cO (x := 101) (e := .load 3 0 8) (by decide),
        gOf_svIs sv_cR_cO (x := 102) (e := mkBin .shl .W64 (triS (.load 11 0 4)) (.lit 4)) (by decide),
        e34, eval_dx h11]
      exact congrArg (· + _) h3
    · refine alias_new (show cO.rs[11]? = some (33, 24) from rfl) ?_
      rw [eval_var_envAt, gOf_svIs sv_cR_cO (x := 106) (e := keyRow) (by decide), hA.m.aliases _ _ _ al_cR,
        ek 33 (by decide), base_envAt (show cR.rs[11]? = some (33, 24) from rfl)]
      exact BitVec.add_zero _
  · intro q hq
    simp only [show cO.bounds = [(.var 27, 32)] from rfl, List.mem_singleton] at hq
    subst hq
    show (gOf σ E 27).toNat < 32
    rw [ek 27 (by decide)]
    exact hA.m.bounds (.var 27) 32 (List.mem_singleton_self _)

end

end

end ProverAsm.Layout.FillJob.Jump
