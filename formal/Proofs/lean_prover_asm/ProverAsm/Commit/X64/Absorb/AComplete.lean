module

public import ProverAsm.Commit.X64.Absorb.AU
public import ProverAsm.Model.Merkle.Complete.Finish
public import ProverAsm.Commit.X64.Keep.Reanchor

/-!
# `MerkleBuilder::absorb`: `complete`'s entry state

The `Stage` the entry's flags give for the block's size (`stage_of_flags`), and an uncut tree's block on it:
`complete` of the hashed block keeps every written node and is safe (`uncut_complete`). What `absorb`'s run asks
of the model in place of the flags is `HashedOk`: `complete` of the block's hashed builder (`hashedSt`, which the
model's `absorb` completes: `absorb_hashed`) keeps every written node and is safe, which the flags' `Stage` gives
(`hashedOk_of_stage`). The nodes and the
counters were data memory at the entry (`xn_mapped`), each region a byte at least (`xn_pos`); the flags, the
entry's or fresh ones, are apart from every region of data memory none of the runtime's (`flags_apart`).
From these, `complete`'s entry state at a call of `absorb` (`completePre`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverAsm.Bus.X64 (bytes_of_usizeAt)
open ProverAsm.Statement (TablesAt TableAt BufAt tableRegions stackOf ApartTables)
open LeanVM.Parameters LeanVM.Semantics

set_option Elab.async false

@[expose] public section

/-- Two ranges of a byte at least with no byte in common are apart. -/
theorem apart_of_bytes {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h : ∀ i < n, ∀ j < n2, b + BitVec.ofNat 64 i ≠ b2 + BitVec.ofNat 64 j) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hc
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, he⟩ := addr_of_range h3 h4
  exact h i hi j hj he

/-- **The `Stage` the flags give** for blocks of `2^c` leaves: none done and no count without flags, else
`FlagsAt`'s, when there are `N >> c` flags. -/
theorem stage_of_flags {d : DataMem} {st : Builder} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
    (hF : FlagsAt d st fp done) {K c : Nat} (hK : st.numLeaves = 2 ^ K) (hK62 : K ≤ 62) (hcK : c ≤ K)
    (hcut : st.cut ≤ c) (hl0 : 0 < st.lanes) (hl : st.lanes ≤ 512)
    (h24 : ∀ f, fp = some f → f.2 = st.numLeaves >>> c) :
    Builder.Stage st.numLeaves st.lanes 64 st.cut (2 ^ (c - st.cut)) done st := by
  obtain ⟨-, hF⟩ := hF
  rcases fp with _ | ⟨f, n⟩
  · obtain ⟨hd, hu⟩ := hF
    obtain rfl : done = fun _ => false := funext hd
    exact Builder.stage_none hK hl0 hl hu (by omega) (by omega)
  · obtain ⟨b, hnb, -, -, -, hS⟩ := hF
    have hn : n = 2 ^ (K - c) := by
      have := h24 _ rfl
      dsimp only at this
      rw [this, hK, Nat.shiftRight_eq_div_pow, Nat.pow_div hcK (by decide)]
    have hb : b = c := by
      rw [hn, hK, ← Nat.pow_add] at hnb
      have := Nat.pow_right_injective (le_refl 2) hnb
      omega
    rw [← hb]; exact hS

/-- **An uncut tree's block**: block `g` of `2^c` leaves, not done, hashed into the `Stage` of the blocks;
`complete` of it keeps every written node and is safe. -/
theorem uncut_complete {st : Builder} {done : Nat → Bool} {K c g : Nat} (hK : st.numLeaves = 2 ^ K)
    (hl0 : 0 < st.lanes) (hl : st.lanes ≤ 512) (hcK : c ≤ K)
    (hS : Builder.Stage st.numLeaves st.lanes 64 0 (2 ^ c) done st) (hg : done g = false) (hgK : g < 2 ^ (K - c))
    {rows : List (List UInt8)} (hrows : rows.length = 2 ^ c) :
    Builder.Grows (st.hashLeaves keccakF1600 (g * 2 ^ c) rows)
        (Builder.complete keccakF1600 64 (st.hashLeaves keccakF1600 (g * 2 ^ c) rows) 0 (g * 2 ^ c) (2 ^ c)) ∧
      Builder.CompleteOk keccakF1600 64 (st.hashLeaves keccakF1600 (g * 2 ^ c) rows) 0 (g * 2 ^ c) (2 ^ c) := by
  obtain ⟨hh1, hh2⟩ := Builder.hashLeaves_written (π := keccakF1600) st (g * 2 ^ c) rows
  rw [hrows] at hh2
  have hS1 := Builder.Stage.mono hS hh1 fun j _ _ => by rw [Builder.hashLeaves_units]
  have := Builder.complete_stage (π := keccakF1600) hK hl0 hl 64 0 c done _ g (by simp) (by simp) (by omega)
    hS1 hg (by simpa using hgK) (fun i h1 h2 => hh2 i h1 (by rwa [Nat.succ_mul] at h2))
  exact ⟨this.1, this.2.2⟩

/-- **The block's hashed builder**, which `absorb` completes (`absorb_hashed`): the block's leaves hashed, and in a
cut tree each chunk of `min n SCRATCH_LEAVES` leaves climbed to the cut. -/
def hashedSt (st : Builder) (first : Nat) (xs : List K) : Builder :=
  let rows := rowsOf st.leaves.rowBytes xs
  if st.cut = 0 then st.hashLeaves keccakF1600 first rows
  else (List.range (rows.length / min rows.length scratchLeaves)).foldl
    (Builder.scratchStep keccakF1600 first (min rows.length scratchLeaves)) (st.hashLeaves keccakF1600 first rows)

/-- **`absorb`'s `complete` of the block is safe**: from the block's hashed builder, `complete(cut, first >> cut,
n >> cut)` keeps every written node (`Grows`) and is safe (`CompleteOk`). What `absorb`'s run asks of the model in
place of the flags' `Stage`: a concurrent dispatch's representation gives it (`MerkleInst.groupOk_of_rep` of the
claim's task at its climb), a sequential call's flags through `stage_of_flags` (`hashedOk_of_stage`). -/
def HashedOk (st : Builder) (first : Nat) (xs : List K) : Prop :=
  let n := (rowsOf st.leaves.rowBytes xs).length
  Builder.Grows (hashedSt st first xs)
      (Builder.complete keccakF1600 64 (hashedSt st first xs) st.cut (first >>> st.cut) (n >>> st.cut)) ∧
    Builder.CompleteOk keccakF1600 64 (hashedSt st first xs) st.cut (first >>> st.cut) (n >>> st.cut)

/-- **The model's `absorb` is `complete` of the block's hashed builder** (`Builder.absorb_eq`). -/
theorem absorb_hashed (st : Builder) (first : Nat) (xs : List K) :
    st.absorb keccakF1600 first (rowsOf st.leaves.rowBytes xs) =
      Builder.complete keccakF1600 64 (hashedSt st first xs) st.cut (first >>> st.cut)
        ((rowsOf st.leaves.rowBytes xs).length >>> st.cut) := by
  rw [Builder.absorb_eq]
  unfold hashedSt
  split
  · rename_i hc0
    simp only [hc0, Nat.shiftRight_zero]
  · rfl

/-- **`HashedOk` from the flags' `Stage`**: block `k` of `2^b` leaves, not absorbed yet, from the `Stage` of the
blocks (`absorb_cut`, `uncut_complete`). -/
theorem hashedOk_of_stage {st : Builder} {done : Nat → Bool} {h b k : Nat} {xs : List K}
    (hK : st.numLeaves = 2 ^ h) (hl0 : 0 < st.lanes) (hl : st.lanes ≤ 512) (hcb : st.cut ≤ b) (hc8 : st.cut ≤ 8)
    (hbK : b ≤ h) (hrows : (rowsOf st.leaves.rowBytes xs).length = 2 ^ b)
    (hS : Builder.Stage st.numLeaves st.lanes 64 st.cut (2 ^ (b - st.cut)) done st) (hk : done k = false)
    (hkr : k < 2 ^ (h - b)) : HashedOk st (k * 2 ^ b) xs := by
  unfold HashedOk hashedSt
  dsimp only
  rw [hrows]
  split
  · rename_i hc0
    rw [hc0, Nat.sub_zero] at hS
    simp only [hc0, Nat.shiftRight_zero]
    exact uncut_complete hK hl0 hl hbK hS hk hkr hrows
  · rw [Builder.min_scratch, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Builder.two_pow_mul_div hcb,
      Nat.pow_div hcb (by decide)]
    obtain ⟨-, h2, -, h4⟩ := Builder.absorb_cut (π := keccakF1600) hK hl0 hl rfl rfl rfl hcb hc8 hbK hrows hS hk hkr
    exact ⟨h2, h4⟩

/-- The builder's regions with flags: its regions without, then the flags. -/
theorem builderRegions_some (p np up : BitVec 64) (ups : List (BitVec 64)) (fl : BitVec 64 × Nat) (st : Builder) :
    builderRegions p np up ups (some fl) st = builderRegions p np up ups none st ++ [fl] := by
  simp [builderRegions]

/-- The builder's regions see the model only through its leaves' count and its cut. -/
theorem builderRegions_congr (p np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat))
    {st st' : Builder} (hN : st'.numLeaves = st.numLeaves) (hc : st'.cut = st.cut) :
    builderRegions p np up ups fp st' = builderRegions p np up ups fp st := by
  simp only [builderRegions, unitCount, Builder.width, hN, hc]

/-- **The block's numbers**: `n = 2^c` leaves at `first`, a multiple of `n`, inside `2^K` leaves: `c ≤ K`, and
`first` is block `first >> c`, below the `2^(K - c)` blocks. -/
theorem block_facts {st : Builder} {first : Nat} {g : Nat → BitVec 64} (hbl : Block st first g) {K : Nat}
    (hK : st.numLeaves = 2 ^ K) {c : Nat} (hc : (g 25).toNat = c) :
    c ≤ K ∧ first = (first >>> c) * 2 ^ c ∧ first >>> c < 2 ^ (K - c) := by
  obtain ⟨hpow, -, hal, hfn, -⟩ := hbl
  rw [hc] at hpow
  have hcK : c ≤ K := by
    have : 2 ^ c ≤ 2 ^ K := by rw [← hpow, ← hK]; omega
    exact (Nat.pow_le_pow_iff_right (by decide)).mp this
  have hfirst : first = (first >>> c) * 2 ^ c := by
    rw [Nat.shiftRight_eq_div_pow]; rw [hpow] at hal
    exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hal)).symm
  refine ⟨hcK, hfirst, ?_⟩
  have h1 : (first >>> c + 1) * 2 ^ c ≤ 2 ^ (K - c) * 2 ^ c := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hcK, ← hK, Nat.succ_mul, ← hfirst, ← hpow]; exact hfn
  have := Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos c)
  omega

/-- A cut tree's block holds a leaf group at least: the cut is at most the block's `log2 n`. -/
theorem cut_le_block {st : Builder} {xs : List K} {first : Nat} {g : Nat → BitVec 64} (hsh : Shape st xs g)
    (hbl : Block st first g) : st.cut ≤ (g 25).toNat := by
  by_cases h0 : st.cut = 0
  · omega
  · have hpos := (hsh.2.2.2.2.2 h0).1
    rw [hbl.1, Nat.shiftRight_eq_div_pow] at hpos
    refine Nat.le_of_not_lt fun hlt => ?_
    rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)] at hpos
    exact Nat.lt_irrefl _ hpos

section
variable [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

omit [Kraken.Labels] in
/-- A region of the builder without flags is one of the entry's. -/
theorem mem_aRs_none {r : BitVec 64 × Nat} (hr : r ∈ builderRegions (reg m0 .rdi) np up ups none st) :
    r ∈ aRs m0 st np up ups fp xs := by
  refine List.mem_cons_of_mem _ ?_
  rw [show builderRegions (reg m0 .rdi) np up ups fp st = builderRegions (reg m0 .rdi) np up ups none st ++ fp.toList
    by simp [builderRegions]]
  exact List.mem_append_left _ hr

/-- **A byte of the nodes or the counters was data memory at the entry**: the nodes' buffer is mapped, and
the counters are `usize`s. -/
theorem xn_mapped (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {a : BitVec 64}
    (ha : Xn m0 st np up ups a) : (m0.dmem.get? a).isSome := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hmapN, -, -, -, -, hcs, -⟩ := apre_b h
  obtain ⟨r, hr, hin⟩ := ha
  have hnr := (aRs_off h (mem_aRs_of_tail (xs := xs) (mem_tail_of_none (fp := fp) hr))).1.1
  obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hnr).mp hin).1 ((inRange_iff hnr).mp hin).2
  have hu : ∀ {b : BitVec 64} {o v : Nat}, UsizeAt m0.dmem (off b o) v → ∀ t < 8,
      (m0.dmem.get? (b + BitVec.ofNat 64 (o + t))).isSome := fun hu t ht => by
    rw [← addr_add, bytes_of_usizeAt hu t ht]; rfl
  simp only [builderRegions, List.tail_cons, Option.toList_none, List.append_nil, List.mem_cons,
    List.mem_map, List.mem_range] at hr
  rcases hr with rfl | rfl | ⟨j, hj, rfl⟩
  · exact hmapN i hi
  · obtain ⟨c0, c8, -⟩ := hcs (i / 16) (by dsimp only at hi; omega)
    rcases Nat.lt_or_ge (i % 16) 8 with h8 | h8
    · have := hu c0 (i % 16) h8
      rwa [show 16 * (i / 16) + i % 16 = i by omega] at this
    · have := hu c8 (i % 16 - 8) (by omega)
      rwa [show 16 * (i / 16) + 8 + (i % 16 - 8) = i by omega] at this
  · obtain ⟨-, -, cu⟩ := hcs j hj
    have := hu (cu (i / 8) (by dsimp only at hi; omega)) (i % 8) (Nat.mod_lt _ (by decide))
    rw [show 8 * (i / 8) + i % 8 = i by omega] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using this

/-- Each region of the nodes and the counters is a byte at least. -/
theorem xn_pos (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {r : BitVec 64 × Nat}
    (hr : r ∈ (builderRegions (reg m0 .rdi) np up ups none st).tail) : 0 < r.2 := by
  obtain ⟨-, ⟨K, hK, -⟩, hcut, -, -, -, -, -, -, -, -, -, -, -, -, hlen, -⟩ := apre_b h
  rw [hK, Nat.log2_two_pow] at hcut hlen
  simp only [builderRegions, List.tail_cons, Option.toList_none, List.append_nil, List.mem_cons,
    List.mem_map, List.mem_range] at hr
  rcases hr with rfl | rfl | ⟨j, hj, rfl⟩
  · have : 2 ≤ (2 * st.numLeaves) >>> st.cut := by
      rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.two_pow_pos _), hK]
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hcut
      omega
    dsimp only; omega
  · dsimp only; omega
  · have : 1 ≤ st.width j := by
      rw [Builder.width, hK, Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
      exact Nat.one_mul _ ▸ Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only
    unfold unitCount
    rw [show unitNodes = 1024 from rfl]
    omega

omit [Kraken.Labels] in
/-- **The flags are apart from a range** of data memory none of the runtime's, of a byte at least: the
entry's flags by the entry state, fresh ones because each was the runtime's or not data memory. -/
theorem flags_apart {σ : RtState} {d : MachineData} {fl : BitVec 64 × Nat}
    (hnone : fp = none → Fresh S σ0 σ m0 d fl.1 fl.2) (hsome : ∀ f, fp = some f → fl = f) (hpos : 0 < fl.2)
    {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hb : ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i))
    (hreg : ∀ f, fp = some f → Apart f.1 f.2 b n) : Apart fl.1 fl.2 b n := by
  rcases hfp : fp with _ | f
  · refine apart_of_bytes hpos hn fun i hi j hj he => ?_
    obtain ⟨hm, ho⟩ := hb j hj
    rcases ((hnone hfp).1.2.2 i hi).1 with h0 | h0 | h0
    · exact ho (he ▸ h0)
    · have h1 := Option.isNone_iff_eq_none.mp h0
      rw [he] at h1; rw [h1] at hm; cases hm
    · exact h0
  · rw [hsome f hfp]; exact hreg f hfp

/-- **A byte of a node's slot is one of the nodes'**, for a model with the entry's leaves' count and cut. -/
theorem slot_xn (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {st1 : Builder}
    (hN : st1.numLeaves = st.numLeaves) (hc : st1.cut = st.cut) {j i t : Nat} (hcj : st1.cut ≤ j)
    (hjl : j ≤ Nat.log2 st1.numLeaves) (hi : i < st1.width j) (ht : t < 32) :
    Xn m0 st np up ups (off np (32 * (flatStart st1.numLeaves j - flatStart st1.numLeaves st1.cut + i)) +
      BitVec.ofNat 64 t) := by
  obtain ⟨-, ⟨K, hK, -⟩, -, -, -, -, -, -, -, -, hnwN, -⟩ := apre_b h
  simp only [Builder.width, hN, hc] at hcj hjl hi ⊢
  have hjK : j ≤ K := by rw [hK, Nat.log2_two_pow] at hjl; exact hjl
  have hsl := slot_lt (k := K) (c := st.cut) hcj hjK (by rw [← hK]; exact hi)
  rw [← hK] at hsl
  unfold NoWrap at hnwN
  refine ⟨(np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)), by simp [builderRegions], ?_⟩
  simp only [off]
  rw [addr_add]
  exact Runtime.inRange_add (by omega)

/-- **The bytes `absorb` and `complete` may write are the nodes' and the counters'**, for a model with the
entry's leaves' count and cut. -/
theorem builderWrites_xn (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {st1 : Builder}
    (hN : st1.numLeaves = st.numLeaves) (hc : st1.cut = st.cut) {a : BitVec 64}
    (hw : BuilderWrites (reg m0 .rdi) np up ups st1 a) : Xn m0 st np up ups a := by
  rcases hw with ⟨j, i, hcj, hjl, hi, -, hin⟩ | ⟨r, hr, hin⟩
  · have he : a = off np (32 * (flatStart st1.numLeaves j - flatStart st1.numLeaves st1.cut + i)) +
        BitVec.ofNat 64 (a - off np (32 * (flatStart st1.numLeaves j - flatStart st1.numLeaves st1.cut + i))).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [he]
    exact slot_xn h hN hc hcj hjl hi hin
  · rw [builderRegions_congr _ _ _ _ _ hN hc] at hr
    exact ⟨r, List.mem_of_mem_tail hr, hin⟩

omit [Kraken.Labels] in
/-- **The bytes a model may write grow with its nodes**, for a model with the same leaves' count and cut. -/
theorem builderWrites_mono {p : BitVec 64} {s s' : Builder} (hg : Builder.Grows s s')
    (hN : s'.numLeaves = s.numLeaves) (hc : s'.cut = s.cut) {a : BitVec 64}
    (hw : BuilderWrites p np up ups s a) : BuilderWrites p np up ups s' a := by
  rcases hw with ⟨j, i, hcj, hjl, hi, hs, hin⟩ | hr
  · refine .inl ⟨j, i, hc ▸ hcj, hN ▸ hjl, ?_, hg j i hs, by rw [hN, hc]; exact hin⟩
    simp only [Builder.width, hN] at hi ⊢; exact hi
  · exact .inr (by rw [builderRegions_congr _ _ _ _ _ hN hc]; exact hr)

/-- **The builder across a change of memory on the stack only**, its model the entry's but its nodes and
counters, the flags `fl` in its `OnceLock`. -/
theorem builderAt_of_same (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {st1 : Builder}
    (hN : st1.numLeaves = st.numLeaves) (hc : st1.cut = st.cut) {d d' : DataMem} {fl : BitVec 64 × Nat}
    (hB : BuilderAt d (reg m0 .rdi) lanes st1 np up ups (some fl))
    (hol : OnceLockAt d (off (reg m0 .rdi) 288) (some fl)) (hs : SameOutside d d' (scratchRet m0 S))
    (hk : Kept d d') : BuilderAt d' (reg m0 .rdi) lanes st1 np up ups (some fl) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnodes, -⟩ := id hB
  refine builderAt_transport hB rfl rfl rfl rfl rfl (fun i hi _ => hs _ (p_mine h hi).2.2.1)
    (fun a ha _ => hs a (xa_off h (xn_xa (by
      rw [builderRegions_congr _ _ _ _ _ hN hc] at ha
      obtain ⟨r, hr, hin⟩ := ha
      exact ⟨r, List.mem_of_mem_tail hr, hin⟩)))) hk (fun j i v hcj hjl hiw hv t ht => ?_)
    (onceLockAt_of_agree hol (fun i hi => hs _ (by
      simp only [off]; rw [addr_add]; exact (p_mine h (show 288 + i < 328 by omega)).2.2.1)) hk)
  rw [hs _ (xa_off h (xn_xa (slot_xn h hN hc hcj hjl hiw (by rwa [length_digestBytes] at ht))))]
  exact hnodes j i v hcj hjl hiw hv t ht

omit [Kraken.Labels] in
/-- The flags an initialized `OnceLock` holds are its. -/
theorem onceLockAt_some_unique {d : DataMem} {q : BitVec 64} {f f' : BitVec 64 × Nat}
    (h : OnceLockAt d q (some f)) (h' : OnceLockAt d q (some f')) : f = f' := by
  obtain ⟨f1, n1⟩ := f
  obtain ⟨f2, n2⟩ := f'
  obtain ⟨-, a1, b1, -⟩ := h
  obtain ⟨-, a2, b2, -⟩ := h'
  rw [BitVec.eq_of_toNat_eq (usizeAt_unique a1 a2), usizeAt_unique b1 b2]

omit [Kraken.Labels] in
/-- The entry's flags are one of its regions. -/
theorem mem_aRs_flags {f : BitVec 64 × Nat} (hf : fp = some f) : f ∈ aRs m0 st np up ups fp xs := by
  subst hf; simp [aRs, builderRegions]

omit [Kraken.Labels] in
set_option maxRecDepth 20000 in
/-- The tables `absorb` reads are a byte at least each. -/
theorem absorbTables_pos : ∀ t ∈ absorbTables, 0 < t.2.length := by decide

/-- **`complete`'s entry state but its arguments** at a call of `absorb` (`CompletePre` without the registers'
arguments and their facts): the builder of `st1` (the entry's model but its nodes and counters) with the flags
`fl` (the entry's, or fresh ones); the tables and `memcpy`'s GOT slot in place, read as at the entry. -/
theorem completePreC (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {Sc : Nat}
    (hSc : Sc + fsz ≤ S) {d1 : MachineData} (hdf : d1.df = false) (hk : Kept m0.dmem d1.dmem)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    (hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      d1.dmem.get? a = m0.dmem.get? a)
    {st1 : Builder} (hN : st1.numLeaves = st.numLeaves) (hc : st1.cut = st.cut)
    {fl : BitVec 64 × Nat} (hB : BuilderAt d1.dmem (reg m0 .rdi) lanes st1 np up ups (some fl))
    {σ : RtState} {d : MachineData} (hnone : fp = none → Fresh S σ0 σ m0 d fl.1 fl.2)
    (hsome : ∀ f, fp = some f → fl = f) (hpos : 0 < fl.2) (hrdi : reg d1 .rdi = reg m0 .rdi) :
    StackOk d1 Sc ∧ d1.df = false ∧ BuilderAt d1.dmem (reg d1 .rdi) lanes st1 np up ups (some fl) ∧
      Mapped d1.dmem (reg d1 .rdi) builderBytes ∧ NodesBound st1 ∧
      (∀ r ∈ builderRegions (reg d1 .rdi) np up ups (some fl) st1, OffStack d1 Sc r.1 r.2) ∧
      (builderRegions (reg d1 .rdi) np up ups (some fl) st1).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
      ProverAsm.Statement.TablesAt d1 Sc absorbTables ∧
      (∀ r ∈ builderRegions (reg d1 .rdi) np up ups (some fl) st1,
        ProverAsm.Statement.ApartTables r.1 r.2 absorbTables) ∧
      GotAt d1 Sc (builderRegions (reg d1 .rdi) np up ups (some fl) st1) ["memcpy"] := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hr1 : (rspOf d1).toNat = (rspOf m0).toNat - fsz := by rw [hrsp]; exact toNat_sub_ofNat (by omega)
  have hd1 : (rspOf d1 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - fsz - Sc := by
    rw [toNat_sub_ofNat (by omega), hr1]
  have hst0 : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := toNat_sub_ofNat hS0
  have hPmem : (reg m0 .rdi, builderBytes) ∈ aRs m0 st np up ups fp xs := by simp [aRs, builderRegions]
  have hBT : ∀ t ∈ absorbTables, ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions absorbTables :=
    fun t ht => List.mem_map.mpr ⟨t, ht, rfl⟩
  have hpwT := (List.pairwise_append.mp (apre_regions h).2).2.2
  -- the flags, off the stack
  have hfnw : NoWrap fl.1 fl.2 ∧ ∀ i < fl.2, ¬scratchRet m0 S (fl.1 + BitVec.ofNat 64 i) := by
    rcases hfp : fp with _ | f0
    · obtain ⟨⟨-, hnw, hb⟩, -⟩ := hnone hfp
      exact ⟨hnw, fun i hi => (hb i hi).2.2⟩
    · obtain rfl := hsome f0 hfp
      have hoff := (aRs_off h (mem_aRs_flags (xs := xs) hfp)).1
      exact ⟨hoff.1, fun i hi => off_not_scratch hrt hoff
        (Runtime.inRange_add hi)⟩
  -- the builder's regions without the flags, pairwise apart, apart from the entry's flags
  have hpwB : (builderRegions (reg m0 .rdi) np up ups fp st).Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2) :=
    (List.pairwise_cons.mp (List.pairwise_append.mp (apre_regions h).2).1).2
  have hpwN : (builderRegions (reg m0 .rdi) np up ups none st).Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2) ∧
      ∀ f0, fp = some f0 → ∀ r ∈ builderRegions (reg m0 .rdi) np up ups none st, Apart r.1 r.2 f0.1 f0.2 := by
    rcases hfp : fp with _ | f0
    · rw [hfp] at hpwB; exact ⟨hpwB, fun _ h => by cases h⟩
    · rw [hfp, builderRegions_some] at hpwB
      obtain ⟨h1, -, h3⟩ := List.pairwise_append.mp hpwB
      refine ⟨h1, fun f1 hf1 r hr => ?_⟩
      obtain rfl := Option.some.inj hf1
      exact h3 r hr _ List.mem_cons_self
  -- a region of the builder: a byte at least, data memory none of the runtime's
  have hBR : ∀ r ∈ builderRegions (reg m0 .rdi) np up ups none st, 0 < r.2 ∧
      ∀ i < r.2, (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (r.1 + BitVec.ofNat 64 i) := by
    intro r hr
    have hoff := aRs_off h (mem_aRs_none (fp := fp) (xs := xs) hr)
    rw [show builderRegions (reg m0 .rdi) np up ups none st =
      (reg m0 .rdi, builderBytes) :: (builderRegions (reg m0 .rdi) np up ups none st).tail from rfl] at hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact ⟨show 0 < 328 by omega, fun i hi => ⟨apre_pmap h i hi, hoff.2 i hi⟩⟩
    · have hnr := hoff.1.1
      unfold NoWrap at hnr
      exact ⟨xn_pos h hr', fun i hi => ⟨xn_mapped h ⟨r, hr', Runtime.inRange_add hi⟩, hoff.2 i hi⟩⟩
  have hfl : ∀ {b : BitVec 64} {m : Nat}, 0 < m →
      (∀ i < m, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i)) →
      (∀ f0, fp = some f0 → Apart f0.1 f0.2 b m) → Apart fl.1 fl.2 b m :=
    fun hm hb hreg => flags_apart hnone hsome hpos hm hb hreg
  have hTb : ∀ t ∈ absorbTables, ∀ i < t.2.length,
      (m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)).isSome ∧
        ¬σ0.own ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun t ht i hi =>
    ⟨(apre_tables h t ht).2.1 i hi, ((apre_regions h).1 _ (List.mem_append_right _ (hBT t ht))).2.1 i hi⟩
  obtain ⟨hgot, hgown⟩ := apre_got h
  have hmc : "memcpy" ∈ absorbGot := by simp [absorbGot]
  obtain ⟨hgb, hgnw, hgap, hgar⟩ := hgot.1 _ hmc
  simp only [hrdi, builderRegions_congr _ _ _ _ _ hN hc, builderRegions_some]
  refine ⟨stackOk_callee hrt hSc hk hrsp, hdf, hB, fun i hi => hk _ (apre_pmap h i hi),
    by have := apre_nodes h; unfold NodesBound at this ⊢; rwa [hN, hc], fun r hr => ?_,
    List.pairwise_append.mpr ⟨hpwN.1, List.pairwise_singleton _ _, fun r hr r' hr' => ?_⟩,
    fun t ht => tableAt_callee h hSc hk hrsp hmine ht, fun r hr t ht => ?_,
    gotAt_callee h hSc hrsp hmine (by simp [absorbGot]) (List.pairwise_singleton _ _) fun l hl a ha => ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · have hoff := (aRs_off h (mem_aRs_none (fp := fp) (xs := xs) hr)).1
      exact ⟨hoff.1, apart_callee hrt hSc hrsp hoff.2⟩
    · obtain rfl := List.mem_singleton.mp hr
      refine ⟨hfnw.1, apart_of_bytes hpos (by omega) fun i hi j hj he => hfnw.2 i hi ?_⟩
      rw [he]
      exact (callee_stack hrt hSc hrsp (Runtime.inRange_add hj)).1
  · obtain rfl := List.mem_singleton.mp hr'
    exact apart_symm (hfl (hBR r hr).1 (hBR r hr).2 fun f0 hf0 => apart_symm (hpwN.2 f0 hf0 r hr))
  · rcases List.mem_append.mp hr with hr | hr
    · exact hpwT r (mem_aRs_none hr) _ (hBT t ht)
    · obtain rfl := List.mem_singleton.mp hr
      exact hfl (absorbTables_pos t ht) (hTb t ht) fun f0 hf0 => hpwT f0 (mem_aRs_flags hf0) _ (hBT t ht)
  · -- `memcpy`'s GOT slot apart from the builder's regions
    obtain rfl := List.mem_singleton.mp hl
    rcases List.mem_append.mp ha with ha | ha
    · exact hgar a (mem_aRsP (mem_aRs_none ha) (hBR a ha).1)
    · obtain rfl := List.mem_singleton.mp ha
      exact apart_symm (hfl (by decide) (fun i hi => ⟨GotAt.mapped hgot hmc i hi, hgown _ hmc i hi⟩)
        fun f0 hf0 => apart_symm (hgar f0 (mem_aRsP (mem_aRs_flags hf0) (by rw [← hsome f0 hf0]; exact hpos))))

/-- **`complete`'s entry state** at a call of `absorb` (`completePreC`): with `n` nodes of `level` from `f` that
`complete` climbs safely. -/
theorem completePre (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {Sc : Nat}
    (hSc : Sc + fsz ≤ S) {d1 : MachineData} (hdf : d1.df = false) (hk : Kept m0.dmem d1.dmem)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    (hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      d1.dmem.get? a = m0.dmem.get? a)
    {st1 : Builder} (hN : st1.numLeaves = st.numLeaves) (hc : st1.cut = st.cut)
    {fl : BitVec 64 × Nat} (hB : BuilderAt d1.dmem (reg m0 .rdi) lanes st1 np up ups (some fl))
    {σ : RtState} {d : MachineData} (hnone : fp = none → Fresh S σ0 σ m0 d fl.1 fl.2)
    (hsome : ∀ f, fp = some f → fl = f) (hpos : 0 < fl.2)
    {level f n : Nat} (hrdi : reg d1 .rdi = reg m0 .rdi) (hrsi : (reg d1 .rsi).toNat = level)
    (hrdx : (reg d1 .rdx).toNat = f) (hrcx : (reg d1 .rcx).toNat = n)
    (hlev : st1.cut ≤ level) (hpow : ∃ k, n = 2 ^ k) (hal : f % n = 0) (hfn : f + n ≤ st1.width level)
    (hok : Builder.CompleteOk keccakF1600 64 st1 level f n) :
    CompletePre Sc lanes st1 np up ups (some fl) level f n d1 :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    completePreC h hSc hdf hk hrsp hmine hN hc hB hnone hsome hpos hrdi
  ⟨h1, h2, h3, h4, h5, h6, h7, hrsi, hrdx, hrcx, hlev, hpow, hal, hfn, hok, h8, h9, h10⟩

end

/-! ## A weak return of `complete` -/

/-- **`absorb`'s regions at its cuts from the claim on** (`rs3`), from its entry `m0`: its frame and return slot,
the builder's `328` bytes and `memcpy`'s GOT slot. -/
def absorbProt [Kraken.Labels] (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) a ∨ InRange (reg m0 .rdi) 328 a ∨
    InRange (gotAddr "memcpy") 8 a

/-- The builder's `OnceLock`, bytes `288` to `312` from `p`: the flags' pointer, their count and the lock's
state. Other claims set it, and the model's renaming moves the flags' pointer. -/
def OnceB (p a : BitVec 64) : Prop := p.toNat + 288 ≤ a.toNat ∧ a.toNat < p.toNat + 312

instance (p a : BitVec 64) : Decidable (OnceB p a) := by unfold OnceB; infer_instance

/-- **`absorb`'s regions that a weak return of `complete` keeps**: `absorbProt` but the builder's `OnceLock`. -/
def absorbProtW [Kraken.Labels] (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) a ∨ (InRange (reg m0 .rdi) 328 a ∧ ¬ OnceB (reg m0 .rdi) a) ∨
    InRange (gotAddr "memcpy") 8 a

/-- **A weak return**, from `m` to `m'`: the callee-saved registers and mapped memory kept, the direction flag
clear and the bytes `Prot` unchanged; nothing of the model. -/
def RetW (Prot : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  Saved m m' ∧ m'.df = false ∧ ∀ a, Prot a → m'.dmem.get? a = m.dmem.get? a

/-- **`absorb` back at `cC` from a weak return of `complete`** (called at `m`): `absorb`'s cut `cC`, from its
entry `m0`, with any change outside its regions as outer memory and only the direction flag known. The return
keeps `absorb`'s regions but the builder's `OnceLock` (`absorbProtW`), which `cC` holds dirty. -/
def BackW [Host] (k : Nat) (m0 : MachineData) (σ0 : RtState) (S : Nat) (X : BitVec 64 → Prop) (m : MachineData)
    (s : MachineState) : Prop :=
  RetW (absorbProtW m0) m s.data →
    ∃ g', AtF k m0 fsz σ0 S (fun a => X a ∨ ¬ absorbProt m0 a) cC (fun _ d => d.df = false) g' s

/-- **A cut with more outer memory**: `Out'` holds `Out` and no byte of a region the cut does not bear. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.weakenOut [Host] {k fsz : Nat} {m0 : MachineData}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {C : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H C P g st) {Out' : BitVec 64 → Prop} (hO : ∀ a, Out a → Out' a)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (C.regions g)[r]? = some (b, n) → r ∉ C.born →
      ∀ i < n, ¬ Out' (b + BitVec.ofNat 64 i)) :
    At2 k m0 fsz Out' H C P g st :=
  { hA with
    frame := hA.frame.mono fun _ h ↦ h.elim .inl fun h ↦ h.elim (.inr ∘ .inl) fun h ↦
      h.elim (fun h ↦ .inr (.inr (.inl (hO _ h)))) (.inr ∘ .inr ∘ .inr)
    outer := hout
    born := fun r hr b n hb i hi ↦ (hA.born r hr b n hb i hi).imp_left (hO _) }

/-- `d2` with the bytes `O` of `d1`. -/
def patchMem (O : BitVec 64 → Prop) [DecidablePred O] (d1 d2 : DataMem) : DataMem :=
  d2.filter (fun a _ => !decide (O a)) ∪ d1.filter (fun a _ => decide (O a))

theorem patchMem_get (O : BitVec 64 → Prop) [DecidablePred O] (d1 d2 : DataMem) (a : BitVec 64) :
    (patchMem O d1 d2).get? a = if O a then d1.get? a else d2.get? a := by
  simp only [patchMem, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_filter']
  by_cases h : O a
  · simp [h]; cases d1[a]? <;> rfl
  · simp [h]; cases d2[a]? <;> rfl

/-- `cC`'s words lie in its frame (region `0`) and `memcpy`'s GOT slot (region `2`). -/
theorem cC_words : ∀ w ∈ cC.words, (w.r = 0 ∧ w.off + w.n ≤ fsz + 8) ∨ (w.r = 2 ∧ w.off + w.n ≤ 8) := by
  decide +kernel

theorem cC_memFree : ProverAsm.Commit.X64.Keep.MemFree cC := by decide +kernel

/-- **The call of `complete` gives `absorb`'s weak return** (`BackW`): at a call from a cut `A` of `absorb` whose
regions are `absorb`'s (`rs3`), to `cC` (`hok`, the cut's writes covered by `cC`'s, `hcov`), every weak return
of the call lands at `cC` with the outer memory all but `absorb`'s regions. The return with the `OnceLock` as at
the call (`patchMem`) is the callee's (`At2.call_result`); the `OnceLock` is dirty at `cC`, whose template reads
no memory (`At2.drift`). -/
theorem backW_of_call [Host] {k : Nat} {m0 : MachineData} {σ0 : RtState} {S : Nat} {X : BitVec 64 → Prop}
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s0 s1 : MachineState}
    {Sy : SState} (hA : AtF k m0 fsz σ0 S X A P g s0) (hm : Match (A.envAt k g s0.data) Sy s1.data)
    (hreg : (A.envAt k g s0.data).regions =
      [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 328), (gotAddr "memcpy", 8)])
    (hok : callOk2 [] [] [] A cC 3 Sy limF [] [] = true)
    (hcov : ∀ (d : MachineData) a, InLim (A.envAt k g s0.data) (A.dirty ++ limF ++ []) a →
      InLim (cC.envAt k (gC [] [] [] (A.envAt k g s0.data) d) d) cC.dirty a)
    (hret : retOf s1.data = Host.addrOf (k + cC.i)) :
    ∀ s2 : MachineState, s2.pc = retOf s1.data → rspOf s2.data = rspOf s1.data + 8#64 →
      BackW k m0 σ0 S X s1.data s2 := by
  intro s2 hpc2 hsp2 hw0
  -- the return with the `OnceLock` as at the call
  let p := reg m0 .rdi
  let s2p : MachineState := ⟨{ s2.data with dmem := patchMem (OnceB p) s1.data.dmem s2.data.dmem }, s2.pc⟩
  have hget : ∀ a, s2p.data.dmem.get? a = if OnceB p a then s1.data.dmem.get? a else s2.data.dmem.get? a :=
    patchMem_get _ _ _
  have hW : ∀ a, absorbProt m0 a → ¬ OnceB p a → absorbProtW m0 a := fun a ha ho => by
    rcases ha with ha | ha | ha
    exacts [.inl ha, .inr (.inl ⟨ha, ho⟩), .inr (.inr ha)]
  have hw : RetW (absorbProt m0) s1.data s2p.data := by
    refine ⟨⟨hw0.1.1, fun a ha => ?_⟩, hw0.2.1, fun a ha => ?_⟩
    · rw [hget]
      split
      · exact ha
      · exact hw0.1.2 a ha
    · rw [hget]
      split
      · rfl
      · rename_i ho
        exact hw0.2.2 a (hW a ha ho)
  have hprot : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g s0.data).regions[r]? = some (b, n) →
      ∀ i < n, absorbProt m0 (b + BitVec.ofNat 64 i) := fun r b n hb i hi ↦ by
    rw [hreg] at hb
    match r, hb with
    | 0, hb =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl (Runtime.inRange_add hi)
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (.inl (Runtime.inRange_add hi))
    | 2, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (.inr (Runtime.inRange_add hi))
  have hA' : At2 k m0 fsz (OutF σ0 S fsz m0 (fun a => X a ∨ ¬ absorbProt m0 a)) (fun _ _ => False) A P g s0 :=
    hA.weakenOut (fun a h ↦ by
        unfold OutF at h ⊢
        rcases h with h | h | h
        exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))])
      fun r b n hb hr i hi h ↦ by
        have ho := hA.outer r b n hb hr i hi
        unfold OutF at h ho
        rcases h with h | h | h | h
        · exact ho (.inl h)
        · exact ho (.inr (.inl h))
        · exact ho (.inr (.inr h))
        · exact h (hprot r b n hb i hi)
  have hC := At2.call_result hA' hm (B := cC) rfl (σ := []) (res := []) (resM := []) (p := 3) (lim := limF)
    (clim := []) (cp := []) (H' := fun _ _ => False) (P' := fun _ d => d.df = false)
    (Rc := fun a => ¬ absorbProt m0 a) hok (st2 := s2p) (hpc2.trans hret) hsp2 hw ?_
  · -- back to the return itself: it differs only on the `OnceLock`, dirty at `cC`
    revert hC
    generalize gC [] [] [] (A.envAt k g s0.data) s2p.data = g'
    intro hC
    have hreg2 := rs3_regions hC rfl rfl (d := s2p.data)
    refine ⟨_, Keep.At2.drift hC cC_memFree (d' := s2.data.dmem) (fun a ha => ?_) (fun a ha => ?_) (fun w hw i hi => ?_)
      hw0.2.1⟩
    · rw [hget] at ha
      split at ha
      · exact hw0.1.2 a ha
      · exact ha
    · rw [hget]
      split
      · rename_i ho
        refine absurd ⟨(1, 288, 312), by simp [cC, dirtyO], reg m0 .rdi, 328, ?_, ho⟩ ha
        rw [hreg2]
        rfl
      · rfl
    · rw [hget]
      split
      · refine hw0.2.2 _ ?_
        rcases cC_words w hw with ⟨hr, hn⟩ | ⟨hr, hn⟩
        · rw [hr, Env.base_eq (env := cC.envAt k g' s2p.data) (r := 0) (n := fsz + 8) (by rw [hreg2]; rfl)]
          exact .inl (Runtime.inRange_add (by omega))
        · rw [hr, Env.base_eq (env := cC.envAt k g' s2p.data) (r := 2) (n := 8) (by rw [hreg2]; rfl)]
          exact .inr (.inr (Runtime.inRange_add (by omega)))
      · rfl
  rintro st2 ⟨⟨hsv, hkept⟩, hdf2, hsame⟩
  refine ⟨⟨by intro a ha; exact hsame a (Classical.byContradiction fun h ↦ ha (.inr (.inl h))),
      fun a ha ↦ .inl (by unfold OutF; exact .inr (.inr (.inr ha))), fun r b n hb i hi h ↦ h (hprot r b n hb i hi),
      hkept, hsv⟩,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (hcov _ a h)) (fun h => False.elim h), hdf2⟩

/-- **At `complete`'s entry, called from `absorb`**: the arguments meet `CompletePre` for some builder and
group, every return from there in `CompletePost` goes on in `K`, and every return goes on in `Kw` of the entry
(`absorb`'s `BackW`, for a weak return). -/
def IntoComplete [Host] (Sc lanes : Nat) (K : MachineState → Prop) (Kw : MachineData → MachineState → Prop)
    (s : MachineState) : Prop :=
  s.pc = Kraken.label! completeLabel ∧ (∃ st np up ups fp level first n,
    CompletePre Sc lanes st np up ups fp level first n s.data ∧
    ∀ s2 : MachineState, s2.pc = retOf s.data → rspOf s2.data = rspOf s.data + 8#64 →
      CompletePost Sc lanes st np up ups fp level first n s.data s2.data → K s2) ∧
    ∀ s2 : MachineState, s2.pc = retOf s.data → rspOf s2.data = rspOf s.data + 8#64 → Kw s.data s2

/-- **`complete`'s contract runs the call**: from its entry to its continuation `K`. -/
theorem IntoComplete.run [Host] {Sc lanes : Nat} {K : MachineState → Prop}
    {Kw : MachineData → MachineState → Prop} {s : MachineState}
    (hspec : CompleteSpec Sc lanes) (h : IntoComplete Sc lanes K Kw s) :
    Eventually (step1 Host.exe) K s := by
  obtain ⟨m, pc⟩ := s
  obtain ⟨hpc, ⟨st, np, up, ups, fp, level, first, n, hP, hK⟩, -⟩ := h
  simp only at hpc
  subst hpc
  exact (hspec st np up ups fp level first n m hP).mono fun s' h => hK s' h.1 h.2.1 h.2.2

end

end ProverAsm.Commit.X64.Absorb
