module

public import ProverAsm.Commit.X64.RunLayers.Lone.MulKit

/-!
# The lone-layer closure: the mul loop's cuts

- `P125`: four lanes on the mul path, the chunks of four words from lane `c` (ghosts `50`, `51`);
- `P168`: the row's tail of `n mod 4` lanes, after the first `memcpy` copied the top row's tail to
  the frame's buffer at offset `72` (zeroed past the tail);
- `tail_call`: a leaf's call of that `memcpy`, from `c109` or `c125`, to `c168`;
- `mul_next`: `P109` at the next row's head.
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure4 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **Four lanes on the mul path** (`c125`): row pair `j`, its first `c` lanes done, `c` a multiple
of 4 short of `n` rounded down to 4; `c` (ghost `48`) and `c / 4` (`49`) the code's counters, the
chunks of four words from lane `c` of the top row (`50`) and the bottom row (`51`), `j · n` (`52`). -/
def P125 (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ MulG a g ∧ a.tw ≠ 0 ∧ ∃ j < a.half, ∃ c, MulRow a g j ∧ c % 4 = 0 ∧
    c + 4 ≤ 4 * (a.n / 4) ∧ g 48 = BitVec.ofNat 64 c ∧ g 49 = BitVec.ofNat 64 (c / 4) ∧
    g 50 = g 37 + BitVec.ofNat 64 (8 * c) ∧ g 51 = g 38 + BitVec.ofNat 64 (8 * c) ∧
    g 52 = BitVec.ofNat 64 (j * a.n) ∧ Rows a m0.dmem d.dmem j c

/-- **The row's tail on the mul path** (`c168`): row pair `j`, its lanes before `n` rounded down to
4 done, `n mod 4` lanes left; the bottom row (ghost `53`) and the top row's tail (`54`); the frame's
buffer at offset `72` holds the top row's tail, then zeros. -/
def P168 (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ MulG a g ∧ a.tw ≠ 0 ∧ 0 < a.n % 4 ∧ ∃ j < a.half, MulRow a g j ∧
    g 53 = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n)) ∧
    g 54 = a.blk + BitVec.ofNat 64 (8 * (j * a.n + 4 * (a.n / 4))) ∧
    Rows a m0.dmem d.dmem j (4 * (a.n / 4)) ∧
    ∀ i < 32, d.dmem.get? (fBase 296 m0 + BitVec.ofNat 64 (72 + i)) =
      if i < 8 * (a.n % 4) then d.dmem.get? (g 54 + BitVec.ofNat 64 i) else some 0

omit [Host] in
/-- `MulG` under ghosts that agree below `48`. -/
theorem MulG.of_low {a : LoneArgs} {g g' : Nat → BitVec 64} (h : MulG a g)
    (hl : ∀ i < 48, g' i = g i) : MulG a g' := by
  obtain ⟨h29, h31, h32, h33, h39, h40, h41, h42, h43, h44, h45, h46, h47⟩ := h
  exact ⟨(hl 29 (by omega)).trans h29, (hl 31 (by omega)).trans h31, (hl 32 (by omega)).trans h32,
    (hl 33 (by omega)).trans h33, (hl 39 (by omega)).trans h39, (hl 40 (by omega)).trans h40,
    (hl 41 (by omega)).trans h41, (hl 42 (by omega)).trans h42, (hl 43 (by omega)).trans h43,
    (hl 44 (by omega)).trans h44, (hl 45 (by omega)).trans h45, (hl 46 (by omega)).trans h46,
    (hl 47 (by omega)).trans h47⟩

omit [Host] in
/-- `MulRow` under ghosts that agree below `48`. -/
theorem MulRow.of_low {a : LoneArgs} {g g' : Nat → BitVec 64} {j : Nat} (h : MulRow a g j)
    (hl : ∀ i < 48, g' i = g i) : MulRow a g' j := by
  obtain ⟨h30, h37, h38⟩ := h
  exact ⟨(hl 30 (by omega)).trans h30, (hl 37 (by omega)).trans h37, (hl 38 (by omega)).trans h38⟩

variable {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-- **The next row's head on the mul path** after row pair `j`'s last lane, from a cut `A`. -/
theorem mul_next {A : Cut2} {g : Nat → BitVec 64} {d d' : MachineData} {j : Nat}
    (hb : LoneBase S a m0 d') (hG : G11 a m0 (gOf σNext (A.envAt k g d))) (hmul : MulG a g)
    (htw : a.tw ≠ 0) (hrow : MulRow a g j) (hj : j + 1 < a.half)
    (hr : Rows a m0.dmem d'.dmem j a.n) : P109 S a m0 (gOf σNext (A.envAt k g d)) d' := by
  have hrow' : MulRow a (gOf σNext (A.envAt k g d)) (j + 1) := by
    refine ⟨?_, ?_, ?_⟩
    · show BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1) = _
      rw [add64, hrow.1, ← BitVec.ofNat_add]
    · show BinOp.apply .add .W64 (g 46) (g 37) = _
      rw [add64, hmul.2.2.2.2.2.2.2.2.2.2.2.1, hrow.2.1, BitVec.add_comm, addr_add]
      congr 2
      ring
    · show BinOp.apply .add .W64 (g 46) (g 38) = _
      rw [add64, hmul.2.2.2.2.2.2.2.2.2.2.2.1, hrow.2.2, BitVec.add_comm, addr_add]
      congr 2
      ring
  exact ⟨⟨hb, hG⟩, hmul, htw, j + 1, hj, hrow', hr.next⟩

omit [Host] in
/-- The ghosts after a call with no results are the edge's. -/
theorem gC_nil [Kraken.Labels] (σ : List (Nat × Sym)) (E : Env) (d2 : MachineData) (j : Nat) :
    gC σ [] [] E d2 j = gOf σ E j := rfl

omit [Host] in
/-- The ranges of a list are among those of two lists. -/
theorem inLim_split [Kraken.Labels] {E : Env} {L fr l : List (Nat × Nat × Nat)}
    (h : L.all (fun q => fr.contains q || l.contains q) = true) {x : BitVec 64} (hx : InLim E L x) :
    InLim E fr x ∨ InLim E l x := by
  obtain ⟨q, hq, rest⟩ := hx
  have := List.all_eq_true.mp h q hq
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  exact this.elim (fun h => .inl ⟨q, h, rest⟩) fun h => .inr ⟨q, h, rest⟩

omit [Host] in
/-- The writes of a leaf in regions `13` and `14`, chunks of the block, are in the block. -/
theorem inBlk2 [Kraken.Labels] {E : Env} {b13 b14 : BitVec 64} {n13 n14 W : Nat}
    (h13 : E.regions[13]? = some (b13, n13)) (h14 : E.regions[14]? = some (b14, n14))
    (h1 : a.blk.toNat ≤ b13.toNat) (h2 : b13.toNat + W ≤ a.blk.toNat + 8 * a.be)
    (h3 : a.blk.toNat ≤ b14.toNat) (h4 : b14.toNat + W ≤ a.blk.toNat + 8 * a.be)
    (hnw : a.blk.toNat + 8 * a.be ≤ 2 ^ 64) {l : List (Nat × Nat × Nat)}
    (hl : l.all (fun q => (q.1 == 13 || q.1 == 14) && decide (q.2.2 ≤ W)) = true) :
    ∀ x, InLim E l x → InRange a.blk (8 * a.be) x := by
  rintro x ⟨q, hq, b', sz, hb, hlo, hhi⟩
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [inRange_iff hnw]
  rcases hq'.1 with he | he
  · rw [he, h13] at hb
    cases hb
    omega
  · rw [he, h14] at hb
    cases hb
    omega

/-- No byte of the block is outer memory's stack part. -/
theorem blk_not_out (h : LonePre S a m0) (hS : 400 ≤ S) {x : BitVec 64}
    (hx : InRange a.blk (8 * a.be) x) : ¬Out 296 S m0 x := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  have hg := frame_geom 296 (m0 := m0) (by omega)
  rw [offStack_iff hS0] at hbo
  rw [inRange_iff (blk_nw h)] at hx
  rw [out_iff hS0 hS]
  omega

/-- **A leaf into a row head** `B` (`R13`'s regions, the captures' aliases): `B`'s facts given. -/
theorem to_row (h : LonePre S a m0) (hS : 400 ≤ S) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : LoneBase S a m0 st.data)
    (hG : G11 a m0 g) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 σ A B 13 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hBrs : B.rs = rs13) (hBal : B.aliases = cellAl) (hBbd : B.bounds = bnds)
    (hlow : ∀ j < 29, gOf σ (A.envAt k g st.data) j = g j)
    (hQ : LoneBase S a m0 st'.data → G11 a m0 (gOf σ (A.envAt k g st.data)) →
      Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' :=
  to_cut h hS hA hb hG hm hpc hok hlim hcov (X := []) (by rw [hBrs, List.append_nil]) hBbd hlow
    fun hb' hG' hR' => ⟨fresh2_none (by rw [hBrs]; decide), by rw [hBal]; exact cellAl_ok h hR' hb',
      hQ hb' hG'⟩

/-- A row-tail cut `B` after a call (`R13`'s regions, the captures' aliases): its new regions,
aliases and bounds. -/
theorem b_facts (h : LonePre S a m0) (hS : 400 ≤ S) {A B : Cut2} {Out' : BitVec 64 → Prop}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g2 : Nat → BitVec 64} {st : MachineState} {d2 : MachineData}
    (hA : At2 k m0 48 Out' H' A P g st) (hBrs : B.rs = rs13) (hBal : B.aliases = cellAl)
    (hBbd : B.bounds = bnds) (hlow : ∀ i < 29, g2 i = g i) (hG : G11 a m0 g)
    (hb2 : LoneBase S a m0 d2) :
    Fresh2 m0 d2 (OutB S a m0) B g2 13 ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k g2 d2) = (B.envAt k g2 d2).base q.2.1 +
        BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k g2 d2)).toNat < q.2) := by
  have hG2 := G11_of hG hlow
  have hR2 : B.regions g2 = R13 a m0 := rs13_R hBrs ((hlow 17 (by omega)).trans hA.fixed.base_eq)
    ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG2
  exact ⟨fresh2_none (by rw [hBrs]; decide), by rw [hBal]; exact cellAl_ok h (fun r _ => by rw [hR2]) hb2,
    by rw [hBbd]; exact bnds_ok h hS (base_of hR2 4) (base_of hR2 3)⟩

/-- **A leaf's call of `memcpy` into the frame's buffer** at offset `72`, to a row-tail cut `B`, from a
cut whose first regions are `R13`'s: the leaf zeroes the buffer's 32 bytes, then `memcpy` copies
`L ≤ 32` bytes of the block at `p` there. `B`'s facts given the block as before the call and the
buffer: the block's bytes, then zeros. -/
theorem buf_call {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 400 ≤ S)
    (h : LonePre S a m0) (hS : 400 ≤ S) {A B : Cut2} {P Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : LoneBase S a m0 st.data)
    (hG : G11 a m0 g) (hR : ∀ r < 13, (A.regions g)[r]? = (R13 a m0)[r]?)
    (hnout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬Out 296 S m0 (b + BitVec.ofNat 64 i))
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {i0 : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i0)) (hBi : B.i = i0)
    (hBrs : B.rs = rs13) (hBal : B.aliases = cellAl) (hBbd : B.bounds = bnds)
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B 13 Sy lim [(4, 72, 104)] [] = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ d2 : MachineData, ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ [(4, 72, 104)]) x →
      InLim (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) B.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hlow : ∀ d2 : MachineData, ∀ i < 29, gC σ [] [] (A.envAt k g st.data) d2 i = g i)
    {src len : Sym} (hrsp : Sy.reg .rsp = some (.ptr 4 0)) (hrdi : Sy.reg .rdi = some (.ptr 4 72))
    (hrsi : Sy.reg .rsi = some src) (hrdx : Sy.reg .rdx = some len)
    (hzw : ∀ t < 4, ∀ u < 8, findWrite 4 (72 + 8 * t + u) Sy.mem = some (.lit 0, u))
    {o L : Nat} (hL0 : 0 < L) (hL : L ≤ 32) (hoL : o + L ≤ 8 * a.be)
    (hsrc : src.eval (A.envAt k g st.data) = a.blk + BitVec.ofNat 64 o)
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 L)
    (hQ : ∀ d2 : MachineData, LoneBase S a m0 d2 → G11 a m0 (gC σ [] [] (A.envAt k g st.data) d2) →
      (∀ i < 8 * a.be, d2.dmem.get? (a.blk + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (a.blk + BitVec.ofNat 64 i)) →
      (∀ i < 32, d2.dmem.get? (fBase 296 m0 + BitVec.ofNat 64 (72 + i)) =
        if i < L then d2.dmem.get? (a.blk + BitVec.ofNat 64 o + BitVec.ofNat 64 i) else some 0) →
      Q (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' s) st1 := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, hbm, hbo⟩ := pre_parts h
  have hnwb := blk_nw h
  rw [offStack_iff hS0] at hbo
  have hst : (a.blk + BitVec.ofNat 64 o).toNat = a.blk.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine memcpy_to_buf hmc (by omega) h hS (bo := 72) (by decide) hA hb (by rw [hR 4 (by omega)]; rfl)
    hnout hm hpc hBi hok hlim hcov (fun d2 hb2 _ => ?_) hrsp hrdi hrsi hrdx hzw hL0 hL
    (by rw [hst]; omega) (fun i hi => by rw [addr_add]; exact hbm _ (by omega)) (by rw [hst]; omega)
    hsrc hlen fun d2 hb2 hblk2 hbuf => hQ d2 hb2 (G11_of hG fun i hi => hlow d2 i hi) hblk2
      fun i hi => ?_
  · exact b_facts h hS hA hBrs hBal hBbd (hlow d2) hG hb2
  · rw [hbuf i hi]
    split
    · rw [addr_add, (hblk2 (o + i) (by omega)).symm]
    · rfl

/-- **A leaf's call of `memcpy` from the frame's buffer** at offset `72` into the block, to a
row-tail cut `B`, from a cut with `R13`'s regions whose leaf writes only the frames: `memcpy` copies
`L ≤ 32` bytes of the buffer to the block at `o`. `B`'s facts given the block after the call. -/
theorem row_call {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 400 ≤ S)
    (h : LonePre S a m0) (hS : 400 ≤ S) {A B : Cut2} {P Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : LoneBase S a m0 st.data)
    (hG : G11 a m0 g) (hR : A.regions g = R13 a m0)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {i0 : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i0)) (hBi : B.i = i0)
    (hBrs : B.rs = rs13) (hBal : B.aliases = cellAl) (hBbd : B.bounds = bnds)
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B 13 Sy lim [] [] = true)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 48) ∨ (q.1 = 4 ∧ q.2.2 ≤ 296))
    (hcov : (A.dirty ++ lim ++ []).all (covered σ (exOf [] []) A B) = true)
    (hlow : ∀ d2 : MachineData, ∀ i < 29, gC σ [] [] (A.envAt k g st.data) d2 i = g i)
    {dst len : Sym} (hrsp : Sy.reg .rsp = some (.ptr 4 0)) (hrdi : Sy.reg .rdi = some dst)
    (hrsi : Sy.reg .rsi = some (.ptr 4 72)) (hrdx : Sy.reg .rdx = some len)
    {o L : Nat} (hL0 : 0 < L) (hL : L ≤ 32) (hoL : o + L ≤ 8 * a.be)
    (hdst : dst.eval (A.envAt k g st.data) = a.blk + BitVec.ofNat 64 o)
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 L)
    (hQ : ∀ d2 : MachineData, LoneBase S a m0 d2 → G11 a m0 (gC σ [] [] (A.envAt k g st.data) d2) →
      (∀ i < 8 * a.be, d2.dmem.get? (a.blk + BitVec.ofNat 64 i) =
        if o ≤ i ∧ i < o + L then st1.data.dmem.get? (fBase 296 m0 + BitVec.ofNat 64 (72 + (i - o)))
        else st1.data.dmem.get? (a.blk + BitVec.ofNat 64 i)) →
      Q (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' s) st1 := by
  refine memcpy_to_blk hmc (by omega) h hS (bo := 72) (by decide) hA hb (by rw [hR]; rfl)
    (fun r b n hr i hi => have H := R13_outB h hS (by rw [← hR]; exact hr) hi
      ⟨fun hx => H (.inl hx), fun hx => H (.inr (inRange_dst h hL0 hoL hx))⟩) hm hpc hBi hok
    (lim_frames h hS (by show (A.regions g)[0]? = _; rw [hR]; rfl)
      (by show (A.regions g)[4]? = _; rw [hR]; rfl) _ hl)
    (fun d2 x hx => covered_all (gC_gok _ _ _ _ _) hcov hx) (fun d2 hb2 _ => ?_) hrsp hrdi hrsi hrdx
    hL0 hL hoL hdst hlen fun d2 hb2 hblk => hQ d2 hb2 (G11_of hG fun i hi => hlow d2 i hi) hblk
  exact b_facts h hS hA hBrs hBal hBbd (hlow d2) hG hb2

/-- **A leaf's call of the row tail's first `memcpy`** (to `c168`), from a cut whose first regions
are `R13`'s: the leaf zeroes the frame's buffer at offset `72` and copies the top row's tail
(`n mod 4` words at `src`) there. -/
theorem tail_call {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 400 ≤ S)
    (h : LonePre S a m0) (hS : 400 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : LoneBase S a m0 st.data)
    (hG : G11 a m0 g) (hR : ∀ r < 13, (A.regions g)[r]? = (R13 a m0)[r]?)
    (hnout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬Out 296 S m0 (b + BitVec.ofNat 64 i))
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" 168))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A c168 13 Sy lim [(4, 72, 104)] [] = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ d2 : MachineData, ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ [(4, 72, 104)]) x →
      InLim (c168.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) c168.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hlow : ∀ d2 : MachineData, ∀ i < 53, gC σ [] [] (A.envAt k g st.data) d2 i = g i)
    {src len : Sym} (hrsp : Sy.reg .rsp = some (.ptr 4 0)) (hrdi : Sy.reg .rdi = some (.ptr 4 72))
    (hrsi : Sy.reg .rsi = some src) (hrdx : Sy.reg .rdx = some len)
    (hzw : ∀ t < 4, ∀ u < 8, findWrite 4 (72 + 8 * t + u) Sy.mem = some (.lit 0, u))
    {j : Nat} (hj : j < a.half) (hmul : MulG a g) (hrow : MulRow a g j) (htw : a.tw ≠ 0)
    (hr4 : 0 < a.n % 4) (hrows : Rows a m0.dmem st1.data.dmem j (4 * (a.n / 4)))
    (hsrc : src.eval (A.envAt k g st.data) =
      a.blk + BitVec.ofNat 64 (8 * (j * a.n + 4 * (a.n / 4))))
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * (a.n % 4)))
    (h53 : ∀ d2, gC σ [] [] (A.envAt k g st.data) d2 53 =
      a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n)))
    (h54 : ∀ d2, gC σ [] [] (A.envAt k g st.data) d2 54 = src.eval (A.envAt k g st.data)) :
    Eventually (step1 Host.exe)
      (fun s => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) c168 (P168 S a m0) g' s ∧ g' 30 = g 30) st1 := by
  have hbe := (nums a h).1
  have hjn := Nat.mul_le_mul_right a.n (show j + 1 ≤ a.half by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a.half a.n] at hjn
  have hn4 : 4 * (a.n / 4) + a.n % 4 = a.n := by omega
  refine (buf_call hmc hSm h hS hA hb hG hR hnout hm hpc rfl rfl rfl rfl hok hlim hcov
    (Q := fun g' d => P168 S a m0 g' d ∧ g' 30 = g 30)
    (fun d2 i hi => hlow d2 i (by omega)) hrsp hrdi hrsi hrdx hzw (by omega) (by omega) (by omega) hsrc hlen
    fun d2 hb2 hG2 hblk2 hbuf => ?_).mono fun _ h => At2.split h
  have hlow2 := hlow d2
  refine ⟨?_, hlow2 30 (by omega)⟩
  refine ⟨⟨hb2, hG2⟩, hmul.of_low fun i hi => hlow2 i (by omega), htw, hr4, j, hj,
    hrow.of_low fun i hi => hlow2 i (by omega), h53 d2, (h54 d2).trans hsrc,
    hrows.frame fun i hi => hblk2 i hi, fun i hi => ?_⟩
  rw [hbuf i hi, (h54 d2).trans hsrc, addr_add]

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
