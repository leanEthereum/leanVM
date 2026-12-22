module

public import ProverAsm.Commit.X64.RunLayers.Kit
public import ProverAsm.Commit.X64.RunLayers.Oct.Contract
public import ProverAsm.Contract.Commit.Equiv

/-!
# `run_layers`' sweeps, from its closures' returns

The driver's view of a buffer of words `n` a row (`bufAt`), and of a sweep as its closure calls,
block by block.

- `QuadPost.rows`, `OctPost.rows`: a fused closure's return puts, in its block, the model's
  `fusedPass` of the buffer it read (`fused_rows`); `LonePost.rows` the lone layer's `layerPass`.
  `QuadPost.toSweep`, `OctPost.toSweep`, `LonePost.toSweep`: with the driver's geometry, that block of
  the model's `sweep` of `standard(N)`.
- `Blocks`: the buffer during a sweep, the swept rows in the blocks done, the old rows elsewhere;
  `Blocks.step` adds the block a call returns, `bufAt_frame`, `bufAt_outside` keep the others.
  `Blocks.next` and `Blocks.all` are the loop over every block, `Blocks.liveMask` the end of the
  loop over the live rows' blocks.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters

@[expose] public section

/-- The buffer of words at `p`, `n` a row: row `r`'s lane `l` is the word at `p + 8 (r n + l)`. -/
def bufAt (d : DataMem) (p : BitVec 64) (n : Nat) : Buf := fun r l ↦
  kAt d (p + BitVec.ofNat 64 (8 * (r * n + l)))

/-! ## A closure's block as the model's sweep -/

/-- **A fused closure's block**: if the block `b` of `nr = 2^a` slabs of `e` rows holds the schedule
on each group, with the twiddles `t`, of the words read at `inP`, then its rows are the model's
`fusedPass` of the buffer read there. -/
theorem fused_rows {d d' : DataMem} {bufP inP : BitVec 64} {a nr e n b : Nat} (hnr : nr = 2 ^ a)
    {sched : List (Nat × Nat × Nat)} {t : Array K}
    (h : ∀ r < e, ∀ l < n, ∀ k < nr,
      kAt d' (bufP + BitVec.ofNat 64 (8 * (b * (nr * e * n))) + BitVec.ofNat 64 (8 * ((k * e + r) * n + l))) =
        (runSchedule sched t ((List.range nr).map fun i ↦
          kAt d (inP + BitVec.ofNat 64 (8 * (b * (nr * e * n) + (i * e + r) * n + l))))).getD k 0)
    {tw : Nat → Array K} (htw : tw b = t) {L c : Nat} (he : e = 2 ^ (L - c - a))
    {p l : Nat} (hp : p / (nr * e) = b) (hl : l < n) :
    bufAt d' bufP n p l = fusedPass a sched tw L c (bufAt d inP n) p l := by
  have he0 : 0 < e := he ▸ Nat.two_pow_pos _
  have hm : p % (nr * e) < nr * e := Nat.mod_lt _ (Nat.mul_pos (hnr ▸ Nat.two_pow_pos _) he0)
  have hk : p % (nr * e) / e < nr := by
    rw [Nat.div_lt_iff_lt_mul he0]; exact hm
  have hr : p % (nr * e) % e < e := Nat.mod_lt _ he0
  have hpe : p = b * (nr * e) + (p % (nr * e) / e * e + p % (nr * e) % e) := by
    rw [Nat.div_add_mod' (p % (nr * e)) e, ← hp, Nat.div_add_mod']
  unfold fusedPass
  simp only [← hnr, ← he, hp, htw]
  have e1 := h _ hr l hl _ hk
  unfold bufAt
  rw [addr_add] at e1
  convert e1 using 3
  · congr 2
    conv_lhs => rw [hpe]
    ring
  · congr 1
    funext i
    unfold pos
    congr 3
    ring

/-- **The radix-4 closure's block** is the model's radix-4 sweep of what it read. -/
theorem QuadPost.rows {S : Nat} {a : QuadArgs} {m m' : MachineData} (h : QuadPost S a m m')
    {tw : Nat → Array K} (htw : tw a.b = a.tws) {L c : Nat} (hq : a.q = 2 ^ (L - c - 2))
    {p l : Nat} (hp : p / (4 * a.q) = a.b) (hl : l < a.n) :
    bufAt m'.dmem a.bufPtr a.n p l = fusedPass 2 radix4Schedule tw L c (bufAt m.dmem a.inPtr a.n) p l :=
  fused_rows (nr := 4) rfl h.1 htw hq hp hl

/-- **The radix-8 closure's block** is the model's radix-8 sweep of what it read. -/
theorem OctPost.rows {S : Nat} {a : OctArgs} {m m' : MachineData} (h : OctPost S a m m')
    {tw : Nat → Array K} (htw : tw a.b = a.tws) {L c : Nat} (he : a.e = 2 ^ (L - c - 3))
    {p l : Nat} (hp : p / (8 * a.e) = a.b) (hl : l < a.n) :
    bufAt m'.dmem a.bufPtr a.n p l = fusedPass 3 radix8Schedule tw L c (bufAt m.dmem a.inPtr a.n) p l :=
  fused_rows (nr := 8) rfl h.1 htw he hp hl

/-- **The lone-layer closure's block** is the model's layer of what it read. -/
theorem LonePost.rows {S : Nat} {a : LoneArgs} {m m' : MachineData} (h : LonePost S a m m')
    {tw : Nat → K} (htw : tw a.b = a.tw) {L c : Nat} (hh : a.half = 2 ^ (L - c - 1))
    {p l : Nat} (hp : p / (2 * a.half) = a.b) (hl : l < a.n) :
    bufAt m'.dmem a.bufPtr a.n p l = layerPass tw L c (bufAt m.dmem a.inPtr a.n) p l := by
  have h0 : 0 < a.half := hh ▸ Nat.two_pow_pos _
  have hm : p % (2 * a.half) < 2 * a.half := Nat.mod_lt _ (by omega)
  have hpe : p = a.b * (2 * a.half) + p % (2 * a.half) := by
    rw [← hp]; exact (Nat.div_add_mod' p _).symm
  have hblk : ∀ x, a.blk + BitVec.ofNat 64 (8 * x) =
      a.bufPtr + BitVec.ofNat 64 (8 * (a.b * (2 * a.half) * a.n) + 8 * x) := fun x => by
    rw [LoneArgs.blk, LoneArgs.start, LoneArgs.be, addr_add]; congr 2; ring
  have hin : ∀ x, 8 * ((a.b * (2 * a.half) + x) * a.n + l) = 8 * (a.start + x * a.n + l) := fun x => by
    rw [LoneArgs.start, LoneArgs.be]; ring
  unfold layerPass bufAt
  simp only [← hh, hp, htw]
  generalize p % (2 * a.half) = r at hpe hm ⊢
  subst hpe
  have hbot : ∀ x, 8 * ((a.b * (2 * a.half) + x + a.half) * a.n + l) =
      8 * (a.start + (a.half + x) * a.n + l) := fun x => by
    rw [LoneArgs.start, LoneArgs.be]; ring
  split_ifs with hlt
  · have hA : a.bufPtr + BitVec.ofNat 64 (8 * ((a.b * (2 * a.half) + r) * a.n + l)) =
        a.blk + BitVec.ofNat 64 (8 * (r * a.n + l)) := by rw [hblk]; congr 2; ring
    rw [Nat.mod_eq_of_lt hlt, hA, hin, hbot]
    exact (h.1 _ hlt l hl).1
  · obtain ⟨r, hr, rfl⟩ : ∃ r' < a.half, r = a.half + r' := ⟨r - a.half, by omega, by omega⟩
    have hA : a.bufPtr + BitVec.ofNat 64 (8 * ((a.b * (2 * a.half) + (a.half + r)) * a.n + l)) =
        a.blk + BitVec.ofNat 64 (8 * ((a.half + r) * a.n + l)) := by rw [hblk]; congr 2; ring
    rw [show (a.half + r) % a.half = r by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr], hA, hin, hbot]
    exact (h.1 _ hr l hl).2

/-! ## A closure's block as the driver's sweep -/

section
open ProverAsm.Statement.Commit ProverAsm.Contract.Commit.Equiv

/-- A twiddle of a block of layer `layer + i`, `i < 3`, whose index is below `2^(layer + i)`. -/
theorem twiddleOf_std {N layer i gb j : Nat} (hN : N ≤ 63) (hl : layer + i < N) (hgb : gb < 2 ^ layer)
    (hj : j < 2 ^ i) :
    twiddleOf N (layer + i) (2 ^ i * gb + j) = (AdditiveNtt.standard N).twiddle (layer + i) (2 ^ i * gb + j) :=
  twiddleOf_eq N _ _ hN hl (by
    have := lt_pow_mul (m := i) hgb hj
    rw [Nat.mul_comm]; exact this)

/-- **The radix-4 closure's block, in the driver's sweep from layer `layer`** of `2^logD` rows, sub-block
`sub` of `2^outer`: `2^(layer - outer)` blocks of four slabs of `2^(logD - layer - 2)` rows. -/
theorem QuadPost.toSweep {S : Nat} {a : QuadArgs} {m m' : MachineData} (h : QuadPost S a m m') {logD outer : Nat}
    (hN : a.N ≤ 63) (hD : logD ≤ a.N) (ho : outer ≤ a.layer) (hrad : radixLayers (logD - a.layer) = 2)
    (hnb : a.nb = 2 ^ (a.layer - outer)) (hq : a.q = 2 ^ (logD - a.layer - 2)) (hgb : a.gb < 2 ^ a.layer)
    {p l : Nat} (hp : p / (4 * a.q) = a.b) (hl : l < a.n) :
    bufAt m'.dmem a.bufPtr a.n p l =
      sweep (AdditiveNtt.standard a.N) logD outer a.sub a.layer (bufAt m.dmem a.inPtr a.n) p l := by
  have h2 : 2 ≤ logD - a.layer := hrad ▸ radixLayers_le _
  unfold sweep
  simp only [hrad, show (2 : Nat) ≠ 3 by decide, ite_false, ite_true]
  have hgb' : a.sub * 2 ^ (a.layer - outer) + a.b = a.gb := by rw [QuadArgs.gb, hnb]
  refine h.rows (tw := fun b ↦ #[(AdditiveNtt.standard a.N).twiddle a.layer (a.sub * 2 ^ (a.layer - outer) + b),
    (AdditiveNtt.standard a.N).twiddle (a.layer + 1) (2 * (a.sub * 2 ^ (a.layer - outer) + b)),
    (AdditiveNtt.standard a.N).twiddle (a.layer + 1) (2 * (a.sub * 2 ^ (a.layer - outer) + b) + 1)])
    ?_ (by rw [hq]; congr 1; omega) hp hl
  simp only [hgb', QuadArgs.tws]
  have e0 := twiddleOf_std (i := 0) (j := 0) hN (by omega) hgb (by decide)
  have e1 := twiddleOf_std (i := 1) (j := 0) hN (by omega) hgb (by decide)
  have e2 := twiddleOf_std (i := 1) (j := 1) hN (by omega) hgb (by decide)
  simp only [pow_zero, one_mul, Nat.add_zero, pow_one] at e0 e1 e2
  rw [e0, e1, e2]

/-- **The radix-8 closure's block, in the driver's sweep**: `2^(layer - outer)` blocks of eight slabs of
`2^(logD - layer - 3)` rows. -/
theorem OctPost.toSweep {S : Nat} {a : OctArgs} {m m' : MachineData} (h : OctPost S a m m') {logD outer : Nat}
    (hN : a.N ≤ 63) (hD : logD ≤ a.N) (ho : outer ≤ a.layer) (hrad : radixLayers (logD - a.layer) = 3)
    (hnb : a.nb = 2 ^ (a.layer - outer)) (he : a.e = 2 ^ (logD - a.layer - 3)) (hgb : a.gb < 2 ^ a.layer)
    {p l : Nat} (hp : p / (8 * a.e) = a.b) (hl : l < a.n) :
    bufAt m'.dmem a.bufPtr a.n p l =
      sweep (AdditiveNtt.standard a.N) logD outer a.sub a.layer (bufAt m.dmem a.inPtr a.n) p l := by
  have h3 : 3 ≤ logD - a.layer := hrad ▸ radixLayers_le _
  unfold sweep
  simp only [hrad, ite_true]
  have hgb' : a.sub * 2 ^ (a.layer - outer) + a.b = a.gb := by rw [OctArgs.gb, hnb]
  refine h.rows ?_ (by rw [he]; congr 1; omega) hp hl
  simp only [hgb', OctArgs.tws, radix8_eq a.N a.layer a.gb (by omega)]
  have e0 := twiddleOf_std (i := 0) (j := 0) hN (by omega) hgb (by decide)
  have e1 := twiddleOf_std (i := 1) (j := 0) hN (by omega) hgb (by decide)
  have e2 := twiddleOf_std (i := 1) (j := 1) hN (by omega) hgb (by decide)
  have e3 := twiddleOf_std (i := 2) (j := 0) hN (by omega) hgb (by decide)
  have e4 := twiddleOf_std (i := 2) (j := 1) hN (by omega) hgb (by decide)
  have e5 := twiddleOf_std (i := 2) (j := 2) hN (by omega) hgb (by decide)
  have e6 := twiddleOf_std (i := 2) (j := 3) hN (by omega) hgb (by decide)
  simp only [pow_zero, one_mul, Nat.add_zero, pow_one, show 2 ^ 2 = 4 by rfl] at e0 e1 e2 e3 e4 e5 e6
  rw [e0, e1, e2, e3, e4, e5, e6]

/-- **The lone-layer closure's block, in the driver's sweep**: `2^(layer - outer)` blocks of two slabs of
`2^(logD - layer - 1)` rows. -/
theorem LonePost.toSweep {S : Nat} {a : LoneArgs} {m m' : MachineData} (h : LonePost S a m m') {logD outer : Nat}
    (hN : a.N ≤ 63) (hD : logD ≤ a.N) (ho : outer ≤ a.layer) (hlt : a.layer < logD)
    (hrad : radixLayers (logD - a.layer) = 1)
    (hnb : a.nb = 2 ^ (a.layer - outer)) (hh : a.half = 2 ^ (logD - a.layer - 1))
    (hgb : a.sub * a.nb + a.b < 2 ^ a.layer)
    {p l : Nat} (hp : p / (2 * a.half) = a.b) (hl : l < a.n) :
    bufAt m'.dmem a.bufPtr a.n p l =
      sweep (AdditiveNtt.standard a.N) logD outer a.sub a.layer (bufAt m.dmem a.inPtr a.n) p l := by
  unfold sweep
  simp only [hrad, show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 2 by decide, ite_false]
  refine h.rows ?_ (by rw [hh]; congr 1; omega) hp hl
  rw [LoneArgs.tw, ← hnb, twiddleOf_eq _ _ _ hN (by omega) hgb]

end

/-! ## A sweep, block by block -/

/-- `kAt` reads only the word's bytes. -/
theorem bufAt_frame {d d' : DataMem} {W : BitVec 64 → Prop} (hs : SameOutside d d' W) {p : BitVec 64}
    {n r l : Nat} (hW : ∀ i < 8, ¬W (p + BitVec.ofNat 64 (8 * (r * n + l)) + BitVec.ofNat 64 i)) :
    bufAt d' p n r l = bufAt d p n r l := by
  unfold bufAt kAt
  rw [wordOf_congr fun i hi => hs _ (hW i hi)]

/-- **A row outside the block a call writes** keeps its words: the block `b` of `R` rows, the buffer
of `rows` rows of `n` words not wrapping and off the scratch stack. -/
theorem bufAt_outside {d d' : DataMem} {m : MachineData} {S : Nat} {p : BitVec 64} {n rows R b : Nat}
    (hs : SameOutside d d' fun x ↦ InRange (p + BitVec.ofNat 64 (8 * (b * (R * n)))) (8 * (R * n)) x ∨
      scratch m S x)
    (hnw : p.toNat + 8 * (rows * n) ≤ 2 ^ 64) (hb : (b + 1) * R ≤ rows)
    (hsc : ∀ i < 8 * (rows * n), ¬scratch m S (p + BitVec.ofNat 64 i))
    {r l : Nat} (hr : r < rows) (hl : l < n) (hrb : r / R ≠ b) :
    bufAt d' p n r l = bufAt d p n r l := by
  have hrn : (r + 1) * n ≤ rows * n := Nat.mul_le_mul_right n hr
  have hw : 8 * (r * n + l) + 8 ≤ 8 * (rows * n) := by rw [Nat.add_mul] at hrn; omega
  have hbn : (b + 1) * R * n ≤ rows * n := Nat.mul_le_mul_right n hb
  refine bufAt_frame hs fun i hi => ?_
  rw [addr_add]
  rintro (hin | hsc')
  · rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp [InRange] at hin
    have hx : ∀ x, x < 8 * (rows * n) → (p + BitVec.ofNat 64 x).toNat = p.toNat + x := fun x hx => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    have hbR : b * (R * n) + R * n ≤ rows * n := by
      calc _ = (b + 1) * R * n := by ring
        _ ≤ _ := hbn
    have hRn : 0 < R * n := Nat.mul_pos hR (by omega)
    rw [inRange_iff (by rw [hx _ (by omega)]; omega), hx _ (by omega), hx _ (by omega)] at hin
    rcases Nat.lt_or_gt_of_ne hrb with h1 | h1
    · have h2 : (r + 1) * n ≤ b * R * n := Nat.mul_le_mul_right n
        (by have := (Nat.div_lt_iff_lt_mul hR).mp h1; omega)
      have : r * n + n ≤ b * (R * n) := by
        calc _ = (r + 1) * n := by ring
          _ ≤ b * R * n := h2
          _ = _ := by ring
      omega
    · have h2 : (b + 1) * R * n ≤ r * n := Nat.mul_le_mul_right n
        (by have := (Nat.le_div_iff_mul_le hR).mp h1; omega)
      have : b * (R * n) + R * n ≤ r * n := by
        calc _ = (b + 1) * R * n := by ring
          _ ≤ _ := h2
      omega
  · exact hsc _ (by omega) hsc'

/-- **A sweep's buffer between calls**: in the buffer at `p` of `rows` rows of `n` words, the rows of the
blocks of `R` rows `done` says the swept `Sw`, the others `O`. -/
def Blocks (d : DataMem) (p : BitVec 64) (n rows R : Nat) (done : Nat → Bool) (Sw O : Buf) : Prop :=
  ∀ r < rows, ∀ l < n, bufAt d p n r l = if done (r / R) then Sw r l else O r l

/-- **No block swept yet.** -/
theorem Blocks.start (d : DataMem) (p : BitVec 64) (n rows R : Nat) (Sw : Buf) :
    Blocks d p n rows R (fun _ ↦ false) Sw (bufAt d p n) := fun _ _ _ _ => rfl

/-- **A call sweeps block `b`**: its rows the swept ones, the others kept. -/
theorem Blocks.step {d d' : DataMem} {p : BitVec 64} {n rows R : Nat} {done : Nat → Bool} {Sw O : Buf}
    (h : Blocks d p n rows R done Sw O) {b : Nat}
    (hnew : ∀ r < rows, r / R = b → ∀ l < n, bufAt d' p n r l = Sw r l)
    (hold : ∀ r < rows, r / R ≠ b → ∀ l < n, bufAt d' p n r l = bufAt d p n r l) :
    Blocks d' p n rows R (fun x ↦ done x || x == b) Sw O := fun r hr l hl => by
  by_cases hb : r / R = b
  · rw [hnew r hr hb l hl, hb]; simp
  · rw [hold r hr hb l hl, h r hr l hl]; simp [hb]

/-- The blocks done, restated. -/
theorem Blocks.congr {d : DataMem} {p : BitVec 64} {n rows R : Nat} {done done' : Nat → Bool} {Sw O : Buf}
    (h : Blocks d p n rows R done Sw O) (he : ∀ x, done x = done' x) : Blocks d p n rows R done' Sw O :=
  fun r hr l hl => by rw [h r hr l hl, he]

/-- **The blocks below `j` done, and block `j`**: the blocks below `j + 1`. -/
theorem Blocks.next {d d' : DataMem} {p : BitVec 64} {n rows R j : Nat} {Sw O : Buf}
    (h : Blocks d p n rows R (fun x ↦ decide (x < j)) Sw O)
    (hnew : ∀ r < rows, r / R = j → ∀ l < n, bufAt d' p n r l = Sw r l)
    (hold : ∀ r < rows, r / R ≠ j → ∀ l < n, bufAt d' p n r l = bufAt d p n r l) :
    Blocks d' p n rows R (fun x ↦ decide (x < j + 1)) Sw O :=
  (h.step hnew hold).congr fun x => by
    refine Bool.eq_iff_iff.mpr ?_; simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]; omega

/-- **Every block done**: the buffer is the swept one. -/
theorem Blocks.all {d : DataMem} {p : BitVec 64} {n nb R : Nat} {Sw O : Buf}
    (h : Blocks d p n (nb * R) R (fun x ↦ decide (x < nb)) Sw O) :
    ∀ r < nb * R, ∀ l < n, bufAt d p n r l = Sw r l := fun r hr l hl => by
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hr
  rw [h r hr l hl]
  simp [(Nat.div_lt_iff_lt_mul hR).mpr hr]

/-- **The blocks of the live rows done**: the buffer is the model's `liveMask` of the swept rows over
the old. -/
theorem Blocks.liveMask {d : DataMem} {p : BitVec 64} {n rows k : Nat} {rs : List Nat} {Sw O : Buf}
    (h : Blocks d p n rows (2 ^ k) (fun x ↦ rs.any fun q ↦ q / 2 ^ k == x) Sw O) :
    ∀ r < rows, ∀ l < n, bufAt d p n r l = liveMask (some rs) k Sw O r l := fun r hr l hl => by
  rw [h r hr l hl]; rfl

end

end ProverAsm.Commit.X64.RunLayers
