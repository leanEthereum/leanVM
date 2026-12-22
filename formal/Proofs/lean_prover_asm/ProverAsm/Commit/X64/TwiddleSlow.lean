module

public import ProverAsm.Commit.X64.TwiddleSlowLoops

/-!
# `AdditiveNttF64::twiddle` from `2^24` on (x86-64)

**`twiddle_slow`**: rustc's `twiddle(&self, layer, block)`, placed anywhere in the program, meets
`TwiddleSpec`'s contract for a block of `2^24` or more, given its constant pools (`TablesAt m
twiddleStack twiddleTables`, the hypothesis `prover-fv/a` adds to `TwiddlePre`). The entry blocks
(`b0`, `b4`, `b5`, `b6`, `b7`, `b8`, `b11`, `b13`) run by the symbolic executor in one environment
of the entry state (`envAt`): the frame, the table's 48 bytes, the six constant pools read-only.
They compute the row `r = dim - layer - 1`, its offset `dim r - r (r - 1) / 2` (`evalStart`), pass
the bounds checks, and set up the 16-wide loop (`I16` at `0`); `from16` runs the rest.
-/

namespace ProverAsm.Commit.X64.TwiddleSlow

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Runtime ProverAsm.Commit.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash

public section

/-! ## The entry blocks' values -/

section
variable [Kraken.Labels] {env : Env} {dim layer : Nat} (hd : env.load 1 40 8 = BitVec.ofNat 64 dim)
  (hsi : env.regs .rsi = BitVec.ofNat 64 layer) (hl : layer < dim) (hdim : dim ≤ 63)
include hd hsi hl hdim

theorem tS_eval : tS.eval env = BitVec.ofNat 64 (dim - layer - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [tS, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hd, hsi, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat]
  omega

theorem satS_eval : satS.eval env = BitVec.ofNat 64 (dim - layer - 1 - 1) := by
  simp only [satS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, tS_eval hd hsi hl hdim]
  have hu : (BitVec.ofNat 64 (dim - layer - 1)).ult (BitVec.ofNat 64 1) = decide (dim - layer - 1 < 1) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_decide]
    omega
  rw [hu]
  by_cases h : dim - layer - 1 < 1
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show dim - layer - 1 - 1 = 0 by omega]
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 (dim - layer - 1) - BitVec.ofNat 64 1).toNat = (BitVec.ofNat 64 (dim - layer - 1 - 1)).toNat
    rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

theorem hS_eval : hS.eval env = BitVec.ofNat 64 ((dim - layer - 1 - 1) * (dim - layer - 1) / 2) := by
  have hm : (dim - layer - 1 - 1) * (dim - layer - 1) ≤ 63 * 63 :=
    Nat.mul_le_mul (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [hS, Sym.eval, BinOp.apply, low_W64, ext_W64, satS_eval hd hsi hl hdim, tS_eval hd hsi hl hdim]
  rw [show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
    ← BitVec.ofNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem prodS_eval : prodS.eval env = BitVec.ofNat 64 (dim * (dim - layer - 1)) := by
  simp only [prodS, Sym.eval, BinOp.apply, low_W64, ext_W64, hd, tS_eval hd hsi hl hdim]
  rw [← BitVec.ofNat_mul]

theorem startS_eval : startS.eval env = BitVec.ofNat 64 (st0 dim layer) := by
  have hm : (dim - layer - 1 - 1) * (dim - layer - 1) ≤ dim * (dim - layer - 1) :=
    Nat.mul_le_mul (by omega) le_rfl
  have hP : dim * (dim - layer - 1) ≤ 63 * 63 := Nat.mul_le_mul hdim (by omega)
  simp only [startS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [prodS_eval hd hsi hl hdim, hS_eval hd hsi hl hdim, st0, evalStart_eq dim _ (by omega),
    Nat.mul_comm (dim - layer - 1) dim, Nat.mul_comm (dim - layer - 1) (dim - layer - 1 - 1)]
  generalize dim * (dim - layer - 1) = P at *
  generalize (dim - layer - 1 - 1) * (dim - layer - 1) = D at *
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 P - BitVec.ofNat 64 (D / 2)).toNat = (BitVec.ofNat 64 (P - D / 2)).toNat
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] hd hsi in
theorem st0_le : st0 dim layer ≤ 63 * 63 := by
  rw [st0, evalStart_eq dim _ (by omega)]
  have : (dim - layer - 1) * dim ≤ 63 * 63 := Nat.mul_le_mul (by omega) hdim
  omega

theorem rowS_eval {ev : BitVec 64} (he : env.load 1 8 8 = ev) : rowS.eval env = rowv ev dim layer := by
  have := st0_le hl hdim
  simp only [rowS, Sym.eval, BinOp.apply, low_W64, ext_W64, he, startS_eval hd hsi hl hdim, rowv]
  generalize st0 dim layer = s at *
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

theorem raxS_eval {ev : BitVec 64} (he : env.load 1 8 8 = ev) :
    raxS.eval env = rowv ev dim layer + BitVec.ofNat 64 96 := by
  have hm : (dim - layer - 1 - 1) * (dim - layer - 1) ≤ dim * (dim - layer - 1) :=
    Nat.mul_le_mul (by omega) le_rfl
  have hP : dim * (dim - layer - 1) ≤ 63 * 63 := Nat.mul_le_mul hdim (by omega)
  have hst : st0 dim layer = dim * (dim - layer - 1) - (dim - layer - 1 - 1) * (dim - layer - 1) / 2 := by
    rw [st0, evalStart_eq dim _ (by omega), Nat.mul_comm (dim - layer - 1) dim,
      Nat.mul_comm (dim - layer - 1) (dim - layer - 1 - 1)]
  have hH : (dim - layer - 1 - 1) * (dim - layer - 1) / 2 ≤ dim * (dim - layer - 1) :=
    (Nat.div_le_self _ _).trans hm
  simp only [raxS, Sym.eval, BinOp.apply, low_W64, ext_W64, he, prodS_eval hd hsi hl hdim,
    hS_eval hd hsi hl hdim, rowv]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl, hst]
  generalize dim * (dim - layer - 1) = P at *
  generalize (dim - layer - 1 - 1) * (dim - layer - 1) / 2 = H at *
  obtain ⟨Q, rfl⟩ : ∃ Q, P = H + Q := ⟨P - H, by omega⟩
  have e1 : BitVec.ofNat 64 (H + Q) * 8#64 = BitVec.ofNat 64 (8 * Q) + BitVec.ofNat 64 (8 * H) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_mul]; congr 1; omega
  have e2 : BitVec.ofNat 64 H <<< 3 = BitVec.ofNat 64 (8 * H) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = 8#64 from rfl, ← BitVec.ofNat_mul,
      Nat.mul_comm]
  have e3 : BitVec.ofNat 64 (8 * (H + Q - H + 1)) = BitVec.ofNat 64 (8 * Q) + 8#64 := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [e1, e2, e3, ← BitVec.add_assoc ev, BitVec.add_sub_cancel, show (104#64 : BitVec 64) = 8#64 + 96#64 from rfl]
  ac_rfl

omit hd hl hdim in
theorem lenS_eval (h1 : 1 ≤ layer) : lenS.eval env = BitVec.ofNat 64 (8 * layer - 8) := by
  simp only [lenS, Sym.eval, BinOp.apply, low_W64, ext_W64, hsi]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

omit hd hl hdim in
theorem layS_eval (h1 : 1 ≤ layer) (h64 : layer < 64) : layS.eval env = BitVec.ofNat 64 layer := by
  apply BitVec.eq_of_toNat_eq
  simp only [layS, Sym.eval, BinOp.apply, low_W64, ext_W64, lenS_eval hsi h1]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl, BitVec.toNat_add, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

omit [Kraken.Labels] hd hsi hl hdim in
theorem and16 : ∀ l < 64, BitVec.ofNat 64 l &&& BitVec.ofNat 64 4611686018427387888 = BitVec.ofNat 64 (n16 l) := by
  decide

omit hd hl hdim in
theorem n16S_eval (h1 : 1 ≤ layer) (h64 : layer < 64) : n16S.eval env = BitVec.ofNat 64 (n16 layer) := by
  simp only [n16S, Sym.eval, BinOp.apply, low_W64, ext_W64, layS_eval hsi h1 h64]
  exact and16 layer (by omega)

end

/-! ## Memory off the frame -/

/-- A byte of `len` bytes apart from the `n` bytes at `f` is not one of them. -/
theorem not_inRange {f a : BitVec 64} {n len i : Nat} (hf : f.toNat + n ≤ 2 ^ 64) (hw : a.toNat + len ≤ 2 ^ 64)
    (hap : Apart a len f n) (hi : i < len) : ¬ InRange f n (a + BitVec.ofNat 64 i) := by
  rw [inRange_iff hf, Sym.toNat_add_ofNat _ _ (by omega)]
  unfold Apart at hap
  omega

theorem bytesAt_keep {d d' : DataMem} {f a : BitVec 64} {n : Nat} {bs : List UInt8}
    (hout : ∀ x, ¬ InRange f n x → d'.get? x = d.get? x) (hf : f.toNat + n ≤ 2 ^ 64)
    (hw : a.toNat + bs.length ≤ 2 ^ 64) (hap : Apart a bs.length f n) (h : BytesAt d a bs) : BytesAt d' a bs :=
  fun i hi => (hout _ (not_inRange hf hw hap hi)).trans (h i hi)

theorem mapped_keep {d d' : DataMem} {f a : BitVec 64} {n len : Nat}
    (hout : ∀ x, ¬ InRange f n x → d'.get? x = d.get? x) (hf : f.toNat + n ≤ 2 ^ 64)
    (hw : a.toNat + len ≤ 2 ^ 64) (hap : Apart a len f n) (h : Mapped d a len) : Mapped d' a len :=
  fun i hi => by rw [hout _ (not_inRange hf hw hap hi)]; exact h i hi

/-! ## The entry blocks -/

section
variable [Kraken.Labels]

/-- A constant pool's address. -/
@[expose] def lab (l : Label) : BitVec 64 := (Kraken.label! l).toBitVec

/-- The frame, the table's 48 bytes, the six constant pools. -/
@[expose] def regions (m : MachineData) : List (BitVec 64 × Nat) :=
  [(fbase m, 32), (reg m .rdi, 48), (lab ".LCPI638_0", 32), (lab ".LCPI638_1", 8), (lab ".LCPI638_2", 8),
    (lab ".LCPI638_3", 8), (lab ".LCPI638_4", 8), (lab ".LCPI638_5", 8)]

/-- The entry blocks' environment: all but the frame read-only. -/
@[expose] def envAt (m : MachineData) : Env :=
  { Env.ofMachine m (regions m) with roRegions := [1, 2, 3, 4, 5, 6, 7] }

end

theorem h25_of {layer block : Nat} (h24 : 2 ^ 24 ≤ block) (hb : block < 2 ^ layer) : 25 ≤ layer := by
  by_contra h
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show layer ≤ 24 by omega)
  omega

theorem hend_of {dim layer : Nat} (hl : layer < dim) : st0 dim layer + 1 + layer ≤ (nttEvals dim).length := by
  have h := evalStart_mono dim (dim - layer - 1 + 1) dim (by omega)
  rw [nttEvals, length_flatMap_evalRow]
  rw [evalStart_succ] at h
  rw [st0]
  omega

/-- **`twiddle` from `2^24` on meets its contract**, given its constant pools. -/
theorem twiddle_slow [Host] {k : Nat} (hp : Placed code k) {dim layer block : Nat} (h24 : 2 ^ 24 ≤ block) :
    Spec (Kraken.label! twiddleLabel)
      (fun m => TwiddlePre dim layer block m ∧ TablesAt m twiddleStack twiddleTables)
      (TwiddlePost dim layer block) := by
  intro m ⟨hpre, htab⟩
  obtain ⟨hstk, ⟨ev, tb, hntt, hoff⟩, hdim, hrsi, hl, hrdx, hb⟩ := hpre
  obtain ⟨⟨⟨cap, hcap, hev, hlen, -⟩, hks⟩, ⟨cap2, hcap2, htb, hcnt, -⟩, -⟩ := hntt
  have hoffP := hoff _ List.mem_cons_self
  have hoffE := hoff (ev, 8 * (nttEvals dim).length) (by simp [nttRegions])
  simp only [OffStack, NoWrap, twiddleStack, nttBytes] at hoffP hoffE
  obtain ⟨hs24, hs8, hsmap⟩ := hstk
  have hs24 : 24 ≤ (rspOf m).toNat := hs24
  have hsmap : Mapped m.dmem (fbase m) 32 := hsmap
  have h25 := h25_of h24 hb
  set p := reg m .rdi with hpdef
  have hfb : (fbase m).toNat = (rspOf m).toNat - 24 := by
    rw [fbase, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hf32 : (fbase m).toNat + 32 ≤ 2 ^ 64 := by rw [hfb]; omega
  have hsf : rspOf m - BitVec.ofNat 64 24 = fbase m := rfl
  rw [hsf] at hoffP hoffE
  have hword : ∀ t < 6, ∃ n, UsizeAt m.dmem (p + BitVec.ofNat 64 (8 * t)) n := by
    have e : ∀ t, off p (8 * t) = p + BitVec.ofNat 64 (8 * t) := fun _ => rfl
    have e24 : ∀ t, off (off p 24) (8 * t) = p + BitVec.ofNat 64 (8 * (3 + t)) := fun t => by
      rw [off, off, Sym.addr_add]; congr 2; omega
    intro t ht
    match t, ht with
    | 0, _ => exact ⟨_, by simpa using hcap⟩
    | 1, _ => exact ⟨_, by rw [← e]; exact hev⟩
    | 2, _ => exact ⟨_, by rw [← e]; exact hlen⟩
    | 3, _ => exact ⟨_, by rw [show 8 * 3 = 8 * (3 + 0) from rfl, ← e24]; simpa using hcap2⟩
    | 4, _ => exact ⟨_, by rw [show 8 * 4 = 8 * (3 + 1) from rfl, ← e24]; exact htb⟩
    | 5, _ => exact ⟨_, by rw [show 8 * 5 = 8 * (3 + 2) from rfl, ← e24]; exact hcnt⟩
  have hpmap : Mapped m.dmem p 48 := fun i hi => by
    obtain ⟨n, hn⟩ := hword (i / 8) (by omega)
    have := Twiddle.UsizeAt.mapped hn (i := i % 8) (by omega)
    rwa [Sym.addr_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  have T : ∀ l bs, (l, bs) ∈ twiddleTables → ∀ n, bs.length = n →
      Mapped m.dmem (lab l) n ∧ NoWrap (lab l) n ∧ Apart (fbase m) 32 (lab l) n := by
    intro l bs ht n hn
    obtain ⟨-, ⟨hM, hW, hA⟩, -⟩ := htab _ ht
    subst hn
    refine ⟨hM, hW, ?_⟩
    have hA : Apart (lab l) bs.length (fbase m) 32 := hA
    unfold Apart at hA ⊢; omega
  have T0 := T _ _ (show (".LCPI638_0", [0, 1, 2, 3].flatMap wordBytes) ∈ twiddleTables by simp [twiddleTables]) 32
    (by simp [length_wordBytes])
  have T1 := T _ _ (show (".LCPI638_1", wordBytes 4) ∈ twiddleTables by simp [twiddleTables]) 8 (length_wordBytes _)
  have T2 := T _ _ (show (".LCPI638_2", wordBytes 8) ∈ twiddleTables by simp [twiddleTables]) 8 (length_wordBytes _)
  have T3 := T _ _ (show (".LCPI638_3", wordBytes 12) ∈ twiddleTables by simp [twiddleTables]) 8 (length_wordBytes _)
  have T4 := T _ _ (show (".LCPI638_4", wordBytes 63) ∈ twiddleTables by simp [twiddleTables]) 8 (length_wordBytes _)
  have T5 := T _ _ (show (".LCPI638_5", wordBytes 16) ∈ twiddleTables by simp [twiddleTables]) 8 (length_wordBytes _)
  let env := envAt m
  have hreg : env.regions = regions m := rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hsmap, hf32⟩, ⟨hpmap, hoffP.1⟩, ⟨T0.1, T0.2.1⟩, ⟨T1.1, T1.2.1⟩, ⟨T2.1, T2.2.1⟩,
      ⟨T3.1, T3.2.1⟩, ⟨T4.1, T4.2.1⟩, ⟨T5.1, T5.2.1⟩, trivial⟩ ?_
    intro a b x y n n' hro hne h1 h2
    rw [hreg] at h1 h2
    rcases a with _ | a
    · simp only [regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b <;>
        simp only [regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq,
          List.getElem?_nil, reduceCtorEq] at h2
      · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ := h2
        have := hoffP.2; unfold Apart at this ⊢; rw [← hpdef]; omega
      · obtain ⟨rfl, rfl⟩ := h2; exact T0.2.2
      · obtain ⟨rfl, rfl⟩ := h2; exact T1.2.2
      · obtain ⟨rfl, rfl⟩ := h2; exact T2.2.2
      · obtain ⟨rfl, rfl⟩ := h2; exact T3.2.2
      · obtain ⟨rfl, rfl⟩ := h2; exact T4.2.2
      · obtain ⟨rfl, rfl⟩ := h2; exact T5.2.2
    · rcases a with _ | _ | _ | _ | _ | _ | _ | a
      all_goals first
        | exact (hro (by show _ ∈ [1, 2, 3, 4, 5, 6, 7]; decide)).elim
        | simp only [regions, List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h1
  -- The values the entry blocks read.
  have hbl : block < 2 ^ 64 := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
  have hsi : env.regs .rsi = BitVec.ofNat 64 layer := by
    show reg m .rsi = _
    apply BitVec.eq_of_toNat_eq; rw [hrsi, BitVec.toNat_ofNat]; omega
  have hdx : env.regs .rdx = BitVec.ofNat 64 block := by
    show reg m .rdx = _
    apply BitVec.eq_of_toNat_eq; rw [hrdx, BitVec.toNat_ofNat]; omega
  have hd : env.load 1 40 8 = BitVec.ofNat 64 dim := by
    refine Twiddle.UsizeAt.load ?_
    show UsizeAt m.dmem (p + BitVec.ofNat 64 40) dim
    rw [show p + BitVec.ofNat 64 40 = off (off p 24) 16 by rw [off, off, Sym.addr_add]]
    exact hcnt
  have he : env.load 1 8 8 = ev := by
    have h8 : UsizeAt env.mem0 (env.base 1 + BitVec.ofNat 64 8) ev.toNat := hev
    rw [Twiddle.UsizeAt.load h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hn : env.load 1 16 8 = BitVec.ofNat 64 (nttEvals dim).length := Twiddle.UsizeAt.load hlen
  -- The entry state.
  have kb : ∀ (r : Nat) (l : Label) (ws : List UInt64), env.base r = lab l →
      BytesAt m.dmem (lab l) (ws.flatMap wordBytes) → ∀ t < ws.length, ∀ i < 8,
      env.mem0.get? (env.base r + BitVec.ofNat 64 (8 * t + i)) =
        some (byteOf ((Sym.lit (ws.getD t 0).toNat).eval env) i) := by
    intro r l ws hbase hB t ht i hi
    rw [hbase]
    refine (bytesAt_word hB ht hi).trans ?_
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [Sym.eval]
  have hB : ∀ l bs, (l, bs) ∈ twiddleTables → BytesAt m.dmem (lab l) bs := fun l bs ht => (htab _ ht).1
  have hB0 := hB _ _ (show (".LCPI638_0", [0, 1, 2, 3].flatMap wordBytes) ∈ twiddleTables by simp [twiddleTables])
  have hB1 : BytesAt m.dmem (lab ".LCPI638_1") ([4].flatMap wordBytes) := by
    simpa using hB _ _ (show (".LCPI638_1", wordBytes 4) ∈ twiddleTables by simp [twiddleTables])
  have hB2 : BytesAt m.dmem (lab ".LCPI638_2") ([8].flatMap wordBytes) := by
    simpa using hB _ _ (show (".LCPI638_2", wordBytes 8) ∈ twiddleTables by simp [twiddleTables])
  have hB3 : BytesAt m.dmem (lab ".LCPI638_3") ([12].flatMap wordBytes) := by
    simpa using hB _ _ (show (".LCPI638_3", wordBytes 12) ∈ twiddleTables by simp [twiddleTables])
  have hB4 : BytesAt m.dmem (lab ".LCPI638_4") ([63].flatMap wordBytes) := by
    simpa using hB _ _ (show (".LCPI638_4", wordBytes 63) ∈ twiddleTables by simp [twiddleTables])
  have hB5 : BytesAt m.dmem (lab ".LCPI638_5") ([16].flatMap wordBytes) := by
    simpa using hB _ _ (show (".LCPI638_5", wordBytes 16) ∈ twiddleTables by simp [twiddleTables])
  have hal : (lab ".LCPI638_0").toNat % 32 = 0 := by
    have := (htab _ (show (".LCPI638_0", [0, 1, 2, 3].flatMap wordBytes) ∈ twiddleTables by
      simp [twiddleTables])).2.2
    exact (by simpa [tableAlign] using this : (Kraken.label! ".LCPI638_0").toBitVec.toNat % 32 = 0)
  have halign : ((alignFact 2 32).1.eval env).toNat < (alignFact 2 32).2 := by
    simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show env.base 2 = lab ".LCPI638_0" from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      BitVec.toNat_and, show (BitVec.ofNat 64 (32 - 1)).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hm0 : Match env (initRo [1, 2, 3, 4, 5, 6, 7] [32, 48, 32, 8, 8, 8, 8, 8]
      [(.rsp, .ptr 0 24), (.rdi, .ptr 1 0)] (labels := lcpi)) m :=
    match_ofMachine_ro (sregions := [32, 48, 32, 8, 8, 8, 8, 8])
      (known := [(.rsp, .ptr 0 24), (.rdi, .ptr 1 0)]) (labels := lcpi) (bounds := []) (aliases := [])
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨by show rspOf m = rspOf m - BitVec.ofNat 64 24 + BitVec.ofInt 64 24; bv_omega,
        by show p = p + BitVec.ofInt 64 0; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ trivial trivial
  have hm : Match env preS m :=
    hm0 |>.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .lit 0) (kb 2 _ _ rfl hB0 0 (by decide))
      |>.withKnownBytes (r := 2) (off := 8) (n := 8) (v := .lit 1) (kb 2 _ _ rfl hB0 1 (by decide))
      |>.withKnownBytes (r := 2) (off := 16) (n := 8) (v := .lit 2) (kb 2 _ _ rfl hB0 2 (by decide))
      |>.withKnownBytes (r := 2) (off := 24) (n := 8) (v := .lit 3) (kb 2 _ _ rfl hB0 3 (by decide))
      |>.withKnownBytes (r := 3) (off := 0) (n := 8) (v := .lit 4) (kb 3 _ _ rfl hB1 0 (by decide))
      |>.withKnownBytes (r := 4) (off := 0) (n := 8) (v := .lit 8) (kb 4 _ _ rfl hB2 0 (by decide))
      |>.withKnownBytes (r := 5) (off := 0) (n := 8) (v := .lit 12) (kb 5 _ _ rfl hB3 0 (by decide))
      |>.withKnownBytes (r := 6) (off := 0) (n := 8) (v := .lit 63) (kb 6 _ _ rfl hB4 0 (by decide))
      |>.withKnownBytes (r := 7) (off := 0) (n := 8) (v := .lit 16) (kb 7 _ _ rfl hB5 0 (by decide))
      |>.withBound halign
      |>.withVReg .mm2 (vecOk_vin' rfl) |>.withVReg .mm9 (vecOk_vin' rfl)
      |>.withVReg .mm10 (vecOk_vin' rfl) |>.withVReg .mm11 (vecOk_vin' rfl)
  -- `b0`: the block is `2^24` or more.
  have hlen' : (nttEvals dim).length < 2 ^ 64 := by have := hks.1; unfold NoWrap at this; omega
  have hend := hend_of hl
  have hs := st0_le hl hdim
  have e1 : BitVec.ofNat 64 layer + 1#64 = BitVec.ofNat 64 (layer + 1) := (BitVec.ofNat_add _ _).symm
  have e2 : BitVec.ofNat 64 (layer + 1) + BitVec.ofNat 64 (st0 dim layer) = BitVec.ofNat 64 (layer + 1 + st0 dim layer) :=
    (BitVec.ofNat_add _ _).symm
  have hlbl : Kraken.label! twiddleLabel = Host.addrOf (k + b0Offset) := hp.label entry_at
  rw [hlbl]
  refine exec_then_ro (b0_in_code.trans hp.1 (by simp [b0])) q0.run hwf
    (fun _ h => by rw [q0_exit] at h; cases h) hm fun s0 hm0' hpc0 => ?_
  rw [q0_exit] at hpc0
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc0
  have hpc0 : s0.pc = Host.addrOf (k + b4Offset) := by
    rw [hpc0]; split <;> rename_i hc
    · exact hp.label label_1_at
    · exfalso; simp [BitVec.ult, hdx] at hc; omega
  -- `b4`: no carry in the row's end.
  refine Twiddle.exec_at_ro (b4_in_code.trans hp.1 (by simp [b4])) q4.run hwf
    (fun _ h => by rw [q4_exit] at h; cases h) hpc0 (by rw [q0_after]; exact hm0') fun s4 hm4 hpc4 => ?_
  rw [q4_exit] at hpc4
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc4
  have hpc4 : s4.pc = Host.addrOf (k + b5Offset) := by
    rw [hpc4]; split <;> rename_i hc
    · exfalso
      simp only [BinOp.apply, hsi, startS_eval hd hsi hl hdim, low_W64, ext_W64, e1, e2, BitVec.unsigned,
        BitVec.toNat_ofNat, Width.bits, bne_iff_ne, ne_eq] at hc
      exact hc (by push_cast; omega)
    · rw [Nat.add_assoc, b4_next]
  -- `b5`: the row ends within the evaluations.
  refine Twiddle.exec_at_ro (b5_in_code.trans hp.1 (by simp [b5])) q5.run hwf
    (fun _ h => by rw [q5_exit] at h; cases h) hpc4 (by rw [q4_after]; exact hm4) fun s5 hm5 hpc5 => ?_
  rw [q5_exit] at hpc5
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc5
  have hpc5 : s5.pc = Host.addrOf (k + b6Offset) := by
    rw [hpc5]; split <;> rename_i hc
    · exfalso
      simp [endS, Sym.eval, BinOp.apply, BitVec.ult, hsi, hn, startS_eval hd hsi hl hdim] at hc
      rw [e1, e2] at hc
      exact hc.2 (congrArg _ (by omega))
    · rw [Nat.add_assoc, b5_next]
  -- `b6`: `layer + 1` is not zero.
  refine Twiddle.exec_at_ro (b6_in_code.trans hp.1 (by simp [b6])) q6.run hwf
    (fun _ h => by rw [q6_exit] at h; cases h) hpc5 (by rw [q5_after]; exact hm5) fun s6 hm6 hpc6 => ?_
  rw [q6_exit] at hpc6
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc6
  have hpc6 : s6.pc = Host.addrOf (k + b7Offset) := by
    rw [hpc6]; split <;> rename_i hc
    · exfalso
      simp [BinOp.apply, hsi] at hc
      rw [e1] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat] at this
      simp at this; omega
    · rw [Nat.add_assoc, b6_next]
  -- `b7`: `layer` is not zero.
  refine Twiddle.exec_at_ro (b7_in_code.trans hp.1 (by simp [b7])) q7.run hwf
    (fun _ h => by rw [q7_exit] at h; cases h) hpc6 (by rw [q6_after]; exact hm6) fun s7 hm7 hpc7 => ?_
  rw [q7_exit] at hpc7
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc7
  have hpc7 : s7.pc = Host.addrOf (k + b8Offset) := by
    rw [hpc7]; split <;> rename_i hc
    · exfalso
      simp [BinOp.apply, hsi] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat] at this
      simp at this; omega
    · rw [Nat.add_assoc, b7_next]
  -- `b8`, `b11`: `layer` is 4 or more, then 16 or more.
  refine Twiddle.exec_at_ro (b8_in_code.trans hp.1 (by simp [b8])) q8.run hwf
    (fun _ h => by rw [q8_exit] at h; cases h) hpc7 (by rw [q7_after]; exact hm7) fun s8 hm8 hpc8 => ?_
  rw [q8_exit] at hpc8
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc8
  have hpc8 : s8.pc = Host.addrOf (k + b11Offset) := by
    rw [hpc8]; split <;> rename_i hc
    · exact hp.label label_8_at
    · exfalso; simp [BitVec.ult, lenS_eval hsi (show 1 ≤ layer by omega)] at hc; omega
  refine Twiddle.exec_at_ro (b11_in_code.trans hp.1 (by simp [b11])) q11.run hwf
    (fun _ h => by rw [q11_exit] at h; cases h) hpc8 (by rw [q8_after]; exact hm8) fun s11 hm11 hpc11 => ?_
  rw [q11_exit] at hpc11
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc11
  have hpc11 : s11.pc = Host.addrOf (k + b13Offset) := by
    rw [hpc11]; split <;> rename_i hc
    · exact hp.label label_10_at
    · exfalso; simp [BitVec.ult, lenS_eval hsi (show 1 ≤ layer by omega)] at hc; omega
  -- `b13`: the 16-wide loop's set-up.
  refine Twiddle.exec_at_ro (b13_in_code.trans hp.1 (by simp [b13])) q13.run hwf
    (fun _ h => by rw [q13_exit] at h; cases h) hpc11 (by rw [q11_after]; exact hm11) fun s13 hm13 hpc13 => ?_
  rw [q13_exit] at hpc13
  simp only [PcOk] at hpc13
  -- Memory: the pushes in the frame.
  have hout : ∀ x, ¬ InRange (fbase m) 24 x → s13.data.dmem.get? x = m.dmem.get? x := fun x hx =>
    hm13.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb', h1, h2⟩ => hx (by
      have := List.all_eq_true.mp q13_mem w hw
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      obtain ⟨hr0, hle⟩ := this
      rw [hr0, hreg] at hb'
      simp only [regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [inRange_iff (by omega)]
      omega)
  have hf24 : (fbase m).toNat + 24 ≤ 2 ^ 64 := by omega
  have ap24 : ∀ {a : BitVec 64} {n : Nat}, Apart a n (fbase m) (24 + 8) → Apart a n (fbase m) 24 := fun h => by
    unfold Apart at h ⊢; omega
  have c : Ctx m s13.data.dmem dim layer block ev :=
    { hdim, hl, hb, h25, hend
      ks := ⟨hks.1, bytesAt_keep hout hf24 (by rw [Twiddle.length_flatMap_toBytes]; exact hks.1)
        (by rw [Twiddle.length_flatMap_toBytes]; exact ap24 hoffE.2) hks.2⟩
      s24 := hs24
      s8 := hs8
      fmap := fun i hi => hm13.kept_ro hwf _ (hsmap i hi)
      same := fun x hx => hout x hx
      kept := hm13.kept_ro hwf
      rmap := fun i hi => by
        have := hsmap (24 + i) (by omega)
        rwa [show fbase m + BitVec.ofNat 64 (24 + i) = rspOf m + BitVec.ofNat 64 i by
          rw [fbase, ← Sym.addr_add]; bv_omega] at this
      rbx := fun i hi => by
        rw [hm13.mem 0 (fbase m) 32 rfl (8 + i) (by omega)]
        unfold memByte
        rw [(q13_pushes i hi).2]
        rfl
      r14 := fun i hi => by
        rw [hm13.mem 0 (fbase m) 32 rfl (16 + i) (by omega)]
        unfold memByte
        rw [(q13_pushes i hi).1]
        rfl
      tab := fun t ht => by
        obtain ⟨hB, ⟨hM, hW, hA⟩, -⟩ := htab t ht
        have hA : Apart (Kraken.label! t.1).toBitVec t.2.length (fbase m) (24 + 8) := hA
        exact ⟨bytesAt_keep hout hf24 hW (ap24 hA) hB, mapped_keep hout hf24 hW (ap24 hA) hM, hW⟩ }
  -- The 16-wide loop's head.
  obtain ⟨hax, hbx, hcx, hdx', hdi, hsi', hr8, hr9, hr10, hr11, hr14, hsp, hbp, hr12, hr13, hr15⟩ := q13_regs
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11⟩ := q13_vregs
  have h1 : 1 ≤ layer := by omega
  have h64 : layer < 64 := by omega
  have hz : ∀ {r : RegMm}, q13.out.vreg r = some [.lit 0, .lit 0] → ∀ j, j < 4 →
      lane64 (s13.data.zmms.get512 r) j = 0#64 := fun h j hj => by
    rw [lane_lit hm13 h (by omega)]
    obtain _ | _ | _ | _ | j := j <;> rfl
  have hbc : ∀ {r : RegMm} {v : Nat}, q13.out.vreg r = some (bc (.lit v)) → ∀ j, j < 4 →
      lane64 (s13.data.zmms.get512 r) j = BitVec.ofNat 64 v := fun h j hj => by
    rw [lane_lit hm13 h (by omega), vlaneAt_bc hj]; rfl
  exact from16 hp c (i := 0)
    { mem := rfl
      df := hm13.df.trans hm.df.symm
      rsp := (hm13.regs _ _ hsp).trans (by
        show env.base 0 + BitVec.ofInt 64 0 = _
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)
      rbp := hm13.regs _ _ hbp
      r12 := hm13.regs _ _ hr12
      r13 := hm13.regs _ _ hr13
      r15 := hm13.regs _ _ hr15
      rdx := (hm13.regs _ _ hdx').trans hdx
      r8 := (hm13.regs _ _ hr8).trans he
      r10 := (hm13.regs _ _ hr10).trans (rowS_eval hd hsi hl hdim he)
      r11 := (hm13.regs _ _ hr11).trans (layS_eval hsi h1 h64)
      rsi := (hm13.regs _ _ hsi').trans hsi
      rdi := (hm13.regs _ _ hdi).trans (startS_eval hd hsi hl hdim)
      z0 := by rw [lane_lit hm13 hv0 (by decide)]; exact hdx
      pc := by rw [hpc13, Nat.add_assoc, b13_next]
      rax := (hm13.regs _ _ hax).trans (raxS_eval hd hsi hl hdim he)
      r14 := hm13.regs _ _ hr14
      rcx := (hm13.regs _ _ hcx).trans (n16S_eval hsi h1 h64)
      r9 := (hm13.regs _ _ hr9).trans (by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, rowS_eval hd hsi hl hdim he, n16S_eval hsi h1 h64]
        rw [← BitVec.ofNat_mul, Nat.mul_comm])
      rbx := hm13.regs _ _ hbx
      z1 := fun j hj => by rw [lane_lit hm13 hv1 (by omega), vlaneAt_bc hj]; exact hdx
      z3 := fun j hj => by
        rw [lane_lit hm13 hv3 (by omega)]
        obtain _ | _ | _ | _ | j := j <;> first | rfl | omega
      z4 := hbc hv4
      z5 := hbc hv5
      z6 := hbc hv6
      z7 := hbc hv7
      z8 := hbc hv8
      acc := by
        have h2 := hz hv2; have h9 := hz hv9; have h10 := hz hv10; have h11 := hz hv11
        simp (disch := decide) only [X16, q16, h2, h9, h10, h11, BitVec.xor_zero]
        rfl
      i16 := rfl
      lt := by unfold n16; omega }

end

end ProverAsm.Commit.X64.TwiddleSlow
