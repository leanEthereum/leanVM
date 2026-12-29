module

public import ProverAsm.Bus.X64.LayoutTables.Placed.S1

/-!
# `placed`: the terms' table

From `cA1` (the sum `acc + prod(f, out(k), 0)` at the frame's 40, moved to 280): the table of
`keccak_place_limb(c, k)`'s four `(tag, value)` pairs at the frame's 152 (`ents`): a fill column alone when the
limb is below or past the write, else the general case through `cW`, the switch table's byte and the input words'
columns (`mid_ents`). The three other leaves (the switch's bounds checks, `past = 8`) contradict their conditions.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure8

set_option Elab.async false

@[expose] public section

/-- The table's four pairs, from the ghosts 40 to 45 (the cuts' words at the frame's 152). -/
def ents (g : Nat → BitVec 64) : List (Nat × Nat) :=
  [(1, (g 40).toNat), ((g 41).toNat, (g 42).toNat), ((g 43).toNat, 4), ((g 44).toNat, (g 45).toNat)]

/-- The ghosts with the table `es`. -/
def GE (place : List Nat) (c : Nat) (es : List (Nat × Nat)) (g : Nat → BitVec 64) : Prop :=
  GB place c g ∧ ents g = es

/-- `k` and `c` as an environment. -/
abbrev EKC (k c : Nat) : Env := envKC (BitVec.ofNat 64 k) (BitVec.ofNat 64 c)

/-- The value of a symbol of `k` and `c` alone. -/
abbrev vKC (k c : Nat) (s : Sym) : BitVec 64 := @Sym.eval noLabels (EKC k c) s

/-- The ghosts at the switch's load: `c`, `f`, and the switch's values. -/
def GW (place : List Nat) (k c : Nat) (g : Nat → BitVec 64) : Prop :=
  GB place c g ∧ g 30 = vKC k c idxS ∧ g 31 = vKC k c belowS ∧
    UnOp.apply .trunc .W8 (g 32) = UnOp.apply .trunc .W8 (vKC k c (gtS oS k8S)) ∧ g 33 = vKC k c pastPosS ∧
    g 34 = vKC k c pastPosS ∧ g 35 = vKC k c lastS

theorem idx_kc : ∀ k < 26, ∀ c < 8, 2 * c < 8 * k + 8 → 8 * k < 2 * c + 20 →
    vKC k c idxS = BitVec.ofNat 64 (8 * k + 6 - 2 * c) ∧ 8 * k + 6 - 2 * c < 25 := by
  decide +kernel

/-- **The general case's table**, as the code builds it from `k` and `c`. -/
theorem mid_ents : ∀ k < 26, ∀ c < 8, 2 * c < 8 * k + 8 → 8 * k < 2 * c + 20 →
    [(1, swBytes.getD (8 * k + 6 - 2 * c) 0),
      ((BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8 (vKC k c (gtS oS k8S)))).toNat,
        (BinOp.apply .add .W64 (BitVec.ofNat 64 99) (BinOp.apply .shr .W64 (vKC k c belowS)
          (BitVec.ofNat 64 1))).toNat),
      ((vKC k c pastPosS).toNat, 4), ((vKC k c pastPosS).toNat, (vKC k c lastS).toNat)].filterMap entSel =
      keccakPlaceLimbRs c k := by
  decide +kernel

theorem sw_lt : ∀ i < 25, swBytes.getD i 0 < 256 := by decide

theorem zext_byte : ∀ x < 256, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
  decide +kernel

theorem trunc_merge (x y : BitVec 64) :
    UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x y) = UnOp.apply .trunc .W8 y := by
  simp only [UnOp.apply, BinOp.apply, ext, low, BitVec.replaceLow, Width.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth]
  erw [BitVec.getLsbD_append]
  by_cases h8 : i < 8 <;> simp [h8, hi]

/-- **A symbol of `k` and `c` alone**: its value is its value in `EKC`. -/
theorem eval_kc [Kraken.Labels] {env : Env} {s : Sym}
    (he : s.eval env = @Sym.eval noLabels (envKC (env.vars 2) (env.vars 22)) s) {k c : Nat}
    (h2 : env.vars 2 = BitVec.ofNat 64 k) (h22 : env.vars 22 = BitVec.ofNat 64 c) : s.eval env = vKC k c s := by
  rw [he, h2, h22]

/-- The tag the terms' loop tests, of the pair `i` (ghost 24). -/
def tagS : Sym :=
  .ite (.cmp .eq .W64 (.var 24) (.lit 0)) (.load 0 152 4) (.ite (.cmp .eq .W64 (.var 24) (.lit 1)) (.load 0 168 4)
    (.ite (.cmp .eq .W64 (.var 24) (.lit 2)) (.load 0 184 4) (.load 0 200 4)))

theorem sw_mem : ∀ i < 25, (⟨7, i, 1, .lit (swBytes.getD i 0)⟩ : Write) ∈ cW.words := by decide +kernel

theorem sw_none : ∀ i < 25, findWrite 7 (i + 0) cW.S.mem = none := by decide +kernel

theorem entW_mem : ∀ w ∈ entW, w ∈ cT1.words := by decide +kernel

theorem entW_none : ∀ w ∈ entW, ∀ t < 8, findWrite 0 (w.off + t) cT1.S.mem = none := by decide +kernel

theorem ite_eq_lit [Kraken.Labels] {env : Env} {i j : Nat} (h : env.vars 24 = BitVec.ofNat 64 i) (a b : Sym) :
    (Sym.ite (.cmp .eq .W64 (.var 24) (.lit j)) a b).eval env =
      if (BitVec.ofNat 64 i == BitVec.ofNat 64 j) = true then a.eval env else b.eval env := by
  show (if CmpOp.apply .eq .W64 (env.vars 24) (BitVec.ofNat 64 j) = true then a.eval env else b.eval env) = _
  rw [h, eq_apply]

theorem eq32_one (x : Nat) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 (x % 2 ^ 32)) (BitVec.ofNat 64 1) = decide (x % 2 ^ 32 = 1) := by
  simp only [CmpOp.apply, low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {place : List Nat} {fb : FormRs}
  {tb : Option Node} {m0 : MachineData}

/-- **A cut's word, as the cut loads its low `m` bytes.** -/
theorem cut_load {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S σ0 tb m0 c P g st) {w : Write} (hw : w ∈ c.words) {b : BitVec 64} {n : Nat}
    (hb : (c.envAt k g st.data).regions[w.r]? = some (b, n)) (hn : w.off + w.n ≤ n)
    (hnone : ∀ i < w.n, findWrite w.r (w.off + i) c.S.mem = none) {m : Nat} (hm : m ≤ w.n) :
    (c.envAt k g st.data).load w.r w.off m =
      BitVec.ofNat 64 ((w.v.eval (c.envAt k g st.data)).toNat % 2 ^ (8 * m)) :=
  ProverAsm.Bus.X64.LayoutOf.DyingNext.load_bytes fun i hi => by
    rw [Env.base_eq hb, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact known_byte hA hA.m hw hb hn hnone i (by omega)

/-- The facts at the table's first term: the sum at the frame's 280, the table `es`. -/
abbrev HT0 (rt : Runtime) (σ0 : RtState) (place : List Nat) (fb : FormRs) (tb : Option Node) (m0 : MachineData)
    (c : Nat) (es : List (Nat × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Held rt (σT σ0 tb) m0 384 (GE place c es) (rP [(280, sum1 place fb (kOf m0) c)]) [] g d ∧ XR m0 True 280 d

/-- **The table**, from `cA1`: a fill column alone (to `cT0`), else the general case (to `cW`). -/
theorem a1_step (hp : Placed code k) (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {c : Nat}
    (hc : c < 8) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cA1 (fun g d => Held rt (σT σ0 tb) m0 384 (GB place c)
      (rP [(40, sum1 place fb (kOf m0) c)]) [] g d ∧ XR m0 True 40 d) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ es, es.filterMap entSel = keccakPlaceLimbRs c (kOf m0) ∧ ∃ g', AtP k S σ0 tb m0 cT0
        (HT0 rt σ0 place fb tb m0 c es) g' st') ∨
      (2 * c < 8 * kOf m0 + 8 ∧ 8 * kOf m0 < 2 * c + 20 ∧ ∃ g', AtP k S σ0 tb m0 cW
        (fun g d => Held rt (σT σ0 tb) m0 384 (GW place (kOf m0) c) (rP [(280, sum1 place fb (kOf m0) c)]) [] g d ∧
          XR m0 True 280 d) g' st')) st := by
  have hk := k_lt h
  have h2 := g2 hA
  obtain ⟨h22, h23⟩ : GB place c g := hA.p.1.2.1
  have hm0 := a1_mv0
  have hm1 := a1_mv1
  have hm5 := a1_mv5
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wA1 ⟨trivial, trivial, rfl, rfl, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ => .done _ (.inl ?_), fun st' ⟨hm, hcd, hpc⟩ => .done _ (.inl ?_),
      fun st' ⟨hm, hcd, hpc⟩ => (kc_of (Q := fun _ _ => False) hcd rfl (by decide +kernel) hk hc h2 h22).elim,
      fun st' ⟨hm, hcd, hpc⟩ => (kc_of (Q := fun _ _ => False) hcd rfl (by decide +kernel) hk hc h2 h22).elim,
      fun st' ⟨hm, hcd, hpc⟩ => (kc_of (Q := fun _ _ => False) hcd rfl (by decide +kernel) hk hc h2 h22).elim,
      fun st' ⟨hm, hcd, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · -- below the write: `fill_b`
    have hb : 8 * kOf m0 + 8 ≤ 2 * c :=
      kc_of (Q := fun k c => 8 * k + 8 ≤ 2 * c) hcd rfl (by decide +kernel) hk hc h2 h22
    refine ⟨ents (gOf (σFill 16) (cA1.envAt k g st.data)), ?_, gOf (σFill 16) (cA1.envAt k g st.data), ?_⟩
    · rw [limb_below c hc _ hk hb]
      rfl
    · exact p_move h hS (A := cA1) (B := cT0) (by decide) (by decide) rfl (fs := [(40, sum1 place fb (kOf m0) c)])
        rfl hA (blkIn_shortP (by decide) rfl) hm hpc a1_t0b (edgeOk2_within a1_t0b) (by decide) (by decide)
        (fun q hq => nomatch hq) (fun _ => 280) (by simp [movedRe, hm0]) (by simp)
        (Q := GE place c (ents (gOf (σFill 16) (cA1.envAt k g st.data)))) fun _ => ⟨⟨h22, h23⟩, rfl⟩
  · -- past the write: `fill_a`
    obtain ⟨hp1, hp2⟩ : 2 * c < 8 * kOf m0 + 8 ∧ 2 * c + 20 ≤ 8 * kOf m0 :=
      kc_of (Q := fun k c => 2 * c < 8 * k + 8 ∧ 2 * c + 20 ≤ 8 * k) hcd rfl (by decide +kernel) hk hc h2 h22
    refine ⟨ents (gOf (σFill 17) (cA1.envAt k g st.data)), ?_, gOf (σFill 17) (cA1.envAt k g st.data), ?_⟩
    · rw [limb_past c hc _ hk hp1 hp2]
      rfl
    · exact p_move h hS (A := cA1) (B := cT0) (by decide) (by decide) rfl (fs := [(40, sum1 place fb (kOf m0) c)])
        rfl hA (blkIn_shortP (by decide) rfl) hm hpc a1_t0a (edgeOk2_within a1_t0a) (by decide) (by decide)
        (fun q hq => nomatch hq) (fun _ => 280) (by simp [movedRe, hm1]) (by simp)
        (Q := GE place c (ents (gOf (σFill 17) (cA1.envAt k g st.data)))) fun _ => ⟨⟨h22, h23⟩, rfl⟩
  · -- the general case
    obtain ⟨hp1, hp2⟩ : 2 * c < 8 * kOf m0 + 8 ∧ 8 * kOf m0 < 2 * c + 20 :=
      kc_of (Q := fun k c => 2 * c < 8 * k + 8 ∧ 8 * k < 2 * c + 20) hcd rfl (by decide +kernel) hk hc h2 h22
    obtain ⟨hidx, hi25⟩ := idx_kc _ hk c hc hp1 hp2
    have e30 : (gOf σW (cA1.envAt k g st.data)) 30 = vKC (kOf m0) c idxS := eval_kc rfl h2 h22
    refine ⟨hp1, hp2, gOf σW (cA1.envAt k g st.data), p_move h hS (A := cA1) (B := cW) (by decide) (by decide) rfl
      (fs := [(40, sum1 place fb (kOf m0) c)]) rfl hA (blkIn_shortP (by decide) rfl) hm hpc a1_w
      (edgeOk2_within a1_w) (by decide) (by decide) (fun q hq => ?_) (fun _ => 280) (by simp [movedRe, hm5])
      (by simp) (Q := GW place (kOf m0) c) fun _ => ⟨⟨h22, h23⟩, e30, eval_kc rfl h2 h22, ?_, eval_kc rfl h2 h22,
        eval_kc rfl h2 h22, eval_kc rfl h2 h22⟩⟩
    · simp only [cW, mk, List.mem_singleton] at hq
      subst hq
      show ((gOf σW (cA1.envAt k g st.data)) 30).toNat < 25
      rw [e30, hidx, BitVec.toNat_ofNat]
      omega
    · show UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 ((Sym.reg .r9).eval (cA1.envAt k g st.data))
        ((gtS oS k8S).eval (cA1.envAt k g st.data))) = _
      rw [trunc_merge, eval_kc rfl h2 h22]

/-- **The switch's load**, from `cW` to `cT0`: the general case's table. -/
theorem w_step (hp : Placed code k) (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {c : Nat}
    (hc : c < 8) (hp1 : 2 * c < 8 * kOf m0 + 8) (hp2 : 8 * kOf m0 < 2 * c + 20) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtP k S σ0 tb m0 cW (fun g d => Held rt (σT σ0 tb) m0 384 (GW place (kOf m0) c)
      (rP [(280, sum1 place fb (kOf m0) c)]) [] g d ∧ XR m0 True 280 d) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ es, es.filterMap entSel = keccakPlaceLimbRs c (kOf m0) ∧ ∃ g', AtP k S σ0 tb m0 cT0
        (HT0 rt σ0 place fb tb m0 c es) g' st') st := by
  have hk := k_lt h
  obtain ⟨⟨h22, h23⟩, h30, h31, h32, h33, h34, h35⟩ : GW place (kOf m0) c g := hA.p.1.2.1
  obtain ⟨hidx, hi25⟩ := idx_kc _ hk c hc hp1 hp2
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wW ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨ents (gOf σSw (cW.envAt k g st.data)), ?_, gOf σSw (cW.envAt k g st.data),
      p_move h hS (A := cW) (B := cT0) (by decide) (by decide) rfl (fs := [(280, sum1 place fb (kOf m0) c)]) rfl hA
        (blkIn_shortP (by decide) rfl) hm hpc w_t0 (edgeOk2_within w_t0) (by decide) (by decide)
        (fun q hq => nomatch hq) id (by simp [movedRe, Tables.movedOk, w_un]) (by simp)
        (Q := GE place c (ents (gOf σSw (cW.envAt k g st.data)))) fun _ => ⟨⟨h22, h23⟩, rfl⟩⟩, trivial⟩
  set x := swBytes.getD (8 * kOf m0 + 6 - 2 * c) 0 with hx
  have hx256 : x < 256 := sw_lt _ hi25
  have hb7 : (cW.envAt k g st.data).regions[7]? = some (g 21, 25) := by
    show (cW.regions g)[7]? = _
    rw [region_get (by decide) (by decide)]
    rfl
  have e40 : (gOf σSw (cW.envAt k g st.data) 40).toNat = x := by
    show (UnOp.apply (.zext .W8) .W32 ((cW.envAt k g st.data).load 7 (0 + (g 30).toNat) 1)).toNat = _
    rw [h30, hidx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add,
      cut_load hA (sw_mem _ hi25) hb7 (by show 8 * kOf m0 + 6 - 2 * c + 1 ≤ 25; omega) (fun i hi => by
        obtain rfl : i = 0 := by simp at hi; omega
        exact sw_none _ hi25) (le_refl _)]
    show (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 ((BitVec.ofNat 64 x).toNat % 2 ^ (8 * 1)))).toNat = x
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), zext_byte x hx256,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e41 : gOf σSw (cW.envAt k g st.data) 41 =
      BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8 (vKC (kOf m0) c (gtS oS k8S))) := by
    show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8 (g 32)) = _
    rw [h32]
  have e42 : gOf σSw (cW.envAt k g st.data) 42 =
      BinOp.apply .add .W64 (BitVec.ofNat 64 99)
        (BinOp.apply .shr .W64 (vKC (kOf m0) c belowS) (BitVec.ofNat 64 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 99) (BinOp.apply .shr .W64 (g 31) (BitVec.ofNat 64 1)) = _
    rw [h31]
  have e43 : gOf σSw (cW.envAt k g st.data) 43 = vKC (kOf m0) c pastPosS := h33
  have e44 : gOf σSw (cW.envAt k g st.data) 44 = vKC (kOf m0) c pastPosS := h34
  have e45 : gOf σSw (cW.envAt k g st.data) 45 = vKC (kOf m0) c lastS := h35
  unfold ents
  rw [e40, e41, e42, e43, e44, e45]
  exact mid_ents _ hk c hc hp1 hp2

end

end

end ProverAsm.Bus.X64.LayoutTables.Placed
