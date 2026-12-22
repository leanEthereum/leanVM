module

public import ProverAsm.Commit.X64.RunLayers.Oct.LoopKit
public import ProverAsm.Commit.X64.RunLayers.Oct.Words
public import ProverAsm.Commit.X64.RunLayers.Lanes

/-!
# The radix-8 closure: eight lanes' facts

From the inner loop's head `c492` the code takes group `i`'s lanes `c … c + 7`: the loads (`c540`,
`c515`), then the schedule's twelve butterflies, each twiddle tested once, to the stores (`c458`).

- `twS_val`: the twiddles' words, as the code broadcasts them, are the block's seven twiddles;
  `tw_zero`: a twiddle the code tests zero is zero.
- `ChunkG`, `SrcG`: the rows' chunks at lane `c`, regions `14` to `21` and `22` to `29`.
- `P540`: before the loads; `PSt Y F`: at a lane cut, its words `LanesG`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt ProverAsm.Statement.Commit
open LeanVM.Parameters
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF word_apart)

set_option Elab.async false

@[expose] public section

section
variable [Host] {S : Nat} {a : OctArgs} {m0 : MachineData}

/-- **The twiddles' words** at a cut of the loop: twiddle `k` of the block. -/
theorem twS_val (h : OctPre S a m0) {g : Nat → BitVec 64} {d : MachineData} (hP : PS S a m0 g d)
    {E : Env} (hE : E.vars = g) : ∀ k < 7, kOf (twS k) E = a.tws.getD k 0 := by
  obtain ⟨hN, hL, -⟩ := pre_nums h
  have h30 : g 30 = _ := hP.1.1.1.1.2.2.2.2.2
  have h31 : g 31 = _ := hP.1.1.1.2
  have h32 : g 32 = _ := hP.1.1.2
  obtain ⟨h50, h51, h52⟩ := words_eq h hP.2.2.2.2.2.1
  have e : ∀ (j : Nat) (x : K), g j = x.lane.toBitVec → kOf (.var j) E = x := fun j x hj => by
    show K.ofLane (UInt64.ofBitVec (E.vars j)) = x
    rw [hE, hj]
  rw [tws_eq hN hL]
  intro k hk
  interval_cases k <;>
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
  · exact e 30 _ h30
  · exact e 31 _ h31
  · show kOf (.bin .xor .W64 (.var 50) (.var 31)) E = _
    rw [kOf_bxor, e 50 _ h50, e 31 _ h31, add_comm]
  · exact e 32 _ h32
  · show kOf (.bin .xor .W64 (.var 51) (.var 32)) E = _
    rw [kOf_bxor, e 51 _ h51, e 32 _ h32, add_comm]
  · show kOf (.bin .xor .W64 (.var 52) (.var 32)) E = _
    rw [kOf_bxor, e 52 _ h52, e 32 _ h32, add_comm]
  · show kOf (.bin .xor .W64 (.bin .xor .W64 (.var 51) (.var 32)) (.var 52)) E = _
    rw [kOf_bxor, kOf_bxor, e 51 _ h51, e 32 _ h32, e 52 _ h52]
    ring

end

/-- Every twiddle `k` multiplied but `k0`, and `k0` when `mul`. -/
def fz (k0 : Nat) (mul : Bool) (k : Nat) : Bool := mul || k != k0

/-- **A twiddle word the code finds zero** is a zero twiddle. -/
theorem tw_zero [Kraken.Labels] {E : Env} {x : Sym} {t : K} (hx : kOf x E = t)
    (h0 : x.eval E = 0) : t = 0 := by
  rw [← hx]
  unfold kOf
  rw [h0]
  rfl

/-- The block's rows' chunks at lane `c` (regions `14` to `21`). -/
def ChunkG (a : OctArgs) (g : Nat → BitVec 64) (i c : Nat) : Prop :=
  ∀ j < 8, g (94 + j) = a.shape.row j i + BitVec.ofNat 64 (8 * c)

/-- The source's rows' chunks at lane `c` (regions `22` to `29`). -/
def SrcG (a : OctArgs) (g : Nat → BitVec 64) (i c : Nat) : Prop :=
  ∃ p len, a.src = some (p, len) ∧ ∀ j < 8, g (102 + j) = a.shape.srow p j i + BitVec.ofNat 64 (8 * c)

/-- The words the loads read: lane `t` of half `h` of row `j`, from region `b + j`. -/
def ldS (b _m j h t : Nat) : Sym := .load (b + j) (32 * h + 8 * t) 8

/-- The loads' entries: every row's two halves, as at the input. -/
def inL : List (Nat × Nat × Nat) := (List.range 8).flatMap fun j => [(0, j, 0), (0, j, 1)]

/-- **The loads' words** are the input's lanes. -/
theorem lanes_ld [Kraken.Labels] {a : OctArgs} {E : Env} {d0 : DataMem} {i c b : Nat}
    (hld : ∀ j < 8, ∀ h < 2, ∀ t < 4, K.ofLane (UInt64.ofBitVec (E.load (b + j) (8 * (4 * h + t)) 8)) =
      a.shape.inAt d0 (j * a.shape.q + i) (c + (4 * h + t))) :
    LanesAt a.shape d0 i c (c + 8) (ldS b) E inL := by
  rintro ⟨m, j, h⟩ he t ht _
  simp only [inL, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at he
  obtain ⟨j', hj, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := he
  · show K.ofLane (UInt64.ofBitVec (E.load (b + j) (32 * 0 + 8 * t) 8)) = _
    rw [Shape.val_zero (by simpa using hj), show 32 * 0 + 8 * t = 8 * (4 * 0 + t) by ring,
      hld j hj 0 (by decide) t ht, Nat.add_assoc]
  · show K.ofLane (UInt64.ofBitVec (E.load (b + j) (32 * 1 + 8 * t) 8)) = _
    rw [Shape.val_zero (by simpa using hj), show 32 * 1 + 8 * t = 8 * (4 * 1 + t) by ring,
      hld j hj 1 (by decide) t ht, Nat.add_assoc]

/-- The block's chunks' regions. -/
theorem chX_blk (sc : Bool) : ∀ j < 8, (chX sc)[j]? = some (94 + j, 64) := fun j hj => by
  cases sc <;> simp [chX, blkC, srcC, List.getElem?_append_left, hj]

/-- The source's chunks' regions. -/
theorem chX_src : ∀ j < 8, (chX true)[8 + j]? = some (102 + j, 64) := fun j hj => by
  simp [chX, blkC, srcC, List.getElem?_append_right, List.getElem?_range hj]

/-- Row `b`'s chunk at lane `c`. -/
theorem a8_eval [Kraken.Labels] {E : Env} {b c : Nat} {x : BitVec 64} (hb : E.vars b = x)
    (h76 : E.vars 76 = BitVec.ofNat 64 c) : (a8 b).eval E = x + BitVec.ofNat 64 (8 * c) := by
  show BinOp.apply .add .W64 (E.vars b) (BinOp.apply .mul .W64 (E.vars 76) (BitVec.ofNat 64 8)) = _
  rw [add64, mul64, hb, h76, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- **Group `i`'s rows without a source.** -/
theorem LaneG.src_none {a : OctArgs} {g : Nat → BitVec 64} {i c : Nat} (hL : LaneG a g false i c) :
    a.src = none := by
  obtain ⟨-, -, -, hs⟩ := hL
  revert hs
  cases a.src with
  | none => intro; rfl
  | some q => exact fun hs => absurd hs.1 (by decide)

/-- **Group `i`'s rows with a source.** -/
theorem LaneG.src_some {a : OctArgs} {g : Nat → BitVec 64} {i c : Nat} (hL : LaneG a g true i c) :
    ∃ p len, a.src = some (p, len) ∧ g 59 = a.shape.srow p 0 i := by
  obtain ⟨-, -, -, hs⟩ := hL
  revert hs
  cases a.src with
  | none => exact fun hs => absurd hs.1 (by decide)
  | some q => exact fun hs => ⟨q.1, q.2, rfl, hs.2.1⟩

section
variable [Host]

/-- **Before the loads** (`c540`, `c515`): group `i`, lane `c`, the chunks. -/
def P540 (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PS S a m0 g d ∧ ∃ i < a.e, ∃ c, c + 8 ≤ a.n ∧ LaneG a g s i c ∧ SrcLane a g i c ∧ ChunkG a g i c ∧
    (s = true → SrcG a g i c) ∧ a.shape.Rows m0.dmem d.dmem i c

/-- **At a lane cut** with the registers `Y` and the frame slots `F`: also their words, and the
twiddles `zs` the code found zero. -/
def PSt (Y F : List (Nat × Nat × Nat × Nat)) (zs : List Nat) (S : Nat) (a : OctArgs) (m0 : MachineData)
    (s : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS S a m0 g d ∧ (∀ k ∈ zs, a.tws.getD k 0 = 0) ∧ ∃ i < a.e, ∃ c, c + 8 ≤ a.n ∧ LaneG a g s i c ∧
    SrcLane a g i c ∧ ChunkG a g i c ∧ a.shape.Rows m0.dmem d.dmem i c ∧
    LanesG a.shape m0.dmem i c (c + 8) 200 g (laneL Y F)

end

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- **The twiddles' words**, every `k`: past the seventh, `0`. -/
theorem twS_all (h : OctPre S a m0) {g : Nat → BitVec 64} {d : MachineData} (hP : PS S a m0 g d)
    {E : Env} (hE : E.vars = g) (k : Nat) :
    K.ofLane (UInt64.ofBitVec ((twS k).eval E)) = a.tws.getD k 0 := by
  rcases Nat.lt_or_ge k 7 with hk | hk
  · exact twS_val h hP hE k hk
  · have h1 : twS k = .lit 0 := by
      unfold twS
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    have h2 : a.tws.getD k 0 = 0 := by
      unfold Array.getD
      split
      · rename_i hlt
        simp [OctArgs.tws] at hlt
        omega
      · rfl
    rw [h1, h2]
    rfl

/-- **The twiddle `k0` the code found zero**, its word zero: every twiddle the edge skips is zero. -/
theorem hz_of (h : OctPre S a m0) {g : Nat → BitVec 64} {d : MachineData} (hP : PS S a m0 g d)
    {E : Env} (hE : E.vars = g) {k0 : Nat} (hk : k0 < 7) (h0 : (twS k0).eval E = 0) :
    ∀ k, fz k0 false k = false → a.tws.getD k 0 = 0 := fun k hk' => by
  simp only [fz, Bool.false_or, bne_eq_false_iff_eq] at hk'
  subst hk'
  exact tw_zero (twS_val h hP hE k hk) h0

omit [Host] in
/-- Every twiddle multiplied: none skipped. -/
theorem hz_mul {k0 : Nat} : ∀ k, fz k0 true k = false → a.tws.getD k 0 = 0 := fun k hk => by
  simp [fz] at hk

omit [Host] in
/-- Two words the code finds equal xor to zero. -/
theorem xor_zero {x y : BitVec 64} (h : CmpOp.apply .eq .W64 x y = true) :
    BinOp.apply .xor .W64 x y = 0 := by
  rw [eq64, beq_iff_eq] at h
  rw [xor64, h, BitVec.xor_self]
  rfl

omit [Host] in
theorem not_false {b : Bool} (h : (!b) = false) : b = true := by simpa using h

omit [Host] in
/-- Two words the code finds not unequal xor to zero. -/
theorem xor_zero' {x y : BitVec 64} (h : (!CmpOp.apply .eq .W64 x y) = false) :
    BinOp.apply .xor .W64 x y = 0 :=
  xor_zero (by simpa using h)

omit [Host] in
/-- The ghosts of the edge into a lane cut, from `200` on. -/
theorem laneσ_keys {Y F : List (Nat × Nat × Nat × Nat)} {Sy : SState} : ∀ q ∈ laneσ Y F Sy, 200 ≤ q.1 := by
  intro q hq
  simp only [laneσ, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hq
  rcases hq with ⟨_, -, t, -, rfl⟩ | ⟨_, -, t, -, rfl⟩ <;> simp only [gh] <;> omega

omit [Host] in
/-- **Group `i`'s rows** under new ghosts that keep those below `94`. -/
theorem LaneG.of_low {g g' : Nat → BitVec 64} {s : Bool} {i c : Nat} (hL : LaneG a g s i c)
    (he : ∀ j < 94, g' j = g j) : LaneG a g' s i c := by
  obtain ⟨h57, hrow, h76, hs⟩ := hL
  refine ⟨(he 57 (by omega)).trans h57, fun j hj => (he _ (by omega)).trans (hrow j hj),
    (he 76 (by omega)).trans h76, ?_⟩
  revert hs
  cases a.src with
  | none =>
    rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (he 59 (by omega)).trans h2, (he 93 (by omega)).trans h3⟩
  | some q =>
    rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, (he 59 (by omega)).trans h2, (he 93 (by omega)).trans h3, fun j hj =>
      ⟨(he _ (by omega)).trans (h4 j hj).1, (he _ (by omega)).trans (h4 j hj).2⟩⟩

omit [Host] in
theorem SrcLane.of_low {g g' : Nat → BitVec 64} {i c : Nat} (hL : SrcLane a g i c)
    (he : ∀ j < 94, g' j = g j) : SrcLane a g' i c := fun p len hs =>
  ⟨(he 77 (by omega)).trans (hL p len hs).1, (he 78 (by omega)).trans (hL p len hs).2⟩

omit [Host] in
theorem ChunkG.of_low {g g' : Nat → BitVec 64} {i c : Nat} (hL : ChunkG a g i c)
    (he : ∀ j < 110, g' j = g j) : ChunkG a g' i c := fun j hj => (he _ (by omega)).trans (hL j hj)

/-- **A leaf into a cut of lane `c`'s chunks** (`R14`'s regions, then `chX sc`'s) from a loop cut
whose first regions are `R14`'s: the chunks' ghosts `ChunkG`, with the source's (`sc`) `SrcG`. -/
theorem to_ch (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : OctBase S a m0 st.data)
    (hG : G11 a m0 g) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 σ A B 14 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (sc : Bool) (hBrs : B.rs = rs14 ++ chX sc) (hBbd : B.bounds = bnds)
    (hBal : B.aliases = cellAl ++ chAl sc) (hBborn : B.born = (List.range 8).map (14 + ·))
    (hBro : B.ro = chRo sc) (hlow : ∀ j < 30, gOf σ (A.envAt k g st.data) j = g j) {s : Bool}
    {i c : Nat} (hi : i < a.e) (hc : c + 8 ≤ a.n) (hL : LaneG a (gOf σ (A.envAt k g st.data)) s i c)
    (hsl : SrcLane a (gOf σ (A.envAt k g st.data)) i c)
    (hch : ChunkG a (gOf σ (A.envAt k g st.data)) i c)
    (hsg : sc = true → SrcG a (gOf σ (A.envAt k g st.data)) i c)
    (hQ : OctBase S a m0 st'.data → Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' := by
  obtain ⟨-, hrow, h76, hsrc⟩ := hL
  have hblk := chX_blk sc
  have hro14 : ∀ j < 8, 14 + j ∉ chRo sc := by cases sc <;> decide
  -- the source's chunks, regions `22 + j`
  have hsrcX : ∀ j b n, 8 ≤ j → (chX sc)[j]? = some (b, n) →
      sc = true ∧ j < 16 ∧ b = 102 + (j - 8) ∧ n = 64 := fun j b n hj hx => by
    cases sc
    · rw [chX, blkC, List.getElem?_map, List.getElem?_eq_none (by simpa using hj)] at hx
      cases hx
    · simp only [chX, blkC, srcC, List.getElem?_append_right (show (List.map _ (List.range 8)).length ≤ j by simp; omega),
        List.length_map, List.length_range, List.getElem?_map] at hx
      rcases Nat.lt_or_ge (j - 8) 8 with h8 | h8
      · rw [List.getElem?_range h8] at hx
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
        exact ⟨rfl, by omega, hx.1.symm, hx.2.symm⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at hx
        cases hx
  have hrow' : ∀ x : BitVec 64, ∀ j, (gOf σ (A.envAt k g st.data)) j = x → (a8 j).eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) = x + BitVec.ofNat 64 (8 * c) :=
    fun x j hj => by
    show BinOp.apply .add .W64 ((gOf σ (A.envAt k g st.data)) j) (BinOp.apply .mul .W64 ((gOf σ (A.envAt k g st.data)) 76) (BitVec.ofNat 64 8)) = _
    rw [add64, mul64, hj, h76, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hbase : ∀ j, ∀ x, (chX sc)[j]? = some (x, 64) →
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base (14 + j) = (gOf σ (A.envAt k g st.data)) x := fun j x hx => by
    apply Env.base_eq (n := 64)
    show (B.regions (gOf σ (A.envAt k g st.data)))[14 + j]? = _
    rw [regions_hi hBrs (m := 14) rfl, hx]
    rfl
  refine to_lp h hS hA hb hG hm hpc hok hlim hcov hBrs hBbd hBal hlow fun hb' hR' => ⟨?_, ?_, hQ hb'⟩
  · refine fresh_chunks h hS R14_ok (hA.kept.trans (hm.kept_ro hA.wf)) hR' (nR := 14) rfl
      (by rw [hBro]; cases sc <;> decide) hi hc (by decide) fun r b n hr hb => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [regions_hi hBrs (m := 14) rfl] at hb
    rcases Nat.lt_or_ge j 8 with hj | hj
    · rw [hblk j hj] at hb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨rfl, .inl ⟨j, by simpa using hj, rfl, ?_, ?_, hch j hj⟩⟩
      · rw [hBborn]
        simp only [List.mem_map, List.mem_range]
        exact ⟨j, hj, rfl⟩
      · rw [hBro]
        exact hro14 j hj
    · obtain ⟨⟨x, nx⟩, hx, he⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨rfl, hj16, rfl, rfl⟩ := hsrcX j x nx hj hx
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨p, len, hs, hsr⟩ := hsg rfl
      refine ⟨rfl, .inr ⟨j - 8, by simp; omega, by simp; omega, ?_, ?_, p, len, hs, hsr _ (by omega)⟩⟩
      · rw [hBborn]
        simp only [List.mem_map, List.mem_range, not_exists, not_and]
        omega
      · rw [hBro]
        simp only [chRo, List.mem_append, List.mem_map, List.mem_range]
        exact .inr ⟨j - 8, by omega, by omega⟩
  · intro q hq
    have h0 : BitVec.ofInt 64 0 = 0#64 := by decide
    have hb' : ∀ j < 8, (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base (14 + j) = (gOf σ (A.envAt k g st.data)) (94 + j) := fun j hj =>
      hbase j _ (hblk j hj)
    have hblkAl : ∀ q ∈ blkAl, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
        (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
      intro q hq
      simp only [blkAl, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      rw [hb' j hj, h0, BitVec.add_zero, hch j hj]
      exact hrow' _ _ (hrow j hj)
    cases sc with
    | false => exact hblkAl q hq
    | true =>
      rcases List.mem_append.mp hq with hq | hq
      · exact hblkAl q hq
      obtain ⟨p, len, hs, hsr⟩ := hsg rfl
      rw [hs] at hsrc
      obtain ⟨-, h59, -, hsrj⟩ := hsrc
      have hbs : ∀ j < 8, (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base (22 + j) =
          gOf σ (A.envAt k g st.data) (102 + j) := fun j hj => by
        rw [show 22 + j = 14 + (8 + j) by omega]
        exact hbase (8 + j) _ (chX_src j hj)
      simp only [srcAl, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
        List.not_mem_nil, or_false] at hq
      rcases hq with (rfl | ⟨j, hj, rfl⟩) | rfl | rfl
      · rw [hbs 0 (by decide), h0, BitVec.add_zero, hsr 0 (by decide)]
        exact hrow' _ _ h59
      · dsimp only
        rw [show 23 + j = 22 + (j + 1) by omega, hbs (j + 1) (by omega), h0, BitVec.add_zero,
          hsr (j + 1) (by omega)]
        exact hrow' _ _ (hsrj j hj).1
      · rw [hbs 6 (by decide), h0, BitVec.add_zero, hsr 6 (by decide)]
        exact (hsl p len hs).1
      · rw [hbs 7 (by decide), h0, BitVec.add_zero, hsr 7 (by decide)]
        exact (hsl p len hs).2

/-- **The chunks' bytes** at a cut of lane `c`'s chunks: in the block. -/
theorem ch_blk (h : OctPre S a m0) {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {sc : Bool}
    (hArs : A.rs = rs14 ++ chX sc) {i c : Nat} (hi : i < a.e) (hc : c + 8 ≤ a.n)
    (hch : ChunkG a g i c) : ∀ x, InLim (A.envAt k g d) chunkD x → InRange a.blk (8 * a.be) x := by
  have hnwb := blk_nw h
  rintro x ⟨q, hq', b, sz, hb, hlo, hhi⟩
  simp only [chunkD, List.mem_map, List.mem_range] at hq'
  obtain ⟨j, hj, rfl⟩ := hq'
  have hb' : (A.regions g)[14 + j]? = some (b, sz) := hb
  rw [regions_hi hArs (m := 14) rfl, chX_blk sc j hj] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have hin := a.shape.chunk_in (w := 8) (j := j) hi (by simpa using hj) hc (by decide)
  simp only [OctArgs.shape_q, OctArgs.shape_n, OctArgs.shape_be] at hin
  dsimp only at hlo hhi
  rw [hch j hj, Shape.row_chunk, OctArgs.shape_q, OctArgs.shape_n, OctArgs.shape_blk,
    toNat_add_ofNat _ _ (by omega)] at hlo hhi
  rw [inRange_iff hnwb]
  omega

/-- **The bytes a cut of lane `c`'s chunks may have written**: the frames and the block. -/
theorem ch_dirty (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st)
    {sc : Bool} (hArs : A.rs = rs14 ++ chX sc) (hd : A.dirty = [(0, 0, 48), (4, 0, 1384)] ++ chunkD)
    (hG : G11 a m0 g) {i c : Nat} (hi : i < a.e) (hc : c + 8 ≤ a.n) (hch : ChunkG a g i c) :
    ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x := by
  have hR := rsX_R (B := A.toCut) hArs hA.fixed.base_eq ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)
    hG
  have hfr := frames_scr (R := R14 a m0) (E := A.envAt k g st.data) h hS rfl rfl hR
    (lim := [(0, 0, 48), (4, 0, 1384)]) (by decide)
  intro x hx
  rw [hd, inLim_append] at hx
  exact hx.elim (fun hx => .inr (hfr x hx)) fun hx => .inl (ch_blk h hArs hi hc hch x hx)

omit [Host] in
/-- **Group `i`'s rows, eight lanes on.** -/
theorem LaneG.next8 {g g' : Nat → BitVec 64} {s : Bool} {i c : Nat} (hL : LaneG a g s i c)
    (he : ∀ j, j ≠ 76 → j ≠ 77 → j ≠ 78 → g' j = g j) (h76 : g' 76 = g 76 + BitVec.ofNat 64 8) :
    LaneG a g' s i (c + 8) := by
  obtain ⟨h57, hrow, e76, hs⟩ := hL
  refine ⟨(he 57 (by omega) (by omega) (by omega)).trans h57,
    fun j hj => (he _ (by omega) (by omega) (by omega)).trans (hrow j hj),
    h76.trans (by rw [e76, ← BitVec.ofNat_add]), ?_⟩
  revert hs
  cases a.src with
  | none =>
    rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (he 59 (by omega) (by omega) (by omega)).trans h2,
      (he 93 (by omega) (by omega) (by omega)).trans h3⟩
  | some q =>
    rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, (he 59 (by omega) (by omega) (by omega)).trans h2,
      (he 93 (by omega) (by omega) (by omega)).trans h3, fun j hj =>
        ⟨(he _ (by omega) (by omega) (by omega)).trans (h4 j hj).1,
          (he _ (by omega) (by omega) (by omega)).trans (h4 j hj).2⟩⟩

omit [Host] in
/-- **The source's rows `6` and `7`, eight lanes on.** -/
theorem SrcLane.next8 {g g' : Nat → BitVec 64} {i c : Nat} (hsl : SrcLane a g i c)
    (h77 : g' 77 = BitVec.ofNat 64 64 + g 77) (h78 : g' 78 = BitVec.ofNat 64 64 + g 78) :
    SrcLane a g' i (c + 8) := fun p len hs => by
  have hc : ∀ x : BitVec 64, BitVec.ofNat 64 64 + (x + BitVec.ofNat 64 (8 * c)) =
      x + BitVec.ofNat 64 (8 * (c + 8)) := fun x => by
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * c + 64 = 8 * (c + 8) by omega]
  exact ⟨h77.trans (by rw [(hsl p len hs).1, hc]), h78.trans (by rw [(hsl p len hs).2, hc])⟩

/-- **The loads from the block**, without a source: the input's lanes. -/
theorem ld_lanes_blk {A : Cut2} {g : Nat → BitVec 64} {st : MachineState} {sc : Bool} (hArs : A.rs = rs14 ++ chX sc) (hs : a.src = none) {i c : Nat}
    (hi : i < a.e) (hc : c + 8 ≤ a.n) (hch : ChunkG a g i c)
    (hrows : a.shape.Rows m0.dmem st.data.dmem i c) :
    LanesAt a.shape m0.dmem i c (c + 8) (ldS 14) (A.envAt k g st.data) inL :=
  lanes_ld fun j hj _ _ _ _ => Shape.ld_blk (w := 8) (nR := 14) (Blocks.in_none (pre := OctPre) a hs)
    hrows hi hc (by simpa using hj) (by
      show (A.regions g)[14 + j]? = _
      rw [regions_hi hArs (m := 14) rfl, chX_blk sc j hj, Option.map_some, hch j hj]) (by omega)

/-- **The loads from the source**: the input's lanes. -/
theorem ld_lanes_src (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hArs : A.rs = rs14 ++ chX true)
    (hd : A.dirty = [(0, 0, 48), (4, 0, 1384)] ++ chunkD) (hG : G11 a m0 g) {i c : Nat}
    (hi : i < a.e) (hc : c + 8 ≤ a.n) (hch : ChunkG a g i c) (hsg : SrcG a g i c) :
    LanesAt a.shape m0.dmem i c (c + 8) (ldS 22) (A.envAt k g st.data) inL := by
  obtain ⟨p, len, hs, hsr⟩ := hsg
  have hsame := src_same h hS hA (ch_dirty h hS hA hArs hd hG hi hc hch) hs
  exact lanes_ld fun j hj _ _ _ _ => Shape.ld_src (w := 8) (nR := 22) (E := A.envAt k g st.data)
    (d0 := m0.dmem) (Blocks.in_some (pre := OctPre) a hs) (fun x hx => hsame x hx) hi hc (by simpa using hj) (by
      show (A.regions g)[22 + j]? = _
      rw [show 22 + j = 14 + (8 + j) by omega, regions_hi hArs (m := 14) rfl, chX_src j hj,
        Option.map_some, hsr j hj]) (by omega)

/-- **The stores of lanes `c … c + 7`**: a leaf from a cut of lane `c`'s chunks that writes only
the chunks, each word of row `j`'s chunk the schedule's output; the block, eight lanes on. -/
theorem rows_store {A : Cut2} {g : Nat → BitVec 64} {st st' : MachineState} {sc : Bool}
    (hArs : A.rs = rs14 ++ chX sc) (h : OctPre S a m0) {i c : Nat} (hi : i < a.e) (hc : c + 8 ≤ a.n)
    (hch : ChunkG a g i c) (hrows : a.shape.Rows m0.dmem st.data.dmem i c) {Sy : SState}
    (hwf : (A.envAt k g st.data).WFRo) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hwr : writesWithin Sy chunkD = true)
    (hw : ∀ j < 8, ∀ h < 2, ∀ t < 4, ∃ w, (∀ u < 8, findWrite (14 + j) (32 * h + 8 * t + u) Sy.mem =
      some (w, u)) ∧ kOf w (A.envAt k g st.data) = (a.shape.out m0.dmem i (c + 4 * h + t)).getD j 0) :
    a.shape.Rows m0.dmem st'.data.dmem i (c + 8) := by
  have hnwb := blk_nw h
  let E := A.envAt k g st.data
  have hreg : ∀ j < 8, E.regions[14 + j]? = some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 64) :=
    fun j hj => by
    show (A.regions g)[14 + j]? = _
    rw [regions_hi hArs (m := 14) rfl, chX_blk sc j hj, Option.map_some, hch j hj]
  refine hrows.step (fun j hj l h1 h2 => ?_) fun r hr l hl j hj hn => ?_
  · obtain ⟨hh, t, hh2, ht, rfl⟩ : ∃ hh t, hh < 2 ∧ t < 4 ∧ l = c + 4 * hh + t :=
      ⟨(l - c) / 4, (l - c) % 4, by omega, by omega, by omega⟩
    have hj' : j < 8 := hj
    obtain ⟨w, hwu, hk⟩ := hw j hj' hh hh2 t ht
    have hwd := word_write hm (hreg j hj') (o := 32 * hh + 8 * t) (by omega) hwu
    have ha : a.shape.blk + BitVec.ofNat 64 (8 * ((j * a.shape.q + i) * a.shape.n + (c + 4 * hh + t))) =
        a.shape.row j i + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 (32 * hh + 8 * t) := by
      rw [Shape.row_chunk, addr_add]
      congr 2
      ring
    unfold Shape.blkAt kAt
    rw [ha, hwd, ← hk]
    exact K.ext (by simp [kOf, K.toBitVec_ofLane])
  · have hw' := a.shape.word_in (r := j * a.e + r) (l := l) (Shape.slab_row_lt hj hr) hl
    simp only [OctArgs.shape_n, OctArgs.shape_be] at hw' hl hr
    unfold Shape.blkAt kAt
    simp only [OctArgs.shape_blk, OctArgs.shape_n]
    congr 2
    refine wordOf_congr fun x hx => hm.sameOutside_within hwf hwr _ ?_
    rintro ⟨q, hq', b, sz, hb, hlo, hhi⟩
    simp only [chunkD, List.mem_map, List.mem_range] at hq'
    obtain ⟨j2, hj2, rfl⟩ := hq'
    rw [hreg j2 hj2] at hb
    cases hb
    have hin := a.shape.chunk_in (w := 8) hi (j := j2) (by simpa using hj2) hc (by decide)
    simp only [OctArgs.shape_q, OctArgs.shape_n, OctArgs.shape_be] at hin
    have hap := word_apart (r := j * a.e + r) (q := j2 * a.e + i) (c := c) (m := 8) hl hc
      fun ⟨e, h1, h2⟩ => hn ⟨Shape.slab_eq hr hi e, h1, h2⟩
    simp only [OctArgs.shape_q] at hlo hhi
    have e1 : (a.blk + BitVec.ofNat 64 (8 * ((j * a.e + r) * a.n + l))).toNat =
        a.blk.toNat + 8 * ((j * a.e + r) * a.n + l) := toNat_add_ofNat _ _ (by omega)
    have e2 : (a.blk + BitVec.ofNat 64 (8 * ((j * a.e + r) * a.n + l)) + BitVec.ofNat 64 x).toNat =
        a.blk.toNat + 8 * ((j * a.e + r) * a.n + l) + x := by
      rw [toNat_add_ofNat _ x (by rw [e1]; omega), e1]
    have e3 : (a.blk + BitVec.ofNat 64 (8 * ((j2 * a.e + i) * a.n + c))).toNat =
        a.blk.toNat + 8 * ((j2 * a.e + i) * a.n + c) := toNat_add_ofNat _ _ (by omega)
    rw [Shape.row_chunk, OctArgs.shape_q, OctArgs.shape_n, OctArgs.shape_blk, e2, e3] at hlo hhi
    omega

/-- **A leaf into a lane cut** from a cut of lane `c`'s chunks (`R14`'s regions, then `X`'s): the
old cut's words `LanesAt`, the butterflies between them, multiplied but where `f` says the code found
the twiddle zero; the measure from cut `kA` to `kB` of the lane. -/
theorem lane_leaf (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2} {X : List (Nat × Nat)}
    {YB FB : List (Nat × Nat × Nat × Nat)} {zB : List Nat} {s : Bool} {g : Nat → BitVec 64}
    {st st' : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hArs : A.rs = rs14 ++ X)
    (hP : PS S a m0 g st.data) {i c : Nat} (hi : i < a.e) (hc : c + 8 ≤ a.n) (hL : LaneG a g s i c)
    (hsl : SrcLane a g i c) (hch : ChunkG a g i c) (hrows : a.shape.Rows m0.dmem st.data.dmem i c)
    {LA : List (Nat × Nat × Nat)} {src : Nat → Nat → Nat → Nat → Sym}
    (hLA : LanesAt a.shape m0.dmem i c (c + 8) src (A.envAt k g st.data) LA)
    (hz0 : ∀ k ∈ zB, a.tws.getD k 0 = 0) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 18 (laneσ YB FB Sy) A B 14 Sy [(4, 0, 1384)] = true)
    (hcov : (A.dirty ++ [(4, 0, 1384)]).all (covered (laneσ YB FB Sy) [] A B) = true)
    {f : Nat → Bool} (hz : ∀ k, f k = false → a.tws.getD k 0 = 0)
    (hlanes : (laneL YB FB).all (entryOk 200 radix8Schedule 8 LA src (laneσ YB FB Sy) twS f) = true)
    (hBrs : B.rs = rs14 ++ chX false) (hBbd : B.bounds = bnds)
    (hBal : B.aliases = cellAl ++ chAl false) (hBborn : B.born = (List.range 8).map (14 + ·))
    (hBro : B.ro = chRo false) {kA kB : Nat} (hk : kA < kB)
    (hkB : kB ≤ 15) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B (PSt YB FB zB S a m0 s) g' st' ∧
      μLane kB a g' < μLane kA a g := by
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  let E := A.envAt k g st.data
  have hlo : ∀ j < 200, gOf (laneσ YB FB Sy) E j = g j := fun j hj => gOf_below hj laneσ_keys
  have hb : OctBase S a m0 st.data := hP.1.1.1.1.1.1
  have hG : G11 a m0 g := hP.1.1.1.1.1.2
  have hR := rsX_R (B := A.toCut) hArs hA.fixed.base_eq
    ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hG
  have hscr := frames_scr (R := R14 a m0) (E := E) h hS rfl rfl hR (lim := [(4, 0, 1384)]) (by decide)
  have h76 := hL.2.2.1
  exact Lone.At2.split (to_ch h hS hA hb hG hm hpc hok (fun x hx => .inr (hscr x hx))
    (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx)) false hBrs hBbd hBal hBborn
    hBro (fun j hj => hlo j (by omega)) hi hc (hL.of_low fun j hj => hlo j (by omega))
    (hsl.of_low fun j hj => hlo j (by omega)) (hch.of_low fun j hj => hlo j (by omega))
    (fun h => nomatch h) fun hb' =>
      ⟨⟨hP.of_low (fun x hx => hlo x (by omega)) hb', hz0, i, hi, c, hc,
        hL.of_low (fun j hj => hlo j (by omega)), hsl.of_low (fun j hj => hlo j (by omega)),
        hch.of_low (fun j hj => hlo j (by omega)),
        rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr hrows,
        lanes_step (E := E) hLA (fun k _ => twS_all h hP rfl k) hz rfl rfl hlanes⟩,
        μLane_lt (hlo 57 (by omega)) h76 ((hlo 76 (by omega)).trans h76) hnw (by omega) (by omega)
          (by omega) (by omega)⟩)

/-- **A leaf from a lane cut into the next.** -/
theorem st_leaf (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2}
    {YA FA YB FB : List (Nat × Nat × Nat × Nat)} {zA zB : List Nat} {s : Bool} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A (PSt YA FA zA S a m0 s) g st)
    (hArs : A.rs = rs14 ++ blkC) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 18 (laneσ YB FB Sy) A B 14 Sy [(4, 0, 1384)] = true)
    (hcov : (A.dirty ++ [(4, 0, 1384)]).all (covered (laneσ YB FB Sy) [] A B) = true)
    {f : Nat → Bool} (hz : ∀ k, f k = false → a.tws.getD k 0 = 0)
    (hlanes : (laneL YB FB).all
      (entryOk 200 radix8Schedule 8 (laneL YA FA) (ghS 200) (laneσ YB FB Sy) twS f) = true)
    (hzB : ∀ k ∈ zB, k ∈ zA ∨ a.tws.getD k 0 = 0)
    (hBrs : B.rs = rs14 ++ chX false) (hBbd : B.bounds = bnds)
    (hBal : B.aliases = cellAl ++ chAl false) (hBborn : B.born = (List.range 8).map (14 + ·))
    (hBro : B.ro = chRo false) {kA kB : Nat} (hk : kA < kB)
    (hkB : kB ≤ 15) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B (PSt YB FB zB S a m0 s) g' st' ∧
      μLane kB a g' < μLane kA a g := by
  obtain ⟨hP, hzA, i, hi, c, hc, hL, hsl, hch, hrows, hln⟩ := hA.p
  exact lane_leaf h hS hA hArs hP hi hc hL hsl hch hrows hln.at
    (fun k hk => (hzB k hk).elim (hzA k) id) hm hpc hok hcov hz hlanes hBrs hBbd hBal hBborn hBro hk hkB

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
