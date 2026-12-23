module

public import ProverAsm.Layout.FillJob.Block.Set.Calls
public import ProverAsm.Layout.FillJob.Block.Set.Row
public import ProverAsm.Layout.FillJob.Block.Op

/-!
# `SET`'s block closure: what the sites' steps share

- `bdOf_lt`: site `s`'s `TABLES` indices, `x mod 2^16` and `x / 2^16` as the walk computes them, are below `2^16`;
- `fresh_tables`: the regions a `TABLES` cut (`tablesC`) adds, its two buffers, born: outer memory, apart from the
  frame region and `TABLES`' 56 bytes;
- `gpow_at`: `gpow`'s buffer and length in `ctx`, and its words, bytes the claims read.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)

@[expose] public section

/-- **Site `s`'s `TABLES` indices are below `2^16`.** -/
theorem bdOf_lt [Kraken.Labels] (env : Env) (s : Nat) : ∀ q ∈ bdOf s, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [bdOf, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (UnOp.apply (.zext .W16) .W32 ((idxOf s).2.eval env)).toNat < 65536
    simp [UnOp.apply, ext, low, Width.bits]
    omega
  · show (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 ((idxOf s).2.eval env)) (BitVec.ofNat 64 16)).toNat < 65536
    simp [BinOp.apply, UnOp.apply, ext, low, shiftCount, shiftMask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

/-- **Site `s`'s `TABLES[0]` index**: `x mod 2^16`. -/
theorem loIx_eval [Kraken.Labels] {env : Env} {s x : Nat} (hx : (idxOf s).2.eval env = BitVec.ofNat 64 x) :
    ((loIx s).eval env).toNat = x % 2 ^ 16 := by
  show (UnOp.apply (.zext .W16) .W32 ((idxOf s).2.eval env)).toNat = _
  rw [hx]
  simp [UnOp.apply, ext, low, Width.bits]
  omega

/-- **Site `s`'s `TABLES[1]` index**, of an index `x < 2^32`: `x / 2^16`. -/
theorem hiIx_eval [Kraken.Labels] {env : Env} {s x : Nat} (hx : (idxOf s).2.eval env = BitVec.ofNat 64 x)
    (hx32 : x < 2 ^ 32) : (hiIx s).eval env = BitVec.ofNat 64 (x / 2 ^ 16) := by
  show BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 ((idxOf s).2.eval env)) (BitVec.ofNat 64 16) = _
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, UnOp.apply, ext, low, shiftCount, shiftMask, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

section
variable [Host] {k : Nat} {B : Blk} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The regions a `TABLES` cut adds**, `TABLES` built: its two buffers, born. -/
theorem fresh_tables (hpre : B.Pre) (hS8 : 8 ≤ B.S) {s i : Nat} {g' : Nat → BitVec 64} {d : MachineData}
    (hrt : BlockRt B.rt B.T B.tbs B.off B.σ0 B.lines B.m0.dmem d.dmem) (hb : Built d.dmem)
    (h17 : g' 17 = Fragment.fragBase B.m0) (h22 : g' 22 = addrOf gPowTablesLabel)
    (h40 : UsizeAt d.dmem (off (addrOf gPowTablesLabel) 8) (g' 40).toNat)
    (h41 : UsizeAt d.dmem (off (addrOf gPowTablesLabel) 32) (g' 41).toNat) :
    Fresh2 B.m0 d (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (tablesC s i) g' 7 := by
  obtain ⟨σ, hrt⟩ := hrt
  have key : ∀ (kk : Nat) (hk : kk < 2) (x : BitVec 64),
      UsizeAt d.dmem (off (addrOf gPowTablesLabel) (24 * kk + 8)) x.toNat →
      Mapped d.dmem x 524288 ∧ NoWrap x 524288 ∧ Apart x 524288 (g' 17) 2336 ∧ Apart x 524288 (g' 22) 56 ∧
        ∀ i < 524288, OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0 (x + BitVec.ofNat 64 i) := by
    intro kk hk x hx
    obtain ⟨buf, hu, hmap, hnw, -, hf, ht, hout, -⟩ := tables_buf hpre hS8 hrt hb hk
    have e : x = buf := usize_unique hx hu
    subst e
    rw [h17, h22]
    exact ⟨hmap, hnw, hf, ht, hout⟩
  have hro : ∀ r < 9, r ∉ ([1, 2, 3, 4, 6, 7, 8] : List Nat) → r = 0 ∨ r = 5 := by decide
  intro r hr b n hbr
  have hlt : r < 9 := regions_lt (B := (tablesC s i).toCut) hbr
  have hr' : r = 7 ∨ r = 8 := by omega
  obtain ⟨hmap, hnw, ha0, ha5, hout⟩ : Mapped d.dmem b n ∧ NoWrap b n ∧ Apart b n (g' 17) 2336 ∧
      Apart b n (g' 22) 56 ∧ ∀ i < n, OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0 (b + BitVec.ofNat 64 i) := by
    rcases hr' with rfl | rfl
    · have hb' : (some (g' 40, 524288) : Option (BitVec 64 × Nat)) = some (b, n) := hbr
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact key 0 (by decide) _ h40
    · have hb' : (some (g' 41, 524288) : Option (BitVec 64 × Nat)) = some (b, n) := hbr
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact key 1 (by decide) _ h41
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, fun hnb => absurd (by show r ∈ [7, 8]; rcases hr' with rfl | rfl <;> decide) hnb,
    fun _ i hi => .inl (hout i hi)⟩
  have hlt2 : r2 < 9 := regions_lt (B := (tablesC s i).toCut) hb2
  have hr2 : r2 ∉ ([1, 2, 3, 4, 6, 7, 8] : List Nat) :=
    hro2.resolve_left fun h => h (by show r ∈ [1, 2, 3, 4, 6, 7, 8]; rcases hr' with rfl | rfl <;> decide)
  rcases hro r2 hlt2 hr2 with rfl | rfl
  · have hb2' : (some (g' 17, 2336) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
    obtain ⟨rfl, rfl⟩ := hb2'
    exact ha0
  · have hb2' : (some (g' 22, 56) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
    obtain ⟨rfl, rfl⟩ := hb2'
    exact ha5

/-- **`gpow` in `ctx`**, in the memory restricted to the bytes the claims read: its buffer and length, its words
bytes the claims read. -/
theorem gpow_reads (hpre : B.Pre) :
    ∃ gb : BitVec 64, UsizeAt (restrictTo B.m0.dmem B.a.reads) (off B.y.ctx 40) gb.toNat ∧
      UsizeAt (restrictTo B.m0.dmem B.a.reads) (off B.y.ctx 48) B.a.gpow.size ∧
      KsAt B.m0.dmem gb B.a.gpow.toList ∧ ∀ i < 8 * B.a.gpow.size, B.a.reads (gb + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, ⟨gb, hgb, hlen, hks⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  obtain ⟨hks', hR⟩ := KsAt.of_restrictTo hks
  exact ⟨gb, hgb, hlen, hks', fun i hi => hR i (by simpa using hi)⟩

end

end

end ProverAsm.Layout.FillJob.Block.Set
