module

public import ProverAsm.Bus.X64.Balance.Steps.DedupLoop

/-!
# `prove_balance`'s shapes: the groups' buffer

With the shapes in place (1654, `w` of them), the code allocates the groups' `Vec` (`Vec::with_capacity(w)`, 24
bytes an element): `__rust_alloc(24 w, 8)` at 1659 (`Q1659`); after it (1660, `Q1660`) RAX is the block or null, the
newest of the blocks.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms

@[expose] public section

/-- **The shapes of the blocks `ks` at `p`** in the buffer (ghost 1084) of capacity `cap` (1080), the newest of the
blocks `L` but `Lg`, the blocks' array in the older blocks `L0`; their count `w` at `112(%rsp)` (1014), their end at
`184(%rsp)` (1023). -/
def ShapesP (L Lg : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (w : Nat) (p : BitVec 64)
    (ks : List (Nat × Nat)) : Prop :=
  ∃ L0 cap, L = Lg ++ (g 1084, 16 * cap) :: L0 ∧ Blks L0 d.dmem p ks ks.length ∧ 16 * cap < 2 ^ 63 ∧
    (shapesOf ks).length = w ∧ 0 < w ∧ w ≤ cap ∧ PairsAt d.dmem (g 1084) (shapesOf ks) ∧
    g 1080 = BitVec.ofNat 64 cap ∧ g 1014 = BitVec.ofNat 64 w ∧ g 1023 = off (g 1084) (16 * w) ∧ BlkG g p ks

/-- **The shapes** of some blocks (`ShapesP`). -/
def ShapesAt (L Lg : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (w : Nat) : Prop :=
  ∃ p ks, ShapesP L Lg g d w p ks

/-- **`__rust_alloc(24 w, 8)`** (1659): the size in RDI (ghost 33) and R15 (34), `8` in RSI (32) and RBX (31). -/
def Q1659 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w, ShapesAt L [] g d w ∧ g 33 = BitVec.ofNat 64 (24 * w) ∧ g 34 = BitVec.ofNat 64 (24 * w) ∧
    g 32 = BitVec.ofNat 64 8 ∧ g 31 = BitVec.ofNat 64 8

/-- **After `__rust_alloc`** (1660): its result in RAX (ghost 31), the newest block unless null, 8-aligned; `8` in
RBX (32), `24 w` in R15 (33). -/
def Q1660 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w, ShapesAt L (got (g 31) (24 * w)) g d w ∧ (g 31 ≠ 0 → (g 31).toNat % 8 = 0) ∧
    g 32 = BitVec.ofNat 64 8 ∧ g 33 = BitVec.ofNat 64 (24 * w)

/-- The shapes where the blocks' bytes are kept, the ghosts they read as they were. -/
theorem ShapesP.keep {L Lg : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w : Nat}
    {p : BitVec 64} {ks : List (Nat × Nat)} (h : ShapesP L Lg g d w p ks)
    (hg : ∀ j ∈ [1014, 1023, 1080, 1082, 1083, 1084], g' j = g j)
    (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) : ShapesP L Lg g' d' w p ks := by
  obtain ⟨L0, cap, hL, hblks, h63, hw, h0, hc, hpr, h1080, h1014, h1023, hbg⟩ := h
  have e : ∀ j ∈ [1014, 1023, 1080, 1082, 1083, 1084], g' j = g j := hg
  have g1084 := e 1084 (by simp)
  have hnw := hpr.1
  unfold NoWrap at hnw
  have hin : ∀ {x}, x ∈ (g 1084, 16 * cap) :: L0 → x ∈ L := fun hx => by rw [hL]; exact List.mem_append_right _ hx
  refine ⟨L0, cap, by rw [g1084]; exact hL, ⟨(Scan.keep (i := 0) ⟨hblks.1, hblks.2.1, Nat.zero_le _,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩ fun q ⟨x, hx, h1, h2⟩ => hk q ⟨x, hin (List.mem_cons_of_mem _ hx), h1, h2⟩).1,
      hblks.2.1, hblks.2.2⟩, h63, hw, h0, hc, ?_, by rw [e 1080 (by simp)]; exact h1080,
    by rw [e 1014 (by simp)]; exact h1014, by rw [e 1023 (by simp), g1084]; exact h1023,
    hbg.keep (e 1082 (by simp)) (e 1083 (by simp))⟩
  rw [g1084]
  exact hpr.keep fun o ho => hk _ (by
    obtain ⟨x, hx, h1, h2⟩ := InL.byte ⟨(g 1084, 16 * cap), List.mem_cons_self, Nat.le_refl _, by
      dsimp only; rw [hw] at ho ⊢; omega⟩ hpr.1 ho
    exact ⟨x, hin hx, h1, h2⟩)

/-- The shapes where the blocks' bytes are kept, the ghosts they read as they were. -/
theorem ShapesAt.keep {L Lg : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w : Nat}
    (h : ShapesAt L Lg g d w) (hg : ∀ j ∈ [1014, 1023, 1080, 1082, 1083, 1084], g' j = g j)
    (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) : ShapesAt L Lg g' d' w :=
  let ⟨p, ks, h⟩ := h
  ⟨p, ks, h.keep hg hk⟩

/-- The shapes under a newer block. -/
theorem ShapesAt.cons {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w : Nat}
    (h : ShapesAt L [] g d w) (Lg Lg' : List (BitVec 64 × Nat)) (he : Lg = Lg') : ShapesAt (Lg ++ L) Lg' g d w := by
  obtain ⟨p, ks, L0, cap, hL, rest⟩ := h
  exact ⟨p, ks, L0, cap, by rw [hL, he]; rfl, rest⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **The shapes** (1654 to 1659): `__rust_alloc(24 w, 8)`'s arguments. -/
theorem e1654_1659 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1654 (BaseB rt S σ0 m0 a c1654 Q1654) g st)
    {lf : Leaf} {wl : List Write}
    (hok : leafOk c1654 (.edge c1659 7 (some [(31, .lit 8), (32, .lit 8), (33, .var 31), (34, .var 31)]) (some wl))
      lf = true) (h0 : (limOf lf.S).all (·.1 == 0) = true)
    {st' : MachineState} (hl : lf.Holds (c1654.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1659 (BaseB rt S σ0 m0 a c1659 Q1659)
      (gOf (sigmaOf c1654 c1659 lf.S) (c1654.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1654.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1654.labels = labsF := rfl
  have hrs : c1659.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1659.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1659.rs.length - 7)).all c1659.born.contains = true := by decide
  have hbd : c1659.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim h0
  obtain ⟨L0, p, ks, cap, hL, hblks, h63, h0', hc, hpr, h1080, h1014, h31, h1023, hbg⟩ := hq
  have hsh : ShapesAt L [] g st.data (shapesOf ks).length :=
    ⟨p, ks, L0, cap, hL, hblks, h63, rfl, h0', hc, hpr, h1080, h1014, h1023, hbg⟩
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), _,
    hsh.keep (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rw [hσ]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) hk,
    by rw [hσ]; exact h31, by rw [hσ]; exact h31, by rw [hσ]; rfl, by rw [hσ]; rfl⟩

/-- **The shapes** (`c1654`): the groups' `__rust_alloc`. -/
theorem step_c1654 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1654 (BaseB rt S σ0 m0 a c1654 Q1654) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1659 (BaseB rt S σ0 m0 a c1659 Q1659) g st) st := by
  have hw := w1654_ok
  rw [w1654] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1654 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1654_1659 h hS hA h1 (by unfold limOf; rw [leafOk_edge_ws h1]; rfl) hl⟩, trivial⟩

/-- **The groups' `__rust_alloc(24 w, 8)`** (1659 to 1660). -/
theorem e1659_1660 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1659 (BaseB rt S σ0 m0 a c1659 Q1659) g st)
    {lf : Leaf} (hok : leafOk c1659 (.callTo
      { B := c1660, p := 7, res := [(.rax, 31)], σ := some [(32, .var 31), (33, .var 34)], ws := some [⟨0, 0, 8,
        .retAddr⟩], args := [(.rdi, .var 33), (.rsi, .var 32)] }) lf = true)
    {st1 : MachineState} (hl : lf.Holds (c1659.envAt k g st.data) k st1) (hstop : lf.stop = .call rustAllocLabel 1660) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1660
      (BaseB rt S σ0 m0 a c1660 Q1660) g' st2) st1 := by
  have hS : fsz ≤ S := by omega
  have hσ := leafOk_call_sigma rfl hok
  have hws := leafOk_call_ws rfl hok
  obtain ⟨-, -, -, -, -, -, w, ⟨L0, p, ks, cap, -, -, h63, hw, hw0, hc, -, -, h1014, -⟩, h33, h34, h32, h31⟩ := hA.p
  have hrdi : (reg st1.data .rdi).toNat = 24 * w := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .var 33) (by simp))]
    show (g 33).toNat = _
    rw [h33, toNat_ofNat_lt (by omega)]
  have hrsi : (reg st1.data .rsi).toNat = 8 := by
    rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ (leafOk_call_arg hok (r := .rsi) (v := .var 32) (by simp))]
    show (g 32).toNat = _
    rw [h32]
    rfl
  have hrsA : c1659.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1659.labels = labsF := rfl
  have hrs : c1660.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1660.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1660.rs.length - 7)).all c1660.born.contains = true := by decide
  have hbd : c1660.bounds = alignF ++ [] := (List.append_nil _).symm
  refine (alloc_stepB h hSr hA hrsA hlabA hok hl hstop rfl rfl hrs hpos hborn hbd
    (Pc := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ PowTwo (reg m .rsi).toNat ∧ m.df = false)
    (Qc := fun σ m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (fun p ↦ p.toNat % (reg m .rsi).toNat = 0)) ∧ m'.df = false)
    (fun σ => hral σ) (fun _ h1 h2 => ⟨h1, by rw [hrdi]; omega, ⟨3, by rw [hrsi]⟩, h2⟩) (n := 24 * w) (by omega)
    (al := fun p ↦ p.toNat % 8 = 0)
    (fun _ _ hq => by rw [hrdi, hrsi] at hq; exact hq) ?_).mono fun _ h => ⟨_, h⟩
  intro st2 σ σ1 L hs1 hreg hq hs2 hkeep hal
  obtain ⟨w', hsh, -, -, -, -⟩ := hq
  have hw' : w' = w := by
    obtain ⟨_, _, _, cap', _, _, h63', hwl', _, hc', _, _, h1014', _, _⟩ := hsh
    exact ofNat_inj (by omega) (by omega) (h1014'.symm.trans h1014)
  subst hw'
  have hk0 := blk_kept h hS hA hreg hs1.2.2.1 hl.1 (leafOk_call_within hok) (limOk_of (leafOk_call_low hok).1)
    (by unfold limOf; rw [hws]; rfl)
  have hσ' : sigmaOf c1659 c1660 lf.S (exOf [(.rax, 31)] []) = [(32, .var 31), (33, .var 34)] := hσ
  have hg : ∀ j, j ≠ 31 → gC (sigmaOf c1659 c1660 lf.S (exOf [(.rax, 31)] [])) [(.rax, 31)] []
      (c1659.envAt k g st.data) st2.data j = (sv [(32, .var 31), (33, .var 34)] j).eval (c1659.envAt k g st.data) :=
    fun j hj => by
      rw [hσ', gC_sv]
      simp only [List.find?]
      split <;> simp_all
  have hsh2 := hsh.keep (g' := gC (sigmaOf c1659 c1660 lf.S (exOf [(.rax, 31)] [])) [(.rax, 31)] []
      (c1659.envAt k g st.data) st2.data) (d' := st2.data)
    (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hg _ (by decide))
    (fun q hq => (hkeep q hq).trans (hk0 q hq))
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w',
    hsh2.cons _ _ (congrArg (got · _) (gC_rax _ 31 _ _).symm), fun hne => ?_,
    (hg 32 (by decide)).trans h31, (hg 33 (by decide)).trans h34⟩
  have e : ∀ x : BitVec 64, x = reg st2.data .rax → x ≠ 0 → x.toNat % 8 = 0 := fun x hx hx0 => by
    rw [hx] at hx0 ⊢
    exact hal hx0
  exact e _ (gC_rax _ 31 _ _) hne

/-- **The groups' `__rust_alloc`** (`c1659`): after it, at 1660. -/
theorem step_c1659 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1659 (BaseB rt S σ0 m0 a c1659 Q1659) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1660
      (BaseB rt S σ0 m0 a c1660 Q1660) g st) st := by
  have hw := w1659_ok
  rw [w1659] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1659 ⟨rfl, trivial⟩
    ⟨fun st' hl => e1659_1660 h hSr hral hA h1 hl rfl, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
