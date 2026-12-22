module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailHead

/-!
# The radix-8 closure: a group's last lanes, the loads' step

The loads' cuts (`cW`, `cL s k`) and their walks: each leaf is refuted for the cut's counts, or
calls `memcpy` for the next half-row into `cL s k'` (`to_cL`), or reaches the schedule's inputs
`c1982`, or `c2937` after half-row `15`'s `memcpy` (`to_in`, `PIn`: the sixteen half-rows as the
input's, lanes below `n`). `ld_step`: a load's walk, its leaves checked by one Boolean (`ldLive`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt.RunLayersClosure2 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- **The schedule's inputs** (`c1982`, `c2937`): the sixteen half-rows the input's, lanes below
`n`. -/
def PIn [Host] (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ c < a.n ∧ a.shape.Rows m0.dmem d.dmem i c ∧
    LanesG a.shape m0.dmem i c a.n 200 g (halfL 16)

/-- Row `b`'s chunk at lane `c + 4`. -/
def a84 (b : Nat) : Sym :=
  .bin .add .W64 (.var b) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.lit 4)) (.lit 8))

/-- The region of row `j`'s first half at lane `c`: the source's with a source. -/
def ldReg (s : Bool) (j : Nat) : Nat := (if s then 22 else 14) + j

/-- **The leaves of a load's walk** handled: the `memcpy` of the next half-row into `cL s k'`, its
tests refuting the counts `Rn`, the regions of the cut `A` inherited; or the schedule's inputs
`B`, refuting `Re`. -/
def ldLive (s : Bool) (A B : Cut2) (k' : Nat) (σN σE : List (Nat × Sym)) (src len : Sym)
    (Rn Re : List Nat) (lf : Leaf) : Bool :=
  (lf.stop == .call "memcpy" (cL s k').i && Dead s Rn lf.conds &&
      callOk2 σN [] [] A (cL s k') A.rs.length lf.S frL bufL [] &&
      (A.dirty ++ frL ++ bufL).all (covered σN (exOf [] []) A (cL s k')) && bufCall lf src len) ||
  (lf.stop == .at B.i && Dead s Re lf.conds && edgeOkF 18 σE A B 14 lf.S frL &&
      (frD ++ frL).all (covered σE [] A B))

/-- Half-row `k` loaded from the frame's buffer. -/
def σBuf (k : Nat) : List (Nat × Sym) :=
  (List.range 4).map fun t => (gh 200 0 (k / 2) (k % 2) t, .load 4 (40 + 8 * t) 8)

/-- Half-row `k` zero. -/
def σZero (k : Nat) : List (Nat × Sym) :=
  (List.range 4).map fun t => (gh 200 0 (k / 2) (k % 2) t, .lit 0)

/-- Row `j`'s first half loaded whole: region `14 + j`, or `22 + j` with a source. -/
def σWhole (s : Bool) (j : Nat) : List (Nat × Sym) :=
  (List.range 4).map fun t => (gh 200 0 j 0 t, .load ((if s then 22 else 14) + j) (8 * t) 8)

/-- **The edge from `cL s k`**: half-row `k` from the buffer, then with `r < 4` the next half
zero, with `r > 4` the next row's first half loaded whole (none after half-row `15`). -/
def σL (s : Bool) (k : Nat) : List (Nat × Sym) :=
  σBuf k ++ (if k % 2 = 0 then σZero (k + 1) else if k < 15 then σWhole s (k / 2 + 1) else [])

/-- **Into the schedule from the whole loads** (`r = 4`): the second halves zero. -/
def σIn (s : Bool) : List (Nat × Sym) :=
  (List.range 8).flatMap fun j => σWhole s j ++ σZero (2 * j + 1)

/-- The half-row after `cL s k`'s. -/
def nxtL (k : Nat) : Nat := if k + 2 < 16 then k + 2 else 16

/-- The schedule's inputs a load reaches: `c1982`, or `c2937` after half-row `15`. -/
def inC (s : Bool) (k : Nat) : Cut2 := if k % 2 = 0 then c1982 s else c2937 s

/-- What the loads' edges set. -/
theorem sv_ld (s : Bool) :
    (∀ k < 15, k % 2 = 0 → ∀ t < 4, sv (σL s k) (gh 200 0 (k / 2) 0 t) = .load 4 (40 + 8 * t) 8) ∧
    (∀ k < 16, k % 2 = 1 → ∀ t < 4, sv (σL s k) (gh 200 0 (k / 2) 1 t) = .load 4 (40 + 8 * t) 8) ∧
    (∀ k < 15, k % 2 = 1 → ∀ t < 4,
      sv (σL s k) (gh 200 0 (k / 2 + 1) 0 t) = .load (ldReg s (k / 2 + 1)) (8 * t) 8) ∧
    (∀ k < 16, ∀ q ∈ σL s k, 200 + 4 * k ≤ q.1) ∧
    (∀ t < 4, sv (σWhole s 0) (gh 200 0 0 0 t) = .load (ldReg s 0) (8 * t) 8) ∧
    (∀ j < 8, ∀ t < 4, sv (σIn s) (gh 200 0 j 0 t) = .load (ldReg s j) (8 * t) 8) ∧
    (∀ q ∈ σWhole s 0, 200 ≤ q.1) ∧ (∀ q ∈ σIn s, 200 ≤ q.1) := by
  cases s <;> decide

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

omit [Host] in
theorem a84_eval [Kraken.Labels] {E : Env} {b c : Nat} {x : BitVec 64} (hb : E.vars b = x)
    (h76 : E.vars 76 = BitVec.ofNat 64 c) : (a84 b).eval E = x + BitVec.ofNat 64 (8 * (c + 4)) := by
  show BinOp.apply .add .W64 (E.vars b)
    (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.vars 76) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 8)) = _
  rw [add64, mul64, add64, hb, h76, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- The tail's ghosts read for its count. -/
theorem TailG.reads {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) : Reads (tA s (a.n - c)) c g := ht.2.2.2.2.2

/-- **The source's row `0` known nonzero.** -/
theorem TailG.nz (h : OctPre S a m0) {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) : s = true → g 59 ≠ 0 :=
  ht.2.2.2.2.1.nz h ht.2.1 (Nat.pos_of_mul_pos_left ht.1.2.2.2.2.2.2)

/-- The chunks' ghosts under an edge that sets only ghosts from `200`. -/
theorem ChunkG.keep {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) {i c : Nat}
    (hch : ChunkG a g i c) {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, 200 ≤ q.1) :
    ChunkG a (gOf σ E) i c := fun r hr =>
  ((gOf_below (by omega) hk).trans (congrFun hE _)).trans (hch r hr)

theorem SrcG.keep {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) {i c : Nat}
    (hs : SrcG a g i c) {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, 200 ≤ q.1) :
    SrcG a (gOf σ E) i c := by
  obtain ⟨p, len, hs, hr⟩ := hs
  exact ⟨p, len, hs, fun r hr' => ((gOf_below (by omega) hk).trans (congrFun hE _)).trans (hr r hr')⟩

/-- **The regions of a cut with the rows' first halves at lane `c`**: none is outer memory, the
block's halves are its rows' at lane `c`, and the halves the code reads are the input's. -/
theorem half_regs (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2} {s : Bool} {g : Nat → BitVec 64}
    {d : MachineData} (hBrs : A.rs = rs14 ++ tlX s)
    (hR : A.regions g = R14 a m0 ++ (tlX s).map fun p => (g p.1, p.2)) {i c : Nat} (hi : i < a.e)
    (hc : c + 4 ≤ a.n) (hL : LaneG a g s i c) (hch : ChunkG a g i c)
    (hsrc : s = true → SrcG a g i c) :
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 1384 S m0 (b + BitVec.ofNat 64 u)) ∧
    (∀ j < 8, (A.envAt k g d).regions[14 + j]? =
      some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32)) ∧
    (∀ j < 8, (A.envAt k g d).regions[ldReg s j]? =
      some (inRow a.shape a.src j i + BitVec.ofNat 64 (8 * c), 32)) := by
  have hreg : ∀ j, (A.regions g)[14 + j]? = (tlX s)[j]?.map fun p => (g p.1, p.2) :=
    regions_hi (B := A.toCut) hBrs (m := 14) rfl g
  have hblk : ∀ j < 8, (A.regions g)[14 + j]? =
      some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32) := fun j hj => by
    rw [hreg, tlX_blk s j hj, ← hch j hj]
    rfl
  have hsr : ∀ p len, a.src = some (p, len) → s = true → ∀ j < 8,
      (A.regions g)[22 + j]? = some (a.shape.srow p j i + BitVec.ofNat 64 (8 * c), 32) :=
    fun p len hs hs1 j hj => by
      subst hs1
      obtain ⟨p', len', hs', hsr⟩ := hsrc rfl
      rw [hs] at hs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
      rw [show 22 + j = 14 + (8 + j) by omega, hreg, tlX_src j hj, ← hsr j hj]
      rfl
  refine ⟨fun r b n hr u hu hx => ?_, hblk, fun j hj => ?_⟩
  · by_cases hr14 : r < 14
    · rw [R_get hR (by simp [R14, R10]; omega)] at hr
      exact R_outB h hS R14_ok hr hu (.inl hx)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hr14)
      rw [hreg] at hr
      obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hr
      rcases Nat.lt_or_ge j 8 with hj | hj
      · rw [← hreg, hblk j hj] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        exact blk_not_out h hS (chunk_blk h (by simpa using hi) (by simpa using hj)
          (by simpa using hc) (by decide) hu) hx
      · obtain ⟨rfl, hj16, -⟩ := tlX_hi s hj hq
        obtain ⟨p, len, hs, -⟩ := hsrc rfl
        rw [← hreg, show 14 + j = 22 + (j - 8) by omega, hsr p len hs rfl _ (by omega)] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        exact src_not_out h hS hs (chunk_src h hs (by simpa using hi) (by simp; omega)
          (by simpa using hc) (by decide) hu) hx
  · show (A.regions g)[ldReg s j]? = _
    unfold ldReg inRow
    cases s with
    | false =>
      rw [hL.src_none]
      exact hblk j hj
    | true =>
      obtain ⟨p, len, hs, -⟩ := hL.src_some
      rw [hs]
      exact hsr p len hs rfl j hj

/-- **A cut with the rows' first halves at lane `c` after a call**: its aliases and bounds. -/
theorem bhalf_facts (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2} {Out' : BitVec 64 → Prop}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g2 : Nat → BitVec 64} {st : MachineState} {d2 : MachineData}
    (hA : At2 k m0 48 Out' H' A P g st) {s : Bool} (hBrs : B.rs = rs14 ++ tlX s)
    (hBal : B.aliases = cellAl ++ tlAl s) (hBbd : B.bounds = bnds) (hlow : ∀ j < 30, g2 j = g j)
    (hG : G11 a m0 g) (hb2 : OctBase S a m0 d2) {i c : Nat} (hL : LaneG a g2 s i c)
    (hch : ChunkG a g2 i c) (hsrc : s = true → SrcG a g2 i c) :
    (∀ q ∈ B.aliases, q.1.eval (B.envAt k g2 d2) = (B.envAt k g2 d2).base q.2.1 +
        BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k g2 d2)).toNat < q.2) := by
  have hG2 := G11_of hG hlow
  have hR2 := rsX_R (B := B.toCut) hBrs ((hlow 17 (by omega)).trans hA.fixed.base_eq)
    ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG2
  refine ⟨fun q hq => ?_, by rw [hBbd]; exact bnds_ok h hS (base_of hR2 4) (base_of hR2 3)⟩
  rw [hBal] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact cellAl_ok h hR2 hb2.2 q hq
  · exact al_half hBrs hL hch hsrc q hq

/-- **A load's leaf calls `memcpy` for half-row `k'`** into the buffer, on to `cL s k'`. -/
theorem to_cL {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S) (h : OctPre S a m0)
    (hS : 1600 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {s : Bool} {k' : Nat}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st)
    (hb : OctBase S a m0 st.data) {L : List (Nat × Nat)}
    (hR : A.regions g = R14 a m0 ++ L.map fun p => (g p.1, p.2))
    (hnout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 1384 S m0 (b + BitVec.ofNat 64 u))
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" (cL s k').i)) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [] A (cL s k') A.rs.length Sy frL bufL [] = true)
    (hcov : (A.dirty ++ frL ++ bufL).all (covered σ (exOf [] []) A (cL s k')) = true)
    (hk : ∀ q ∈ σ, 200 ≤ q.1)
    (hB : ∀ d2 : MachineData, OctBase S a m0 d2 → Kept m0.dmem d2.dmem →
      Fresh2 m0 d2 (OutB S a m0) (cL s k') (gOf σ (A.envAt k g st.data)) A.rs.length ∧
      (∀ q ∈ (cL s k').aliases, q.1.eval ((cL s k').envAt k (gOf σ (A.envAt k g st.data)) d2) =
        ((cL s k').envAt k (gOf σ (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ (cL s k').bounds,
        (q.1.eval ((cL s k').envAt k (gOf σ (A.envAt k g st.data)) d2)).toNat < q.2))
    {src len : Sym} (hbc : bufCall ⟨[], Sy, .at 0⟩ src len = true)
    {i c : Nat} (ht : TailG S a m0 s g st.data i c) (hrows : a.shape.Rows m0.dmem st.data.dmem i c)
    (hk16 : k' < 16)
    (hev : k' % 2 = 0 → c < a.n ∧ a.n < c + 4)
    (hodd : k' % 2 = 1 → c + 4 < a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c))
    (hlanes : LanesG a.shape m0.dmem i c a.n 200 (gOf σ (A.envAt k g st.data)) (halfL k'))
    (hsrc : src.eval (A.envAt k g st.data) =
      inRow a.shape a.src (k' / 2) i + BitVec.ofNat 64 (8 * (c + 4 * (k' % 2))))
    (hlen : len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * (a.n - (c + 4 * (k' % 2)))))
    (hpos : c + 4 * (k' % 2) < a.n) (hle : a.n ≤ c + 4 * (k' % 2) + 4) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cL s k')
      (PL S a m0 s k') g' st' ∧ g' 57 = g 57) st1 := by
  let E := A.envAt k g st.data
  have hRE : E.regions = R14 a m0 ++ L.map fun p => (g p.1, p.2) := hR
  have hscr := frames_scr (R := R14 a m0) h hS rfl rfl hRE (lim := frL) (by decide)
  have hlow : ∀ j < 200, gOf σ E j = g j := fun j hj => gOf_below hj hk
  unfold bufCall at hbc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hbc
  obtain ⟨⟨⟨⟨hrsp, hrdi⟩, hrsi⟩, hrdx⟩, hzw⟩ := hbc
  refine (ld_call hmc (by omega) h hS (bo := 40) (by decide) hA hb (by rw [hR]; rfl) hnout hd hm
    hpc rfl hok hscr (fun d2 x hx => .inl (covered_all (gC_gok _ _ _ _ _) hcov hx)) hB hrsp hrdi
    hrsi hrdx (fun t ht u hu => hzw t ht u hu)
    (Q := fun g' d => PL S a m0 s k' g' d ∧ g' 57 = g 57)
    (j := k' / 2) (l := c + 4 * (k' % 2)) (r := a.n - (c + 4 * (k' % 2))) ht.2.1 (by simp; omega)
    hrows (by omega) (by omega) (by omega) (by simp; omega) hsrc hlen fun d2 hb2 hrows2 hbuf => ?_).mono
    fun _ hs => Lone.At2.split hs
  refine ⟨⟨i, c, ht.keep rfl (keys200 hk) hb2, hev, fun h1 => ?_, hrows2, hlanes, fun t ht4 htn => ?_⟩,
    hlow 57 (by omega)⟩
  · obtain ⟨h2, hch, hsr⟩ := hodd h1
    exact ⟨h2, hch.keep rfl hk, fun hs => (hsr hs).keep rfl hk⟩
  · rw [hbuf t (by omega)]

/-- **A load's leaf into the schedule's inputs** `B` (`c1982` or `c2937`). -/
theorem to_in (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {s : Bool} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st)
    (hb : OctBase S a m0 st.data) (hG : G11 a m0 g) {L : List (Nat × Nat)}
    (hR : A.regions g = R14 a m0 ++ L.map fun p => (g p.1, p.2))
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x →
      InLim (A.envAt k g st.data) frD x ∨ InRange a.blk (8 * a.be) x)
    (hBrs : B.rs = rs14) (hBal : B.aliases = cellAl) (hBbd : B.bounds = bnds)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOkF 18 σ A B 14 Sy frL = true)
    (hcov : (frD ++ frL).all (covered σ [] A B) = true) (hk : ∀ q ∈ σ, 200 ≤ q.1)
    {i c : Nat} (ht : TailG S a m0 s g st.data i c) (hrows : a.shape.Rows m0.dmem st.data.dmem i c)
    (hcn : c < a.n) (hlanes : LanesG a.shape m0.dmem i c a.n 200 (gOf σ (A.envAt k g st.data)) (halfL 16)) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B (PIn S a m0 s) g' st' ∧ g' 57 = g 57 := by
  let E := A.envAt k g st.data
  have hRE : E.regions = R14 a m0 ++ L.map fun p => (g p.1, p.2) := hR
  have hscr := frames_scr (R := R14 a m0) h hS rfl rfl hRE (lim := frL) (by decide)
  have hlow : ∀ j < 200, gOf σ E j = g j := fun j hj => gOf_below hj hk
  have hcov' : ∀ x, InLim E (A.dirty ++ frL) x →
      InLim (B.envAt k (gOf σ E) st'.data) B.dirty x ∨ InRange a.blk (8 * a.be) x :=
    fun x hx => by
      rcases inLim_append.mp hx with hx | hx
      · rcases hd x hx with hx | hx
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov (inLim_append.mpr (.inl hx)))
        · exact .inr hx
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov (inLim_append.mpr (.inr hx)))
  exact Lone.At2.split (to_lp h hS hA hb hG hm hpc hok (fun x hx => .inr (hscr x hx)) hcov'
    (X := []) (Y := []) (by rw [hBrs, List.append_nil]) hBbd (by rw [hBal, List.append_nil])
    (fun j hj => hlow j (by omega)) (Q := fun g' d => PIn S a m0 s g' d ∧ g' 57 = g 57)
    fun hb' _ => ⟨fresh2_none (by rw [hBrs]; decide), (fun _ h => nomatch h),
      ⟨i, c, ht.keep rfl (keys200 hk) hb', hcn, rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr hrows,
        hlanes⟩, hlow 57 (by omega)⟩)

/-- What a load's step reaches. -/
def AfterL (k S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (k' : Nat) (B : Cut2)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  (k' < 16 ∧ ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cL s k') (PL S a m0 s k') g' st ∧ g' 57 = g 57) ∨
    (∃ g', At2 k m0 48 (OutB S a m0) (HB a) B (PIn S a m0 s) g' st ∧ g' 57 = g 57)

/-- **A load's walk**: its leaves refuted for the counts `R`, or `ldLive`'s: the `memcpy` of the next
half-row (the counts past `Rn`, `hN`'s facts) or the schedule's inputs `B` (the counts past `Re`,
`hE`'s). -/
theorem ld_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) {cs : List Nat} {lv : List Leaf}
    (hw : run code jtT cs A.i A.S = some lv) {R : List Nat} {k' : Nat}
    {σN σE : List (Nat × Sym)} {src len : Sym} {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB A lf.stop &&
      (Dead s R lf.conds || ldLive s A B k' σN σE src len Rn Re lf)) = true)
    (hBrs : B.rs = rs14) (hBal : B.aliases = cellAl) (hBbd : B.bounds = bnds)
    (hb : OctBase S a m0 st.data) (hG : G11 a m0 g) {L : List (Nat × Nat)}
    (hR : A.regions g = R14 a m0 ++ L.map fun p => (g p.1, p.2))
    (hnout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 1384 S m0 (b + BitVec.ofNat 64 u))
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x →
      InLim (A.envAt k g st.data) frD x ∨ InRange a.blk (8 * a.be) x)
    {i c : Nat} (ht : TailG S a m0 s g st.data i c) (hrows : a.shape.Rows m0.dmem st.data.dmem i c)
    (hr : a.n - c ∈ R) (hkN : ∀ q ∈ σN, 200 ≤ q.1) (hkE : ∀ q ∈ σE, 200 ≤ q.1)
    (hB : a.n - c ∉ Rn → ∀ d2 : MachineData, OctBase S a m0 d2 → Kept m0.dmem d2.dmem →
      Fresh2 m0 d2 (OutB S a m0) (cL s k') (gOf σN (A.envAt k g st.data)) A.rs.length ∧
      (∀ q ∈ (cL s k').aliases, q.1.eval ((cL s k').envAt k (gOf σN (A.envAt k g st.data)) d2) =
        ((cL s k').envAt k (gOf σN (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ (cL s k').bounds,
        (q.1.eval ((cL s k').envAt k (gOf σN (A.envAt k g st.data)) d2)).toNat < q.2))
    (hN : a.n - c ∉ Rn → k' < 16 ∧ (k' % 2 = 0 → c < a.n ∧ a.n < c + 4) ∧
      (k' % 2 = 1 → c + 4 < a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c)) ∧
      LanesG a.shape m0.dmem i c a.n 200 (gOf σN (A.envAt k g st.data)) (halfL k') ∧
      src.eval (A.envAt k g st.data) =
        inRow a.shape a.src (k' / 2) i + BitVec.ofNat 64 (8 * (c + 4 * (k' % 2))) ∧
      len.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * (a.n - (c + 4 * (k' % 2)))) ∧
      c + 4 * (k' % 2) < a.n ∧ a.n ≤ c + 4 * (k' % 2) + 4)
    (hE : a.n - c ∉ Re → c < a.n ∧
      LanesG a.shape m0.dmem i c a.n 200 (gOf σE (A.envAt k g st.data)) (halfL 16)) :
    Eventually (step1 Host.exe) (AfterL k S a m0 s k' B g) st := by
  have hv := ht.reads
  have hnz := ht.nz h
  have hc32 := tail_c32 h ht.2.1 ht.2.2.1
  have hd' : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x :=
    fun x hx => (hd x hx).elim (fun hx => .inr (frames_scr (R := R14 a m0) h hS rfl rfl
      (E := A.envAt k g st.data) hR (lim := frD) (by decide) x hx)) .inl
  refine At2.walkT hp hA hw (dead := fun lf => Dead s R lf.conds) hchk
    (fun lf _ hdd => unreached (A := tA s) hdd hr hv (nzOf_ok hnz) hc32)
    fun lf _ hl st' ⟨hm, hcs, hpc⟩ => ?_
  have hnot : ∀ {R' : List Nat}, Dead s R' lf.conds = true → a.n - c ∉ R' :=
    fun hdd hr' => unreached (A := tA s) hdd hr' hv (nzOf_ok hnz) hc32 hcs
  unfold ldLive at hl
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hl
  rcases hl with ⟨⟨⟨⟨hst, hdn⟩, hok⟩, hcov⟩, hbc⟩ | ⟨⟨⟨hst, hde⟩, hok⟩, hcov⟩
  · rw [beq_iff_eq.mp hst] at hpc
    obtain ⟨hk16, hev, hodd, hlanes, hsrc, hlen, hpos, hle⟩ := hN (hnot hdn)
    exact (to_cL hmc hSm h hS hA hb hR hnout hd' hm hpc hok hcov hkN (hB (hnot hdn))
      (Sy := lf.S) (by unfold bufCall at hbc ⊢; exact hbc) ht hrows hk16 hev hodd hlanes hsrc hlen
      hpos hle).mono fun _ h => .inl ⟨hk16, h⟩
  · rw [beq_iff_eq.mp hst] at hpc
    obtain ⟨hcn, hlanes⟩ := hE (hnot hde)
    exact .done _ (.inr (to_in h hS hA hb hG hR hd hBrs hBal hBbd hm hpc hok hcov hkE ht hrows hcn
      hlanes))


/-! ## The loads' cuts -/

/-- `memcpy`'s length, `8 min(r, 4)` (`111`) or `8 min(r - 4, 4)` (`114`), from the readings. -/
theorem len_eval {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) {E : Env} (hE : E.vars = g) :
    (Sym.var 111).eval E = BitVec.ofNat 64 (8 * min (a.n - c) 4) ∧
      (Sym.var 114).eval E = BitVec.ofNat 64 (8 * min (a.n - c - 4) 4) := by
  have hv := ht.reads
  refine ⟨?_, ?_⟩
  · show E.vars 111 = _
    rw [hE, (hv 111 _ rfl).2]
    simp [Aff.val]
  · show E.vars 114 = _
    rw [hE, (hv 114 _ rfl).2]
    simp [Aff.val]

/-- A loads' cut with `R14`'s regions: their facts for `ld_step`. -/
theorem regs14 (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2} (hrs : A.rs = rs14)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hG : G11 a m0 g) :
    A.regions g = R14 a m0 ++ ([] : List (Nat × Nat)).map (fun p => (g p.1, p.2)) ∧
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 1384 S m0 (b + BitVec.ofNat 64 u)) ∧
    (A.envAt k g st.data).regions[4]? = some (fBase 1384 m0, 1384) := by
  have hR := su_R h (B := A.toCut) hrs hA.fixed hG (g' := g) fun _ _ => rfl
  refine ⟨by rw [hR]; rfl,
    fun r b n hr u hu hx => R_outB h hS R14_ok (by rw [← hR]; exact hr) hu (.inl hx),
    by show (A.regions g)[4]? = _; rw [hR]; rfl⟩

/-- A loads' cut with the rows' first halves at lane `c`: their facts for `ld_step`. -/
theorem regsH (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2} {s : Bool} (hrs : A.rs = rs14 ++ tlX s)
    (hdir : A.dirty = halfD) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hG : G11 a m0 g)
    {i c : Nat} (hi : i < a.e) (hc : c + 4 ≤ a.n) (hL : LaneG a g s i c) (hch : ChunkG a g i c)
    (hsrc : s = true → SrcG a g i c) :
    A.regions g = R14 a m0 ++ (tlX s).map (fun p => (g p.1, p.2)) ∧
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 1384 S m0 (b + BitVec.ofNat 64 u)) ∧
    (∀ x, InLim (A.envAt k g st.data) A.dirty x →
      InLim (A.envAt k g st.data) frD x ∨ InRange a.blk (8 * a.be) x) ∧
    (A.envAt k g st.data).regions[4]? = some (fBase 1384 m0, 1384) ∧
    (∀ j < 8, (A.envAt k g st.data).regions[ldReg s j]? =
      some (inRow a.shape a.src j i + BitVec.ofNat 64 (8 * c), 32)) := by
  have hR := rsX_R (B := A.toCut) hrs hA.fixed.base_eq
    ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hG
  obtain ⟨hnout, hblk, hld⟩ := half_regs (k := k) (d := st.data) h hS hrs hR hi hc hL hch hsrc
  refine ⟨hR, hnout, fun x hx => ?_, by show (A.regions g)[4]? = _; rw [hR]; rfl, hld⟩
  rw [hdir, halfD, inLim_append] at hx
  refine hx.imp id fun ⟨q, hq, b, n, hb, h1, h2⟩ => ?_
  simp only [List.mem_map, List.mem_range] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  rw [hblk j hj] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have := chunk_blk h (by simpa using hi) (by simpa using hj) (by simpa using hc) (by decide)
    (u := x.toNat - (a.shape.row j i + BitVec.ofNat 64 (8 * c)).toNat) (by simp only at h1 h2; omega)
  rwa [show a.shape.row j i + BitVec.ofNat 64 (8 * c) +
      BitVec.ofNat 64 (x.toNat - (a.shape.row j i + BitVec.ofNat 64 (8 * c)).toNat) = x by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt
    simp only at h1 h2
    omega] at this

/-- **A load's walk from `cL s k`, `k` even** (`r < 4`): half-row `k` from the buffer, `k + 1` past
`n`; then the `memcpy` of half-row `k + 2` (`k < 14`) or the schedule's inputs (`k = 14`). -/
theorem cLe_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {kk : Nat} (hk2 : kk % 2 = 0) (hk14 : kk ≤ 14)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cL s kk) (PL S a m0 s kk) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code jtT cs (cL s kk).i (cL s kk).S = some lv)
    {σ : List (Nat × Sym)} {k' : Nat} {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB (cL s kk) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      ldLive s (cL s kk) (c1982 s) k' σ σ (a8 (rowV s (kk / 2 + 1))) (.var 111) Rn Re lf)) = true)
    (hRn : kk < 14 → Rn = [] ∧ k' = kk + 2) (hRn14 : kk = 14 → Rn = List.range 8 ∧ k' = 16)
    (hRe : kk < 14 → Re = List.range 8) (hRe14 : kk = 14 → Re = [])
    (hhalf : halfL (kk + 2) = halfL kk ++ [(0, kk / 2, 0), (0, kk / 2, 1)])
    (hsv : ∀ t < 4, sv σ (gh 200 0 (kk / 2) 0 t) = .load 4 (40 + 8 * t) 8)
    (hkσ : ∀ q ∈ σ, 200 + 4 * kk ≤ q.1) :
    Eventually (step1 Host.exe) (AfterL k S a m0 s k' (c1982 s) g) st := by
  obtain ⟨i, c, ht, hev, -, hrows, hlanes, hbuf⟩ := hA.p
  obtain ⟨hcn, hnc⟩ := hev hk2
  have hb : OctBase S a m0 st.data := ht.1.1.1.1.1.1.1
  have hG : G11 a m0 g := ht.1.1.1.1.1.1.2
  have hrs : (cL s kk).rs = rs14 := by simp [cL, hk2]
  obtain ⟨hR, hnout, hR4⟩ := regs14 h hS hrs hA hG
  have hdir : (cL s kk).dirty = frD := by simp [cL, hk2]
  have h76 := ht.2.2.2.2.1.2.2.1
  let E := (cL s kk).envAt k g st.data
  have hσ : ∀ q ∈ σ, 200 ≤ q.1 := fun q hq => by have := hkσ q hq; omega
  -- the half-rows `0 … kk + 1`
  have hl2 : LanesG a.shape m0.dmem i c a.n 200 (gOf σ E) (halfL (kk + 2)) := by
    rw [hhalf, show [(0, kk / 2, 0), (0, kk / 2, 1)] =
      [(0, kk / 2, 0)] ++ [(0, kk / 2, 1)] from rfl, ← List.append_assoc]
    refine lanes_snoc (lanes_snoc (lanes_keepK rfl hlanes hkσ) ?_) (lanes_pad (by simp; omega))
    have := lanes_buf (E := E) (g' := gOf σ E) (k := kk) (bo := 40) hR4
      hbuf fun t ht => by
        show (sv σ _).eval E = _
        rw [hk2, hsv t ht]
    rwa [hk2] at this
  refine ld_step hp hmc hSm h hS hA hw hchk rfl rfl rfl hb hG hR hnout
    (fun x hx => .inl (hdir ▸ hx)) ht hrows (by simp; omega) hσ hσ ?_ ?_ ?_
  · intro hn d2 hb2 _
    rcases Nat.lt_or_ge kk 14 with h6 | h6
    · obtain ⟨rfl, rfl⟩ := hRn h6
      have hl14 : (cL s kk).rs.length = 14 := by simp only [cL, hk2]; rfl
      rw [hl14]
      exact b14_facts h hS hA (by simp [cL, hk2]) (by simp [cL, hk2]) rfl
        (fun j hj => gOf_below (by omega) hσ) hG hb2
    · obtain ⟨rfl, -⟩ := hRn14 (by omega)
      exact absurd (List.mem_range.mpr (by omega)) hn
  · intro hn
    rcases Nat.lt_or_ge kk 14 with h6 | h6
    · obtain ⟨rfl, rfl⟩ := hRn h6
      have e2 : (kk + 2) % 2 = 0 := by omega
      have e3 : (kk + 2) / 2 = kk / 2 + 1 := by omega
      obtain ⟨h111, -⟩ := len_eval ht (E := E) rfl
      refine ⟨by omega, fun _ => ⟨hcn, hnc⟩, fun h1 => absurd h1 (by omega), hl2, ?_, ?_, by omega,
        by omega⟩
      · rw [e2, e3, Nat.mul_zero, Nat.add_zero]
        exact a8_eval (rowV_eq ht.2.2.2.2.1 (by omega)) h76
      · rw [e2, h111]
        congr 2
        omega
    · obtain ⟨rfl, -⟩ := hRn14 (by omega)
      exact absurd (List.mem_range.mpr (by omega)) hn
  · intro hn
    rcases Nat.lt_or_ge kk 14 with h6 | h6
    · exact absurd (List.mem_range.mpr (by omega)) (hRe h6 ▸ hn)
    · obtain rfl : kk = 14 := by omega
      exact ⟨hcn, hl2⟩

/-- **A load's walk from `cL s k`, `k` odd** (`r > 4`): half-row `k` from the buffer; then the next
row's first half loaded whole and the `memcpy` of its second (`k < 15`), or the schedule's inputs
`c2937` (`k = 15`). -/
theorem cLo_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {kk : Nat} (hk2 : kk % 2 = 1) (hk15 : kk ≤ 15)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cL s kk) (PL S a m0 s kk) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code jtT cs (cL s kk).i (cL s kk).S = some lv)
    {σ : List (Nat × Sym)} {k' : Nat} {Rn Re : List Nat}
    (hchk : lv.all (fun lf => retB (cL s kk) lf.stop && (Dead s [5, 6, 7] lf.conds ||
      ldLive s (cL s kk) (c2937 s) k' σ σ (a84 (rowV s (kk / 2 + 1))) (.var 114) Rn Re lf)) = true)
    (hRn : kk < 15 → Rn = [] ∧ k' = kk + 2) (hRn15 : kk = 15 → Rn = List.range 8 ∧ k' = 16)
    (hRe : kk < 15 → Re = List.range 8) (hRe15 : kk = 15 → Re = [])
    (hhalf : kk < 15 → halfL (kk + 2) = halfL kk ++ [(0, kk / 2, 1), (0, kk / 2 + 1, 0)])
    (hhalf15 : kk = 15 → halfL 16 = halfL 15 ++ [(0, 7, 1)])
    (hsv : ∀ t < 4, sv σ (gh 200 0 (kk / 2) 1 t) = .load 4 (40 + 8 * t) 8)
    (hsw : kk < 15 → ∀ t < 4, sv σ (gh 200 0 (kk / 2 + 1) 0 t) = .load (ldReg s (kk / 2 + 1)) (8 * t) 8)
    (hkσ : ∀ q ∈ σ, 200 + 4 * kk ≤ q.1) :
    Eventually (step1 Host.exe) (AfterL k S a m0 s k' (c2937 s) g) st := by
  obtain ⟨i, c, ht, -, hodd, hrows, hlanes, hbuf⟩ := hA.p
  obtain ⟨hc4, hch, hsrc⟩ := hodd hk2
  have hb : OctBase S a m0 st.data := ht.1.1.1.1.1.1.1
  have hG : G11 a m0 g := ht.1.1.1.1.1.1.2
  have hnc := ht.2.2.2.1
  have hrs : (cL s kk).rs = rs14 ++ tlX s := by simp [cL, hk2]
  obtain ⟨hR, hnout, hd, hR4, hld⟩ := regsH (k := k) (st := st) h hS hrs (by simp [cL, hk2]) hA hG
    ht.2.1 (by omega) ht.2.2.2.2.1 hch hsrc
  have h76 := ht.2.2.2.2.1.2.2.1
  let E := (cL s kk).envAt k g st.data
  have hσ : ∀ q ∈ σ, 200 ≤ q.1 := fun q hq => by have := hkσ q hq; omega
  have hsame : ∀ p len, a.src = some (p, len) → ∀ x < 8 * a.be,
      E.mem0.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) =
        m0.dmem.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) := fun p len hs =>
    src_same h hS hA (fun x hx => (hd x hx).elim (fun hx => .inr (frames_scr (R := R14 a m0) h hS
      rfl rfl (E := E) hR (lim := frD) (by decide) x hx)) .inl) hs
  have hb1 : ∀ t < 4, c + 4 * 1 + t < a.n →
      kg (gOf σ E) (gh 200 0 (kk / 2) 1 t) = a.shape.val m0.dmem i (c + 4 * 1 + t) 0 (kk / 2) := by
    have := lanes_buf (E := E) (g' := gOf σ E) (k := kk) (bo := 40) hR4
      hbuf fun t ht => by
        show (sv σ _).eval E = _
        rw [hk2, hsv t ht]
    rwa [hk2] at this
  refine ld_step hp hmc hSm h hS hA hw hchk rfl rfl rfl hb hG hR hnout hd ht hrows
    (by simp; omega) hσ hσ ?_ ?_ ?_
  · intro hn d2 hb2 hk
    rcases Nat.lt_or_ge kk 15 with h6 | h6
    · obtain ⟨rfl, rfl⟩ := hRn h6
      have e2 : (kk + 2) % 2 = 1 := by omega
      have hlow : ∀ j < 200, gOf σ E j = g j := fun j hj => gOf_below hj hσ
      refine ⟨fresh2_none (by simp only [cL, e2, hk2, ↓reduceIte]; exact le_rfl), ?_⟩
      exact bhalf_facts h hS hA (by simp [cL, e2]) (by simp [cL, e2]) rfl
        (fun j hj => hlow j (by omega)) hG hb2
        (ht.2.2.2.2.1.of_low fun j hj => hlow j (by omega)) (hch.keep rfl hσ)
        (fun hs => (hsrc hs).keep rfl hσ)
    · obtain ⟨rfl, -⟩ := hRn15 (by omega)
      exact absurd (List.mem_range.mpr (by omega)) hn
  · intro hn
    rcases Nat.lt_or_ge kk 15 with h6 | h6
    · obtain ⟨rfl, rfl⟩ := hRn h6
      have e2 : (kk + 2) % 2 = 1 := by omega
      have e3 : (kk + 2) / 2 = kk / 2 + 1 := by omega
      obtain ⟨-, h114⟩ := len_eval ht (E := E) rfl
      refine ⟨by omega, fun h0 => absurd h0 (by omega), fun _ => ⟨hc4, hch, hsrc⟩, ?_, ?_, ?_,
        by omega, by omega⟩
      · rw [hhalf h6, show [(0, kk / 2, 1), (0, kk / 2 + 1, 0)] =
          [(0, kk / 2, 1)] ++ [(0, kk / 2 + 1, 0)] from rfl, ← List.append_assoc]
        exact lanes_snoc (lanes_snoc (lanes_keepK rfl hlanes hkσ) hb1)
          (lanes_whole h (E := E) (j := kk / 2 + 1) ht.2.1 (by simp; omega) hrows hsame
            (hld _ (by omega)) fun t ht => show (sv σ _).eval E = _ by rw [hsw h6 t ht])
      · rw [e2, e3, Nat.mul_one]
        exact a84_eval (rowV_eq ht.2.2.2.2.1 (by omega)) h76
      · rw [e2, h114]
        congr 2
        omega
    · obtain ⟨rfl, -⟩ := hRn15 (by omega)
      exact absurd (List.mem_range.mpr (by omega)) hn
  · intro hn
    rcases Nat.lt_or_ge kk 15 with h6 | h6
    · exact absurd (List.mem_range.mpr (by omega)) (hRe h6 ▸ hn)
    · obtain rfl : kk = 15 := by omega
      exact ⟨by omega, by rw [hhalf15 rfl]; exact lanes_snoc (lanes_keepK rfl hlanes hkσ) hb1⟩

/-- **The first whole load's walk** (`cW`, `r ≥ 4`): with `r = 4` the schedule's inputs, the first
halves loaded whole and the second past `n`; with `r > 4` row `0`'s first half loaded whole and the
`memcpy` of its second. -/
theorem cW_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cW s) (PW S a m0 s) g st) {cs : List Nat}
    {lv : List Leaf} (hw : run code jtT cs (cW s).i (cW s).S = some lv)
    {σN σE : List (Nat × Sym)}
    (hchk : lv.all (fun lf => retB (cW s) lf.stop && (Dead s [4, 5, 6, 7] lf.conds ||
      ldLive s (cW s) (c1982 s) 1 σN σE (a84 (rowV s 0)) (.var 114) [0, 1, 2, 3, 4]
        [0, 1, 2, 3, 5, 6, 7] lf)) = true)
    (hsN : ∀ t < 4, sv σN (gh 200 0 0 0 t) = .load (ldReg s 0) (8 * t) 8)
    (hsE : ∀ j < 8, ∀ t < 4, sv σE (gh 200 0 j 0 t) = .load (ldReg s j) (8 * t) 8)
    (hkN : ∀ q ∈ σN, 200 ≤ q.1) (hkE : ∀ q ∈ σE, 200 ≤ q.1) :
    Eventually (step1 Host.exe) (AfterL k S a m0 s 1 (c1982 s) g) st := by
  obtain ⟨i, c, ht, hc4, hch, hsrc, hrows⟩ := hA.p
  have hb : OctBase S a m0 st.data := ht.1.1.1.1.1.1.1
  have hG : G11 a m0 g := ht.1.1.1.1.1.1.2
  have hnc := ht.2.2.2.1
  obtain ⟨hR, hnout, hd, hR4, hld⟩ := regsH (k := k) (st := st) h hS rfl rfl hA hG
    ht.2.1 hc4 ht.2.2.2.2.1 hch hsrc
  have h76 := ht.2.2.2.2.1.2.2.1
  let E := (cW s).envAt k g st.data
  have hsame : ∀ p len, a.src = some (p, len) → ∀ x < 8 * a.be,
      E.mem0.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) =
        m0.dmem.get? (a.shape.srcBlk p + BitVec.ofNat 64 x) := fun p len hs =>
    src_same h hS hA (fun x hx => (hd x hx).elim (fun hx => .inr (frames_scr (R := R14 a m0) h hS
      rfl rfl (E := E) hR (lim := frD) (by decide) x hx)) .inl) hs
  refine ld_step hp hmc hSm h hS hA hw hchk rfl rfl rfl hb hG hR hnout hd ht hrows
    (by simp; omega) hkN hkE ?_ ?_ ?_
  · intro hn d2 hb2 hk
    have hlow : ∀ j < 200, gOf σN E j = g j := fun j hj => gOf_below hj hkN
    exact ⟨fresh2_none (by cases s <;> decide), bhalf_facts h hS hA rfl rfl rfl
      (fun j hj => hlow j (by omega)) hG hb2 (ht.2.2.2.2.1.of_low fun j hj => hlow j (by omega))
      (hch.keep rfl hkN) (fun hs => (hsrc hs).keep rfl hkN)⟩
  · intro hn
    obtain ⟨-, h114⟩ := len_eval ht (E := E) rfl
    refine ⟨by decide, fun h0 => absurd h0 (by decide), fun _ => ⟨by simp at hn; omega, hch, hsrc⟩,
      ?_, ?_, ?_, by simp at hn; omega, by omega⟩
    · rw [show halfL 1 = [] ++ [(0, 0, 0)] from rfl]
      exact lanes_snoc (fun e he => absurd he (List.not_mem_nil))
        (lanes_whole h (E := E) ht.2.1 (by simp) hrows hsame (hld 0 (by decide)) fun t ht =>
          show (sv σN _).eval E = _ by rw [hsN t ht])
    · exact a84_eval (rowV_eq ht.2.2.2.2.1 (j := 0) (by decide)) h76
    · rw [h114]
      congr 2
      omega
  · intro hn
    have h4 : a.n = c + 4 := by simp at hn; omega
    refine ⟨by omega, fun e he t ht4 hl => ?_⟩
    simp only [halfL, List.mem_map, List.mem_range] at he
    obtain ⟨m, hm, rfl⟩ := he
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · have := lanes_whole h (g' := gOf σE E) (E := E) (j := m / 2) ht.2.1 (by simp; omega) hrows
        hsame (hld _ (by omega)) (fun t ht => show (sv σE _).eval E = _ by rw [hsE _ (by omega) t ht])
        t ht4
      simp only [hm2] at hl ⊢
      exact this (by simp; omega)
    · simp only [hm2] at hl
      omega

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
