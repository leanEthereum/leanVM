module

public import ProverAsm.Bus.X64.Balance.Decompose.KMatch
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.Bytes
import ProverAsm.Commit.X64.Absorb.Div
import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `prove_balance`'s coordinates loop: the claims' scan at `κ > 0`

At `κ > 0` a claim matches when its column is the coordinate's and its point is `ζ[..κ]` (`kPt`): the scan compares
the column, the point's length with `κ`, then the point with `ζ` coordinate by coordinate (`cPt s`, region 8 the
claim's coordinate `t`, region 9 `ζ`'s), limb by limb.

- `cQ_walk`: claim `q` (`PQ`) to the scan's head (`PQh`, its column or its point's length not a match) or to its
  point's first coordinate (`PPt … 0`);
- `cPt_walk`: coordinate `t` (`PPt … t`) to the scan's head (not `ζ`'s), the next coordinate (`PPt … (t + 1)`) or
  the loop's step (the point `ζ[..κ]`, a match);
- `cQh_walk`: the scan's head to the next claim (`PQ (q + 1)`) or the jobs' scan (`PJh 0`, the claims' end).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Bus.X64.LayoutTables (esAt_limb E_toBytes_length)
open ProverAsm.Commit.X64.Absorb (eq_apply)
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

/-! ## Scalars in memory -/

/-- Scalar `t` of those at `p`, `24 t` bytes on. -/
theorem bytes_get {d : DataMem} : ∀ {p : BitVec 64} {xs : List E} {t : Nat},
    BytesAt d p (xs.flatMap E.toBytes) → (ht : t < xs.length) → BytesAt d (off p (24 * t)) xs[t].toBytes
  | p, x :: xs, 0, h, _ => fun i hi => by
    simp only [List.getElem_cons_zero] at hi ⊢
    have := h i (by rw [List.flatMap_cons, List.length_append]; omega)
    rw [show off p (24 * 0) = p by simp [off], this]
    simp only [List.flatMap_cons, Option.some.injEq]
    exact List.getElem_append_left hi
  | p, x :: xs, t + 1, h, ht => by
    have h' : BytesAt d (off p 24) (xs.flatMap E.toBytes) := fun i hi => by
      have := h (24 + i) (by rw [List.flatMap_cons, List.length_append, E_toBytes_length]; omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, this]
      simp [List.flatMap_cons, List.getElem_append_right, E_toBytes_length]
    have := bytes_get h' (t := t) (by simp at ht; omega)
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 24 * t = 24 * (t + 1) by omega] at this
    simpa using this

/-- **Scalar `t`** of those at `p`, as one. -/
theorem esAt_get {d : DataMem} {p : BitVec 64} {xs : List E} {t : Nat} (h : EsAt d p xs) (ht : t < xs.length) :
    EsAt d (off p (24 * t)) [xs[t]] :=
  ⟨by simpa using nowrap_sub h.1 (o := 24 * t) (m := 24) (by omega), by simpa using bytes_get h.2 ht⟩

/-- Scalars with the same limbs are equal. -/
theorem E_eq_of_lanes {x y : E} (h : ∀ j : Fin 3, (x.limb j).lane.toNat = (y.limb j).lane.toNat) : x = y :=
  E.ext fun j => by
    have e := UInt64.toNat_inj.mp (h j)
    revert e
    generalize x.limb j = u
    generalize y.limb j = v
    intro e
    cases u
    cases v
    simp only at e
    subst e
    rfl

/-- **A scalar's three limbs** in region `r` at its base. -/
theorem e_loads [Kraken.Labels] {env : Env} {d : DataMem} {r : Nat} {x : BitVec 64} {e : E} (hb : env.base r = x)
    (he : EsAt d x [e]) (hd : env.mem0 = d) :
    (env.load r 0 8).toNat = (e.limb 0).lane.toNat ∧ (env.load r 8 8).toNat = (e.limb 1).lane.toNat ∧
      (env.load r 16 8).toNat = (e.limb 2).lane.toNat := by
  subst hd
  have l : ∀ j : Fin 3, (env.load r (8 * j.val) 8).toNat = (e.limb j).lane.toNat := fun j => by
    have hu := esAt_limb he j
    rw [load8 hb hu, toNat_ofNat_lt hu.1]
  exact ⟨l 0, l 1, l 2⟩

/-- The limbs of regions 8 and 9: equal when the scalars are. -/
theorem e_cmp [Kraken.Labels] {env : Env} {d : DataMem} {x y : BitVec 64} {e f : E} (h8 : env.base 8 = x)
    (h9 : env.base 9 = y) (he : EsAt d x [e]) (hf : EsAt d y [f]) (hd : env.mem0 = d) :
    e = f ↔ (env.load 8 0 8).toNat = (env.load 9 0 8).toNat ∧ (env.load 8 8 8).toNat = (env.load 9 8 8).toNat ∧
      (env.load 8 16 8).toNat = (env.load 9 16 8).toNat := by
  obtain ⟨a0, a1, a2⟩ := e_loads h8 he hd
  obtain ⟨b0, b1, b2⟩ := e_loads h9 hf hd
  rw [a0, a1, a2, b0, b1, b2]
  refine ⟨by rintro rfl; exact ⟨rfl, rfl, rfl⟩, fun ⟨c0, c1, c2⟩ => E_eq_of_lanes fun j => ?_⟩
  match j with
  | ⟨0, _⟩ => exact c0
  | ⟨1, _⟩ => exact c1
  | ⟨2, _⟩ => exact c2

/-! ## Tests -/

/-- The claims' end test at `κ > 0`: claim `q`'s address 56 bytes on is the claims' end when `q + 1` is their count. -/
theorem qh_end [Kraken.Labels] {env : Env} {len q : Nat} (h36 : (env.vars 36).toNat = len)
    (h125 : env.vars 125 = off (env.vars 35) (56 * q)) (hq : q < len) (hlen : (env.vars 35).toNat + 56 * len ≤ 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 56) (.var 125))
      (.bin .add .W64 (.var 35) (.bin .mul .W64 (.var 36) (.lit 56)))).eval env = decide (q + 1 = len) := by
  obtain e36 : env.vars 36 = BitVec.ofNat 64 len := by rw [← h36, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl := lt_of_le56 (show 56 * len ≤ 2 ^ 64 by omega)
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 56) (env.vars 125) =
      BitVec.ofNat 64 (56 * q + 56) + env.vars 35 := by
    simp only [BinOp.apply, low_W64, ext_W64, h125, off]
    rw [BitVec.ofNat_add, BitVec.add_comm (env.vars 35), ← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 56)]
  have e2 : BinOp.apply .add .W64 (env.vars 35) (BinOp.apply .mul .W64 (env.vars 36) (BitVec.ofNat 64 56)) =
      BitVec.ofNat 64 (56 * len) + env.vars 35 := by
    simp only [BinOp.apply, low_W64, ext_W64, e36]
    rw [← BitVec.ofNat_mul, Nat.mul_comm, BitVec.add_comm]
  simp only [SBool.eval, Sym.eval, e1, e2, eq_apply]
  refine decide_eq_decide.mpr ⟨fun hh => ?_, fun hh => by subst hh; rfl⟩
  have e := congrArg (· - env.vars 35) (BitVec.eq_of_toNat_eq hh)
  simp only [BitVec.add_sub_cancel] at e
  have := congrArg BitVec.toNat e
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt hl] at this
  omega

/-- The point's coordinates left: `κ - t`, one fewer `0` when `t` is the last. -/
theorem pt_left [Kraken.Labels] {env : Env} {κ t : Nat} (h130 : env.vars 130 = BitVec.ofNat 64 (κ - t)) (ht : t < κ)
    (hκ : κ < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 130) (.lit 1)) (.lit 0)).eval env = decide (t + 1 = κ) := by
  have e : BinOp.apply .sub .W64 (env.vars 130) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (κ - (t + 1)) := by
    simp only [BinOp.apply, low_W64, ext_W64, h130]
    rw [show κ - t = κ - (t + 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
  simp only [SBool.eval, Sym.eval, e, eq_apply]
  rw [toNat_ofNat_lt (by omega)]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_decide]
  omega

/-- `x + (16 + 24 t)` is `24 t` bytes on, plus 16. -/
theorem pt_alias (x : BitVec 64) (t : Nat) :
    BinOp.apply .add .W64 x (BitVec.ofNat 64 (16 + 24 * t)) = off x (24 * t) + BitVec.ofInt 64 16 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofInt_ofNat, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

/-! ## The facts -/

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **At the claims' scan's head at `κ > 0`** (`cQh s`), after claim `q`. -/
def PQh (s b i q : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s jobsW fun r cs L g d =>
    CFacts m0 a s b i r cs L g d ∧ 0 < (blkOf a s b).kappa ∧ q < cs.length ∧ g 125 = off (g 35) (56 * q) ∧
      NoClaim cs (kCol a s b i) (kPt a r s b) (q + 1)

/-- **At coordinate `t` of claim `q`'s point** (`cPt s`): the claim's column the coordinate's, its point of `κ`
coordinates (its buffer ghost 126) and its first `t` `ζ`'s; RDX `16 + 24 t` (ghost 127), the coordinates' addresses
128 and 129, the coordinates left 130. -/
def PPt (s b i q t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s jobsW fun r cs L g d =>
    CFacts m0 a s b i r cs L g d ∧ ∃ hq : q < cs.length, g 125 = off (g 35) (56 * q) ∧
      NoClaim cs (kCol a s b i) (kPt a r s b) q ∧ cs[q].column = kCol a s b i ∧
      cs[q].point.length = (blkOf a s b).kappa ∧ VecEAt d.dmem (g 125) (g 126) cs[q].point ∧
      InBlks (claimsW g ++ L) (g 126) (24 * cs[q].point.length) ∧ t < (blkOf a s b).kappa ∧
      g 127 = BitVec.ofNat 64 (16 + 24 * t) ∧ g 128 = off (g 126) (24 * t) ∧ g 129 = off (g 55) (24 * t) ∧
      g 130 = BitVec.ofNat 64 ((blkOf a s b).kappa - t) ∧ ∀ u < t, cs[q].point[u]? = r.2.2[u]?

end

/-- `CFacts` on ghosts that agree below 97. -/
theorem CFacts.ghosts [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s b i : Nat} (hs : s < 3)
    {r : List E × E × List E} {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64}
    {d : MachineData} (hnw : ∀ x ∈ jobsW g ++ L, NoWrap x.1 x.2) (hg : ∀ j < 97, g' j = g j)
    (h : CFacts m0 a s b i r cs L g d) :
    CFacts m0 a s b i r cs L g' d :=
  ⟨h.1.ghosts hs hnw (fun j hj => hg j (by omega)), h.2.1, (congrArg BitVec.toNat (hg 96 (by decide))).trans h.2.2⟩

/-- A point `κ` long is `ζ[..κ]` when its coordinates are `ζ`'s. -/
theorem pt_eq {pt zeta : List E} {κ : Nat} (hl : pt.length = κ) (h : ∀ u < κ, pt[u]? = zeta[u]?) :
    pt = zeta.take κ :=
  List.ext_getElem? fun u => by
    rw [List.getElem?_take]
    split
    · exact h u (by omega)
    · exact List.getElem?_eq_none (by omega)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **`ζ`'s coordinate `t`** as a region, born. -/
theorem zeta_region (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {σ : RtState} {d : MachineData}
    {r : List E × E × List E} {g : Nat → BitVec 64} (hD : DecStatic a (widen a σ0) m0 r.1 r.2.1 r.2.2 σ g d) {t : Nat}
    (ht : t < r.2.2.length) : RgOk σ0 S pool wp T sc a m0 d.dmem (off (g 55) (24 * t)) 24 true := by
  rcases hD.2.1 with h0 | ⟨n, hn, -, hnb⟩
  · omega
  exact newBlk_region h hS (hnb.sub (o := 24 * t) (n' := 24) (by omega) (by decide)) (by decide)

/-- **The claim's coordinate `t`** as a region, born. -/
theorem pt_region (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {σ : RtState} {d : MachineData}
    {L : List (BitVec 64 × Nat)} (hB : Blocks (widen a σ0) m0 σ d L) {p : BitVec 64} {n t : Nat} (hp : InBlks L p (24 * n))
    (ht : t < n) : RgOk σ0 S pool wp T sc a m0 d.dmem (off p (24 * t)) 24 true :=
  heap_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hB hp (by omega) (by decide)

/-- **Claim `q` at `κ > 0` not a match on its column or its point's length**: from `cQ s` to the scan's head under
`σQh`, writing nothing. -/
theorem cQh_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ s) (PQ rt S σ0 m0 a s b i q) g st)
    {Sy : SState} (hm : Match ((cQ s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cQh s).i))
    (hok : quietChk σQh (cQ s) (cQh s) 8 Sy = true)
    (hne : (((cQ s).envAt k g st.data).load 8 24 8).toNat ≠ (g 96).toNat ∨
      (((cQ s).envAt k g st.data).load 8 16 8).toNat ≠ (g 93).toNat) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQh s) (PQh rt S σ0 m0 a s b i q) g st' := by
  have hg : gOf σQh ((cQ s).envAt k g st.data) = g := funext fun j => by
    by_cases hj : j = 125
    · subst hj
      show ((cQ s).envAt k g st.data).base 8 + BitVec.ofInt 64 0 = g 125
      rw [cut_base (n := 56) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    · exact sv_eval_of (fun q hq he => by simp only [σQh, List.mem_singleton] at hq; subst hq; simp at he; omega) _
  rw [← hg]
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by simp at h2; omega) (by rw [hg]) (by rw [hg])
    (by rw [hg]; exact bCut_nib hA) (fun _ hq => by cases hq) (fun j hj => absurd hj (by simp)) fun hdm => ?_
  rw [hg]
  exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
    (fun _ _ => rfl) fun _ r cs L _ _ hC hq => by
      obtain ⟨hc, hk, hq, h125, hn⟩ := hq
      refine ⟨hc, hk, hq, h125, hn.succ hq fun ⟨e1, e2⟩ => ?_⟩
      obtain ⟨l24, l16⟩ := claim_loads (env := (cQ s).envAt k g st.data) (d := st'.data.dmem) hC hq
        (cut_base (n := 56) rfl |>.trans h125) hdm.symm
      rcases hne with hne | hne
      · exact hne (by rw [l24, e1, hc.2.2])
      · refine hne ?_
        rw [l16, e2, kPt, List.length_take, hc.1.2.2.2.2.2.1]
        exact Nat.min_eq_left hc.1.2.2.2.1

/-- **Claim `q`'s point**: its column and length a match, from `cQ s` to its first coordinate under `σPt0`;
`PQ s b i q` to `PPt s b i q 0`. Regions 8 and 9, the claim's and `ζ`'s first coordinates, are born. -/
theorem cPt_first (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ s) (PQ rt S σ0 m0 a s b i q) g st)
    {Sy : SState} (hm : Match ((cQ s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cPt s).i))
    (hok : quietChk σPt0 (cQ s) (cPt s) 8 Sy = true)
    (h24 : (((cQ s).envAt k g st.data).load 8 24 8).toNat = (g 96).toNat)
    (h16 : (((cQ s).envAt k g st.data).load 8 16 8).toNat = (g 93).toNat) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cPt s) (PPt rt S σ0 m0 a s b i q 0)
      (gOf σPt0 ((cQ s).envAt k g st.data)) st' := by
  set env := (cQ s).envAt k g st.data with henv
  set g' := gOf σPt0 env with hg'
  have gne : ∀ j, j < 125 → g' j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σPt0, List.mem_cons, List.not_mem_nil, or_false] at hq
                                  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at he <;> omega) _
  have hb8 : env.base 8 = g 125 := cut_base (n := 56) rfl
  have g125 : g' 125 = g 125 := by
    show env.base 8 + BitVec.ofInt 64 0 = g 125
    rw [hb8, BitVec.ofInt_ofNat, BitVec.add_zero]
  have g126 : g' 126 = env.load 8 8 8 := rfl
  have g128 : g' 128 = env.load 8 8 8 := rfl
  have g127 : g' 127 = BitVec.ofNat 64 16 := rfl
  have g129 : g' 129 = g 55 := rfl
  have g130 : g' 130 = g 93 := rfl
  -- the point's buffer, from the claim
  have hp : ∀ {d : DataMem} {L : List (BitVec 64 × Nat)} {cs : List ColumnClaim} (hC : ClaimsIn d L g cs)
      (hq : q < cs.length), g 125 = off (g 35) (56 * q) → env.mem0 = d →
      VecEAt d (g 125) (env.load 8 8 8) cs[q].point ∧ InBlks L (env.load 8 8 8) (24 * cs[q].point.length) ∧
        (env.load 8 16 8).toNat = cs[q].point.length ∧ (env.load 8 24 8).toNat = cs[q].column :=
    fun hC hq h125 hd => by
      obtain ⟨⟨p, hv, hin⟩, -, -⟩ := hC.2.2.2.1 q hq
      obtain ⟨l24, l16⟩ := claim_loads (env := env) hC hq (hb8.trans h125) hd
      obtain ⟨cap, -, h8, -⟩ := hv.1
      rw [← h125] at h8
      have e : env.load 8 8 8 = p := by
        rw [load8 hb8 (hd ▸ h8), BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [e, h125]
      exact ⟨hv, hin, l16, l24⟩
  obtain ⟨-, σ, r0, cs0, L0, hB0, hC0, hD0, hq0⟩ := PSide.parts hA.p
  obtain ⟨hc0, hk0, hq0, h125', -⟩ := hq0
  obtain ⟨-, hin0, l16, -⟩ := hp hC0 hq0 h125' rfl
  have hlen0 : cs0[q].point.length = (blkOf a s b).kappa := by rw [← l16, h16, hc0.1.2.2.2.2.2.1]
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by
      simp at h2
      obtain rfl | rfl : r = 8 ∨ r = 9 := by omega
      all_goals simp) (gne 17 (by decide)) (gne 5 (by decide)) ((sv_eval_of (by decide) _).trans (bCut_nib hA))
    (fun x hx => ?_) (fun j hj => ?_) fun hdm => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show BinOp.apply .add .W64 (g' 126) (g' 127) = ((cPt s).envAt k g' st'.data).base 8 + BitVec.ofInt 64 16
      rw [cut_base (n := 24) rfl, g127, g126, g128]
      have := pt_alias (env.load 8 8 8) 0
      rw [Nat.mul_zero, Nat.add_zero, show off (env.load 8 8 8) 0 = env.load 8 8 8 from off_zero _] at this
      exact this
    · show BinOp.apply .add .W64 (g' 55) (g' 127) = ((cPt s).envAt k g' st'.data).base 9 + BitVec.ofInt 64 16
      rw [cut_base (n := 24) rfl, g127, g129, gne 55 (by decide)]
      have := pt_alias (g 55) 0
      rw [Nat.mul_zero, Nat.add_zero, show off (g 55) 0 = g 55 from off_zero _] at this
      exact this
  · have hκ := hc0.1.2.2.2.1
    simp only [List.length_cons, List.length_nil] at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · show RgOk _ _ _ _ _ _ _ _ _ (g' 128) 24 _
      have := pt_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hB0 hin0 (t := 0) (by omega)
      rwa [Nat.mul_zero, off_zero, ← g128] at this
    · show RgOk _ _ _ _ _ _ _ _ _ (g' 129) 24 _
      have := zeta_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hD0 (t := 0) (by omega)
      rwa [Nat.mul_zero, off_zero, ← g129] at this
  · exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
      (fun j hj => gne j (by omega)) fun _ r cs L _ hB hC hq => by
        have hnw := hB.drop_mid.nw
        obtain ⟨hc, hk, hq, h125, hn⟩ := hq
        obtain ⟨hv, hin, l16, l24⟩ := hp hC hq h125 hdm.symm
        have h93 := hc.1.2.2.2.2.2.1
        refine ⟨hc.ghosts hs hnw (fun j hj => gne j (by omega)), hq,
          (by show g' 125 = off (g' 35) _; rw [g125, gne 35 (by decide)]; exact h125), hn,
          (by rw [← l24, h24, hc.2.2]), (by rw [← l16, h16, h93]),
          (by show VecEAt _ (g' 125) (g' 126) _; rw [g125, g126]; exact hv),
          (by show InBlks _ (g' 126) _; rw [g126, claimsW_ghosts (gne 34 (by decide)) (gne 35 (by decide))]
              exact hin), hk, g127,
          (by show g' 128 = off (g' 126) _; rw [g128, g126, Nat.mul_zero, off_zero]),
          (by show g' 129 = off (g' 55) _; rw [g129, gne 55 (by decide), Nat.mul_zero, off_zero]), ?_,
          fun u hu => absurd hu (Nat.not_lt_zero _)⟩
        show g' 130 = _
        rw [g130, Nat.sub_zero, ← h93, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`cQ s`'s walk**: the scan's head (`PQh s b i q`) or the point's first coordinate (`PPt s b i q 0`). -/
theorem cQ_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ s) (PQ rt S σ0 m0 a s b i q) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQh s) (PQh rt S σ0 m0 a s b i q) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cPt s) (PPt rt S σ0 m0 a s b i q 0) g st) st := by
  have go : ∀ {S0 S1 S2 : SState}, run code jumpTargets cutsB (cQ s).i (cQ s).S = some
      [⟨[((SBool.cmp .eq .W64 (.load 8 24 8) (.var 96)).not, true)], S0, .at 4973⟩,
       ⟨[((SBool.cmp .eq .W64 (.load 8 16 8) (.var 93)).not, true),
          ((SBool.cmp .eq .W64 (.load 8 24 8) (.var 96)).not, false)], S1, .at 4973⟩,
       ⟨[((SBool.cmp .eq .W64 (.load 8 16 8) (.var 93)).not, false),
          ((SBool.cmp .eq .W64 (.load 8 24 8) (.var 96)).not, false)], S2, .at 4985⟩] → cQChk s S0 S1 S2 = true →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQh s) (PQh rt S σ0 m0 a s b i q) g st) ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cPt s) (PPt rt S σ0 m0 a s b i q 0) g st) st :=
    fun hw hc => by
      simp only [cQChk, Bool.and_eq_true] at hc
      exact At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cQh_edge h hS hs hA hm hpc hc.1.1 (.inl (ne_of_cond hc'.1))⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cQh_edge h hS hs hA hm hpc hc.1.2 (.inr (ne_of_cond hc'.1))⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inr ⟨_, cPt_first h hS hs hA hm hpc hc.2 (eq_of_cond hc'.2.1)
          (eq_of_cond hc'.1)⟩), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cQ0 w_cQ0_ok
  · exact go w_cQ1 w_cQ1_ok
  · exact go w_cQ2 w_cQ2_ok

/-- **Coordinate `t` of the point and of `ζ`**, regions 8 and 9 at `cPt s`: equal when their limbs are. -/
theorem pt_cmp {s q t : Nat} {g : Nat → BitVec 64} {st : MachineState} {σ : RtState} {r : List E × E × List E}
    {cs : List ColumnClaim} {d : MachineData} (hD : DecStatic a (widen a σ0) m0 r.1 r.2.1 r.2.2 σ g d) (hq : q < cs.length)
    (hv : VecEAt d.dmem (g 125) (g 126) cs[q].point) (h128 : g 128 = off (g 126) (24 * t))
    (h129 : g 129 = off (g 55) (24 * t)) (ht : t < cs[q].point.length) (hz : t < r.2.2.length)
    (hd : ((cPt s).envAt k g st.data).mem0 = d.dmem) :
    cs[q].point[t] = r.2.2[t] ↔
      (((cPt s).envAt k g st.data).load 8 0 8).toNat = (((cPt s).envAt k g st.data).load 9 0 8).toNat ∧
      (((cPt s).envAt k g st.data).load 8 8 8).toNat = (((cPt s).envAt k g st.data).load 9 8 8).toNat ∧
      (((cPt s).envAt k g st.data).load 8 16 8).toNat = (((cPt s).envAt k g st.data).load 9 16 8).toNat :=
  e_cmp (cut_base (n := 24) rfl |>.trans h128) (cut_base (n := 24) rfl |>.trans h129) (esAt_get hv.2 ht)
    (esAt_get hD.1 hz) hd

/-- **Coordinate `t` not `ζ`'s**: from `cPt s` to the scan's head, writing nothing; `PPt s b i q t` to
`PQh s b i q`. -/
theorem cPt_miss (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q t : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cPt s) (PPt rt S σ0 m0 a s b i q t) g st)
    {Sy : SState} (hm : Match ((cPt s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cQh s).i))
    (hok : quietChk [] (cPt s) (cQh s) 8 Sy = true)
    (hne : ¬((((cPt s).envAt k g st.data).load 8 0 8).toNat = (((cPt s).envAt k g st.data).load 9 0 8).toNat ∧
        (((cPt s).envAt k g st.data).load 8 8 8).toNat = (((cPt s).envAt k g st.data).load 9 8 8).toNat ∧
        (((cPt s).envAt k g st.data).load 8 16 8).toNat = (((cPt s).envAt k g st.data).load 9 16 8).toNat)) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQh s) (PQh rt S σ0 m0 a s b i q) g st' := by
  have hg : gOf [] ((cPt s).envAt k g st.data) = g := gOf_nil
  rw [← hg]
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by simp at h2; omega) (by rw [hg]) (by rw [hg])
    (by rw [hg]; exact bCut_nib hA) (fun _ hq => by cases hq) (fun j hj => absurd hj (by simp)) fun hdm => ?_
  rw [hg]
  exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, by simpa only [hd] using hq.2⟩)
    hA.p hdm hm.df (fun _ _ => rfl) fun _ r cs L hD _ _ hq => by
      obtain ⟨hc, hq, h125, hn, -, hlen, hv, -, ht, -, h128, h129, -⟩ := hq
      have ht' : t < cs[q].point.length := by omega
      have hz : t < r.2.2.length := Nat.lt_of_lt_of_le ht hc.1.2.2.2.1
      have hiff := pt_cmp (k := k) (s := s) (st := st) hD hq hv h128 h129 ht' hz hdm.symm
      refine ⟨hc, Nat.lt_of_le_of_lt (Nat.zero_le _) ht, hq, h125, hn.succ hq fun ⟨_, e2⟩ => hne (hiff.mp ?_)⟩
      have e := congrArg (·[t]?) e2
      simp only [kPt, List.getElem?_take, ht, ↓reduceIte, List.getElem?_eq_getElem ht', List.getElem?_eq_getElem hz,
        Option.some.injEq] at e
      exact e

/-- **Coordinate `t` `ζ`'s, not the last**: from `cPt s` to the next under `σPtn`; `PPt s b i q t` to
`PPt s b i q (t + 1)`. Regions 8 and 9, the next coordinates, are born. -/
theorem cPt_next (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q t : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cPt s) (PPt rt S σ0 m0 a s b i q t) g st)
    {Sy : SState} (hm : Match ((cPt s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cPt s).i))
    (hok : quietChk σPtn (cPt s) (cPt s) 8 Sy = true)
    (heq : (((cPt s).envAt k g st.data).load 8 0 8).toNat = (((cPt s).envAt k g st.data).load 9 0 8).toNat ∧
        (((cPt s).envAt k g st.data).load 8 8 8).toNat = (((cPt s).envAt k g st.data).load 9 8 8).toNat ∧
        (((cPt s).envAt k g st.data).load 8 16 8).toNat = (((cPt s).envAt k g st.data).load 9 16 8).toNat)
    (hl : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 130) (.lit 1)) (.lit 0)).eval ((cPt s).envAt k g st.data) =
      false) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cPt s) (PPt rt S σ0 m0 a s b i q (t + 1))
      (gOf σPtn ((cPt s).envAt k g st.data)) st' := by
  set env := (cPt s).envAt k g st.data with henv
  set g' := gOf σPtn env with hg'
  have gne : ∀ j, j < 127 → g' j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σPtn, List.mem_cons, List.not_mem_nil, or_false] at hq
                                  rcases hq with rfl | rfl | rfl | rfl <;> simp at he <;> omega) _
  have g127 : g' 127 = BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 127) := rfl
  have g128 : g' 128 = g 128 + BitVec.ofInt 64 24 := by
    show env.base 8 + BitVec.ofInt 64 24 = _
    rw [cut_base (n := 24) rfl]
  have g129 : g' 129 = g 129 + BitVec.ofInt 64 24 := by
    show env.base 9 + BitVec.ofInt 64 24 = _
    rw [cut_base (n := 24) rfl]
  have g130 : g' 130 = BinOp.apply .sub .W64 (g 130) (BitVec.ofNat 64 1) := rfl
  have step : ∀ x : BitVec 64, off x (24 * t) + BitVec.ofInt 64 24 = off x (24 * (t + 1)) := fun x => by
    rw [BitVec.ofInt_ofNat, off, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  -- the facts the edge reads: `t + 1 < κ`, the next coordinates' addresses
  have hnext : ∀ {r : List E × E × List E} {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {d : MachineData},
      (CFacts m0 a s b i r cs L g d ∧ ∃ hq : q < cs.length, g 125 = off (g 35) (56 * q) ∧
        NoClaim cs (kCol a s b i) (kPt a r s b) q ∧ cs[q].column = kCol a s b i ∧
        cs[q].point.length = (blkOf a s b).kappa ∧ VecEAt d.dmem (g 125) (g 126) cs[q].point ∧
        InBlks (claimsW g ++ L) (g 126) (24 * cs[q].point.length) ∧ t < (blkOf a s b).kappa ∧
        g 127 = BitVec.ofNat 64 (16 + 24 * t) ∧ g 128 = off (g 126) (24 * t) ∧ g 129 = off (g 55) (24 * t) ∧
        g 130 = BitVec.ofNat 64 ((blkOf a s b).kappa - t) ∧ ∀ u < t, cs[q].point[u]? = r.2.2[u]?) →
      t + 1 < (blkOf a s b).kappa ∧ g' 128 = off (g 126) (24 * (t + 1)) ∧ g' 129 = off (g 55) (24 * (t + 1)) := by
    intro r cs L d ⟨hc, _, _, _, _, _, _, _, ht, _, h128, h129, h130, _⟩
    have hκ : (blkOf a s b).kappa < 2 ^ 64 := hc.1.2.2.2.2.2.1 ▸ (g 93).isLt
    rw [pt_left h130 ht hκ] at hl
    exact ⟨Nat.lt_of_le_of_ne ht (of_decide_eq_false hl), by rw [g128, h128, step],
      by rw [g129, h129, step]⟩
  obtain ⟨-, σ, r0, cs0, L0, hB0, -, hD0, hq0⟩ := PSide.parts hA.p
  obtain ⟨ht1, e128, e129⟩ := hnext hq0
  obtain ⟨hc0, hq0', -, -, -, hl0, -, hin0, -, h127, -⟩ := hq0
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by
      simp at h2
      obtain rfl | rfl : r = 8 ∨ r = 9 := by omega
      all_goals simp) (gne 17 (by decide)) (gne 5 (by decide)) ((sv_eval_of (by decide) _).trans (bCut_nib hA))
    (fun x hx => ?_) (fun j hj => ?_) fun hdm => ?_
  · have g127' : g' 127 = BitVec.ofNat 64 (16 + 24 * (t + 1)) := by
      rw [g127, h127]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
      congr 1
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show BinOp.apply .add .W64 (g' 126) (g' 127) = ((cPt s).envAt k g' st'.data).base 8 + BitVec.ofInt 64 16
      rw [cut_base (n := 24) rfl, g127', e128, gne 126 (by decide)]
      exact pt_alias _ _
    · show BinOp.apply .add .W64 (g' 55) (g' 127) = ((cPt s).envAt k g' st'.data).base 9 + BitVec.ofInt 64 16
      rw [cut_base (n := 24) rfl, g127', e129, gne 55 (by decide)]
      exact pt_alias _ _
  · have hκ := hc0.1.2.2.2.1
    simp only [List.length_cons, List.length_nil] at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · show RgOk _ _ _ _ _ _ _ _ _ (g' 128) 24 _
      rw [e128]
      exact pt_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hB0
        (hin0.mono fun _ hx => List.mem_append_right _ hx) (by omega)
    · show RgOk _ _ _ _ _ _ _ _ _ (g' 129) 24 _
      rw [e129]
      exact zeta_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hD0 (by omega)
  · exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, by simpa only [hd] using hq.2⟩)
      hA.p hdm hm.df (fun j hj => gne j (by omega)) fun _ r cs L hD hB _ hq => by
        have hnw := hB.drop_mid.nw
        obtain ⟨ht1, e128, e129⟩ := hnext hq
        obtain ⟨hc, hq, h125, hn, hcol, hlen, hv, hin, ht, h127, h128, h129, h130, hpre⟩ := hq
        have ht' : t < cs[q].point.length := by omega
        have hz : t < r.2.2.length := Nat.lt_of_lt_of_le ht hc.1.2.2.2.1
        have hiff := pt_cmp (k := k) (s := s) (st := st) hD hq hv h128 h129 ht' hz hdm.symm
        refine ⟨hc.ghosts hs hnw (fun j hj => gne j (by omega)), hq,
          (by show g' 125 = off (g' 35) _; rw [gne 125 (by decide), gne 35 (by decide)]; exact h125), hn, hcol, hlen,
          (by show VecEAt _ (g' 125) (g' 126) _; rw [gne 125 (by decide), gne 126 (by decide)]; exact hv),
          (by show InBlks _ (g' 126) _
              rw [gne 126 (by decide), claimsW_ghosts (gne 34 (by decide)) (gne 35 (by decide))]; exact hin), ht1, ?_,
          (by show g' 128 = off (g' 126) _; rw [e128, gne 126 (by decide)]),
          (by show g' 129 = off (g' 55) _; rw [e129, gne 55 (by decide)]), ?_, fun u hu => ?_⟩
        · show g' 127 = _
          rw [g127, h127]
          simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
          congr 1
          omega
        · show g' 130 = _
          rw [g130, h130]
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [show (blkOf a s b).kappa - t = (blkOf a s b).kappa - (t + 1) + 1 by omega, BitVec.ofNat_add,
            BitVec.add_sub_cancel]
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | hut
          · exact hpre u hu
          · rw [hut, List.getElem?_eq_getElem ht', List.getElem?_eq_getElem hz, hiff.mpr heq]

/-- **The point `ζ[..κ]`**: coordinate `t` `ζ`'s and the last, from `cPt s` to the loop's step, writing nothing;
`PKs s b i`. -/
theorem cPt_match (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q t : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cPt s) (PPt rt S σ0 m0 a s b i q t) g st)
    {Sy : SState} (hm : Match ((cPt s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cKs s).i))
    (hok : quietChk [] (cPt s) (cKs s) 8 Sy = true)
    (heq : (((cPt s).envAt k g st.data).load 8 0 8).toNat = (((cPt s).envAt k g st.data).load 9 0 8).toNat ∧
        (((cPt s).envAt k g st.data).load 8 8 8).toNat = (((cPt s).envAt k g st.data).load 9 8 8).toNat ∧
        (((cPt s).envAt k g st.data).load 8 16 8).toNat = (((cPt s).envAt k g st.data).load 9 16 8).toNat)
    (hl : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 130) (.lit 1)) (.lit 0)).eval ((cPt s).envAt k g st.data) =
      true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st' := by
  have hg : gOf [] ((cPt s).envAt k g st.data) = g := gOf_nil
  rw [← hg]
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by simp at h2; omega) (by rw [hg]) (by rw [hg])
    (by rw [hg]; exact bCut_nib hA) (fun _ hq => by cases hq) (fun j hj => absurd hj (by simp)) fun hdm => ?_
  rw [hg]
  exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, by simpa only [hd] using hq.2⟩)
    hA.p hdm hm.df (fun _ _ => rfl) fun _ r cs L hD _ _ hq => by
      obtain ⟨hc, hq, -, -, hcol, hlen, hv, -, ht, -, h128, h129, h130, hpre⟩ := hq
      have ht' : t < cs[q].point.length := by omega
      have hz : t < r.2.2.length := Nat.lt_of_lt_of_le ht hc.1.2.2.2.1
      have hiff := pt_cmp (k := k) (s := s) (st := st) hD hq hv h128 h129 ht' hz hdm.symm
      have hκ : (blkOf a s b).kappa < 2 ^ 64 := hc.1.2.2.2.2.2.1 ▸ (g 93).isLt
      rw [pt_left h130 ht hκ] at hl
      have hlast := of_decide_eq_true hl
      refine kq_done hc (.inl (known_of hq ⟨hcol, pt_eq hlen fun u hu => ?_⟩))
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show u < t + 1 by omega) with hu | hut
      · exact hpre u hu
      · rw [hut, List.getElem?_eq_getElem ht', List.getElem?_eq_getElem hz, hiff.mpr heq]

/-- **`cPt s`'s walk**: the scan's head (`PQh s b i q`, coordinate `t` not `ζ`'s), the next coordinate
(`PPt s b i q (t + 1)`) or the loop's step (`PKs s b i`, the point `ζ[..κ]`). -/
theorem cPt_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {s b i q t : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cPt s) (PPt rt S σ0 m0 a s b i q t) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQh s) (PQh rt S σ0 m0 a s b i q) g st) ∨
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cPt s) (PPt rt S σ0 m0 a s b i q (t + 1)) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st) st := by
  have go : ∀ {S0 S1 S2 S3 : SState}, run code jumpTargets cutsB (cPt s).i (cPt s).S = some
      [⟨[((SBool.cmp .eq .W64 (.load 8 0 8) (.load 9 0 8)).not, true)], S0, .at 4973⟩,
       ⟨[((SBool.cmp .eq .W64 (.load 8 8 8) (.load 9 8 8)).not, true),
          ((SBool.cmp .eq .W64 (.load 8 0 8) (.load 9 0 8)).not, false)], S1, .at 4973⟩,
       ⟨[((SBool.cmp .eq .W64 (.load 8 16 8) (.load 9 16 8)).not, true),
          ((SBool.cmp .eq .W64 (.load 8 8 8) (.load 9 8 8)).not, false),
          ((SBool.cmp .eq .W64 (.load 8 0 8) (.load 9 0 8)).not, false)], S2, .at 4973⟩,
       ⟨[((SBool.cmp .eq .W64 (.bin .sub .W64 (.var 130) (.lit 1)) (.lit 0)).not, true),
          ((SBool.cmp .eq .W64 (.load 8 16 8) (.load 9 16 8)).not, false),
          ((SBool.cmp .eq .W64 (.load 8 8 8) (.load 9 8 8)).not, false),
          ((SBool.cmp .eq .W64 (.load 8 0 8) (.load 9 0 8)).not, false)], S3, .at 4985⟩,
       ⟨[((SBool.cmp .eq .W64 (.bin .sub .W64 (.var 130) (.lit 1)) (.lit 0)).not, false),
          ((SBool.cmp .eq .W64 (.load 8 16 8) (.load 9 16 8)).not, false),
          ((SBool.cmp .eq .W64 (.load 8 8 8) (.load 9 8 8)).not, false),
          ((SBool.cmp .eq .W64 (.load 8 0 8) (.load 9 0 8)).not, false)], S3, .at 4946⟩] →
      cPtChk s S0 S1 S2 S3 = true →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQh s) (PQh rt S σ0 m0 a s b i q) g st) ∨
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cPt s) (PPt rt S σ0 m0 a s b i q (t + 1)) g
          st) ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st) st :=
    fun hw hc => by
      simp only [cPtChk, Bool.and_eq_true] at hc
      exact At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cPt_miss h hS hs hA hm hpc hc.1.1.1.1
          fun ⟨e0, _⟩ => ne_of_cond hc'.1 e0⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cPt_miss h hS hs hA hm hpc hc.1.1.1.2
          fun ⟨_, e1, _⟩ => ne_of_cond hc'.1 e1⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cPt_miss h hS hs hA hm hpc hc.1.1.2
          fun ⟨_, _, e2⟩ => ne_of_cond hc'.1 e2⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inr (.inl ⟨_, cPt_next h hS hs hA hm hpc hc.1.2
          ⟨eq_of_cond hc'.2.2.2.1, eq_of_cond hc'.2.2.1, eq_of_cond hc'.2.1⟩
          (by simpa [SBool.eval] using hc'.1)⟩)),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inr (.inr ⟨_, cPt_match h hS hs hA hm hpc hc.2
          ⟨eq_of_cond hc'.2.2.2.1, eq_of_cond hc'.2.2.1, eq_of_cond hc'.2.1⟩
          (by simpa [SBool.eval] using hc'.1)⟩)), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cPt0 w_cPt0_ok
  · exact go w_cPt1 w_cPt1_ok
  · exact go w_cPt2 w_cPt2_ok

/-- **The claims' end at `κ > 0`**: from `cQh s` to the jobs' scan under `σJh`; `PQh s b i q` at the last claim to
`PJh s b i 0`. -/
theorem cQh_end (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQh s) (PQh rt S σ0 m0 a s b i q) g st)
    {Sy : SState} (hm : Match ((cQh s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cJh s).i))
    (hok : quietChk σJh (cQh s) (cJh s) 8 Sy = true)
    (hend : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 56) (.var 125))
      (.bin .add .W64 (.var 35) (.bin .mul .W64 (.var 36) (.lit 56)))).eval ((cQh s).envAt k g st.data) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i 0)
      (gOf σJh ((cQh s).envAt k g st.data)) st' := by
  have gne : ∀ j, j < 122 → gOf σJh ((cQh s).envAt k g st.data) j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σJh, List.mem_cons, List.not_mem_nil, or_false] at hq
                                  rcases hq with rfl | rfl <;> simp at he <;> omega) _
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by simp at h2; omega) (gne 17 (by decide))
    (gne 5 (by decide)) ((sv_eval_of (by decide) _).trans (bCut_nib hA)) (fun _ hq => by cases hq)
    (fun j hj => absurd hj (by simp)) fun hdm => ?_
  exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
    (fun j hj => gne j (by omega)) fun _ r cs L _ hB hC hq => by
      have hnw := hB.drop_mid.nw
      obtain ⟨hc, -, hq, h125, hn⟩ := hq
      have hlen : q + 1 = cs.length := by
        rw [qh_end hC.1 h125 hq (inBlks_lt hB.right_mid.nw hC.2.2.1 (by omega))] at hend
        exact of_decide_eq_true hend
      have h83 := hc.1.1.2.2.2.2.2.2.2.2.1.1
      refine ⟨hc.ghosts hs hnw (fun j hj => gne j (by omega)), by rw [← hlen]; exact hn, Nat.zero_le _, ?_, ?_,
        by simp⟩
      · show BinOp.apply .shl .W64 (g 83) (BitVec.ofNat 64 4) = _
        rw [shl4 (n := (kJobs a r s cs b i).length) h83, Nat.sub_zero]
      · show g 82 = off (g 82) (16 * 0)
        rw [Nat.mul_zero, off_zero]

/-- **The next claim at `κ > 0`**: from `cQh s` to `cQ s` under `σQn`; `PQh s b i q` to `PQ s b i (q + 1)`. Region
8, the claim, is born. -/
theorem cQ_next (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i q : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQh s) (PQh rt S σ0 m0 a s b i q) g st)
    {Sy : SState} (hm : Match ((cQh s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cQ s).i))
    (hok : quietChk σQn (cQh s) (cQ s) 8 Sy = true)
    (hend : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 56) (.var 125))
      (.bin .add .W64 (.var 35) (.bin .mul .W64 (.var 36) (.lit 56)))).eval ((cQh s).envAt k g st.data) = false) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ s) (PQ rt S σ0 m0 a s b i (q + 1))
      (gOf σQn ((cQh s).envAt k g st.data)) st' := by
  set g' := gOf σQn ((cQh s).envAt k g st.data) with hg'
  have gne : ∀ j, j < 125 → g' j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σQn, List.mem_singleton] at hq; subst hq; simp at he; omega) _
  have g125 : ∀ {q : Nat}, g 125 = off (g 35) (56 * q) → g' 125 = off (g 35) (56 * (q + 1)) := fun h125 => by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 56) (g 125) = _
    simp only [BinOp.apply, low_W64, ext_W64, h125, off]
    rw [← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 56), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add,
      Nat.mul_one, Nat.add_comm]
  have hlt : ∀ {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {d : DataMem}, (∀ x ∈ L, NoWrap x.1 x.2) →
      ClaimsIn d L g cs → q < cs.length → g 125 = off (g 35) (56 * q) → q + 1 < cs.length :=
    fun hnw hC hq h125 => by
      rw [qh_end hC.1 h125 hq (inBlks_lt hnw hC.2.2.1 (by omega))] at hend
      exact Nat.lt_of_le_of_ne hq (of_decide_eq_false hend)
  obtain ⟨-, σ, r0, cs0, L0, hB0, hC0, -, hq0⟩ := PSide.parts hA.p
  have hnw0 := hB0.nw
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by
      have : r = 8 := by simp at h2; omega
      subst this; simp) (gne 17 (by decide)) (gne 5 (by decide))
    ((sv_eval_of (by decide) _).trans (bCut_nib hA)) (fun _ hx => by cases hx) (fun j hj => ?_) fun hdm => ?_
  · obtain rfl : j = 0 := by simpa using hj
    have hq1 := hlt hnw0 hC0 hq0.2.2.1 hq0.2.2.2.1
    have := heap_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hB0 hC0.2.2.1 (o := 56 * (q + 1))
      (m := 56) (by have := hC0.1; omega) (by decide)
    show RgOk _ _ _ _ _ _ _ _ _ (g' 125) 56 _
    rw [g125 hq0.2.2.2.1]
    simpa using this
  · exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
      (fun j hj => gne j (by omega)) fun _ r cs L _ hB hC hq => by
        have hnw := hB.drop_mid.nw
        obtain ⟨hc, hk, hq, h125, hn⟩ := hq
        exact ⟨hc.ghosts hs hnw (fun j hj => gne j (by omega)), hk, hlt hB.right_mid.nw hC hq h125,
          (by show g' 125 = off (g' 35) _; rw [g125 h125, gne 35 (by decide)]), hn⟩

/-- **`cQh s`'s walk**: the jobs' scan (`PJh s b i 0`, the claims' end) or the next claim (`PQ s b i (q + 1)`). -/
theorem cQh_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {s b i q : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQh s) (PQh rt S σ0 m0 a s b i q) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i 0) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ s) (PQ rt S σ0 m0 a s b i (q + 1)) g st) st := by
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsB (cQh s).i (cQh s).S = some
      [⟨[(.cmp .eq .W64 (.bin .add .W64 (.lit 56) (.var 125))
            (.bin .add .W64 (.var 35) (.bin .mul .W64 (.var 36) (.lit 56))), true)], S0, .at 5003⟩,
       ⟨[(.cmp .eq .W64 (.bin .add .W64 (.lit 56) (.var 125))
            (.bin .add .W64 (.var 35) (.bin .mul .W64 (.var 36) (.lit 56))), false)], S1, .at 4977⟩] →
      cQhChk s S0 S1 = true →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i 0) g st) ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cQ s) (PQ rt S σ0 m0 a s b i (q + 1)) g st)
        st :=
    fun hw hc => by
      simp only [cQhChk, Bool.and_eq_true] at hc
      exact At2.walk hp hA hw ⟨trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cQh_end h hS hs hA hm hpc hc.1 hc'.1⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inr ⟨_, cQ_next h hS hs hA hm hpc hc.2 hc'.1⟩), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cQh0 w_cQh0_ok
  · exact go w_cQh1 w_cQh1_ok
  · exact go w_cQh2 w_cQh2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
