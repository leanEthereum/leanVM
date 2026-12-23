module

public import ProverAsm.Commit.X64.RunLayers.Oct.Inv

/-!
# The radix-8 closure: the loop's facts

Group `i`'s lanes `c …` (ghost `76`): its eight rows in the block (`60` to `67`), its index (`57`),
with a source its rows (`59`, `79` to `85`) and the next group's (`93`, `86` to `92`), without one
`59` and `93` zero (`LaneG`). The inner loop's head `c492` has `c + 8 ≤ n`, the tail's head `c367`
fewer than eight lanes left, `c287` the group done.

The measure (`μ`, `grpMeasure`): group `i` weighs `eighth - i` widths `16n + 512`; in a group, the
head `c302` is position `0`, lane `c`'s cuts `16c + 1` to `16c + 15`, the tail's from `16n + 16`
on, the group's end `16n + 510`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit

set_option Elab.async false

@[expose] public section

/-- **Group `i`'s rows, lane `c` next**, with a source (`s`) or without. -/
def LaneG (a : OctArgs) (g : Nat → BitVec 64) (s : Bool) (i c : Nat) : Prop :=
  g 57 = BitVec.ofNat 64 i ∧ (∀ j < 8, g (60 + j) = a.shape.row j i) ∧ g 76 = BitVec.ofNat 64 c ∧
    match a.src with
    | none => s = false ∧ g 59 = 0 ∧ g 93 = 0
    | some (p, _) => s = true ∧ g 59 = a.shape.srow p 0 i ∧ g 93 = a.shape.srow p 0 (i + 1) ∧
        ∀ j < 7, g (79 + j) = a.shape.srow p (j + 1) i ∧ g (86 + j) = a.shape.srow p (j + 1) (i + 1)

/-- With a source, its rows `6` and `7` at lane `c` (`77`, `78`). -/
def SrcLane (a : OctArgs) (g : Nat → BitVec 64) (i c : Nat) : Prop :=
  ∀ p len, a.src = some (p, len) → g 77 = a.shape.srow p 6 i + BitVec.ofNat 64 (8 * c) ∧
    g 78 = a.shape.srow p 7 i + BitVec.ofNat 64 (8 * c)

section
variable [Host]

/-- **The inner loop's head** (`c492`): group `i`, lane `c` next with `c + 8 ≤ n`. -/
def P492 (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PS S a m0 g d ∧ ∃ i < a.e, ∃ c, c + 8 ≤ a.n ∧ LaneG a g s i c ∧ SrcLane a g i c ∧
    a.shape.Rows m0.dmem d.dmem i c

/-- **The tail's head** (`c367`): group `i`, lane `c ≤ n` next with fewer than eight left. -/
def P367 (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PS S a m0 g d ∧ ∃ i < a.e, ∃ c ≤ a.n, a.n < c + 8 ∧ LaneG a g s i c ∧
    a.shape.Rows m0.dmem d.dmem i c

/-- **A group's end** (`c287`): group `i` done. -/
def P287 (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PS S a m0 g d ∧ ∃ i < a.e, LaneG a g s i a.n ∧ a.shape.Rows m0.dmem d.dmem (i + 1) 0

end

/-- The measure's width per group, above every position. -/
def Wo (a : OctArgs) : Nat := 16 * a.n + 512

/-- **The measure at a cut of group `g 57`** at position `p`. -/
def μ (a : OctArgs) (g : Nat → BitVec 64) (p : Nat) : Nat := grpMeasure a.e (Wo a) (g 57).toNat p

/-- The measure at lane `g 76`'s cut `k`. -/
def μLane (k : Nat) (a : OctArgs) (g : Nat → BitVec 64) : Nat := μ a g (16 * (g 76).toNat + k)

/-- **On in a group.** -/
theorem μ_same {a : OctArgs} {g g' : Nat → BitVec 64} {p p' : Nat} (h57 : g' 57 = g 57)
    (hp : p < p') (hW : p + 1 < Wo a) : μ a g' p' < μ a g p := by
  unfold μ
  rw [h57]
  exact grpMeasure_same hp hW

/-- **The next group.** -/
theorem μ_next {a : OctArgs} {g g' : Nat → BitVec 64} {i : Nat}
    (h57 : g 57 = BitVec.ofNat 64 i) (h57' : g' 57 = BitVec.ofNat 64 (i + 1)) (hi : i < a.e)
    (he : a.e < 2 ^ 64) (p p' : Nat) : μ a g' p' < μ a g p := by
  unfold μ
  rw [h57, h57', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact grpMeasure_next hi (by unfold Wo; omega) p p'

/-- **On to lane `c'`** from lane `c`, cut `k` to cut `k'`. -/
theorem μLane_lt {a : OctArgs} {g g' : Nat → BitVec 64} {k k' c c' : Nat} (h57 : g' 57 = g 57)
    (h76 : g 76 = BitVec.ofNat 64 c) (h76' : g' 76 = BitVec.ofNat 64 c') (hn : a.n < 2 ^ 64)
    (hc : c ≤ a.n) (hc' : c' ≤ a.n) (hk : k ≤ 15) (hlt : 16 * c + k < 16 * c' + k') :
    μLane k' a g' < μLane k a g := by
  unfold μLane
  rw [h76, h76', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact μ_same h57 hlt (by unfold Wo; omega)

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

omit [Host] in
/-- `x`, `n` words on. -/
theorem eval_plusN [Kraken.Labels] {E : Env} (h47 : E.vars 47 = BitVec.ofNat 64 a.n) (x : Sym) :
    (plusN x).eval E = x.eval E + BitVec.ofNat 64 (8 * a.n) := by
  show BinOp.apply .add .W64 (x.eval E) (BinOp.apply .mul .W64 (E.vars 47) (BitVec.ofNat 64 8)) = _
  rw [add64, mul64, h47, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- **The regions of a loop cut**: `R14`'s, then `X`'s. -/
theorem rsX_R {B : Cut} {X : List (Nat × Nat)} (hB : B.rs = rs14 ++ X) {g : Nat → BitVec 64}
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48) (h5 : g 5 = a.env) (hG : G11 a m0 g) :
    B.regions g = R14 a m0 ++ X.map fun p => (g p.1, p.2) := by
  have := rs14_R (B := { B with rs := rs14 }) rfl h17 h5 hG
  show B.rs.map (fun p => (g p.1, p.2)) = _
  rw [hB, List.map_append, ← this]
  rfl

/-- **A leaf into a loop cut** `B` (`R14`'s regions, then `X`'s) from one with `R14`'s first: the
leaf writes only the frames and `lim`; `B`'s new regions, its aliases past the captures' and its
facts given. -/
theorem to_lp (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2} {X : List (Nat × Nat)}
    {Y : List (Sym × Nat × Int)} {P Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : OctBase S a m0 st.data)
    (hG : G11 a m0 g) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 σ A B 14 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hBrs : B.rs = rs14 ++ X) (hBbd : B.bounds = bnds) (hBal : B.aliases = cellAl ++ Y)
    (hlow : ∀ j < 30, gOf σ (A.envAt k g st.data) j = g j)
    (hQ : OctBase S a m0 st'.data →
      B.regions (gOf σ (A.envAt k g st.data)) =
        R14 a m0 ++ X.map (fun p => (gOf σ (A.envAt k g st.data) p.1, p.2)) →
      Fresh2 m0 st'.data (OutB S a m0) B (gOf σ (A.envAt k g st.data)) 14 ∧
      (∀ q ∈ Y, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
        (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' := by
  have hw : writesWithin Sy lim = true := by
    simp only [edgeOkF, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hb' := base_step hb rfl rfl hA.wf hm hw hlim
  have hG' := G11_of hG hlow
  have hR' := rsX_R (B := B.toCut) hBrs ((hlow 17 (by omega)).trans hA.fixed.base_eq)
    ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG'
  obtain ⟨hfr, hal, hq⟩ := hQ hb' hR'
  exact ⟨_, hA.nextF hm hpc hok hfr
    (fun q hq => by
      rw [hBal] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact cellAl_ok h hR' hb'.2 q hq
      · exact hal q hq)
    (by rw [hBbd]; exact bnds_ok h hS (base_of hR' 4) (base_of hR' 3))
    (fun x hx => hx.elim (fun hx => (hcov x hx).imp id id) .inr) hq⟩

/-- **A leaf into a loop cut with the setup's regions** from one: the leaf writes only the frames. -/
theorem to_lp0 (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hR : A.regions g = R14 a m0)
    (hb : OctBase S a m0 st.data) (hG : G11 a m0 g) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σ A B 14 Sy lim = true)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 48) ∨ (q.1 = 4 ∧ q.2.2 ≤ 1384))
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true) (hBrs : B.rs = rs14)
    (hBal : B.aliases = cellAl) (hBbd : B.bounds = bnds)
    (hlow : ∀ j < 30, gOf σ (A.envAt k g st.data) j = g j)
    (hQ : OctBase S a m0 st'.data → (∀ x, InLim (A.envAt k g st.data) lim x → scratch m0 S x) →
      Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' := by
  have hscr : ∀ x, InLim (A.envAt k g st.data) lim x → scratch m0 S x := fun x hx =>
    scr_of_inLim h hS (by show (A.regions g)[0]? = _; rw [hR]; rfl)
      (.inl (by show (A.regions g)[4]? = _; rw [hR]; rfl)) hl hx
  exact to_lp h hS hA hb hG hm hpc hok (fun x hx => .inr (hscr x hx))
    (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx)) (X := []) (Y := [])
    (by rw [hBrs, List.append_nil]) hBbd (by rw [hBal, List.append_nil]) hlow fun hb' _ =>
      ⟨fresh2_none (by rw [hBrs]; decide), (fun _ h => nomatch h), hQ hb' hscr⟩

/-- **A source row is not null**: no source when the code finds one zero. -/
theorem src_none_of (h : OctPre S a m0) {i : Nat} (hi : i < a.e) (hn : 0 < a.n) {x : BitVec 64}
    (hx : ∀ p len, a.src = some (p, len) → x = a.shape.srow p 0 i) (h0 : x = 0) : a.src = none := by
  cases hs : a.src with
  | none => rfl
  | some q =>
    obtain ⟨p, len⟩ := q
    exact absurd ((hx p len hs).symm.trans h0) (srow_ne h hs (by simpa using hi) (by simp) (by simpa using hn))

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
