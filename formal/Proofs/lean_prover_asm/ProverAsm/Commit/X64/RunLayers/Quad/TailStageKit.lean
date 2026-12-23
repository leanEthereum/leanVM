module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailLoadKit

/-!
# The radix-4 closure: a group's last lanes, the schedule's facts

The three stages of the radix-4 schedule on the eight half-rows (`c1043` → `c1098` → `c1145` →
`c1181`), each a walk of two leaves: its twiddle zero, the stage skipped, or multiplied. The half-rows
after each stage are `LanesG` of `L1`, `L2`, `L3` (`RunLayers/Lanes`' `lanes_step`). With `r ≥ 4` the
last stage's edge also takes the rows' first halves at lane `c` as regions (`c1181 s true`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt.RunLayersClosure3 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The half-rows after the first stage: rows `0` and `1` its tops, rows `2` and `3` the inputs. -/
def L1 : List (Nat × Nat × Nat) :=
  [(1, 0, 0), (1, 0, 1), (2, 1, 0), (2, 1, 1), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1)]

/-- After the second: rows `0` and `1` its outputs, rows `2` and `3` the first stage's bottoms. -/
def L2 : List (Nat × Nat × Nat) :=
  [(3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (1, 2, 0), (1, 2, 1), (2, 3, 0), (2, 3, 1)]

/-- After the third: the outputs. -/
def L3 : List (Nat × Nat × Nat) :=
  [(3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (4, 2, 0), (4, 2, 1), (4, 3, 0), (4, 3, 1)]

/-- Twiddle `k`'s word: ghost `29 + k`. -/
def twQ (k : Nat) : Sym := if k < 3 then .var (29 + k) else .lit 0

/-- Every twiddle multiplied but `kt`, and `kt` when `mul`. -/
def fq (kt : Nat) (mul : Bool) (k : Nat) : Bool := mul || k != kt

/-- The rows' first halves at lane `c`, the last stage's edge with `r ≥ 4`. -/
def chσ : List (Nat × Sym) := [(64, a8 42), (65, a8 43), (66, a8 44), (67, a8 45)]

/-- **At a stage's cut**: the half-rows `L`. -/
def PSt [Host] (L : List (Nat × Nat × Nat)) (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ c < a.n ∧ a.shape.Rows m0.dmem d.dmem i c ∧
    LanesG a.shape m0.dmem i c a.n 120 g L

/-- **The outputs** (`c1181 s big`): `big` when `r ≥ 4`, then the rows' first halves at lane `c`. -/
def P1181 [Host] (S : Nat) (a : QuadArgs) (m0 : MachineData) (s big : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ c < a.n ∧ a.shape.Rows m0.dmem d.dmem i c ∧
    LanesG a.shape m0.dmem i c a.n 120 g L3 ∧ (big = true ↔ c + 4 ≤ a.n) ∧
    (big = true → ChunkG a g i c)

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

omit [Host] in
/-- **The twiddles' words** are the block's. -/
theorem twQ_val [Kraken.Labels] {g : Nat → BitVec 64} (hT : TwG a g) {E : Env} (hE : E.vars = g) :
    ∀ k, kOf (twQ k) E = a.shape.tws.getD k 0 := by
  intro k
  unfold twQ
  split
  · rename_i hk
    show K.ofLane (UInt64.ofBitVec (E.vars (29 + k))) = _
    rw [hE]
    obtain ⟨h29, h30, h31⟩ := hT
    interval_cases k
    · rw [h29]; rfl
    · rw [h30]; rfl
    · rw [h31]; rfl
  · rename_i hk
    show K.ofLane (UInt64.ofBitVec (BitVec.ofNat 64 0)) = _
    simp only [QuadArgs.shape, QuadArgs.tws, Array.getD, List.size_toArray, List.length_cons,
      List.length_nil]
    have h3 : ¬k < (#[twiddleOf a.N a.layer a.gb, twiddleOf a.N (a.layer + 1) (2 * a.gb),
        twiddleOf a.N (a.layer + 1) (2 * a.gb + 1)] : Array K).size := by simp; omega
    simp only [h3, ↓reduceDIte]
    rfl

omit [Host] in
/-- **A skipped stage**: the twiddle it tests zero is zero. -/
theorem fq_zero [Kraken.Labels] {g : Nat → BitVec 64} (hT : TwG a g) {E : Env} (hE : E.vars = g)
    {kt : Nat} (hkt : kt < 3) {mul : Bool} (hz : mul = false → E.vars (29 + kt) = 0) :
    ∀ k, fq kt mul k = false → a.shape.tws.getD k 0 = 0 := fun k hk => by
  simp only [fq, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hk
  obtain ⟨hm, rfl⟩ := hk
  rw [← twQ_val hT hE]
  unfold twQ
  simp only [hkt, ↓reduceIte]
  show K.ofLane (UInt64.ofBitVec (E.vars (29 + k))) = _
  rw [hz hm]
  rfl

/-- **The tail's facts under an edge** that keeps the ghosts below `64` and from `72` to `120`. -/
theorem TailG.keepG {s : Bool} {E : Env} {g : Nat → BitVec 64} {d d' : MachineData}
    (hE : E.vars = g) {i c : Nat} (ht : TailG S a m0 s g d i c) {σ : List (Nat × Sym)}
    (hk : ∀ q ∈ σ, (64 ≤ q.1 ∧ q.1 < 72) ∨ 120 ≤ q.1) (hb : QuadBase S a m0 d') :
    TailG S a m0 s (gOf σ E) d' i c := by
  have hkeep : ∀ j, j < 64 ∨ (72 ≤ j ∧ j < 120) → gOf σ E j = g j := fun j hj =>
    (gOf_not_mem fun q hq he => by have := hk q hq; omega).trans (congrFun hE j)
  obtain ⟨hq, hi, hc, hnc, hL, hv⟩ := ht
  refine ⟨hq.of_low hb (fun j hj => hkeep j (by omega)) (hkeep 55 (by omega)) (hkeep 56 (by omega)),
    hi, hc, hnc, hL.of_eq fun j hj => hkeep j (by omega), fun j x hx => ?_⟩
  have hj := tA_dom hx
  simp only [tD, List.mem_cons, List.not_mem_nil, or_false] at hj
  rw [hkeep j (by omega)]
  exact hv j x hx

/-- **A stage's leaf** into a cut `B` with `R13`'s regions, or with `big` the rows' first halves at
lane `c` (`chσ`'s ghosts). -/
theorem st_leaf (h : QuadPre S a m0) (hS : 800 ≤ S) {A B : Cut2} {LA LB : List (Nat × Nat × Nat)}
    {s big : Bool} {kt : Nat} {mul : Bool} (hArs : A.rs = rs13) (hAd : A.dirty = frD)
    (hBrs : B.rs = rs13 ++ (if big then ldX false else [])) (hBbd : B.bounds = bnds)
    (hBal : B.aliases = cellAl ++ (if big then ldY false else []))
    (hBro : B.ro = roB) (hBborn : big = true → B.born = [13, 14, 15, 16])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) {i c : Nat} (ht : TailG S a m0 s g st.data i c)
    (hrows : a.shape.Rows m0.dmem st.data.dmem i c)
    (hl : LanesG a.shape m0.dmem i c a.n 120 g LA) (hbig : big = true → c + 4 ≤ a.n) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeOkF 18 σ A B 13 Sy frL = true)
    (hcov : (frD ++ frL).all (covered σ [] A B) = true)
    (hk : ∀ q ∈ σ, (big = true ∧ 64 ≤ q.1 ∧ q.1 < 68) ∨ 120 ≤ q.1)
    (hch : big = true → ∀ j < 4, sv σ (64 + j) = a8 (42 + j))
    (hz : mul = false → (A.envAt k g st.data).vars (29 + kt) = 0) (hkt : kt < 3)
    (hlan : LB.all (entryOk 120 radix4Schedule 4 LA (ghS 120) σ twQ (fq kt mul)) = true)
    {Q : (Nat → BitVec 64) → MachineData → Prop}
    (hQ : ∀ g' d, TailG S a m0 s g' d i c → a.shape.Rows m0.dmem d.dmem i c →
      LanesG a.shape m0.dmem i c a.n 120 g' LB → (big = true → ChunkG a g' i c) → Q g' d) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B (fun g' d => Q g' d ∧ g' 41 = g 41) g' st' := by
  obtain ⟨⟨hb, hG⟩, hT, -⟩ := ht.1
  obtain ⟨hR, -, -⟩ := regs13 h hS hArs hA hG
  let E := A.envAt k g st.data
  have hRE : E.regions = R13 a m0 ++ ([] : List (Nat × Nat)).map fun p => (g p.1, p.2) := hR
  have hscr := frames_scr (R := R13 a m0) h hS rfl rfl hRE (lim := frL) (by decide)
  have hk' : ∀ q ∈ σ, 64 ≤ q.1 ∧ (q.1 < 72 ∨ 120 ≤ q.1) := fun q hq =>
    (hk q hq).elim (fun h => ⟨h.2.1, .inl (by omega)⟩) fun h => ⟨by omega, .inr h⟩
  have hlow : ∀ j < 64, gOf σ E j = g j := fun j hj => gOf_below hj fun q hq => (hk' q hq).1
  have hL := ht.2.2.2.2.1
  obtain ⟨-, h42, h43, h44, h45, h58, -⟩ := id hL
  have hch' : big = true → ChunkG a (gOf σ E) i c := fun hbg r hr => by
    show (sv σ (64 + r)).eval E = _
    rw [hch hbg r hr, a8_eval (c := c) rfl h58]
    interval_cases r
    exacts [congrArg (· + _) h42, congrArg (· + _) h43, congrArg (· + _) h44, congrArg (· + _) h45]
  have hcov' : ∀ x, InLim E (A.dirty ++ frL) x →
      InLim (B.envAt k (gOf σ E) st'.data) B.dirty x ∨ InRange a.blk (8 * a.be) x := fun x hx =>
    .inl (covered_all (ex := []) (fun _ _ => rfl) hcov (by rw [hAd] at hx; exact hx))
  have hQ' : QuadBase S a m0 st'.data → Q (gOf σ E) st'.data ∧ gOf σ E 41 = g 41 := fun hb' =>
    ⟨hQ _ _ (ht.keepG rfl (fun q hq => (hk' q hq).2.imp (fun h => ⟨(hk' q hq).1, h⟩) id) hb')
      (rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr hrows)
      (lanes_step (hl.at (E := E)) (fun k _ => twQ_val hT rfl k) (fq_zero hT rfl hkt hz) rfl rfl hlan)
      hch', hlow 41 (by omega)⟩
  cases big with
  | false =>
    exact to_lp0 h hS hA hb hG hm hpc hok (fun x hx => .inr (hscr x hx)) hcov'
      (by simpa using hBrs) hBbd (by simpa using hBal) (fun j hj => hlow j (by omega))
      fun hb' _ => hQ' hb'
  | true =>
    have hBrs' : B.rs = rs13 ++ ldX false := hBrs
    refine to_lp h hS hA hb hG hm hpc hok (fun x hx => .inr (hscr x hx)) hcov' hBrs' hBbd hBal
      (fun j hj => hlow j (by omega)) fun hb' _ hR' => ⟨?_, ?_, hQ' hb'⟩
    · exact fresh_ld h hS (hA.kept.trans (hm.kept_ro hA.wf)) hBrs' hR'
        (by rw [hBro]; decide) (hBborn rfl) (by rw [hBro]; rfl) ht.2.1 (hbig rfl) (hch' rfl)
        (fun h => absurd h (by decide))
    · exact al_ld (s := false) (s' := s) hBrs' (hL.of_eq fun j hj =>
          gOf_not_mem fun q hq he => by have := hk' q hq; omega)
        (fun h => absurd h (by decide)) (hch' rfl) (fun h => absurd h (by decide))

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
