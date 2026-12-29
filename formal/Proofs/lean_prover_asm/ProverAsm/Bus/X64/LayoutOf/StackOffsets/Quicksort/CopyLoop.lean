module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Rec

/-!
# `quicksort`'s first partition: the right part's copy loops

A round of each copy loop (`w16_step`, `w4_step`, `w1_step`) copies its words (`rev_store`), then
goes round again, on to a shorter copy, or, the copy done, to the equal partition (no left part,
`done_eq0`) or the recursion on the right part (`rec_at`). The loops (`w1_loop`, `w4_loop`,
`w16_loop`) end there (`CopyDone`); `cp1_done` from the cut after the left part's copy.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-! ## The code's arithmetic -/

theorem ofNat_inj' {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y :=
  ⟨fun h => by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this,
    fun h => by rw [h]⟩

/-- `-16 - cc`. -/
theorem lit16 (cc : Nat) :
    BitVec.ofNat 64 18446744073709551600 + -BitVec.ofNat 64 cc = -BitVec.ofNat 64 (cc + 16) := by
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 18446744073709551600 = -BitVec.ofNat 64 16 from rfl]
  ring

/-- `b + 8 n - 8 m - 8 M` with the code's literal for `-8 m`. -/
theorem lit_words_sub (b : BitVec 64) {n m M c : Nat} (h : M + m ≤ n)
    (hc : BitVec.ofNat 64 c = -(BitVec.ofNat 64 8 * BitVec.ofNat 64 m)) :
    b + BitVec.ofNat 64 c + BitVec.ofNat 64 (n * 8) - BitVec.ofNat 64 (M * 8) =
      b + BitVec.ofNat 64 (8 * (n - M - m)) := by
  rw [add_lit_words b (by omega) hc, show 8 * (n - m) = 8 * (n - M - m) + M * 8 by omega,
    BitVec.ofNat_add]
  ring

/-- The sixteen-word copy's scratch base after a round. -/
theorem loop16_67 (b : BitVec 64) {n cc : Nat} (h : cc + 32 ≤ n) :
    b + BitVec.ofNat 64 (8 * (n - 4)) +
        (BitVec.ofNat 64 18446744073709551600 + -BitVec.ofNat 64 cc) * BitVec.ofNat 64 8 +
        BitVec.ofNat 64 18446744073709551520 =
      b + BitVec.ofNat 64 (8 * (n - (cc + 16) - 16)) := by
  have hm : BitVec.ofNat 64 (cc * 8) = BitVec.ofNat 64 cc * BitVec.ofNat 64 8 := BitVec.ofNat_mul ..
  rw [show 8 * (n - 4) = 8 * (n - (cc + 16) - 16) + cc * 8 + 224 by omega, BitVec.ofNat_add,
    BitVec.ofNat_add, hm, show BitVec.ofNat 64 18446744073709551600 = -BitVec.ofNat 64 16 from rfl,
    show BitVec.ofNat 64 18446744073709551520 = -BitVec.ofNat 64 96 from rfl,
    show BitVec.ofNat 64 224 = BitVec.ofNat 64 16 * BitVec.ofNat 64 8 + BitVec.ofNat 64 96 from rfl]
  ring

/-- `b + y + 128`, the code's `-(-128)`. -/
theorem sub128 (b : BitVec 64) (y : Nat) :
    b + BitVec.ofNat 64 y - BitVec.ofNat 64 18446744073709551488 = b + BitVec.ofNat 64 (y + 128) := by
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 18446744073709551488 = -BitVec.ofNat 64 128 from rfl]
  ring

/-- `b + y + 128 - 96`. -/
theorem sub128_96 (b : BitVec 64) (y : Nat) :
    b + BitVec.ofNat 64 y - BitVec.ofNat 64 18446744073709551488 + BitVec.ofNat 64 18446744073709551520 =
      b + BitVec.ofNat 64 (y + 32) := by
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 18446744073709551488 = -BitVec.ofNat 64 128 from rfl,
    show BitVec.ofNat 64 18446744073709551520 = -BitVec.ofNat 64 96 from rfl,
    show BitVec.ofNat 64 128 = BitVec.ofNat 64 96 + BitVec.ofNat 64 32 from rfl]
  ring

/-- `-m + (b + x)` with the code's literal for `-m`. -/
theorem lit_add (b : BitVec 64) {x m c : Nat} (hm : m ≤ x) (hc : BitVec.ofNat 64 c = -BitVec.ofNat 64 m) :
    BitVec.ofNat 64 c + (b + BitVec.ofNat 64 x) = b + BitVec.ofNat 64 (x - m) := by
  rw [hc, ofNat_sub' hm]
  ring

theorem words_add (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 (8 * x) + BitVec.ofNat 64 (y * 8) = b + BitVec.ofNat 64 (8 * (x + y)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * x + y * 8 = 8 * (x + y) by ring]

section
variable [Kraken.Labels] {E : Env}

/-- The right part's length's bits `2` and `3` (8-bit) clear: fewer than four words past the last
multiple of `16`. -/
theorem ev_and12 {a : Sym} {x : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    (SBool.cmp .eq .W8 (.bin .and .W8 a (.lit 12)) (.lit 0)).eval E = decide (x % 16 < 4) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (a.eval E) (BitVec.ofNat 64 12)) (BitVec.ofNat 64 0) = _
  rw [ha]
  have key : ∀ z < 16, (z &&& 12 = 0 ↔ z < 4) := by decide
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have e1 : (12 : Nat) % 2 ^ 64 % 2 ^ 8 = 12 := rfl
  have e0 : (0 : Nat) % 2 ^ 64 % 2 ^ 8 = 0 := rfl
  have hb : x % 2 ^ 8 &&& 12 < 2 ^ 8 := Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
  rw [Nat.mod_eq_of_lt hx, e1, e0, Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide)), Nat.mod_eq_of_lt hb]
  have h : x % 2 ^ 8 &&& 12 = x % 16 &&& 12 :=
    calc x % 2 ^ 8 &&& 12 = x % 2 ^ 8 &&& (15 &&& 12) := rfl
      _ = (x % 2 ^ 8 &&& 15) &&& 12 := (Nat.and_assoc ..).symm
      _ = x % 2 ^ 8 % 16 &&& 12 := by
        rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      _ = x % 16 &&& 12 := by rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 8)]
  rw [h]
  exact key _ (Nat.mod_lt _ (by decide))

/-- The left count zero. -/
theorem ev_l0 {l : Nat} (h32 : E.vars 32 = BitVec.ofNat 64 l) (hl : l < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var 32) (.var 32)) (.lit 0)).eval E = decide (l = 0) :=
  ev_eqN (by rw [ev_and]; show E.vars 32 &&& E.vars 32 = _; rw [BitVec.and_self, h32]) rfl hl
    (by decide)

end

/-! ## The copy's end -/

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **The first partition's copy done**: at the equal partition (no left part), after the recursion
on the right part, or stopped. -/
def CopyDone (Stp : MachineState → Prop)
    (k : Nat) (rt : Runtime) (σ : RtState) (S L : Nat) (m0 : MachineData)
    (sizes xs : List Nat) (e c sp : BitVec 64) (ℓ pp : Nat) (A cur B : List Nat) (st : MachineState) :
    Prop :=
  (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) eq0 (Pq rt σ S m0 eq0 (PEQ0 L ℓ m0 sizes xs A cur B e c sp pp))
      g st (rtRel σ.own)) ∨
    (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) rq (Pq rt σ S m0 rq (PRQ L ℓ m0 sizes xs A cur B e c pp)) g st
        (rtRel σ.own)) ∨
    Stp st

omit [Host] in
/-- A copy's born regions, whole in a call's written ranges. -/
theorem born56 {Bc : Cut2} {w : Nat} (hb : Bc.born = [5, 6]) (h5 : Cfg.sizeAt Bc.toCut 5 ≤ w)
    (h6 : Cfg.sizeAt Bc.toCut 6 ≤ w) :
    ∀ r ∈ Bc.born, ∃ n, (r, 0, n) ∈ [((5 : Nat), (0 : Nat), w), (6, 0, w)] ∧ Cfg.sizeAt Bc.toCut r ≤ n := by
  intro r hr
  rw [hb] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨w, by simp, h5⟩
  · exact ⟨w, by simp, h6⟩

/-- **The copy done at a call leaf**: the recursion on the right part, to `rq`. -/
theorem fin_rec (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {Sr N : Nat}
    (hSr : Sr + 128 ≤ S) (hqs : QuicksortLeS Stp rt Sr (L - 1) N) (hN : xs.length ≤ N)
    {A' : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own)) (hcA : FrameCut A')
    (hrs2 : A'.rs[2]? = some (19, 8)) (hw72 : (⟨0, 72, 8, .var 28⟩ : Write) ∈ A'.words)
    (hm : Match (A'.envAt k g st.data) Sy st1.data) (hcall : RecCall Sy)
    (hpc : Stop.Ok (A'.envAt k g st.data) k st1 (.call quicksortLabel 360)) {w : Nat}
    (hok : callOk2 [] [] [] A' rq 5 Sy (writable A') [(5, 0, w), (6, 0, w)] [] = true)
    (hb : A'.born = [5, 6]) (h5 : Cfg.sizeAt A'.toCut 5 ≤ w) (h6 : Cfg.sizeAt A'.toCut 6 ≤ w)
    (hw5 : w ≤ Cfg.sizeAt A'.toCut 5) (hw6 : w ≤ Cfg.sizeAt A'.toCut 6)
    {ℓ pp : Nat} {A cur B : List Nat}
    (hP : PRW (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp
      (cur.filter fun x => !qP sizes cur pp x).length g st1.data)
    (hl0 : 0 < (cur.filter (qP sizes cur pp)).length) :
    Eventually (step1 Host.exe) (CopyDone Stp k rt σ S L m0 sizes xs e c sp ℓ pp A cur B) st1 := by
  obtain ⟨-, -, hreg, -, -⟩ := hA.p
  refine Eventually.mono (rec_at hpre hS hSr hqs hN hA hcA hrs2 hw72 hm hcall hpc rfl hok
    (fun r b n hr hb' i hi => inLim_born hA.wf (born56 hb h5 h6) hr hb' hi)
    (fun a h => inLim_vs hA.wf hreg.bornVS (fun q hq => ?_) h) hP hl0) fun _ h =>
      h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)
  rw [hb]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨by simp, hw5⟩
  · exact ⟨by simp, hw6⟩

/-- The copy's lengths: `v`'s, the left part's and the right part's. -/
theorem rw_counts {q : Nat → Bool} {L' ℓ pp cc : Nat} {A cur B : List Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    (h : PRW q L' ℓ m0 sizes xs A cur B e c sp pp cc g d) :
    g 23 = BitVec.ofNat 64 cur.length ∧ g 32 = BitVec.ofNat 64 (cur.filter q).length ∧
      g 66 = BitVec.ofNat 64 (cur.filter fun x => !q x).length ∧ cur.length < 2 ^ 64 ∧
      cur.length = (cur.filter q).length + (cur.filter fun x => !q x).length ∧
      cc ≤ (cur.filter fun x => !q x).length :=
  let ⟨a, b, c', d'⟩ := cp_counts hpre h.1
  ⟨a, b, h.2.1, c', d', h.2.2⟩

/-! ## The rounds -/

/-- **A round of the copy by sixteen words** (`w16`): another round, the copy by four or by one
word, or the copy done. -/
theorem w16_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {Sr N : Nat} (hSr : Sr + 128 ≤ S) (hqs : QuicksortLeS Stp rt Sr (L - 1) N) (hN : xs.length ≤ N)
    {ℓ pp cc : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) w16
      (Pq rt σ S m0 w16 (PW16 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp cc)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) w16
        (Pq rt σ S m0 w16 (PW16 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 16))) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) w4
        (Pq rt σ S m0 w4 (PW4 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 16))) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) w1
        (Pq rt σ S m0 w1 (PW1 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 16))) g st (rtRel σ.own)) ∨
      CopyDone Stp k rt σ S L m0 sizes xs e c sp ℓ pp A cur B st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨hR, e61, e62, e63, e65, e64, e67, e68, hcm, hcb⟩ := hP
  obtain ⟨e23, e32, e66, hn, hlr, -⟩ := rw_counts hpre hR
  set E := w16.envAt k g st.data with hE
  set n := cur.length
  set l := (cur.filter (qP sizes cur pp)).length
  set R := (cur.filter fun x => !qP sizes cur pp x).length
  have hM : 16 * (R / 16) ≤ R := Nat.mul_div_le _ _
  have h3 : (Sym.var 3).eval E = reg m0 .rdx := hA.fixed.regs .rdx
  have v23 : (Sym.var 23).eval E = BitVec.ofNat 64 n := e23
  have v32 : (Sym.var 32).eval E = BitVec.ofNat 64 l := e32
  have cX : (SBool.cmp .eq .W64 (.var 64) (add64 (.lit 18446744073709551600) (.var 62))).eval E =
      decide (16 * (R / 16) = cc + 16) := by
    rw [ev_eq64, ev_add]
    show decide (g 64 = BitVec.ofNat 64 18446744073709551600 + g 62) = _
    rw [e64, e62, lit16]
    exact decide_eq_decide.mpr (neg_inj.trans (ofNat_inj' (by omega) (by omega)))
  have cE : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = decide (R = 16 * (R / 16)) :=
    ev_eqN e66 e65 (by omega) (by omega)
  have cL : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 32) (.var 32)) (.lit 0)).eval E = decide (l = 0) :=
    ev_l0 e32 (by omega)
  have cU : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = decide (n < l) := ev_ultN v23 v32 hn (by omega)
  have c12 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 66) (.lit 12)) (.lit 0)).eval E =
      decide (R % 16 < 4) := ev_and12 e66 (by omega)
  have r5 : E.regions[5]? = some (reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 16)), 8 * 16) := by
    show (w16.regions g)[5]? = _
    rw [Cut.regions_get, ← e67]; rfl
  have r6 : E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * (l + cc)), 8 * 16) := by
    show (w16.regions g)[6]? = _
    rw [Cut.regions_get, ← e68]; rfl
  have hround : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128), (6, 0, 8 * 16)] = true → RevW Sy 16 →
      PRW (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 16) g st'.data :=
    fun hm hw hW => rev_store hpre hS hA frameCut_w16 hm hw hW hR (by omega) r5 r6
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wW16
    ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- another round
    have h : (!(SBool.cmp .eq .W64 (.var 64) (add64 (.lit 18446744073709551600) (.var 62))).eval E) = true :=
      hc.1
    rw [cX] at h
    have hne : 16 * (R / 16) ≠ cc + 16 := by simpa using h
    have hP' := hround hm wrW16.1 revW16.1
    have hk' := keeps_leaf hpre hS hA frameCut_w16 hreg.bornVS hm (ww_of_edgeOkF okW16W16).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66] → gOf σW16W16 E j = g j := fix_of (by decide)
    have f' : ∀ j, j ∈ [61, 64, 65] → gOf σW16W16 E j = g j := fix_of (by decide)
    refine .done _ (.inl ⟨_, to_w16 hpre hS hA frameCut_w16 hm hpc okW16W16 hk'
      ⟨hP'.ghosts f, (f' 61 (by decide)).trans e61, ?_, ?_, (f' 65 (by decide)).trans e65,
        (f' 64 (by decide)).trans e64, ?_, ?_, by omega, by omega⟩⟩)
    · rw [gOf_sv (s := add64 (.lit 18446744073709551600) (.var 62)) rfl, ev_add]
      show BitVec.ofNat 64 18446744073709551600 + g 62 = _
      rw [e62, lit16]
    · rw [gOf_sv (s := .bin .sub .W64 (.var 63) (.lit 18446744073709551488)) rfl, ev_sub,
        f 22 (by decide)]
      show g 63 - BitVec.ofNat 64 18446744073709551488 = _
      rw [e63, sub128, show 8 * (l + cc + 12) + 128 = 8 * (l + (cc + 16) + 12) by omega]
    · rw [gOf_sv (s := add64 (add64 (.var 61) (mul8 (add64 (.lit 18446744073709551600) (.var 62))))
        (.lit 18446744073709551520)) rfl, ev_add, ev_add, ev_mul8, ev_add]
      show g 61 + (BitVec.ofNat 64 18446744073709551600 + g 62) * BitVec.ofNat 64 8 +
        BitVec.ofNat 64 18446744073709551520 = _
      rw [e61, e62]
      exact loop16_67 _ (by omega)
    · rw [gOf_sv (s := add64 (.bin .sub .W64 (.var 63) (.lit 18446744073709551488))
        (.lit 18446744073709551520)) rfl, ev_add, ev_sub, f 22 (by decide)]
      show g 63 - BitVec.ofNat 64 18446744073709551488 + BitVec.ofNat 64 18446744073709551520 = _
      rw [e63, sub128_96, show 8 * (l + cc + 12) + 32 = 8 * (l + (cc + 16)) by omega]
  · -- the copy done, no left part: the equal partition
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 32) (.var 32)) (.lit 0)).eval E = true := hc.1
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = true := hc.2.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 64) (add64 (.lit 18446744073709551600) (.var 62))).eval E) =
      false := hc.2.2.1
    rw [cL] at h1; rw [cE] at h2; rw [cX] at h3'
    have hl0 : l = 0 := by simpa using h1
    have hRM : R = 16 * (R / 16) := by simpa using h2
    have hMc : 16 * (R / 16) = cc + 16 := by simpa using h3'
    have hP' := hround hm wrW16.2.1 revW16.2.1
    rw [show cc + 16 = R by omega] at hP'
    exact .done _ (.inr (.inr (.inr (.inl ⟨_, done_eq0 hpre hS hA frameCut_w16 hm hpc okW16Eq0 hP' hl0⟩))))
  · -- `n < l`: refuted
    have h : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = true := hc.1
    rw [cU] at h
    exact absurd (of_decide_eq_true h) (by omega)
  · -- the copy done: the recursion on the right part
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 32) (.var 32)) (.lit 0)).eval E = false := hc.2.1
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = true := hc.2.2.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 64) (add64 (.lit 18446744073709551600) (.var 62))).eval E) =
      false := hc.2.2.2.1
    rw [cL] at h1; rw [cE] at h2; rw [cX] at h3'
    have hl0 : l ≠ 0 := by simpa using h1
    have hRM : R = 16 * (R / 16) := by simpa using h2
    have hMc : 16 * (R / 16) = cc + 16 := by simpa using h3'
    have hP' := hround hm wrW16.2.2.2.1 revW16.2.2.2.1
    rw [show cc + 16 = R by omega] at hP'
    exact Eventually.mono (fin_rec hpre hS hSr hqs hN hA frameCut_w16 rfl (by decide) hm recCall.1 hpc
      okW16Rq rfl (by decide) (by decide) (by decide) (by decide) hP' (by omega)) fun _ h =>
        .inr (.inr (.inr h))
  · -- fewer than four words left: the copy by one word
    have h1 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 66) (.lit 12)) (.lit 0)).eval E = true := hc.1
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = false := hc.2.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 64) (add64 (.lit 18446744073709551600) (.var 62))).eval E) =
      false := hc.2.2.1
    rw [c12] at h1; rw [cE] at h2; rw [cX] at h3'
    have hRM : R ≠ 16 * (R / 16) := by simpa using h2
    have hMc : 16 * (R / 16) = cc + 16 := by simpa using h3'
    have hP' := hround hm wrW16.2.2.2.2.1 revW16.2.2.2.2.1
    have hk' := keeps_leaf hpre hS hA frameCut_w16 hreg.bornVS hm (ww_of_edgeOkF okW16W1).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66] → gOf σW16W1 E j = g j := fix_of (by decide)
    have v65 : (Sym.var 65).eval E = BitVec.ofNat 64 (cc + 16) := by rw [← hMc]; exact e65
    have v61 : gOf σW16W1 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (cc + 16) - 1)) := by
      rw [gOf_sv (s := .bin .sub .W64 (add64 (add64 (.var 3) (.lit 18446744073709551608))
        (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .shl .W64 (.var 65) (.lit 3))) rfl, ev_sub, ev_shl3,
        ev_add, ev_add, ev_mulLit v23, h3, v65, ← BitVec.ofNat_mul]
      exact lit_words_sub _ (by omega) rfl
    refine .done _ (.inr (.inr (.inl ⟨_, to_w1 hpre hS hA frameCut_w16 hm hpc okW16W1 hk'
      ⟨hP'.ghosts f, v61, ?_, ?_, ?_, by omega⟩⟩)))
    · rw [gOf_sv (s := add64 (.var 65) (.var 32)) rfl, ev_add, v65, v32, ← BitVec.ofNat_add,
        Nat.add_comm]
    · rw [gOf_sv (s := .bin .sub .W64 (add64 (add64 (.var 3) (.lit 18446744073709551608))
        (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .shl .W64 (.var 65) (.lit 3))) rfl]
      exact (gOf_sv (σ' := σW16W1) (j := 61) rfl).symm
    · rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64 (add64 (.var 65) (.var 32)) (.lit 8))) rfl, ev_add,
        ev_mulLit (y := l + (cc + 16)) (by rw [ev_add, v65, v32, ← BitVec.ofNat_add, Nat.add_comm]),
        f 22 (by decide), Nat.mul_comm]
      rfl
  · -- four words or more left: the copy by four words
    have h1 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 66) (.lit 12)) (.lit 0)).eval E = false := hc.1
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = false := hc.2.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 64) (add64 (.lit 18446744073709551600) (.var 62))).eval E) =
      false := hc.2.2.1
    rw [c12] at h1; rw [cX] at h3'
    have h4 : ¬R % 16 < 4 := by simpa using h1
    have hMc : 16 * (R / 16) = cc + 16 := by simpa using h3'
    have hP' := hround hm wrW16.2.2.2.2.2 revW16.2.2.2.2.2
    have hk' := keeps_leaf hpre hS hA frameCut_w16 hreg.bornVS hm (ww_of_edgeOkF okW16W4).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66] → gOf σW16W4 E j = g j := fix_of (by decide)
    have v65 : (Sym.var 65).eval E = BitVec.ofNat 64 (cc + 16) := by rw [← hMc]; exact e65
    have v61 : gOf σW16W4 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (cc + 16) - 4)) := by
      rw [gOf_sv (s := .bin .sub .W64 (add64 (add64 (.var 3) (.lit 18446744073709551584))
        (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .mul .W64 (.var 65) (.lit 8))) rfl, ev_sub,
        ev_mulLit v65, ev_add, ev_add, ev_mulLit v23, h3]
      exact lit_words_sub _ (by omega) rfl
    have hR4 : 4 * (R / 4) = 4 * (R / 4) := rfl
    refine .done _ (.inr (.inl ⟨_, to_w4 hpre hS hA frameCut_w16 hm hpc okW16W4 hk'
      ⟨hP'.ghosts f, v61, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩⟩))
    · rw [gOf_sv (s := .var 65) rfl]; exact v65
    · rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8))) rfl, ev_add,
        ev_mulLit v32, f 22 (by decide), Nat.mul_comm]
      rfl
    · rw [gOf_sv (s := .bin .and .W64 (.var 66) (.lit 18446744073709551612)) rfl, ev_and,
        show (Sym.var 66).eval E = BitVec.ofNat 64 R from e66,
        show (Sym.lit 18446744073709551612).eval E = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 2) from rfl,
        and_low (by omega) (by decide)]
      rfl
    · rw [gOf_sv (s := .bin .sub .W64 (add64 (add64 (.var 3) (.lit 18446744073709551584))
        (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .mul .W64 (.var 65) (.lit 8))) rfl]
      exact (gOf_sv (σ' := σW16W4) (j := 61) rfl).symm
    · rw [gOf_sv (s := add64 (add64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)))
        (.bin .mul .W64 (.var 65) (.lit 8))) rfl, ev_add, ev_add, ev_mulLit v32, ev_mulLit v65,
        f 22 (by decide), Nat.mul_comm l 8]
      exact words_add _ _ _

/-- **A round of the copy by four words** (`w4`): another round, the copy by one word, or the copy
done. -/
theorem w4_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {Sr N : Nat} (hSr : Sr + 128 ≤ S) (hqs : QuicksortLeS Stp rt Sr (L - 1) N) (hN : xs.length ≤ N)
    {ℓ pp cc : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) w4
      (Pq rt σ S m0 w4 (PW4 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp cc)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) w4
        (Pq rt σ S m0 w4 (PW4 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 4))) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) w1
        (Pq rt σ S m0 w1 (PW1 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 4))) g st (rtRel σ.own)) ∨
      CopyDone Stp k rt σ S L m0 sizes xs e c sp ℓ pp A cur B st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨hR, e61, e62, e63, e65, e67, e68, hcm, hcb⟩ := hP
  obtain ⟨e23, e32, e66, hn, hlr, -⟩ := rw_counts hpre hR
  set E := w4.envAt k g st.data with hE
  set n := cur.length
  set l := (cur.filter (qP sizes cur pp)).length
  set R := (cur.filter fun x => !qP sizes cur pp x).length
  have hM : 4 * (R / 4) ≤ R := Nat.mul_div_le _ _
  have h3 : (Sym.var 3).eval E = reg m0 .rdx := hA.fixed.regs .rdx
  have v23 : (Sym.var 23).eval E = BitVec.ofNat 64 n := e23
  have v32 : (Sym.var 32).eval E = BitVec.ofNat 64 l := e32
  have v62 : (Sym.var 62).eval E = BitVec.ofNat 64 cc := e62
  have v4 : (add64 (.lit 4) (.var 62)).eval E = BitVec.ofNat 64 (cc + 4) := by
    rw [ev_add, v62]
    show BitVec.ofNat 64 4 + _ = _
    rw [← BitVec.ofNat_add, Nat.add_comm]
  have cX : (SBool.cmp .eq .W64 (.var 65) (add64 (.lit 4) (.var 62))).eval E =
      decide (4 * (R / 4) = cc + 4) := ev_eqN e65 v4 (by omega) (by omega)
  have cE : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = decide (R = 4 * (R / 4)) :=
    ev_eqN e66 e65 (by omega) (by omega)
  have cL : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 32) (.var 32)) (.lit 0)).eval E = decide (l = 0) :=
    ev_l0 e32 (by omega)
  have cU : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = decide (n < l) := ev_ultN v23 v32 hn (by omega)
  have r5 : E.regions[5]? = some (reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 4)), 8 * 4) := by
    show (w4.regions g)[5]? = _
    rw [Cut.regions_get, ← e61, ← e67]; rfl
  have r6 : E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * (l + cc)), 8 * 4) := by
    show (w4.regions g)[6]? = _
    rw [Cut.regions_get, ← e68]; rfl
  have hround : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128), (6, 0, 8 * 4)] = true → RevW Sy 4 →
      PRW (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 4) g st'.data :=
    fun hm hw hW => rev_store hpre hS hA frameCut_w4 hm hw hW hR (by omega) r5 r6
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wW4
    ⟨trivial, trivial, trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- another round
    have h : (!(SBool.cmp .eq .W64 (.var 65) (add64 (.lit 4) (.var 62))).eval E) = true := hc.1
    rw [cX] at h
    have hne : 4 * (R / 4) ≠ cc + 4 := by simpa using h
    have hP' := hround hm wrW4.1 revW4.1
    have hk' := keeps_leaf hpre hS hA frameCut_w4 hreg.bornVS hm (ww_of_edgeOkF okW4W4).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66] → gOf σW4W4 E j = g j := fix_of (by decide)
    have f' : ∀ j, j ∈ [63, 65] → gOf σW4W4 E j = g j := fix_of (by decide)
    have v61 : gOf σW4W4 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (cc + 4) - 4)) := by
      rw [gOf_sv (s := add64 (.lit 18446744073709551584) (.var 61)) rfl, ev_add]
      show BitVec.ofNat 64 18446744073709551584 + g 61 = _
      have h8 : cc + 8 ≤ n := by omega
      rw [e61, lit_add _ (x := 8 * (n - cc - 4)) (m := 32) (c := 18446744073709551584) (by omega) rfl,
        show 8 * (n - cc - 4) - 32 = 8 * (n - (cc + 4) - 4) by omega]
    refine .done _ (.inl ⟨_, to_w4 hpre hS hA frameCut_w4 hm hpc okW4W4 hk'
      ⟨hP'.ghosts f, v61, ?_, (f' 63 (by decide)).trans (by rw [e63, f 22 (by decide)]),
        (f' 65 (by decide)).trans e65, ?_, ?_, by omega, by omega⟩⟩)
    · rw [gOf_sv (s := add64 (.lit 4) (.var 62)) rfl, v4]
    · rw [gOf_sv (s := add64 (.lit 18446744073709551584) (.var 61)) rfl]
      exact (gOf_sv (σ' := σW4W4) (j := 61) rfl).symm
    · rw [gOf_sv (s := add64 (.var 63) (.bin .mul .W64 (add64 (.lit 4) (.var 62)) (.lit 8))) rfl, ev_add,
        ev_mulLit v4,
        f 22 (by decide)]
      show g 63 + _ = _
      rw [e63]
      exact words_add _ _ _
  · -- the copy done, no left part: the equal partition
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 32) (.var 32)) (.lit 0)).eval E = true := hc.1
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = true := hc.2.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 65) (add64 (.lit 4) (.var 62))).eval E) = false := hc.2.2.1
    rw [cL] at h1; rw [cE] at h2; rw [cX] at h3'
    have hl0 : l = 0 := by simpa using h1
    have hRM : R = 4 * (R / 4) := by simpa using h2
    have hMc : 4 * (R / 4) = cc + 4 := by simpa using h3'
    have hP' := hround hm wrW4.2.1 revW4.2.1
    rw [show cc + 4 = R by omega] at hP'
    exact .done _ (.inr (.inr (.inl ⟨_, done_eq0 hpre hS hA frameCut_w4 hm hpc okW4Eq0 hP' hl0⟩)))
  · -- `n < l`: refuted
    have h : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = true := hc.1
    rw [cU] at h
    exact absurd (of_decide_eq_true h) (by omega)
  · -- the copy done: the recursion on the right part
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 32) (.var 32)) (.lit 0)).eval E = false := hc.2.1
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = true := hc.2.2.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 65) (add64 (.lit 4) (.var 62))).eval E) = false := hc.2.2.2.1
    rw [cL] at h1; rw [cE] at h2; rw [cX] at h3'
    have hl0 : l ≠ 0 := by simpa using h1
    have hRM : R = 4 * (R / 4) := by simpa using h2
    have hMc : 4 * (R / 4) = cc + 4 := by simpa using h3'
    have hP' := hround hm wrW4.2.2.2.1 revW4.2.2.2.1
    rw [show cc + 4 = R by omega] at hP'
    exact Eventually.mono (fin_rec hpre hS hSr hqs hN hA frameCut_w4 rfl (by decide) hm recCall.2.1 hpc
      okW4Rq rfl (by decide) (by decide) (by decide) (by decide) hP' (by omega)) fun _ h =>
        .inr (.inr h)
  · -- one to three words left: the copy by one word
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = false := hc.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 65) (add64 (.lit 4) (.var 62))).eval E) = false := hc.2.1
    rw [cE] at h2; rw [cX] at h3'
    have hRM : R ≠ 4 * (R / 4) := by simpa using h2
    have hMc : 4 * (R / 4) = cc + 4 := by simpa using h3'
    have hP' := hround hm wrW4.2.2.2.2 revW4.2.2.2.2
    have hk' := keeps_leaf hpre hS hA frameCut_w4 hreg.bornVS hm (ww_of_edgeOkF okW4W1).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66] → gOf σW4W1 E j = g j := fix_of (by decide)
    have v65 : (Sym.var 65).eval E = BitVec.ofNat 64 (cc + 4) := by rw [← hMc]; exact e65
    have v61 : gOf σW4W1 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (cc + 4) - 1)) := by
      rw [gOf_sv (s := .bin .sub .W64 (add64 (add64 (.var 3) (.lit 18446744073709551608))
        (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .shl .W64 (.var 65) (.lit 3))) rfl, ev_sub, ev_shl3,
        ev_add, ev_add, ev_mulLit v23, h3, v65, ← BitVec.ofNat_mul]
      exact lit_words_sub _ (by omega) rfl
    refine .done _ (.inr (.inl ⟨_, to_w1 hpre hS hA frameCut_w4 hm hpc okW4W1 hk'
      ⟨hP'.ghosts f, v61, ?_, ?_, ?_, by omega⟩⟩))
    · rw [gOf_sv (s := add64 (.var 65) (.var 32)) rfl, ev_add, v65, v32, ← BitVec.ofNat_add,
        Nat.add_comm]
    · rw [gOf_sv (s := .bin .sub .W64 (add64 (add64 (.var 3) (.lit 18446744073709551608))
        (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .shl .W64 (.var 65) (.lit 3))) rfl]
      exact (gOf_sv (σ' := σW4W1) (j := 61) rfl).symm
    · rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64 (add64 (.var 65) (.var 32)) (.lit 8))) rfl, ev_add,
        ev_mulLit (y := l + (cc + 4)) (by rw [ev_add, v65, v32, ← BitVec.ofNat_add, Nat.add_comm]),
        f 22 (by decide), Nat.mul_comm]
      rfl

/-- **A round of the copy by one word** (`w1`): another round or the copy done. -/
theorem w1_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {Sr N : Nat} (hSr : Sr + 128 ≤ S) (hqs : QuicksortLeS Stp rt Sr (L - 1) N) (hN : xs.length ≤ N)
    {ℓ pp cc : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) w1
      (Pq rt σ S m0 w1 (PW1 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp cc)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) w1
        (Pq rt σ S m0 w1 (PW1 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 1))) g st (rtRel σ.own)) ∨
      CopyDone Stp k rt σ S L m0 sizes xs e c sp ℓ pp A cur B st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨hR, e61, e62, e67, e68, hcb⟩ := hP
  obtain ⟨e23, e32, e66, hn, hlr, -⟩ := rw_counts hpre hR
  set E := w1.envAt k g st.data with hE
  set n := cur.length
  set l := (cur.filter (qP sizes cur pp)).length
  set R := (cur.filter fun x => !qP sizes cur pp x).length
  have v23 : (Sym.var 23).eval E = BitVec.ofNat 64 n := e23
  have v32 : (Sym.var 32).eval E = BitVec.ofNat 64 l := e32
  have v62 : (Sym.var 62).eval E = BitVec.ofNat 64 (l + cc) := e62
  have v621 : (add64 (.var 62) (.lit 1)).eval E = BitVec.ofNat 64 (l + cc + 1) := by
    rw [ev_add, v62]
    show _ + BitVec.ofNat 64 1 = _
    rw [← BitVec.ofNat_add]
  have cX : (SBool.cmp .eq .W64 (.var 23) (add64 (.var 62) (.lit 1))).eval E = decide (n = l + cc + 1) :=
    ev_eqN v23 v621 hn (by omega)
  have cL : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 32) (.var 32)) (.lit 0)).eval E = decide (l = 0) :=
    ev_l0 e32 (by omega)
  have cU : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = decide (n < l) := ev_ultN v23 v32 hn (by omega)
  have r5 : E.regions[5]? = some (reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 1)), 8 * 1) := by
    show (w1.regions g)[5]? = _
    rw [Cut.regions_get, ← e61, ← e67]; rfl
  have r6 : E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * (l + cc)), 8 * 1) := by
    show (w1.regions g)[6]? = _
    rw [Cut.regions_get, ← e68]; rfl
  have hround : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128), (6, 0, 8 * 1)] = true → RevW Sy 1 →
      PRW (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 1) g st'.data :=
    fun hm hw hW => rev_store hpre hS hA frameCut_w1 hm hw hW hR (by omega) r5 r6
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wW1 ⟨trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- another round
    have h : (!(SBool.cmp .eq .W64 (.var 23) (add64 (.var 62) (.lit 1))).eval E) = true := hc.1
    rw [cX] at h
    have hne : n ≠ l + cc + 1 := by simpa using h
    have hP' := hround hm wrW1.1 revW1.1
    have hk' := keeps_leaf hpre hS hA frameCut_w1 hreg.bornVS hm (ww_of_edgeOkF okW1W1).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66] → gOf σW1W1 E j = g j := fix_of (by decide)
    have v61 : gOf σW1W1 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (cc + 1) - 1)) := by
      rw [gOf_sv (s := add64 (.lit 18446744073709551608) (.var 61)) rfl, ev_add]
      show BitVec.ofNat 64 18446744073709551608 + g 61 = _
      have h2 : cc + 2 ≤ n := by omega
      rw [e61, lit_add _ (x := 8 * (n - cc - 1)) (m := 8) (c := 18446744073709551608) (by omega) rfl,
        show 8 * (n - cc - 1) - 8 = 8 * (n - (cc + 1) - 1) by omega]
    refine .done _ (.inl ⟨_, to_w1 hpre hS hA frameCut_w1 hm hpc okW1W1 hk'
      ⟨hP'.ghosts f, v61, ?_, ?_, ?_, by omega⟩⟩)
    · rw [gOf_sv (s := add64 (.var 62) (.lit 1)) rfl, v621, Nat.add_assoc]
    · rw [gOf_sv (s := add64 (.lit 18446744073709551608) (.var 61)) rfl]
      exact (gOf_sv (σ' := σW1W1) (j := 61) rfl).symm
    · rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64 (add64 (.var 62) (.lit 1)) (.lit 8))) rfl, ev_add,
        ev_mulLit v621, f 22 (by decide), show (l + cc + 1) * 8 = 8 * (l + (cc + 1)) by omega]
      rfl
  · -- the copy done, no left part: the equal partition
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 32) (.var 32)) (.lit 0)).eval E = true := hc.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 23) (add64 (.var 62) (.lit 1))).eval E) = false := hc.2.1
    rw [cL] at h1; rw [cX] at h3'
    have hl0 : l = 0 := by simpa using h1
    have hMc : n = l + cc + 1 := by simpa using h3'
    have hP' := hround hm wrW1.2.1 revW1.2.1
    rw [show cc + 1 = R by omega] at hP'
    exact .done _ (.inr (.inl ⟨_, done_eq0 hpre hS hA frameCut_w1 hm hpc okW1Eq0 hP' hl0⟩))
  · -- `n < l`: refuted
    have h : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = true := hc.1
    rw [cU] at h
    exact absurd (of_decide_eq_true h) (by omega)
  · -- the copy done: the recursion on the right part
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 32) (.var 32)) (.lit 0)).eval E = false := hc.2.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 23) (add64 (.var 62) (.lit 1))).eval E) = false := hc.2.2.1
    rw [cL] at h1; rw [cX] at h3'
    have hl0 : l ≠ 0 := by simpa using h1
    have hMc : n = l + cc + 1 := by simpa using h3'
    have hP' := hround hm wrW1.2.2.2 revW1.2.2.2
    rw [show cc + 1 = R by omega] at hP'
    exact Eventually.mono (fin_rec hpre hS hSr hqs hN hA frameCut_w1 rfl (by decide) hm recCall.2.2 hpc
      okW1Rq rfl (by decide) (by decide) (by decide) (by decide) hP' (by omega)) fun _ h => .inr h

/-! ## The loops -/

/-- **The copy by one word** runs to the copy's end. -/
theorem w1_loop (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {Sr N : Nat} (hSr : Sr + 128 ≤ S) (hqs : QuicksortLeS Stp rt Sr (L - 1) N) (hN : xs.length ≤ N)
    {ℓ pp : Nat} {A cur B : List Nat} :
    ∀ d cc, (cur.filter fun x => !qP sizes cur pp x).length - cc = d → ∀ {g : Nat → BitVec 64}
      {st : MachineState}, At2 k m0 128 (Out σ S m0) (Hv m0) w1
        (Pq rt σ S m0 w1 (PW1 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp cc)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (CopyDone Stp k rt σ S L m0 sizes xs e c sp ℓ pp A cur B) st := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro cc hd g st hA
    have hcb := hA.p.2.2.2.2.2.2.2.2.2
    refine Eventually.bind (w1_step hp hS hpre hSr hqs hN hA) fun st' h => ?_
    rcases h with ⟨g', hA'⟩ | h
    · exact ih _ (by omega) (cc + 1) rfl hA'
    · exact .done _ h

/-- **The copy by four words** runs to the copy's end. -/
theorem w4_loop (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {Sr N : Nat} (hSr : Sr + 128 ≤ S) (hqs : QuicksortLeS Stp rt Sr (L - 1) N) (hN : xs.length ≤ N)
    {ℓ pp : Nat} {A cur B : List Nat} :
    ∀ d cc, (cur.filter fun x => !qP sizes cur pp x).length - cc = d → ∀ {g : Nat → BitVec 64}
      {st : MachineState}, At2 k m0 128 (Out σ S m0) (Hv m0) w4
        (Pq rt σ S m0 w4 (PW4 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp cc)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (CopyDone Stp k rt σ S L m0 sizes xs e c sp ℓ pp A cur B) st := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro cc hd g st hA
    have hcb := hA.p.2.2.2.2.2.2.2.2.2.2.2.2
    have hM : 4 * ((cur.filter fun x => !qP sizes cur pp x).length / 4) ≤
        (cur.filter fun x => !qP sizes cur pp x).length := Nat.mul_div_le _ _
    refine Eventually.bind (w4_step hp hS hpre hSr hqs hN hA) fun st' h => ?_
    rcases h with ⟨g', hA'⟩ | ⟨g', hA'⟩ | h
    · exact ih _ (by omega) (cc + 4) rfl hA'
    · exact w1_loop hp hS hpre hSr hqs hN _ (cc + 4) rfl hA'
    · exact .done _ h

/-- **The copy by sixteen words** runs to the copy's end. -/
theorem w16_loop (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {Sr N : Nat} (hSr : Sr + 128 ≤ S) (hqs : QuicksortLeS Stp rt Sr (L - 1) N) (hN : xs.length ≤ N)
    {ℓ pp : Nat} {A cur B : List Nat} :
    ∀ d cc, (cur.filter fun x => !qP sizes cur pp x).length - cc = d → ∀ {g : Nat → BitVec 64}
      {st : MachineState}, At2 k m0 128 (Out σ S m0) (Hv m0) w16
        (Pq rt σ S m0 w16 (PW16 (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp cc)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (CopyDone Stp k rt σ S L m0 sizes xs e c sp ℓ pp A cur B) st := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro cc hd g st hA
    have hcb := hA.p.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hM : 16 * ((cur.filter fun x => !qP sizes cur pp x).length / 16) ≤
        (cur.filter fun x => !qP sizes cur pp x).length := Nat.mul_div_le _ _
    refine Eventually.bind (w16_step hp hS hpre hSr hqs hN hA) fun st' h => ?_
    rcases h with ⟨g', hA'⟩ | ⟨g', hA'⟩ | ⟨g', hA'⟩ | h
    · exact ih _ (by omega) (cc + 16) rfl hA'
    · exact w4_loop hp hS hpre hSr hqs hN _ (cc + 16) rfl hA'
    · exact w1_loop hp hS hpre hSr hqs hN _ (cc + 16) rfl hA'
    · exact .done _ h

/-- **After the first partition's left part's copy** (`cp1`): the right part's copy runs to its end. -/
theorem cp1_done (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {Sr N : Nat} (hSr : Sr + 128 ≤ S) (hqs : QuicksortLeS Stp rt Sr (L - 1) N) (hN : xs.length ≤ N)
    {ℓ pp : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) cp1
      (Pq rt σ S m0 cp1 (PCP1 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (CopyDone Stp k rt σ S L m0 sizes xs e c sp ℓ pp A cur B) st := by
  refine Eventually.bind (cp1_step (Stp := Stp) hp hS hpre hA) fun st' h => ?_
  rcases h with ⟨g', hA'⟩ | ⟨g', hA'⟩ | ⟨g', hA'⟩ | h
  · exact w16_loop hp hS hpre hSr hqs hN _ 0 rfl hA'
  · exact w4_loop hp hS hpre hSr hqs hN _ 0 rfl hA'
  · exact w1_loop hp hS hpre hSr hqs hN _ 0 rfl hA'
  · exact .done _ (.inr (.inr h))

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
