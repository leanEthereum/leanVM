module

public import ProverAsm.Bus.X64.Rms.Search
public import ProverAsm.Bus.X64.Rms.RunsModel
public import ProverAsm.Bus.X64.Rms.Flags
public import ProverAsm.Bus.X64.Rms.Runs
public import ProverAsm.Bus.X64.FoldWindow.Iter

/-!
# `round_message_scalar`'s window: the runs' loop

From `n63` on every cut of the loops knows the words the setup stored (`LB`: the rows' `Vec`, the
runs' end, the window's end, `hi`'s and `lo`'s buffers and lengths, the low bits and their mask).

The runs' iterator (`ItR`) is `Peekable` over the runs not skipped: at run `j` of the runs (those
before it passed), the cursor (RBX) at run `j` when nothing is peeked, past it when run `j` (or none,
the runs done) is peeked. At the runs' head (`r103`, `QR`): the position (RDX) below the window's end,
the runs from `j` past it, the window's message the totals `T` plus the open runs' sums from there
(`openSum`).
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (lab flag flag_lit Ahead ahead_init ahead_get pp_endsL)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 shr1 shl4 eq64 ult64)
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

@[expose] public section

/-- A pair's quartic summand, weighted by `w`. -/
def termR (values : Array E) (pair : Nat) (w : E) : Msg :=
  quarticSummand (LayerState.lines values pair fun c ↦ values.getD (8 * pair + 4 + c) 0) w

/-- A run's message: `eq`'s sum of its pairs' quartic summands. -/
def fR (eq : SplitEq) (values : Array E) (run : Nat × Nat) : Msg := eq.sum run (termR values)

/-- The loops' words, as the setup stored them. -/
structure LB (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (m0 : MachineData)
    (g : Nat → BitVec 64) : Prop where
  rows : g 19 = vA m0
  fin : g 30 = pA m0 + BitVec.ofNat 64 (16 * identity.length)
  hi : (g 35).toNat = hi R fullPairs index
  hiN : (g 31).toNat = eq.hi.size
  loN : (g 32).toNat = eq.lo.size
  hiP : g 40 = hiA m0
  loP : g 46 = loA m0
  bits : (g 41).toNat = eq.loBits
  mask : g 47 = BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (g 41)

/-- **The runs' iterator** at run `j`, its peek flag `pk`: nothing peeked, the cursor at run `j`;
peeked, the cursor past run `j` and the peeked run `j`'s address, or none once the runs are done. -/
def ItR (identity : List (Nat × Nat)) (m0 : MachineData) (cur : BitVec 64) (pk : Nat) (pkd : BitVec 64)
    (j : Nat) : Prop :=
  j ≤ identity.length ∧ pk < 2 ∧ (pk = 0 → cur = pA m0 + BitVec.ofNat 64 (16 * j)) ∧
    (pk = 1 → cur = pA m0 + BitVec.ofNat 64 (16 * min (j + 1) identity.length) ∧
      pkd = if j < identity.length then pA m0 + BitVec.ofNat 64 (16 * j) else 0#64)

/-- The runs from `j`, each ending at or after `pos`. -/
def PastJ (identity : List (Nat × Nat)) (pos j : Nat) : Prop := ∀ r ∈ identity.drop j, pos ≤ r.2

/-- **The runs' head**: the loops' words, the position below the window's end, the iterator at run
`j`, the runs from `j` past the position, the message the totals plus the open runs' sums from it. -/
def QR (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LB R fullPairs index identity eq m0 g ∧ (g 102).toNat < hi R fullPairs index ∧
    ∃ T, ItR identity m0 (g 100) (flag (g 101) % 2) (g 103) j ∧ PastJ identity (g 102).toNat j ∧
      rmsWindow R fullPairs identity eq values index =
        add4 T (openSum (hi R fullPairs index) (fR eq values) (g 102).toNat (identity.drop j)) ∧ QF T g d

end

public section

theorem rmsWindow_fR (R fullPairs : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (index : Nat) :
    rmsWindow R fullPairs identity eq values index =
      openSum (hi R fullPairs index) (fR eq values) (lo R index)
        (identity.drop (skipN identity R index)) := by
  rw [rmsWindow_openSum, skipN, pp_endsL]
  rfl

/-- The runs not skipped end after the window's start. -/
theorem pastJ_skip {identity : List (Nat × Nat)} (hs : Sorted identity) (s : Nat) :
    PastJ identity s (pp (ProverAsm.Bus.X64.FoldWindow.endsL identity) s) := by
  rw [pp_endsL]
  have ha := ahead_init s identity
  intro r hr
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr
  rw [List.getElem_drop] at e
  subst e
  have hi' := hi
  simp only [List.length_drop] at hi'
  have := ahead_get hs ha (j := (List.takeWhile (fun r => decide (r.2 ≤ s)) identity).length + i) (by omega)
    (by omega)
  omega

section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

theorem w_hiN (hI : Inp S R fullPairs identity eq values index m0) :
    word m0.dmem (off (eA m0) 40) = BitVec.ofNat 64 eq.hi.size := by
  obtain ⟨⟨cap, -, -, h16, -⟩, -⟩ := hI.hiV
  have := ProverAsm.Bus.X64.word_of_usizeAt h16
  rw [off, off, addr_add] at this
  simpa using this

theorem w_loN (hI : Inp S R fullPairs identity eq values index m0) :
    word m0.dmem (off (eA m0) 16) = BitVec.ofNat 64 eq.lo.size := by
  obtain ⟨⟨cap, -, -, h16, -⟩, -⟩ := hI.loV
  simpa using ProverAsm.Bus.X64.word_of_usizeAt h16

theorem w_bits (hI : Inp S R fullPairs identity eq values index m0) :
    word m0.dmem (off (off (eA m0) 72) 0) = BitVec.ofNat 64 eq.loBits := by
  have := ProverAsm.Bus.X64.word_of_usizeAt hI.loBits
  simpa [off] using this

omit [Host] in
theorem w_rows : word m0.dmem (off (wA m0) 0) = vA m0 := by
  simp only [off, BitVec.add_zero]; rfl

omit [Host] in
/-- The low bits masked: themselves. -/
theorem lbS_val {x : BitVec 64} {b : Nat} (hx : x = BitVec.ofNat 64 b) (hb : b < 64) :
    (BinOp.apply .and .W32 x (BitVec.ofNat 64 63)).toNat = b := by
  subst hx
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, Width.bits, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **From the `SplitEq`'s words to the runs' head.** -/
theorem n63_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtR k S m0 n63 (Q63 identity R fullPairs index m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g' j, AtR k S m0 r103 (QR R fullPairs index identity eq values m0 j) g' st') st := by
  obtain ⟨g25, g26, hlh, g55, g30, g56, g57, g58⟩ := hA.p.2
  have hl := len_le hI
  refine At2.walk hp hA (cuts := [r103.i]) (jt := jt) w63 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hσ := σ_63_103
  have hok := e63_103
  have hf := fixed_next (env := n63.envAt k g st.data) hA.fixed rfl (edge_low hok)
  have b4 : (n63.envAt k g st.data).base 4 = wA m0 := by rw [base_of (j := 56) (n := 8) rfl, g56]
  have b5 : (n63.envAt k g st.data).base 5 = eA m0 := by rw [base_of (j := 57) (n := 48) rfl, g57]
  have b6 : (n63.envAt k g st.data).base 6 = off (eA m0) 72 := by rw [base_of (j := 58) (n := 8) rfl, g58]
  have l4 : (n63.envAt k g st.data).load 4 0 8 = vA m0 := by
    rw [ld hI hS hA (o := (wA m0, 8)) (by simp [objs]) (t := 0) (by simp) (by rw [b4]), w_rows]
  have l5 : ∀ t, t + 8 ≤ 48 → (n63.envAt k g st.data).load 5 t 8 = word m0.dmem (off (eA m0) t) := fun t ht =>
    ld hI hS hA (o := (eA m0, 48)) (by simp [objs]) ht (by rw [b5])
  have l6 : (n63.envAt k g st.data).load 6 0 8 = BitVec.ofNat 64 eq.loBits := by
    rw [ld hI hS hA (o := (off (eA m0) 72, 8)) (by simp [objs]) (t := 0) (by simp) (by rw [b6]), w_bits hI]
  have v41 : (lbS.eval (n63.envAt k g st.data)).toNat = eq.loBits := lbS_val l6 hI.bits
  have kv : ∀ (j : Nat) (T : Sym), (σE w63.S0 r103 4 20).lookup j = some T →
      gOf (σE w63.S0 r103 4 20) (n63.envAt k g st.data) j = T.eval (n63.envAt k g st.data) := fun j T h => gOf_some h
  have hdrop : r103.rs.drop 4 = [(19, 24)] := rfl
  have g19 : gOf (σE w63.S0 r103 4 20) (n63.envAt k g st.data) 19 = vA m0 := by
    rw [kv 19 _ (by rw [hσ]; rfl)]; exact l4
  have g102 : (gOf (σE w63.S0 r103 4 20) (n63.envAt k g st.data) 102).toNat = lo R index := by
    rw [kv 102 _ (by rw [hσ]; rfl)]; exact g25
  refine .done _ ⟨_, skipN identity R index, rstep (B := r103) hI hS hA rfl rfl
    (fun q hq => by simpa [n63, mkS, dirtyB] using hq)
    (List.mem_singleton_self _) rfl rfl rfl hm hpc hok
    (fresh_obj hI hS (hA.kept.trans (hm.kept_ro hA.wf)) hf rfl rfl (by decide) (by decide) rfl (by
      rw [hdrop]; intro q hq; simp only [List.mem_singleton] at hq; subst hq
      exact ⟨by rw [g19]; exact hI.obj (vA m0, 24) (by simp [objs]), by decide⟩))
    (fun q hq => by cases hq) ⟨⟨g19, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [g102]; exact hlh, ?_⟩⟩
  · rw [kv 30 _ (by rw [hσ]; rfl)]; exact g30
  · rw [kv 35 _ (by rw [hσ]; rfl)]; exact g26
  · rw [kv 31 _ (by rw [hσ]; rfl)]; show ((n63.envAt k g st.data).load 5 40 8).toNat = _
    obtain ⟨⟨cap, -, -, -, hle, hcap, -⟩, -⟩ := hI.hiV
    rw [l5 40 (by decide), w_hiN hI, toNat_ofNat_lt (by simp at hle; omega)]
  · rw [kv 32 _ (by rw [hσ]; rfl)]; show ((n63.envAt k g st.data).load 5 16 8).toNat = _
    obtain ⟨⟨cap, -, -, -, hle, hcap, -⟩, -⟩ := hI.loV
    rw [l5 16 (by decide), w_loN hI, toNat_ofNat_lt (by simp at hle; omega)]
  · rw [kv 40 _ (by rw [hσ]; rfl)]; exact l5 32 (by decide)
  · rw [kv 46 _ (by rw [hσ]; rfl)]; exact l5 8 (by decide)
  · rw [kv 41 _ (by rw [hσ]; rfl)]; exact v41
  · rw [kv 47 _ (by rw [hσ]; rfl), kv 41 _ (by rw [hσ]; rfl)]; rfl
  · refine ⟨0, ⟨?_, ?_, fun _ => ?_, fun h => ?_⟩, ?_, ?_, ?_⟩
    · have hlE : (ProverAsm.Bus.X64.FoldWindow.endsL identity).length = identity.length := by
        simp [ProverAsm.Bus.X64.FoldWindow.endsL]
      show pp _ _ ≤ _
      rw [← hlE]; exact pp_le _ _
    · rw [kv 101 _ (by rw [hσ]; rfl)]; show flag (BitVec.ofNat 64 0) % 2 < 2; rw [flag_lit (by decide)]; decide
    · rw [kv 100 _ (by rw [hσ]; rfl)]; exact g55
    · rw [kv 101 _ (by rw [hσ]; rfl)] at h; change flag (BitVec.ofNat 64 0) % 2 = 1 at h
      rw [flag_lit (by decide)] at h; exact absurd h (by decide)
    · rw [g102]; exact pastJ_skip hI.sorted _
    · rw [g102, rmsWindow_fR, add4_eq, zero_add]
    · refine QF_zero _ _ fun j h1 h2 => ?_
      obtain ⟨t, rfl⟩ : ∃ t, j = 120 + t := ⟨j - 120, by omega⟩
      have ht : t < 12 := by omega
      have hk : (σE w63.S0 r103 4 20).lookup (120 + t) = some (.lit 0) := by
        rw [hσ]
        match t, ht with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
      rw [kv _ _ hk]
      rfl

end

end

end ProverAsm.Bus.X64.Rms
