module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Loop
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.WalksR
public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.Arith

/-!
# `drift::sort`: from `c1` to the loop

`c1_step`: the division of `len + 2^62 - 1` by `len` (`merge_tree_scale_factor`). The dividend is
at least `2^62`, so the code takes `divq` (directive 20); `divl`'s path is refuted. Before the walk
the cut's ghosts 21 and 22 are set to the quotient and the remainder (`At2.update`); the walk goes on
from the state `step_div` leaves to `hd` with an empty stack, the scan at `0` and the good run's
length (`mgBig` from `4097` words, else `mgSmall`) between `1` and the scratch's length (`mgBig_val`,
`mgSmall_val`). The empty slice's path to the push is refuted by `0 < len`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Commit.X64.Absorb (div64_apply shr_or_eq_zero ofNat_ne shr_apply_toNat)
open ProverAsm.Commit.X64 (bsr_toNat ult_toNat eq_toNat)
open ScratchSort (Hv)

set_option Elab.async false

@[expose] public section

theorem frameCut_hd : FrameCut hd := ⟨rfl, fun q hq => by simpa [hd, mcut] using hq⟩

/-! ## The arithmetic -/


theorem add_ofNat {a b : Nat} : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
    BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

theorem shr_ofNat {a s : Nat} (ha : a < 2 ^ 64) (hs : s < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (a / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [shr_apply_toNat _ hs, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem shS_lit : ∀ L < 64, BinOp.apply .sub .W32 (BitVec.ofNat 64 L)
    (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 L)) (BitVec.ofNat 64 1)) =
      BitVec.ofNat 64 (L - L / 2) := by
  decide +kernel

theorem shl1_lit : ∀ s < 64, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 s) =
    BitVec.ofNat 64 (2 ^ s) := by
  decide +kernel

section
variable [Kraken.Labels] {E : Env}

theorem mgSmall_val {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (mgSmall.eval E).toNat = min (n - n / 2) 64 := by
  have hh : halfUp.eval E = BitVec.ofNat 64 (n - n / 2) := by
    show BinOp.apply .sub .W64 (E.vars 4) (BinOp.apply .shr .W64 (E.vars 4) (BitVec.ofNat 64 1)) = _
    rw [h4, shr_ofNat hn (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [ProverAsm.Commit.X64.sub_toNat (by simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  show (if CmpOp.apply .ult .W64 (halfUp.eval E) (BitVec.ofNat 64 64) = true then halfUp.eval E
    else BitVec.ofNat 64 64).toNat = _
  rw [hh, ult_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n - n / 2 < 2 ^ 64 by omega)]
  by_cases h : n - n / 2 < 64
  · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_ofNat]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]; omega

theorem mgBig_val {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 63) (h4097 : 4097 ≤ n) :
    1 ≤ (mgBig.eval E).toNat ∧ (mgBig.eval E).toNat ≤ n / 2 := by
  have hor1 : n ||| 1 < 2 ^ 64 := Nat.or_lt_two_pow (by omega) (by decide)
  have hor : BinOp.apply .or .W64 (E.vars 4) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n ||| 1) := by
    rw [h4]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_or, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt hor1]
  have horn : n ≤ n ||| 1 := Nat.left_le_or
  have hor2 : n ||| 1 ≤ n + 1 := Nat.or_le_add
  have h0 : n ||| 1 ≠ 0 := by omega
  generalize hL : Nat.log2 (n ||| 1) = L
  have hL12 : 12 ≤ L := by rw [← hL, Nat.le_log2 h0]; omega
  have hL64 : L < 64 := by rw [← hL, Nat.log2_lt h0]; exact hor1
  have hpL : 2 ^ L ≤ n + 1 := by rw [← hL]; exact Nat.le_trans (Nat.log2_self_le h0) hor2
  have hlg : lgS.eval E = BitVec.ofNat 64 L := by
    have hne : BitVec.ofNat 64 (n ||| 1) ≠ 0 := fun h => h0 (by
      have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hor1] at this)
    show (if CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.vars 4) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)
      = true then _ else _) = _
    rw [hor, eq_toNat]
    have hf : decide ((BitVec.ofNat 64 (n ||| 1)).toNat = (BitVec.ofNat 64 0).toNat) = false := by
      simp
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .bsr .W64 (BinOp.apply .or .W64 (E.vars 4) (BitVec.ofNat 64 1))).toNat = _
    rw [hor, bsr_toNat hne, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hor1, hL,
      Nat.mod_eq_of_lt (by omega)]
  generalize hs : L - L / 2 = s
  have hs6 : 6 ≤ s := by omega
  have hs64 : s < 64 := by omega
  have hsh : shS.eval E = BitVec.ofNat 64 s := by
    show BinOp.apply .sub .W32 (lgS.eval E) (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (lgS.eval E))
      (BitVec.ofNat 64 1)) = _
    rw [hlg, shS_lit L hL64, hs]
  have ha : 64 * 2 ^ s ≤ n + 1 := by
    have : 2 ^ 6 * 2 ^ s ≤ 2 ^ L := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hb : 64 * (n / 2 ^ s) ≤ n := by
    have h1 : n / 2 ^ s ≤ n / 64 :=
      Nat.div_le_div_left (by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hs6) (by decide)
    omega
  have h64 : 64 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hs6
  have hval : mgBig.eval E = BitVec.ofNat 64 ((2 ^ s + n / 2 ^ s) / 2) := by
    show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (shS.eval E))
      (BinOp.apply .shr .W64 (E.vars 4) (shS.eval E))) (BitVec.ofNat 64 1) = _
    rw [hsh, shl1_lit s hs64, h4, shr_ofNat (by omega) hs64, add_ofNat, shr_ofNat (by omega) (by decide), Nat.pow_one]
  rw [hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor <;> omega

end

/-! ## The division and the walk to `hd` -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- `merge_tree_scale_factor`'s dividend, `len + 2^62 - 1`. -/
abbrev scaleN (n : Nat) : Nat := n + 4611686018427387903

/-- **From `c1` to `hd`**: the division, then the loop's first run, the stack empty. -/
theorem c1_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) c1 (Pq rt σ S m0 c1 (P1 m0 xs c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 816 (Out σ S m0) (Hv m0) hd (Pq rt σ S m0 hd (PHd m0 sizes xs eager c)) g st (rtRel σ.own)) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, hn, -, -, -, hk, -, -, -, -, -, hend, h0⟩ := id hpre
  obtain ⟨-, -, -, -, hclo, hv⟩ := hA.p
  have hn61 : xs.length < 2 ^ 61 := by omega
  have hsc : scaleN xs.length < 2 ^ 64 := by unfold scaleN; omega
  have e4 : g 4 = BitVec.ofNat 64 xs.length := by
    rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]
    apply BitVec.eq_of_toNat_eq
    rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hQ : ∀ {g : Nat → BitVec 64} {j : Nat} {x : BitVec 64}, 21 ≤ j → P1 m0 xs c g st.data →
      P1 m0 xs c (setG g j x) st.data := fun hj h => ⟨h.1.setG hj, h.2⟩
  have hA1 := At2.update (At2.update hA (j := 21) (x := BitVec.ofNat 64 (scaleN xs.length / xs.length))
    (by decide) (by decide) c1_free.1 (fun _ => Iff.rfl) (pq_setG (by decide) (hQ (by decide)) hA.p))
    (j := 22) (x := BitVec.ofNat 64 (scaleN xs.length % xs.length)) (by decide) (by decide) c1_free.2
    (fun _ => Iff.rfl)
    (pq_setG (by decide) (hQ (by decide)) (pq_setG (by decide) (hQ (by decide)) hA.p))
  generalize hg1 : setG (setG g 21 (BitVec.ofNat 64 (scaleN xs.length / xs.length))) 22
    (BitVec.ofNat 64 (scaleN xs.length % xs.length)) = g1 at hA1
  have e : ∀ j, j ≠ 21 → j ≠ 22 → g1 j = g j := fun j h21 h22 => by
    rw [← hg1, setG_ne h22, setG_ne h21]
  have e21 : g1 21 = BitVec.ofNat 64 (scaleN xs.length / xs.length) := by
    rw [← hg1, setG_ne (by decide), setG_eq]
  have e22 : g1 22 = BitVec.ofNat 64 (scaleN xs.length % xs.length) := by rw [← hg1, setG_eq]
  have e4' : g1 4 = BitVec.ofNat 64 xs.length := (e 4 (by decide) (by decide)).trans e4
  have hclo1 : Clo m0 c g1 := by rw [← hg1]; exact (hclo.setG (by decide)).setG (by decide)
  -- The edge to `hd`, the good run's length `mg`.
  have hnext : ∀ {Sy : SState} {s : MachineState} (mg : Sym), Match (c1.envAt k g1 st.data) Sy s.data →
      s.pc = Host.addrOf (k + hd.i) → edgeOkF 18 (σHd0 mg) c1 hd 4 Sy (writable c1) = true →
      MgOk m0 (gOf (σHd0 mg) (c1.envAt k g1 st.data)) →
      At2 k m0 816 (Out σ S m0) (Hv m0) hd (Pq rt σ S m0 hd (PHd m0 sizes xs eager c))
        (gOf (σHd0 mg) (c1.envAt k g1 st.data)) s (rtRel σ.own) := by
    intro Sy s mg hm hpc hok hmg
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF hok
    have e17 : g1 17 = rspOf m0 - BitVec.ofNat 64 816 := ScratchSort.base17 hA1
    have hclo' : Clo m0 c (gOf (σHd0 mg) (c1.envAt k g1 st.data)) := hclo1
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := hd) (g := gOf (σHd0 mg) (c1.envAt k g1 st.data)) rfl
      (by decide) rfl e17 hclo'
    have hk' := ScratchSort.keeps_leaf hb hS hA1 frameCut_c1 (fun r hr => by cases hr) hm hww
    have hv' := ScratchSort.v_leaf hb hS hA1 frameCut_c1 rfl hm hww rfl hv
    refine ScratchSort.next_at hb hS hA1 frameCut_c1 frameCut_hd (by decide) hm hpc hok hreg hba
      (clos_al hpre rfl hclo' hk' (hA1.fixed.regs .r9)) (fun q hq => by cases hq)
      ⟨hclo', hmg, [], xs, [], [], ⟨by rw [List.nil_append]; exact hv', List.Perm.refl _, ?_, rfl,
        stackAt_nil _ _, depthsOk_nil⟩, rfl, ?_, h0, rfl⟩
    · show RunsAt sizes (reg m0 .rcx).toNat eager [1] []
      exact runsAt_one.mpr ⟨rfl, fun _ => List.Pairwise.nil, fun h => absurd h (by decide)⟩
    · show (g1 4).toNat = xs.length
      rw [e4', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hE4 : (c1.envAt k g1 st.data).vars 4 = BitVec.ofNat 64 xs.length := e4'
  refine At2.walk hp hA1 (cuts := cuts) (jt := jumpTable code) wC1 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => absurd hc.1 ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- `divl`: the dividend is at least `2^62`
    show ¬(CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
      (BinOp.apply .add .W64 (g1 4) (BitVec.ofNat 64 4611686018427387903)) (g1 4)) (BitVec.ofNat 64 32))
      (BitVec.ofNat 64 0) = true)
    rw [e4', add_ofNat, shr_or_eq_zero (by omega) (by omega)]
    simp only [decide_eq_true_eq, not_and, Nat.not_lt]
    omega
  -- `divq`
  obtain ⟨d, pc⟩ := s
  change pc = Host.addrOf (k + 20) at hpc
  subst hpc
  obtain ⟨r1, r2, r3⟩ := wC1_div
  have hrax : d.regs.get64 .rax = BitVec.ofNat 64 (scaleN xs.length) := by
    rw [hm.regs .rax _ r1]
    show BinOp.apply .add .W64 (g1 4) (BitVec.ofNat 64 4611686018427387903) = _
    rw [e4', add_ofNat]
  have hrdx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx _ r2
  have hrsi : d.regs.get64 .rsi = BitVec.ofNat 64 xs.length := (hm.regs .rsi _ r3).trans e4'
  obtain ⟨hq, hr⟩ := div64_apply (scaleN xs.length) xs.length hsc (by omega)
  refine Eventually.bind (step_div (Or.inr rfl) (r := .rsi) (i := 21) (j := 22) (placed_infix hp code20) hm
    (by rw [hrdx]; rfl) (by rw [hrsi]; exact ofNat_ne (by omega) h0)
    (by show g1 21 = _; rw [hrax, hrsi, hq]; exact e21) (by show g1 22 = _; rw [hrax, hrsi, hr]; exact e22))
    fun s' ⟨hps, hms⟩ => ?_
  have hempty : ∀ {b : Bool}, (CmpOp.apply .ult .W64 (g1 4) (BitVec.ofNat 64 0) ||
      CmpOp.apply .eq .W64 (g1 4) (BitVec.ofNat 64 0)) = b → b = false := fun h => by
    rw [← h, e4', ult_toNat, eq_toNat]
    simp only [BitVec.toNat_ofNat, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  refine walk_then hp wD64 hA1.wf ⟨trivial, trivial, trivial, trivial, trivial⟩ (by rw [hps]) hms
    ⟨fun _ ⟨_, hc', _⟩ => absurd (hempty hc'.1) (by decide),
      fun s'' ⟨hm', hc', hpc'⟩ => .done _ ⟨_, hnext mgBig hm' hpc' okD64Hd ?_⟩,
      fun _ ⟨_, hc', _⟩ => absurd (hempty hc'.1) (by decide),
      fun s'' ⟨hm', hc', hpc'⟩ => .done _ ⟨_, hnext mgSmall hm' hpc' okD64Hd2 ?_⟩, trivial⟩
  · have hbig : (!(CmpOp.apply .ult .W64 (g1 4) (BitVec.ofNat 64 4097))) = true := hc'.2.1
    rw [e4', ult_toNat] at hbig
    simp only [BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not] at hbig
    obtain ⟨h1, h2⟩ := mgBig_val hE4 (by omega) (by omega)
    show 1 ≤ (mgBig.eval _).toNat ∧ (mgBig.eval _).toNat ≤ _
    exact ⟨h1, by omega⟩
  · have h := mgSmall_val hE4 (by omega)
    show 1 ≤ (mgSmall.eval _).toNat ∧ (mgSmall.eval _).toNat ≤ _
    rw [h]
    omega

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
