module

public import ProverX64V3Clmul.Shim.DecodeHint.Arms1
import ProverAsm.Heavy
public import ProverX64V3Clmul.Shim.DecodeHint.Arms2
public import ProverX64V3Clmul.Shim.DecodeHint.Arms4
public import ProverX64V3Clmul.Shim.DecodeHint.Arms3.Arm12
public import ProverX64V3Clmul.Shim.DecodeHint.Arms3.Arm13
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`'s entry and its jump on the kind

The entry's walk: a kind above `15` returns `BAD_INPUT`; else `disp` (RAX the kind, ghost `28`).
`disp`'s walk is one leaf, the jump through `.LJTI18_0` (`relJt_jump`) to the kind's arm, at
`arm i` with nothing allocated (`ArmP`). `disp_final` runs each kind's arm to `Done`, given the
arms that call out (`ArmFin`: `AllocArm`, the name arms).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start (DecodeHintPre)
open ProverX64V3Clmul.Shim (decodeHintJt)
open ProverX64V3Clmul.Shim.Callees (NoH RtAt)
open ProverAsm.Model.Shim (Consumes badInput)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wDisp := run code (jumpTable code) cuts disp.i disp.S

/-- The ghosts at `disp` from the entry: the kind, XMM0's lanes. -/
def σE : List (Nat × Sym) :=
  (28, .load 3 8 8) :: (List.range 8).map fun i ↦ (30 + i, .vreg .mm0 i)

/-- **At `disp`**: DF clear, the runtime at the entry's `σ0` and the hole as there, ghost `28` the kind. -/
def DispP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ RtH rt σ0 m0 σ0 d ∧ (g 28).toNat = w m0 1

/-- **An arm from its block to `Done`**: arm `i` of kind `j`. -/
def ArmFin [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (names : List String) (arms : List Nat)
    (m0 : MachineData) (k i j : Nat) : Prop :=
  ∀ (g : Nat → BitVec 64) (st : MachineState), w m0 1 = j →
    At2 k m0 frameSize (OutD σ0 S m0) NoH (arm i) (ArmP rt σ0 m0) g st (rtRel σ0.own) →
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st

end

public section

/-! ## The kinds -/

/-- A kind above `15` is no hint. -/
theorem armPart_big {rec : List Nat} {names : List String} {arms : List Nat}
    (h : 15 < rec.getD 1 0) : armPart rec names arms = ProverAsm.Model.Shim.fail badInput := by
  unfold armPart
  generalize rec.getD 1 0 = t at h ⊢
  obtain _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t := t
  all_goals first | omega | rfl

/-- `.LJTI18_0`'s targets are the arms' labels. -/
theorem jt0_code : ∀ t < 16, ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.code[armAt.getD t 0]? = some (.label (decodeHintJt.getD t "")) := by
  decide +kernel

/-- A fact of each of the sixteen kinds. -/
private theorem lt16_cases {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12)
    (h13 : P 13) (h14 : P 14) (h15 : P 15) : ∀ t < 16, P t
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5 | 6, _ => h6
  | 7, _ => h7 | 8, _ => h8 | 9, _ => h9 | 10, _ => h10 | 11, _ => h11 | 12, _ => h12
  | 13, _ => h13 | 14, _ => h14 | 15, _ => h15 | _ + 16, h => absurd h (by omega)

/-- An alignment fact of a region from its base's alignment to `16`. -/
theorem align16 [Kraken.Labels] {env : Env} {r : Nat} (h : (env.base r).toNat % 16 = 0) :
    ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat,
    BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceSub]
  rw [Nat.mod_eq_of_lt (show 15 < 2 ^ 64 by decide), show (15 : Nat) = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simpa [BitVec.ofInt, Int.toNat] using h

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat}

/-- **Every kind's arm to `Done`**, given the arms that call out. -/
theorem arms_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (h4 : ArmFin rt S σ0 names arms m0 k 50 4) (h6 : ArmFin rt S σ0 names arms m0 k 337 6)
    (h7 : ArmFin rt S σ0 names arms m0 k 208 7) (h15 : ArmFin rt S σ0 names arms m0 k 175 15) :
    ∀ j < 16, ArmFin rt S σ0 names arms m0 k (armAt.getD j 0) j :=
  lt16_cases
    (fun _ _ hK hA ↦ arm0_final hp hpre hS hfree hSf hK hA)
    (fun _ _ hK hA ↦ arm1_final hp hpre hS hfree hSf hK hA)
    (fun _ _ hK hA ↦ arm2_final hp hpre hS hfree hSf hK hA)
    (fun _ _ hK hA ↦ arm3_final hp hpre hS hfree hSf hK hA) h4
    (fun _ _ hK hA ↦ arm5_final hp hpre hS hfree hSf hK hA) h6 h7
    (fun _ _ hK hA ↦ arm8_final hp hpre hS hfree hSf hK hA)
    (fun _ _ hK hA ↦ arm9_final hp hpre hS hfree hSf hK hA)
    (fun _ _ hK hA ↦ arm10_final hp hpre hS hfree hSf hK hA)
    (fun _ _ hK hA ↦ arm11_final hp hpre hS hK hA)
    (fun _ _ hK hA ↦ arm12_final hp hpre hS hfree hSf hK hA)
    (fun _ _ hK hA ↦ arm13_final hp hpre hS hfree hSf hK hA)
    (fun _ _ hK hA ↦ arm14_final hp hpre hS hfree hSf hK hA) h15

/-! ## The jump on the kind -/

omit [Host] in
/-- `disp`'s kind bound: ghost `28` below `16`. -/
theorem disp_bound [Kraken.Labels] {e : Env} {Sy : SState} {d : MachineData} (hm : Match e Sy d)
    (hb : (Sym.var 28, 16) ∈ Sy.bounds) : (e.vars 28).toNat < 16 :=
  hm.bounds _ _ hb

/-- **The edge to the kind's arm**, its checks for every kind (on literals, at the caller). -/
theorem disp_next {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH disp (DispP rt σ0 m0) g st (rtRel σ0.own))
    (hm : Match (disp.envAt k g st.data) Sy st'.data)
    (htgt : st'.pc = Host.addrOf (k + armAt.getD (w m0 1) 0)) (hj : w m0 1 < 16)
    (hbd : ∀ t, ∀ q ∈ (arm (armAt.getD t 0)).bounds,
      (q.1.eval ((arm (armAt.getD t 0)).envAt k (gOf [] (disp.envAt k g st.data)) st'.data)).toNat <
        q.2)
    (hP : ArmP rt σ0 m0 (gOf [] (disp.envAt k g st.data)) st'.data)
    (hfin : ∀ j < 16, ArmFin rt S σ0 names arms m0 k (armAt.getD j 0) j)
    (hok : ∀ t < 16, edgeOk2 [] disp (arm (armAt.getD t 0)) 8 Sy [] = true)
    (hcv : ∀ t < 16, (disp.dirty ++ []).all (covered [] [] disp (arm (armAt.getD t 0))) = true) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st' :=
  hfin (w m0 1) hj _ _ rfl (At2.next (B := arm (armAt.getD (w m0 1) 0)) hA hm htgt (σ := [])
    (p := 8) (lim := []) (hok _ hj) (fresh2_none (Nat.le_of_eq rfl))
    (fun _ hq ↦ by simp [arm, mk] at hq) (hbd _)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) (hcv _ hj) fun _ h ↦ h.elim) hP)

/-- **From `disp`**: the jump through `.LJTI18_0` to the kind's arm, then the arm. -/
theorem disp_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfin : ∀ j < 16, ArmFin rt S σ0 names arms m0 k (armAt.getD j 0) j)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH disp (DispP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  obtain ⟨hdf, hrt, h28⟩ := hA.p
  have hreg : (disp.envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hj : w m0 1 < 16 := h28 ▸ disp_bound hA.m (by decide +kernel)
  have hlab : (disp.envAt k g st.data).base 4 = (Kraken.label! ".LJTI18_0").toBitVec :=
    hA.m.labels ".LJTI18_0" 4 rfl
  have hpool : (disp.envAt k g st.data).base 6 = (Kraken.label! ".LCPI18_0").toBitVec :=
    hA.m.labels ".LCPI18_0" 6 rfl
  refine At2.walk hp hA wDisp ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hjmp := relJt_jump hpre.2.2.2.2.2.2.2.2.2.2.1 (j := w m0 1) (by exact hj) (by omega) hlab
    (fun i hi ↦ by
      have := ros_kept hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) (x := (labAddr ".LJTI18_0", 64))
        (by simp [ros]) (i := 4 * w m0 1 + i) (by show _ < 64; omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add])
    (x := .var 28) h28
  have htgt : st'.pc = Host.addrOf (k + armAt.getD (w m0 1) 0) :=
    hpc.trans (hjmp.trans (hp.label (jt0_code _ hj)))
  have hrt' := leaf_rt hpre hS hA hreg hm (lim := []) (by decide +kernel) (by decide) hrt
  -- the arm's alignment fact (`vmovdqa .LCPI18_0` at `DigitDecomposeExp`'s): the pool's
  have hbd : ∀ t, ∀ q ∈ (arm (armAt.getD t 0)).bounds,
      (q.1.eval ((arm (armAt.getD t 0)).envAt k (gOf [] (disp.envAt k g st.data)) st'.data)).toNat <
        q.2 := fun t q hq ↦ by
    simp only [arm, mk] at hq
    split at hq
    · rw [List.mem_singleton] at hq
      subst hq
      refine align16 ?_
      show ((disp.envAt k g st.data).base 6).toNat % 16 = 0
      rw [hpool]
      exact (hpre.2.2.2.2.2.2.2.2.2.1 _ (List.mem_singleton_self _)).2
    · cases hq
  exact disp_next hA hm htgt hj hbd ⟨(hm.df).trans hdf, hrt'⟩ hfin (by decide +kernel)
    (by decide +kernel)

/-! ## The entry -/

/-- **`decode_hint` from its entry**: a kind above `15` returns `BAD_INPUT`, else the jump on the
kind and the kind's arm. -/
theorem entry_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfin : ∀ j < 16, ArmFin rt S σ0 names arms m0 k (armAt.getD j 0) j) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at hpre hS (k := k)
  have hreg : (entry.envAt k (gE m0) m0).regions = regs8 m0 ++ [] := by
    rw [List.append_nil]; exact entry_regions m0
  -- the record at the entry: the entry's own memory
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval (entry.envAt k (gE m0) m0)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ by
    have hb : (entry.envAt k (gE m0) m0).base 3 = reg m0 .rsi := by
      refine Env.base_eq (n := 88) ?_
      rw [hreg]
      rfl
    show ((entry.envAt k (gE m0) m0).load 3 o 8).toNat = _
    rw [ProverX64V3Clmul.Shim.Callees.load8, hb, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)]
    unfold w fieldOf
    rw [show 8 * (o / 8) = o by omega]
    rfl
  have hrt : RtH rt σ0 m0 σ0 m0 :=
    ⟨⟨hpre.1.2.1.2.1, hpre.1.2.1.2.2.1, .refl hpre.1.2.1.2.2.2.2.1, fun _ h ↦ .inl h⟩, .refl m0⟩
  have hK : ((Sym.load 3 8 8).eval (entry.envAt k (gE m0) m0)).toNat = w m0 1 := hR 8 rfl (by decide)
  refine At2.walk hp hA wEntry (by simp only [AllOf, Stop.RetOk, and_true]) ?_
  repeat' (first | exact trivial | apply And.intro)
  all_goals
    rintro st' ⟨hm, hc, hpc⟩
    cond_simp hR hc
  -- a kind above `15`: `BAD_INPUT`
  all_goals try exact .done _ (err_done hpre hS hA hreg hm hpc (lim := [(0, 0, frameSize), (1, 0, 8)])
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hA.p hrt (bad_out hm (by rw [hreg]; rfl) (by decide +kernel))
    (consumes_armPart_fail (armPart_big (by rw [getD_recOf _ (by decide)]; omega))))
  -- else `disp`, the kind in ghost `28`
  refine disp_final hp hpre hS hfin (At2.next hA hm (by exact hpc) (σ := σE) (p := 8)
    (lim := [(0, 0, frameSize)]) (by decide +kernel)
    (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun q hq ↦ ?_)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) fun _ h ↦ h.elim)
    ⟨(hm.df).trans hA.p, leaf_rt hpre hS hA hreg hm (lim := [(0, 0, frameSize)]) (by decide +kernel)
      (by decide) hrt, hK⟩)
  simp only [disp, mk, List.mem_singleton] at hq
  subst hq
  show ((Sym.load 3 8 8).eval (entry.envAt k (gE m0) m0)).toNat < 16
  omega

/-- **`decode_hint` meets its contract**, given the arms that call out. -/
theorem decode_hint_spec_of (hp : Placed code k) (hS : frameSize ≤ S)
    (hfin : ∀ σ0 names arms m0, DecodeHintPre rt S σ0 names arms m0 →
      ∀ j < 16, ArmFin rt S σ0 names arms m0 k (armAt.getD j 0) j) :
    ProverX64V3Clmul.Shim.StartK.DecodeHintSpec rt S := by
  intro σ0 names arms m0 hpre
  rw [show Kraken.label! ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.entryLabel =
    Host.addrOf k from hp.label (j := 0) rfl]
  exact entry_final hp hpre hS (hfin σ0 names arms m0 hpre)


#guard_axioms decode_hint_spec_of
end

end ProverX64V3Clmul.Shim.DecodeHint
