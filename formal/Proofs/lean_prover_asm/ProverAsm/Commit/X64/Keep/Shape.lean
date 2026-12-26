module

public import ProverAsm.Commit.X64.Keep.Std
public import ProverAsm.Commit.X64.Absorb.Div
public meta import ProverAsm.Commit.X64.Keep.Walks

/-!
# `commit_keeping` from `standard`'s return to the block's division (`cS` to `cQ`)

At `cS` the walk `wS` checks `n_lanes - 1 < row_words` (else a panic) and divides the message's length (ghost 24)
by `n_lanes` (ghost 32), with `divl` when both fit 32 bits, else `divq`. The quotient and the remainder become
ghosts 40 and 41 before the walk (`At2.update`), `step_div` steps over the division, and `wS1d` or `wS2d` reach
`cQ`, the quotient the block's words `2^(log_n - 6)` (ghost 34, `PQ`, `cS_step`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Commit.X64.Absorb (shr_or_eq_zero div32_apply div64_apply trunc32_apply low32_ne ofNat_ne)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The facts at `cQ`: `PS`'s, and the block's words `2^(log_n - 6)` (ghost 34). -/
def PQ (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS rt σ0 T pool wp cell sc lanes m0 g d ∧ g 34 = BitVec.ofNat 64 (2 ^ (proveCommitLoc.logN m0 - 6))

/-- `GhostN` sees the ghosts below 34. -/
theorem GhostN.of_low {m0 : MachineData} {g g' : Nat → BitVec 64} (h : GhostN m0 g)
    (he : ∀ j, j < 34 → g' j = g j) : GhostN m0 g' := by
  obtain ⟨h1, h29, h32, h33⟩ := h
  exact ⟨fun j a b => (he j (by omega)).trans (h1 j a b), (he 29 (by omega)).trans h29,
    (he 32 (by omega)).trans h32, (he 33 (by omega)).trans h33⟩

/-- `PS` sees the ghosts below 34. -/
theorem PS.of_low {rt : Runtime} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {lanes : Nat} {m0 : MachineData}
    {g g' : Nat → BitVec 64} {d : MachineData} (h : PS rt σ0 T pool wp cell sc lanes m0 g d)
    (he : ∀ j, j < 34 → g' j = g j) : PS rt σ0 T pool wp cell sc lanes m0 g' d :=
  ⟨h.1, h.2.1.of_low he, h.2.2⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat}

/-- **From `cS` to `cQ`**: the block's division by `n_lanes`, or a panic. -/
theorem cS_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hS : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cS (PS rt σ0 T pool wp cell sc lanes m0) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cQ
      (PQ rt σ0 T pool wp cell sc lanes m0) g' s (rtRel σ0.own)) ∨ AtStop s) st := by
  have hG := hA.p.2.1
  obtain ⟨-, -, h24, -, -, hnl1, hnl64⟩ := start_vals h
  generalize hB : 2 ^ (proveCommitLoc.logN m0 - 6) = B at h24
  generalize hnl : nLanesOf m0 = nl at h24 hnl1 hnl64
  have hBlt : nl * B < 2 ^ 64 := by rw [← h24]; exact (startG m0 24).isLt
  have v24 : g 24 = BitVec.ofNat 64 (nl * B) := by
    rw [hG.1 24 (by omega) (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [h24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBlt]
  have v32 : g 32 = BitVec.ofNat 64 nl := by rw [hG.2.2.1, hnl]
  have hq : nl * B / nl = B := Nat.mul_div_cancel_left _ (by omega)
  have hr : nl * B % nl = 0 := Nat.mul_mod_right _ _
  -- the quotient and the remainder as ghosts 40 and 41
  have hA1 := At2.update (j := 41) (x := BitVec.ofNat 64 0)
    (At2.update (j := 40) (x := BitVec.ofNat 64 B) hA (by decide) (by decide) cS_free.1 (fun _ => Iff.rfl)
      (hA.p.of_low fun j hj => setG_ne (by omega))) (by decide) (by decide) cS_free.2 (fun _ => Iff.rfl)
      (hA.p.of_low fun j hj => by rw [setG_ne (by omega), setG_ne (by omega)])
  generalize hg1 : setG (setG g 40 (BitVec.ofNat 64 B)) 41 (BitVec.ofNat 64 0) = g1 at hA1
  have elow : ∀ j, j < 40 → g1 j = g j := fun j hj => by rw [← hg1, setG_ne (by omega), setG_ne (by omega)]
  have e40 : g1 40 = BitVec.ofNat 64 B := by rw [← hg1, setG_ne (by decide), setG_eq]
  have e41 : g1 41 = BitVec.ofNat 64 0 := by rw [← hg1, setG_eq]
  have hrs : cS.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨r0, rax1, rdx1, rsi1, rax2, rdx2, rsi2⟩ := wS_regs
  obtain ⟨ok1, cov1, ok2, cov2⟩ := wSd_ok
  -- the ghosts below 34 at `cQ`, which sets only 34
  have look : ∀ (s : Sym) (j : Nat), j < 34 → gOf [(34, s)] (cS.envAt k g1 st.data) j = g j := fun s j hj => by
    have h1 : (j == 34) = false := by simp; omega
    unfold gOf sv
    rw [show List.lookup j [(34, s)] = none by simp only [List.lookup, h1]]
    exact elow j (by omega)
  -- the edge to `cQ`, the quotient in ghost 34
  have hnext : ∀ {s34 : Sym} {Sy : SState} {s : MachineState},
      Match (cS.envAt k g1 st.data) Sy s.data → s.pc = Host.addrOf (k + cQ.i) →
      edgeOk2 [(34, s34)] cS cQ 5 Sy [(0, 304, 312)] = true →
      (cS.dirty ++ [(0, 304, 312)]).all (covered [(34, s34)] [] cS cQ) = true →
      writesWithin Sy [(0, 304, 312)] = true → gOf [(34, s34)] (cS.envAt k g1 st.data) 34 = BitVec.ofNat 64 B →
      Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cQ
        (PQ rt σ0 T pool wp cell sc lanes m0) g' s (rtRel σ0.own)) ∨ AtStop s) s := by
    intro s34 Sy s hm hpc hok hcov hw h34
    refine .done _ (.inl ⟨_, At2.next hA1 hm hpc hok (fresh2_none (by decide)) (fun q hq => by simp [cQ] at hq)
      (fun q hq => by simp [cQ] at hq)
      (fun a ha => ha.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) fun h => h.elim)
      ⟨PS.walk h hS hA1 hrs hm (by decide) hw (by decide) (by decide) (by decide) (hG.of_low (look s34)), ?_⟩⟩)
    rw [h34, ← hB]
  refine At2.walk (cuts := cuts) (jt := jt) hp hA1 wS ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s hs => (stop_leaf hp hA1 rfl hs.1 r0 (by decide) hs.2.2).mono fun _ h => .inr h,
      fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the 32-bit `div`
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 3335) at hpc
    subst hpc
    have hc32 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (g1 24) (g1 32))
        (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hc.1
    rw [elow 24 (by omega), elow 32 (by omega), v24, v32, shr_or_eq_zero hBlt (by omega),
      decide_eq_true_iff] at hc32
    obtain ⟨h32, hl32⟩ := hc32
    obtain ⟨hq32, hr32⟩ := div32_apply (nl * B) nl h32 hl32
    have hrax := hm.regs .rax _ rax1
    have hrdx := hm.regs .rdx _ rdx1
    have hrsi := hm.regs .rsi _ rsi1
    change _ = UnOp.apply .trunc .W32 (g1 24) at hrax
    change _ = g1 32 at hrsi
    rw [elow 24 (by omega), v24] at hrax
    rw [elow 32 (by omega), v32] at hrsi
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rsi) (i := 40) (j := 41) (placed_infix hp code_divS.1) hm
      (by rw [hrdx]; rfl) (by rw [hrsi]; exact low32_ne hl32 hnl1)
      (by rw [hrax, hrsi, hq32, hq]; exact e40) (by rw [hrax, hrsi, hr32, hr]; exact e41)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp wS1d hA1.wf ⟨trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun s'' ⟨hm', _, hpc'⟩ => hnext hm' hpc' ok1 cov1 ?_ ?_, trivial⟩
    · simp only [edgeOk2, Bool.and_eq_true] at ok1
      exact ok1.1.1.2
    · show UnOp.apply .trunc .W32 (g1 40) = _
      rw [e40]
      exact trunc32_apply (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left B hnl1) h32)
  · -- the 64-bit `div`
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 3329) at hpc
    subst hpc
    obtain ⟨hq64, hr64⟩ := div64_apply (nl * B) nl hBlt (by omega)
    have hrax := hm.regs .rax _ rax2
    have hrdx := hm.regs .rdx _ rdx2
    have hrsi := hm.regs .rsi _ rsi2
    change _ = g1 24 at hrax
    change _ = g1 32 at hrsi
    rw [elow 24 (by omega), v24] at hrax
    rw [elow 32 (by omega), v32] at hrsi
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rsi) (i := 40) (j := 41) (placed_infix hp code_divS.2) hm
      (by rw [hrdx]; rfl) (by rw [hrsi]; exact ofNat_ne (by omega) hnl1)
      (by rw [hrax, hrsi, hq64, hq]; exact e40) (by rw [hrax, hrsi, hr64, hr]; exact e41)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp wS2d hA1.wf ⟨trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun s'' ⟨hm', _, hpc'⟩ => hnext hm' hpc' ok2 cov2 ?_ e40, trivial⟩
    simp only [edgeOk2, Bool.and_eq_true] at ok2
    exact ok2.1.1.2

end

end

end ProverAsm.Commit.X64.Keep
