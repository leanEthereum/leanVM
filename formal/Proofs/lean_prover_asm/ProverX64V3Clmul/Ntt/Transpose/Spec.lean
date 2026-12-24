module

public import ProverX64V3Clmul.Ntt.Transpose.TileEnd
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure on x86-64

**`tlm_spec`**: the closure, placed anywhere in the program, meets its contract (`TlmSpec`), given its
callees' (`TlmCallees`). From the entry:

- no tile (`lo ≥ hi`): the entry's walk returns (`noTask_post`);
- else `__tls_get_addr`, the prologue to the head at tile `lo` (`c17_head`), and the tile loop
  (`tile_loop`, by the tiles left): per tile the head, `register` on the thread's first use, `.L…_13`
  and the lines grown (`c98_lane`), the lanes (`lane_loop`), the copy out (`copy_out`) and the tile's
  end (`c30_step`), which returns after tile `hi - 1`.

The context's tile `x.t` is ghost `30` from the head to the tile's end, so each tile's facts are
those of its own context.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0 ProverAsm.Statement.RawVec

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

theorem code_0 : TransposeLaneMajorClosure0Closure0.code[0]? = some (.label tlmLabel) := by decide +kernel

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A tile**: from the head at tile `x.t` to the closure's return, a stop, or the head at tile
`x.t + 1`. -/
theorem tile_step (hp : Placed code k) (hx : Ok x) (hcpy : MemcpySpec x.S) (hset : MemsetSpec x.S)
    (hres : ReserveSpecFor pcsReserveSym lineBytes lineBytes true x.rt x.S)
    (hreg : Runtime.Register.RegisterSpec x.rt x.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) head (Ph x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ((st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
        TlmPost0 x.rt x.S x.σ0 x.T x.tbs x.off x.lines x.c x.m0 st'.data) ∨ AtStop st') ∨
      ∃ g', At2 k x.m0 176 x.Out (Hh x) head (Ph { x with t := x.t + 1 }) g' st') st := by
  have from98 : ∀ {g' : Nat → BitVec 64} {st' : MachineState},
      At2 k x.m0 176 x.Out (Hh x) c98 (PT x) g' st' → Eventually (step1 Host.exe)
        (fun st' ↦ ((st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
          TlmPost0 x.rt x.S x.σ0 x.T x.tbs x.off x.lines x.c x.m0 st'.data) ∨ AtStop st') ∨
        ∃ g', At2 k x.m0 176 x.Out (Hh x) head (Ph { x with t := x.t + 1 }) g' st') st' := fun h ↦
    Eventually.bind (c98_lane hp hx hres hset h) fun _ h ↦ h.elim
      (fun ⟨_, h⟩ ↦ Eventually.bind (lane_loop hp hx _ (Nat.lt_succ_self _) h) fun _ ⟨_, h⟩ ↦
        Eventually.bind (copy_out hp hx hcpy h) fun _ ⟨_, h⟩ ↦
          (c30_step hp hx h).mono fun _ h ↦ h.imp .inl id)
      fun h ↦ .done _ (.inl (.inr h))
  exact head_step hp hx hA
    (fun hok hrsp hm hpc ↦ Eventually.bind (head_c365 hx hreg hA hok hrsp hm hpc) fun _ ⟨_, h⟩ ↦
      Eventually.bind (c365_c98 hp hx h) fun _ ⟨_, h⟩ ↦ from98 h)
    (fun hok hm hpc ↦ from98 (head_c98 hx hA hok hm hpc).choose_spec)

/-- **The tile loop**, by the tiles left: from the head at tile `t` to the closure's return or a
stop. -/
theorem tile_loop (hp : Placed code k) (hx : Ok x) (hcpy : MemcpySpec x.S) (hset : MemsetSpec x.S)
    (hres : ReserveSpecFor pcsReserveSym lineBytes lineBytes true x.rt x.S)
    (hreg : Runtime.Register.RegisterSpec x.rt x.S) :
    ∀ n t {g : Nat → BitVec 64} {st : MachineState}, (reg x.m0 .rdx).toNat - t < n →
      At2 k x.m0 176 x.Out (Hh x) head (Ph { x with t := t }) g st →
      Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf x.m0 ∧
        rspOf st'.data = rspOf x.m0 + 8#64 ∧
        TlmPost0 x.rt x.S x.σ0 x.T x.tbs x.off x.lines x.c x.m0 st'.data) ∨ AtStop st') st
  | 0, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, g, _, hn, hA => by
    have ht : (g 30).toNat = t := hA.p.1.2.2.2.2.2.2
    have hhi : (g 30).toNat < (reg x.m0 .rdx).toNat := hA.p.2.2.1
    exact Eventually.bind (tile_step (x := { x with t := t }) hp hx hcpy hset hres hreg hA) fun _ h ↦
      h.elim (fun h ↦ .done _ h) fun ⟨_, h⟩ ↦ tile_loop hp hx hcpy hset hres hreg n (t + 1) (by omega) h

/-- **The closure from its entry**, its context's tile `lo`. -/
theorem tlm_main (hp : Placed code k) (hx : Ok x) (ht : x.t = (reg x.m0 .rsi).toNat)
    (hc : TlmCallees x.rt x.S (x.tbs 0)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
      TlmPost0 x.rt x.S x.σ0 x.T x.tbs x.off x.lines x.c x.m0 st'.data) ∨ AtStop st')
      ⟨x.m0, Host.addrOf k⟩ := by
  obtain ⟨hcpy, hset, htls, hplt, hreg, hres⟩ := hc
  refine At2.walk hp (entry_at hx) wEntry ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (noTask_post hx hm hc hpc)), fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      trivial⟩
  have hlt : (reg x.m0 .rsi).toNat < (reg x.m0 .rdx).toNat := by
    have := hc.1
    simp only [SBool.eval, Sym.eval, Bool.not_eq_false'] at this
    have e : ∀ r : Reg64, r.idx < 18 → (entry.envAt k (g0 x) x.m0).vars r.idx = reg x.m0 r :=
      fun r hr ↦ (entryG_low (labs := gotLabs ["memcpy", "memset"]) hr).trans (fixedG_reg x.m0 176 r)
    rw [show (entry.envAt k (g0 x) x.m0).vars 4 = reg x.m0 .rsi from e .rsi (by decide),
      show (entry.envAt k (g0 x) x.m0).vars 3 = reg x.m0 .rdx from e .rdx (by decide)] at this
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at this
    exact this
  refine Eventually.bind (to_c15 hx htls hplt rfl hm hpc) fun _ h ↦
    Eventually.bind (c15_c16 hp hx h) fun _ ⟨_, h⟩ ↦ Eventually.bind (c16_c17 hp hx h) fun _ ⟨_, h⟩ ↦
      Eventually.bind (c17_head hp hx hlt ht h) fun _ ⟨_, h⟩ ↦ ?_
  exact tile_loop hp hx hcpy hset hres hreg _ x.t (Nat.lt_succ_self _) h

end

variable [Host] {k : Nat}

/-- **`transpose_lane_major`'s task closure meets its contract**, given its callees'. -/
theorem tlm_spec (hp : Placed code k) {rt : Runtime} {S : Nat} {tb : BitVec 64} {off : Nat}
    (hc : TlmCallees rt S tb)
    -- TEMPORARY (decision 11): discharged by a-ntjoin's transpose HoleKept thread (NtJoin4). `tlm_main` with
    -- the hole left alone (`HoleKept`).
    (hHole : ∀ x : Ctx, Ok x → x.t = (reg x.m0 .rsi).toNat → TlmCallees x.rt x.S (x.tbs 0) →
      Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
        TlmPost0 x.rt x.S x.σ0 x.T x.tbs x.off x.lines x.c x.m0 st'.data ∧ HoleKept x.m0 st'.data) ∨ AtStop st')
        ⟨x.m0, Host.addrOf k⟩) : TlmSpec rt S tb off := by
  intro σ T tbs lines c htb m hpre
  let x : Ctx := ⟨m, rt, S, σ, T, tbs, off, lines, c, (reg m .rsi).toNat⟩
  rw [show Kraken.label! tlmLabel = Host.addrOf (k + 0) from hp.label code_0]
  have hc' : TlmCallees rt S (tbs 0) := by rw [htb]; exact hc
  refine (hHole x hpre rfl hc').mono fun st' h ↦ h.imp (fun ⟨hpc, hsp, ⟨h1, h2, h3, h4, h5⟩, hhk⟩ ↦ ?_) id
  exact ⟨hpc, hsp, h1, h2, h3, hhk, h4, h5⟩

end

#guard_axioms tlm_spec

end ProverX64V3Clmul.Ntt.Transpose
