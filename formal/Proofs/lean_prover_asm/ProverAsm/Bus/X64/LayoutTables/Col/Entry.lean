module

public import ProverAsm.Bus.X64.LayoutTables.Col.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Term.Call
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Col.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutCol

/-!
# `col`: the entry

The walk from the entry (`Term.entry_at`, its frame 64 bytes) to `malloc(8)` (`entry_step`), which ends
at `post1`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Col

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutCol ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- After the first `malloc`: the runtime at some `σ1`, and RAX (ghost 21) null with the live blocks as
they were, or the new live block of 8 bytes. -/
def P1 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ ∃ σ1, RtOk rt σ0 m0 σ1 d ∧ ((g 21 = 0 ∧ σ1.live = σ0.live) ∨
    (g 21 ≠ 0 ∧ σ1.live = (g 21, 8) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 21) 8 ∧ (g 21).toNat % 8 = 0))

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- `clmul`'s constants at the entry: at their labels apart from the stack, aligned, none the runtime's. -/
theorem pre_clmul (hpre : ColPre rt S σ0 m0) :
    Statement.TablesAt m0 S clmulRodata ∧
      ∀ t ∈ clmulRodata, ∀ i < t.2.length, ¬ σ0.own (off (Kraken.label! t.1).toBitVec i) :=
  hpre.2.2.2.2.2.2.2.2

/-! ## `malloc(8)` -/

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S


/-- **From the entry to `post1`**: `malloc(8)` through the GOT. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hpre0 : ColPre rt S σ0 m0) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) post1 (P1 rt σ0 m0) g st (rtRel σ0.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hT := hpre0.term
  have hC : Ctx 64 S [] σ0 m0 := hT.ctx (by omega)
  have hS : 64 ≤ S := by omega
  have hA := (entry_at (k := k) (ret := 11) hT hC).toRel (rel := rtRel σ0.own)
  obtain ⟨hrt0, hdf, -⟩ := pre_parts hT
  have hrt : RtOk rt σ0 m0 σ0 m0 := rtOk_entry hrt0
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hstd0 : Std0 64 entry = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := Kept.toRel (hm.kept_ro hA.wf)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0 64 m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (hstd.frame')]
    exact BitVec.add_zero _
  have hno : ∀ r, 5 ≤ r → ∀ b n, (entry.envAt k (g0 64 m0) m0).regions[r]? = some (b, n) → False :=
    fun r hr b n hb => absurd (regions_lt (B := entry.toCut) (g' := g0 64 m0) hb) (by
      simp [entry, entryCut, Cut2.entry, Cut.entry, labs, gotLabs]; omega)
  have hrt1 : RtOk rt σ0 m0 σ0 st1.data :=
    rtOk_leaf hC hA hstd hm (lim := [(0, 0, 64)]) (by decide +kernel) (by decide +kernel) hrt
      fun r hr b n hb => (hno r hr b n hb).elim
  have hPc := callee_rtPre_rt hC hSr hrsp hk1 hrt1
  have hpos : 0 < (reg st1.data .rdi).toNat := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 8) rfl]; show 0 < 8; decide
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, hpos, (df_leaf hm).trans hdf⟩ rfl
    (σ := []) (res := [(.rax, 21)]) (resM := []) (p := 5) (lim := [(0, 0, 64)])
    (clim := []) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  obtain ⟨heff, hrt2⟩ := malloc_eff_rt hC hSr hA hstd (hm.kept_ro hA.wf) hrsp hrt1
    (fun r hr b n hb => (hno r hr b n hb).elim) hal.1 hal.2.2
  refine ⟨heff, (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 21)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)), hdf2, σ1, hrt2, ?_⟩
  have h21 : gC [] [(.rax, 21)] [] (entry.envAt k (g0 64 m0) m0) st2.data 21 = reg st2.data .rax := rfl
  rw [h21]
  have hrdi : (reg st1.data .rdi).toNat = 8 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 8) rfl]; rfl
  rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, hal8, hl⟩
  · exact .inl ⟨h0, hl⟩
  · rw [hrdi] at hl hH hal8
    exact .inr ⟨h0, hl, newBlk_of_handed_rt hk1 (fun a h => .inl h) hH, hal8 3 (by decide) (by decide)⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Col
