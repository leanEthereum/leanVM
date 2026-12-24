module

public import ProverX64V3Clmul.Ntt.Transpose.Prologue
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.Hole
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the call of `__tls_get_addr`

`to_c15`: at the entry walk's call leaf (`wEntry`'s second), the call of `__tls_get_addr@PLT`
(`TlsGetAddrSpec.plt`) on `SCRATCH`'s `tls_index` reaches the cut `c15` with RAX the dispatcher's
block of thread-local storage (ghost `42`, `tb`: the `tls_index`'s offset is `0`), the closure's
address the ghost `20`, and the runtime gone to a state with the same live blocks (`P15`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (StackOk.mono TlsGetAddrSpec.plt)
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

@[expose] public section

/-- **The hole left alone since the entry**: no byte of the hole unmapped at the entry is data memory
in `d` (`HoleKept` from the entry). -/
def HoleIn (x : Ctx) (d : DataMem) : Prop := ∀ p, InHole p → Unm x.m0 p → (d.get? p).isNone

/-- A write to bytes that are data memory, or were at the entry, keeps the hole unmapped. -/
theorem HoleIn.frame {x : Ctx} {d d' : DataMem} (h : HoleIn x d) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W) (hW : ∀ p, W p → Unm x.m0 p → (d.get? p).isSome) : HoleIn x d' :=
  fun p hp hu ↦ by
    by_cases hw : W p
    · have := hW p hw hu
      rw [Option.isNone_iff_eq_none.mp (h p hp hu)] at this
      cases this
    · rw [hs p hw]
      exact h p hp hu

/-- A call that leaves the hole alone keeps it unmapped. -/
theorem HoleIn.of_kept {x : Ctx} {d d' : MachineData} (h : HoleIn x d.dmem) (hk : HoleKept d d') :
    HoleIn x d'.dmem := fun p hp hu ↦ hk p hp (h p hp hu)

/-- The runtime at some state `σ` in memory `d`, with the entry's live blocks, owning only what it
owned at the entry or what was not data memory then; the hole left alone since the entry. -/
def RtKept [Kraken.Labels] (x : Ctx) (d : DataMem) : Prop :=
  ∃ σ, RtAt x.rt σ d ∧ σ.live = x.σ0.live ∧ (∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) ∧ HoleIn x d

/-- At `c15`: RAX's ghost the dispatcher's block, ghost `20` the closure's address, the runtime with
the entry's live blocks (`RtKept`), the direction flag clear. -/
def P15 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 42 = x.tbs 0 ∧ g 20 = x.c.cl ∧ RtKept x d.dmem ∧ d.df = false

end

public section

/-- The callee's stack below RSP is part of a larger one's. -/
theorem scratchRet_mono {m : MachineData} {S S' : Nat} (hS : S ≤ (rspOf m).toNat) (hle : S' ≤ S)
    {p : BitVec 64} (hp : scratchRet m S' p) : scratchRet m S p := by
  unfold scratchRet InRange at *
  have := p.isLt
  have := (rspOf m).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hp ⊢
  rw [Nat.mod_eq_of_lt (show S' < 2 ^ 64 by omega)] at hp
  rw [Nat.mod_eq_of_lt (show S < 2 ^ 64 by omega)]
  omega

/-- **The runtime's precondition for a smaller stack.** -/
theorem RtPre.mono [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ : RtState} {m : MachineData}
    (h : RtPre rt S σ m) (hle : S' ≤ S) : RtPre rt S' σ m :=
  ⟨StackOk.mono h.1 hle, h.2.1, h.2.2.1,
    fun p hp ↦ h.2.2.2.1 p (scratchRet_mono h.1.1 hle hp), h.2.2.2.2.1,
    fun l hl i hi hp ↦ h.2.2.2.2.2 l hl i hi (scratchRet_mono h.1.1 hle hp)⟩

variable [Host] {k : Nat} {x : Ctx}

/-- **The call of `__tls_get_addr`**: from the entry walk's call leaf to `c15`. -/
theorem to_c15 (hx : Ok x) {tb : BitVec 64} (htls : TlsGetAddrSpec x.rt x.S tb)
    (hplt : PltJmp "__tls_get_addr") (htb : x.tbs 0 = tb) {st1 : MachineState}
    (hm : Match (entry.envAt k (g0 x) x.m0) wEntry.S1 st1.data)
    (hpc : Stop.Ok (entry.envAt k (g0 x) x.m0) k st1 (.call "__tls_get_addr@PLT" 15)) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k x.m0 176 x.Out NoH c15 (P15 x)
      (gC [(20, .load 1 0 8)] [(.rax, 42)] [] (entry.envAt k (g0 x) x.m0) st2.data) st2) st1 := by
  have hA := entry_at (k := k) hx
  let env := entry.envAt k (g0 x) x.m0
  have hk : Kept x.m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hwi : writesWithin wEntry.S1 [(0, 0, 176)] = true := by
    have := wEntry_1
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hf : ∀ a, InLim env [(0, 0, 176)] a → scratchRet x.m0 x.n a ∧
      InRange (stackBelow x.m0 x.n) x.n a :=
    fun a h ↦ hx.frameLim (c := entry) rfl g0_17 (by decide) h
  obtain ⟨n1, n2, n3⟩ := hx.n_toNat
  have hrsp : rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 176 :=
    (hm.regs .rsp _ wEntry_1_regs.1).trans (by
      show env.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := env) (b := g0 x 17) (n := 184) rfl, g0_17,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl)
  have hrdi : reg st1.data .rdi = tlsIndex := hm.regs .rdi _ wEntry_1_regs.2
  have hpush : SameOutside x.m0.dmem st1.data.dmem (InRange (rspOf x.m0 - BitVec.ofNat 64 176) 176) :=
    hW.mono fun a h ↦ by
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      simp only [List.mem_singleton] at hq
      subst hq
      have hb' : some (g0 x 17, 184) = some (b, sz) := hb
      cases hb'
      rw [g0_17] at h1 h2
      have h00 := (hx.frameByte (i := 0) (by decide)).1
      simp only [BitVec.add_zero] at h00
      dsimp only at h1 h2
      unfold InRange
      rw [show rspOf x.m0 - BitVec.ofNat 64 176 = x.fb from rfl, BitVec.toNat_sub]
      have := a.isLt
      omega
  have hpre : RtPre x.rt x.S x.σ0 st1.data :=
    RtPre.mono (ProverX64V3Clmul.Runtime.RtPre.of_push (S := x.S + 56) (j := 176)
      (by rw [show x.S + 56 + 176 = x.n by simp only [Ctx.n, tlmStack, tlmFrame]; omega]
          exact hx.rtPre) hrsp hk hpush) (by omega)
  have htlsAt := hx.2.2.2.2.1
  have htlsIn : (tlsIndex, 16) ∈ tlmRegions x.c x.a := by simp [tlmRegions]
  refine At2.call hA hm hpc (TlsGetAddrSpec.plt htls hplt x.σ0)
    ⟨hpre, by rw [hrdi]; exact fun i hi ↦ hk _ (htlsAt.1 i hi), by rw [hrdi]; exact htlsAt.2.1,
      hm.df.trans hx.1⟩ rfl (Rc := fun a ↦ x.σ0.own a ∨ scratch st1.data x.S a ∨
        (fun _ ↦ False) a ∨ (st1.data.dmem.get? a).isNone) wEntry_1
    fun st2 ⟨⟨σ', hpost, hlive, hrax, hhk⟩, hdf2⟩ ↦ ?_
  have hscr : ∀ a, scratch st1.data x.S a → InRange x.lo (x.n - 176) a := fun a h ↦ by
    unfold scratch at h
    unfold InRange at h ⊢
    rw [hrsp] at h
    have e1 : (rspOf x.m0 - BitVec.ofNat 64 176 - BitVec.ofNat 64 x.S).toNat =
        x.rsp0.toNat - 176 - x.S := by
      simp only [Ctx.rsp0] at *
      rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Ctx.n, tlmStack, tlmFrame] at n3 n1
      omega
    have e2 : x.lo.toNat = x.rsp0.toNat - x.n := by
      simp only [Ctx.lo]; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_sub, e1] at h
    rw [BitVec.toNat_sub, e2]
    have := a.isLt
    simp only [Ctx.n, tlmStack, tlmFrame] at *
    omega
  have hout : ∀ a, x.σ0.own a ∨ scratch st1.data x.S a ∨ False → x.Out a := fun a h ↦
    h.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (hscr a h)) False.elim
  have hce := CallEff.of_rtpost (E := env) (Out := x.Out) (B := c15)
    (g' := gC [(20, .load 1 0 8)] [(.rax, 42)] [] env st2.data) (p := 4) (clim := []) hpost hk
    (fun a h ↦ .inl (hout a (.inl h))) (fun a h ↦ .inl (hout a (.inr (.inl h))))
    (fun _ h ↦ h.elim) (fun r b n hr i hi ↦ hk _ (hA.wf.mapped r b n hr i hi))
    (fun r b n hr i hi h ↦ entry_out hx hr hi (hout _ h))
  -- The `tls_index`'s offset word, as at the entry.
  have hoff : wordOf st1.data.dmem (tlsIndex + 8#64) 8 = 0 := by
    have hw0 := htlsAt.2.2.1.2
    rw [← hw0]
    unfold wordOf
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range] at hi
    have hin : InRange tlsIndex 16 (tlsIndex + 8#64 + BitVec.ofNat 64 i) := by
      unfold InRange
      rw [BitVec.add_assoc, BitVec.add_comm tlsIndex, BitVec.add_sub_cancel, BitVec.toNat_add,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [hW _ fun h ↦ (hx.regions _ htlsIn _ hin).1 (hf _ h).1]
    rfl
  refine ⟨hce, fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide),
    fun q hq ↦ by simp [c15, pro] at hq, fun q hq ↦ by simp [c15, pro] at hq, fun a h ↦ ?_, ?_⟩
  · rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) wEntry_1_cov (fun _ h ↦ h) a h with
      h | h
    · exact .inl h
    · exact h.elim
  · refine ⟨?_, ?_, ⟨σ', ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, hlive, fun p hp ↦ ?_,
      HoleIn.of_kept (d := st1.data) (fun p _ hu ↦ ?_) hhk⟩, hdf2⟩
    · show gC _ [(.rax, 42)] [] env st2.data 42 = _
      simp only [gC, List.find?, beq_self_eq_true]
      rw [show st2.data.regs.get64 .rax = reg st2.data .rax from rfl, hrax, hrdi, hoff, htb]
      exact BitVec.add_zero _
    · show (Sym.load 1 0 8).eval env = _
      exact KeccakF.load_of_wordAt (by
        rw [Env.base_eq (env := env) (b := g0 x 5) (n := 8) rfl, g0_5,
          show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hx.capture.1)
    · rcases hpost.2.2.2.2.1 p hp with h | h | h
      · exact .inl h
      · refine .inr ?_
        unfold Unm
        cases h0 : x.m0.dmem.get? p
        · rfl
        · have := hk p (by rw [h0]; rfl)
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
      · exact h.elim
    · -- The entry's walk wrote only its frame, data memory at the entry.
      rw [hW p fun h ↦ by
        have := hx.stack.2.2.isSome_of_inRange (hf p h).1
        rw [Option.isNone_iff_eq_none.mp (show (x.m0.dmem.get? p).isNone from hu)] at this
        cases this]
      exact hu

end

end ProverX64V3Clmul.Ntt.Transpose
