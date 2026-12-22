module

public import ProverX64V3Clmul.Shim.Callees.VecWith.Common
public import Bridge.ProverX64V3Clmul.Code.Prove.VecVec
public meta import ProverX64V3Clmul.Shim.Callees.VecWith.Common
public meta import Bridge.ProverX64V3Clmul.Code.Prove.VecVec

/-!
# `vec_with::<Vec<F192>>`, by its cuts

`vec_with` for `Vec<F192>`, 24 bytes aligned to `8` (`VecWith/Common.lean`): the walks from the entry
and from `post`, the call of `finish_grow` between them, and `vw_spec`.
-/

namespace ProverX64V3Clmul.Shim.Callees.VecWith.VecF192

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow (FgPre FgPost FgSpec rsp_sub add_ofNat_sub inRange_nat
  toNat_off unm_of_kept wfro_of word_at old)
open ProverX64V3Clmul.Shim.Callees.VecWith
open ProverX64V3Clmul.Prove.VecVec (code)

set_option Elab.async false

@[expose] public section

/-- `vec_with::<Vec<F192>>`. -/
def sym : Label := "_RINvCs4d0hOShpCcT_17leanvm_prover_pin8vec_withINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EEB2_"

sym_walk wEntry := run code (jumpTable code) [26] entry.i entry.S

sym_walk wPost := run code (jumpTable code) [] post.i post.S

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **After `finish_grow`**: the `Vec` of capacity `n` and the new block, or `ALLOC_FAILED`. -/
theorem post_step (hp : Placed code k) (hS : 48 ≤ S) (hpre : VwPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 []) NoH post (PostP 24 rt σ0 S m0) g st) :
    Eventually (step1 Host.exe) (Done 24 rt S σ0 m0) st := by
  have hreg : (post.envAt k g st.data).regions = frameRs 24 m0 := post_regions hA
  have hb1 : (post.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  obtain ⟨hdf, hn0, σ1, hrt, hcase⟩ := hA.p
  refine At2.walk hp hA wPost ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `finish_grow` succeeded: the `Vec`.
    have hc1 : CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (g 20)) (BitVec.ofNat 64 0) = true :=
      hc.1
    rcases hcase with h1 | ⟨-, hq, hal, hb, hH, hlv⟩
    · rw [h1] at hc1
      exact absurd hc1 (by decide)
    obtain ⟨h1, h2, hdf', hrt', hpost, -⟩ := exit_rt hpre (oldOk_nil _ _ _) hS hA hreg hm hpc (lim := [(1, 0, 24)])
      (by decide +kernel) (by decide +kernel) hdf hrt
    have hw0 := word_at hm (r := 1) (off := 0) (v := .var 4) hb1 (by decide) (by decide +kernel)
    have hw8 := word_at hm (r := 1) (off := 8) (v := .var 21) hb1 (by decide) (by decide +kernel)
    have hw16 := word_at hm (r := 1) (off := 16) (v := .lit 0) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    have hg4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
    refine .done _ ⟨h1, h2, hdf', σ1, (ProverAsm.Runtime.X64.FinishGrow.rtpost_mono hpost fun _ h ↦ h.elim id fun ⟨_, hr, _⟩ ↦ by cases hr), (fun a ha ↦ (hrt'.2.2.2 a ha).imp_right fun h ↦ h.elim id fun ⟨_, hr, _⟩ ↦ by cases hr), .inr ⟨hw0.trans hg4, hw16,
      .inr ⟨fun h ↦ hn0 (BitVec.eq_of_toNat_eq h), ?_⟩⟩⟩
    show word st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 8) ≠ 0 ∧ _
    rw [hw8]
    exact ⟨hq, hal, hb, handed_kept hH (hm.kept_ro hA.wf), hlv⟩
  · -- `finish_grow` failed: `ALLOC_FAILED`.
    obtain ⟨h1, h2, hdf', hrt', hpost, -⟩ := exit_rt hpre (oldOk_nil _ _ _) hS hA hreg hm hpc (lim := [(1, 0, 24)])
      (by decide +kernel) (by decide +kernel) hdf hrt
    have hw0 := word_at hm (r := 1) (off := 0) (v := .lit 18446744073709551615) hb1 (by decide)
      (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    exact .done _ ⟨h1, h2, hdf', σ1, (ProverAsm.Runtime.X64.FinishGrow.rtpost_mono hpost fun _ h ↦ h.elim id fun ⟨_, hr, _⟩ ↦ by cases hr), (fun a ha ↦ (hrt'.2.2.2 a ha).imp_right fun h ↦ h.elim id fun ⟨_, hr, _⟩ ↦ by cases hr),
      .inl ⟨hw0, bytes4 hm (off := 8) hb1 (by decide) (by decide +kernel)⟩⟩

/-- **The entry's walk**: `n = 0` returns the empty `Vec`; else the call of `finish_grow`. -/
theorem entry_step (hp : Placed code k) (hfg : FgSpec pinFgSym rt Sf 24) (hS : Sf + 48 ≤ S)
    (hpre : VwPre rt S σ0 m0) :
    Eventually (step1 Host.exe) (fun st' => Done 24 rt S σ0 m0 st' ∨
      ∃ g', At2 k m0 48 (Out σ0 S m0 []) NoH post (PostP 24 rt σ0 S m0) g' st') ⟨m0, Host.addrOf k⟩ := by
  have hS48 : 48 ≤ S := by omega
  have hA := entry_at 26 (k := k) hpre (oldOk_nil _ _ _) hS48
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs 24 m0 := entry_regions 24 26 m0
  have hb0 : (entry.envAt k (g0 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [hreg]; rfl
  have hb1 : (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  have hbase0 : (entry.envAt k (g0 m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 48 :=
    Env.base_eq (env := entry.envAt k (g0 m0) m0) hb0
  have hg4 : g0 m0 4 = reg m0 .rsi := hA.fixed.regs .rsi
  obtain ⟨hS0, hS1, -⟩ := hpre.2.1.1
  refine At2.walk hp hA wEntry ⟨rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `n ≠ 0`: the call of `finish_grow`.
    have hz : (SBool.not (ProverAsm.Runtime.X64.FinishGrow.cZero (.var 4))).eval
        (entry.envAt k (g0 m0) m0) = true := hc.1
    simp only [SBool.eval, Bool.not_eq_true'] at hz
    have hn0 : reg m0 .rsi ≠ 0 := fun h ↦ by
      have := ProverAsm.Runtime.X64.FinishGrow.cZero_spec hz
      exact absurd (this.trans (decide_eq_true (hg4.trans h))) (by decide)
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [hbase0]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = tmpA m0 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 8) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 8 = _
      rw [hbase0]
      bv_omega
    have hrcx : reg st1.data .rcx = reg m0 .rsi := (hm.regs .rcx (.var 4) rfl).trans hg4
    have hrsi : reg st1.data .rsi = 0 := hm.regs .rsi (.lit 0) rfl
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
    have hW1 : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 48)] a → Ent σ0 S m0 [] a :=
      fun a h => inLim_ent hpre (oldOk_nil _ _ _) hS48 hreg (by decide) h
    have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
      hso1 a fun h => (hW1 a h).2 (.inl ha)
    have hgs := ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.2.1.2.2.2.2.1 hso1
      (inLim_not_got hpre hS48 hreg (by decide))
    have hPc := rtpre_callee hpre hS hrsp hk1 hinv hgs
    have hold : old 24 st1.data = [] := ProverAsm.Runtime.X64.FinishGrow.old_of_eq hrsi
    have h40 := rsp_sub (x := rspOf m0) (n := 40) (by omega)
    have hn1 : 1 ≤ (reg m0 .rsi).toNat := by
      have : (reg m0 .rsi).toNat ≠ 0 := fun h ↦ hn0 (BitVec.eq_of_toNat_eq h)
      omega
    have hFg : FgPre rt Sf 24 σ0 st1.data := by
      refine ⟨hm.df.trans hA.p, hPc, by rw [show reg st1.data .r8 = _ from hm.regs .r8 (.lit 8) rfl]; rfl,
        by rw [show reg st1.data .r9 = _ from hm.regs .r9 (.lit 24) rfl]; rfl, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · show 8 ≤ 24 * (reg st1.data .rcx).toNat
        rw [hrcx]; omega
      · rw [hold]; intro b hb; cases hb
      · rw [hrdi]
        intro i hi
        have ht := tmp_scr hpre hS48 (a := tmpA m0 + BitVec.ofNat 64 i)
          (by unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hi)
        exact hk1 _ (stack_ok hpre (by omega) (by omega)).1
      · rw [hrdi]; unfold NoWrap; rw [h40]; omega
      · rw [hrdi, hrsp]
        unfold Apart
        rw [h40, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
        omega
      · rw [hrdi]
        intro i hi
        have ht := tmp_scr hpre hS48 (a := tmpA m0 + BitVec.ofNat 64 i)
          (by unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hi)
        exact (stack_ok hpre (by omega) (by omega)).2
      · rw [hold]; intro r hr; cases hr
      · rw [hrdi]
        intro l hl i hi h
        exact hpre.2.1.2.2.2.2.2 l hl i hi (tmp_scr hpre hS48 h).1
    have hspec := hfg σ0
    refine Eventually.mono (At2.call hA hm hpc hspec hFg rfl (B := post) (σ := [])
      (res := []) (resM := [(0, 8, 20), (0, 16, 21)]) (p := 2) (lim := [(0, 0, 48)])
      (clim := [(0, 8, 32)]) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sf a ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inr ⟨_, h⟩
    intro st2 ⟨hdf2, σ1, hrp, hown, hres⟩
    have hgift : ∀ a, (InRange (reg st1.data .rdi) 24 a ∨ ProverAsm.Statement.TranscriptTier.InRegions (old 24 st1.data) a) →
        InLim (entry.envAt k (g0 m0) m0) [(0, 8, 32)] a := by
      rintro a (h | ⟨r, hr, -⟩)
      · rw [hrdi] at h
        obtain ⟨-, h1, h2⟩ := tmp_scr hpre hS48 h
        refine ⟨(0, 8, 32), List.mem_singleton_self _, _, _, hb0, ?_, ?_⟩ <;>
          simp only <;> rw [rsp_sub (by omega)] <;> omega
      · rw [hold] at hr; cases hr
    refine ⟨⟨hrp.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_, hrp.1.2,
        hrp.1.1⟩, (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] [(0, 8, 20), (0, 16, 21)]) (gC_gok _ _ _ _ _)
        (by decide +kernel) (h.elim id False.elim)), ?_⟩
    · rcases h with h | h | h | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inl h)))
      · exact .inl (hgift a h)
      · exact .inr (.inl (.inr (.inr h)))
    · rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inl (scratch_out hpre hS hrsp h)
      · exact .inr (unm_of_kept hk1 h)
    · have he := (regions_ent hpre (oldOk_nil _ _ _) hS48 hreg hr).2 i hi
      rcases h with h | h | h
      · exact he.2 (.inl h)
      · exact he.2 (scratch_out hpre hS hrsp h)
      · have := hk1 _ he.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · -- `PostP`
      have he8 : (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 8 = reg st1.data .rdi := by
        rw [hbase0, hrdi]; bv_omega
      have he16 : (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 16 =
          reg st1.data .rdi + 8#64 := by
        rw [hbase0, hrdi]; bv_omega
      have hrt : RtAt rt σ0 m0 [] σ1 st2.data := ⟨hrp.2.1, hrp.2.2.1, hrp.2.2.2.2.2, fun a ha ↦ by
        rcases hown a ha with h | h | ⟨r, hr, -⟩
        · exact .inl h
        · exact .inr (.inl (unm_of_kept hk1 h))
        · rw [hold] at hr; cases hr⟩
      have hg20 : gC [] [] [(0, 8, 20), (0, 16, 21)] (entry.envAt k (g0 m0) m0) st2.data 20 =
          word st2.data.dmem (reg st1.data .rdi) := by
        show word _ (_ + BitVec.ofNat 64 8) = _
        rw [he8]
      have hg21 : gC [] [] [(0, 8, 20), (0, 16, 21)] (entry.envAt k (g0 m0) m0) st2.data 21 =
          word st2.data.dmem (reg st1.data .rdi + 8#64) := by
        show word _ (_ + BitVec.ofNat 64 16) = _
        rw [he16]
      refine ⟨hdf2, hn0, σ1, hrt, ?_⟩
      rw [hg20, hg21]
      rcases hres with h | ⟨h0, hb, hq, hal, hH, -, hlv⟩
      · exact .inl h
      · have hnb : ProverAsm.Runtime.X64.FinishGrow.nbOf 24 st1.data = 24 * (reg m0 .rsi).toNat := by
          unfold ProverAsm.Runtime.X64.FinishGrow.nbOf; rw [hrcx]
        rw [hnb] at hb hH hlv
        rw [hold, List.foldl_nil] at hlv
        exact .inr ⟨h0, hq, hal, hb, handed_up hpre (oldOk_nil _ _ _) (G' := fun _ ↦ False) (hG' := fun _ h ↦ h.elim) (G := ProverAsm.Statement.TranscriptTier.InRegions (old 24 st1.data))
          (fun a ⟨r, hr, _⟩ ↦ by rw [hold] at hr; cases hr) hk1 hH, hlv⟩
  · -- `n = 0`: the empty `Vec`.
    have hz : (SBool.not (ProverAsm.Runtime.X64.FinishGrow.cZero (.var 4))).eval
        (entry.envAt k (g0 m0) m0) = false := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at hz
    have hn : reg m0 .rsi = 0 := by
      have := ProverAsm.Runtime.X64.FinishGrow.cZero_spec hz
      rw [← hg4]; exact of_decide_eq_true this.symm
    obtain ⟨h1, h2, hdf', hrt', hpost, -⟩ := exit_rt hpre (oldOk_nil _ _ _) hS48 hA hreg hm hpc
      (lim := [(0, 0, 48), (1, 0, 24)]) (by decide +kernel) (by decide +kernel) hA.p
      (σ1 := σ0) ⟨hpre.2.1.2.1, hpre.2.1.2.2.1, hpre.2.1.2.2.2.2.1, fun a h => .inl h⟩
    have hw0 := word_at hm (r := 1) (off := 0) (v := .lit 0) hb1 (by decide) (by decide +kernel)
    have hw8 := word_at hm (r := 1) (off := 8) (v := .lit 8) hb1 (by decide) (by decide +kernel)
    have hw16 := word_at hm (r := 1) (off := 16) (v := .lit 0) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    exact .done _ (.inl ⟨h1, h2, hdf', σ0, (ProverAsm.Runtime.X64.FinishGrow.rtpost_mono hpost fun _ h ↦ h.elim id fun ⟨_, hr, _⟩ ↦ by cases hr), fun a h ↦ .inl h, .inr ⟨hw0.trans hn.symm, hw16,
      .inl ⟨by rw [hn]; rfl, hw8, rfl⟩⟩⟩)

/-- **`vec_with::<Vec<F192>>` meets its contract**, given the pin's `finish_grow`'s, whose stack is `48`
bytes less. -/
theorem vw_spec (hp : Placed code k) (hfg : FgSpec pinFgSym rt Sf 24) (hS : Sf + 48 ≤ S) :
    VwSpec sym 24 rt S := by
  intro σ0 m0 hpre
  rw [show Kraken.label! sym = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step hp hfg hS hpre) fun st h => ?_
  rcases h with h | ⟨g, h⟩
  · exact .done _ h
  · exact post_step hp (by omega) hpre h

end

end ProverX64V3Clmul.Shim.Callees.VecWith.VecF192
