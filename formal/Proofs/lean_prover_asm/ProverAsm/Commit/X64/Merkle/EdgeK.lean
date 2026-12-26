module

public import ProverAsm.Commit.X64.Merkle.EdgeM
public meta import ProverAsm.Commit.X64.Merkle.EdgeM
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `MerkleBuilder::new` from `cK`

After a `keccak_f` of the zero prefix's loop: with calls left, the next `keccak_f` and `cK`; after the
last, the leaf hasher written from the state (`Staged` or `Direct`) and `cM`, or the assert on the image
(`panic_fmt`, 288).
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Model.Merkle ProverX64V3Clmul.Commit.MerkleBuilderNew
open ProverAsm.Statement.Transcript (lanesBytes)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wK := run code (jumpTable code) cuts cK.i cK.S

@[expose] public section

/-- The ghosts of `cK` from `cK`: one call fewer left. -/
def σKK : List (Nat × Sym) := [(26, .bin .sub .W64 (.var 26) (.lit 1))]

end

public section

/-- The calls left after a `decq`. -/
theorem dec_eval [Kraken.Labels] {env : Env} (h1 : 1 ≤ (env.vars 26).toNat) :
    ((Sym.bin .sub .W64 (.var 26) (.lit 1)).eval env).toNat = (env.vars 26).toNat - 1 := by
  show (ext .W64 (low .W64 (env.vars 26) - low .W64 (BitVec.ofNat 64 1))).toNat = _
  rw [low_W64, low_W64, ext_W64, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp

theorem zeroPrefix_succ (n : Nat) :
    zeroPrefix LeanVM.Semantics.keccakF1600 (n + 1) =
      LeanVM.Semantics.keccakF1600 (zeroPrefix LeanVM.Semantics.keccakF1600 n) :=
  permuteTimes_succ' _ n _

variable [Host] {k : Nat} {rt : Runtime} {S Srt lanes : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

/-- **From `cK`**: a stop entry, `cK` or `cM`. -/
theorem stepK (hp : Placed code k) (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S)
    (hkf : ProverAsm.Statement.Keccak.KeccakFSpec) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) cK (fact rt σ0 m0 nl rw dw lw 2) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Next k rt S Srt lanes σ0 m0 nl rw dw lw 2 g st.data) st := by
  obtain ⟨σr, hcm, hn, hkf2⟩ := hA.p
  have h0 : (cK.envAt k g st.data).regions[0]? = some (g 17, 616) := by
    show (cK.regions g)[0]? = _
    rw [Cut.regions_get]
    rfl
  have hl1 := hkf2.left1
  have hl2 := hkf2.left2
  have h27 : ((Sym.var 27).eval (cK.envAt k g st.data)).toNat = zbOf dw lw := hkf2.zb
  have h28 : ((Sym.var 28).eval (cK.envAt k g st.data)).toNat = 8 * rw := hkf2.row
  have h29 : ((Sym.var 29).eval (cK.envAt k g st.data)).toNat = 8 * lw := hkf2.leaf
  have hsub : ((Sym.bin .sub .W64 (.var 26) (.lit 1)).eval (cK.envAt k g st.data)).toNat =
      (g 26).toNat - 1 := dec_eval hl1
  -- the last call: the state is the zero prefix's
  have hlast : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 26) (.lit 1)) (.lit 0))).eval
      (cK.envAt k g st.data) = false → BytesAt st.data.dmem (g 17 + BitVec.ofNat 64 136)
        (stateBytes (zeroPrefix LeanVM.Semantics.keccakF1600 (zbOf dw lw))) := fun h => by
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at h
    have h' := congrArg BitVec.toNat h
    rw [hsub] at h'
    have h00 : ((Sym.lit 0).eval (cK.envAt k g st.data)).toNat = 0 := rfl
    have := hkf2.state
    rwa [show zbOf dw lw - (g 26).toNat + 1 = zbOf dw lw by omega] at this
  have himg : ((imgS (.var 29) (.var 27)).eval (cK.envAt k g st.data)).toNat = 8 * lw - 136 * zbOf dw lw := by
    rw [toNat_imgS (by rw [h27, h29]; unfold zbOf; omega), h27, h29]
  have hival : (hasher rw dw lw).image = 8 * lw - 136 * zbOf dw lw := by
    simp [hasher, LeafHasher.new, zbOf, LeanVM.Protocol.KeccakHash.rate, Nat.mul_comm]
  have hmu : ∀ j' g' st', μ j' g' st'.data < μ 2 g st.data →
      At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) (node j') (fact rt σ0 m0 nl rw dw lw j') g' st' (rtRel σ0.own) →
      Next k rt S Srt lanes σ0 m0 nl rw dw lw 2 g st.data st' :=
    fun j' g' st' hlt h => .inr ⟨j', g', h, hlt⟩
  have hμM : ∀ g' d', μ 3 g' d' < μ 2 g st.data := fun g' d' => by
    have := W_big
    simp only [μ, phase]
    simp
    omega
  refine At2.walk hp hA wK ⟨rfl, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- calls left: the next `keccak_f`
    rintro st1 ⟨hm, hc, hpc⟩
    have hne : (g 26).toNat ≠ 1 := by
      have := hc.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at this
      intro h
      apply this
      apply BitVec.eq_of_toNat_eq
      rw [hsub, h]
      rfl
    have hst : BytesAt st1.data.dmem (g 17 + BitVec.ofNat 64 136)
        (lanesBytes (zeroPrefix LeanVM.Semantics.keccakF1600 (zbOf dw lw - (g 26).toNat + 1))) :=
      kept_write hm h0 (by decide) (by decide +kernel) (length_lanesBytes _) hkf2.state
    refine (keccak_call hpre hS hkf (c := cK) rfl rfl rfl hA hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (σ := σKK) (by decide +kernel) (by decide +kernel) hcm.rtf hcm.df hst
      (P' := fact rt σ0 m0 nl rw dw lw 2) fun d2 hf hdf2 hby => ?_).mono fun st2 h => hmu 2 _ st2 ?_ h
    · refine ⟨σr, ⟨hf, hdf2, hcm.pow, hcm.cut, hcm.len⟩, ⟨hn.ne, hn.al, hn.blk⟩,
        ⟨hkf2.args, hkf2.zb, hkf2.row, hkf2.leaf, ?_, ?_, ?_⟩⟩
      · show 1 ≤ ((Sym.bin .sub .W64 (.var 26) (.lit 1)).eval _).toNat
        rw [hsub]; omega
      · show ((Sym.bin .sub .W64 (.var 26) (.lit 1)).eval _).toNat ≤ _
        rw [hsub]; omega
      · show BytesAt _ (g 17 + _) (lanesBytes (zeroPrefix _
          (zbOf dw lw - ((Sym.bin .sub .W64 (.var 26) (.lit 1)).eval (cK.envAt k g st.data)).toNat + 1)))
        rw [hsub, show zbOf dw lw - ((g 26).toNat - 1) + 1 = zbOf dw lw - (g 26).toNat + 1 + 1 by omega,
          zeroPrefix_succ]
        exact hby
    · have := W_big
      show μ 2 (gC σKK [] [] _ st2.data) st2.data < μ 2 g st.data
      simp only [μ, phase]
      simp
      show ((Sym.bin .sub .W64 (.var 26) (.lit 1)).eval (cK.envAt k g st.data)).toNat < (g 26).toNat
      rw [hsub]
      omega
  · rintro st' ⟨hm, -, hpc⟩
    exact (stop_leaf hp hA hm (by decide +kernel) rfl hpc wS288 (by simp [stopEntries])).mono fun _ h => .inl (.inr h)
  · -- the last call, `Staged`
    rintro st1 ⟨hm, hc, hpc⟩
    have hst := hlast hc.2.2.1
    have hne : (hasher rw dw lw).image ≠ 8 * rw := by
      have : c2KS.eval (cK.envAt k g st.data) = true := hc.2.1
      simp only [c2KS, SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at this
      intro h
      apply this
      apply BitVec.eq_of_toNat_eq
      rw [himg, h28, ← hival, h]
    have hlh : LeafHasherAt st1.data.dmem (g 17 + BitVec.ofNat 64 336) (hasher rw dw lw) := by
      refine lh_of ?_ (fun h => absurd h hne) fun _ => ⟨?_, ?_, ?_⟩
      · rw [addr_add]
        exact usize_write hm h0 (by decide) (v := .var 28) (by decide +kernel) h28
      · exact usize_write hm h0 (by decide) (v := .lit 1) (by decide +kernel) rfl
      · rw [addr_add]
        exact usize_write hm h0 (by decide) (v := imgS (.var 29) (.var 27)) (by decide +kernel) (himg.trans hival.symm)
      · rw [addr_add]
        exact copy_write hm h0 (src := 136) (by decide) (by decide +kernel) (length_lanesBytes _) hst
    exact .done _ (hmu 3 _ st1 (hμM _ _)
      (edge_toM hpre hS (c := cK) rfl rfl hA hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel)
        hcm hn hkf2.args hlh))
  · -- the last call, `Direct`
    rintro st1 ⟨hm, hc, hpc⟩
    have hst := hlast hc.2.1
    have heq : (hasher rw dw lw).image = 8 * rw := by
      have : c2KS.eval (cK.envAt k g st.data) = false := hc.1
      simp only [c2KS, SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at this
      have := congrArg BitVec.toNat this
      rw [himg, h28] at this
      rw [hival, this]
    have hlh : LeafHasherAt st1.data.dmem (g 17 + BitVec.ofNat 64 336) (hasher rw dw lw) := by
      refine lh_of ?_ (fun _ => ⟨?_, ?_⟩) fun h => absurd heq h
      · rw [addr_add]
        exact usize_write hm h0 (by decide) (v := .var 28) (by decide +kernel) h28
      · exact usize_write hm h0 (by decide) (v := .lit 0) (by decide +kernel) rfl
      · rw [addr_add]
        exact copy_write hm h0 (src := 136) (by decide) (by decide +kernel) (length_lanesBytes _) hst
    exact .done _ (hmu 3 _ st1 (hμM _ _)
      (edge_toM hpre hS (c := cK) rfl rfl hA hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel)
        hcm hn hkf2.args hlh))

end

end ProverAsm.Commit.X64.Merkle
