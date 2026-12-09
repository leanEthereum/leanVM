/-
  LeanVM.Guest.B1.Sig.SphincsCalls

  `verify_sig_lean_sphincs`'s three calls of `sp_wots`: the words the signature's reader looks the
  frames up by are the reference function's call words.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SphincsLinksAll
public import LeanVM.Guest.B1.Sig.SpWotsSound
public import LeanVM.Guest.CoreFind
public import LeanVM.KernelRfl
-- `sphP_call` reads the body; it also keeps `lake-build.py --dev`'s kernel on this module
-- (`CORE_READ`).
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core

/-!
# The calls of `sp_wots`

Layer `l`'s call is the body's piece `32 + 3 l` (`sphP_call`) and the reference function's
(`sphQ_call`, `layerCall`). Under the body, its values' words are the segment's terms' at the names'
words (`Seg.Agrees`, `sphincs_fwd`): **`sph_call_words`**; so the call relation holds at the words
`sphWotsFrame` looks the frame up by: **`sph_call_rel`**; and under a call relation that unfolds
at the frame map, that frame is one of `sp_wots`, which checks its meaning there: **`sph_wots_ok`**.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

public section

theorem sphP_call0 : sphP 32 = [.call fn_idx% «sp_wots» (sphCallOf 0).1 (sphCallOf 0).2] := by
  kernel_rfl
theorem sphP_call1 : sphP 35 = [.call fn_idx% «sp_wots» (sphCallOf 1).1 (sphCallOf 1).2] := by
  kernel_rfl
theorem sphP_call2 : sphP 38 = [.call fn_idx% «sp_wots» (sphCallOf 2).1 (sphCallOf 2).2] := by
  kernel_rfl

theorem sphQ_call0 : sphQ 32 = layerCall 0 := by kernel_rfl
theorem sphQ_call1 : sphQ 35 = layerCall 1 := by kernel_rfl
theorem sphQ_call2 : sphQ 38 = layerCall 2 := by kernel_rfl

/-- Layer `l`'s call: the body's piece and the reference function's segment. -/
theorem sph_call_at {l : ℕ} (hl : l < 3) :
    sphP (32 + 3 * l) = [.call fn_idx% «sp_wots» (sphCallOf l).1 (sphCallOf l).2] ∧
      sphQ (32 + 3 * l) = layerCall l := by
  interval_cases l
  exacts [⟨sphP_call0, sphQ_call0⟩, ⟨sphP_call1, sphQ_call1⟩, ⟨sphP_call2, sphQ_call2⟩]

/-- **Layer `l`'s call words**: under the body, the words of the call's values are its segment's
terms' at the names' words. -/
theorem sph_call_words {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ Fn.«verify_sig_lean_sphincs».core.body False kret) {l : ℕ}
    (hl : l < 3) :
    (sphCallOf l).1.map σ =
        [sphMap.rho σ .seedLo, (layerC1 l).eval (sphMap.rho σ), (layerC2 l).eval (sphMap.rho σ),
          sphMap.rho σ (.enc l 0), sphMap.rho σ (.enc l 1), sphMap.rho σ (.lside l)] ∧
      (sphCallOf l).2.map σ =
        [sphMap.rho σ (.lleaf l 0), sphMap.rho σ (.lleaf l 1), sphMap.rho σ (.lbit l)] := by
  obtain ⟨-, -, -, -, hag⟩ := sphincs_fwd hb
  obtain ⟨hp, hq⟩ := sph_call_at hl
  have h := hag (32 + 3 * l)
  rw [hp, hq] at h
  exact h _ _ _ rfl

/-- **Layer `l`'s call relation**, at the words the signature's frame is looked up by. -/
theorem sph_call_rel {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ Fn.«verify_sig_lean_sphincs».core.body False kret) {l : ℕ}
    (hl : l < 3) :
    C fn_idx% «sp_wots» ((sphCallOf l).1.map σ) ((sphCallOf l).2.map σ) := by
  obtain ⟨-, -, hs, -, -⟩ := sphincs_fwd hb
  obtain ⟨ha, hr⟩ := sph_call_words hb hl
  have h := hs (layerCall l) (by
    interval_cases l <;> simp [sphincsRef])
  rw [ha, hr]
  exact h

/-- **Layer `l`'s `sp_wots` frame checks its meaning** (`SpWotsOk`) at the call's words, its
arms and chain starts those of the frame the signature is read off. -/
theorem sph_wots_ok {P : Program} [Finds P fn_idx% «sp_wots» Fn.«sp_wots».core] {C : CallRel}
    {rd : Reader} {V : FrameMap} (hV : UnfoldsVP P rd C V) {σ : Val} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ Fn.«verify_sig_lean_sphincs».core.body False kret) {l : ℕ}
    (hl : l < 3) :
    SpWotsOk rd (spArm (spMap.rho (sphWotsFrame σ V l))) (spStartV (spMap.rho (sphWotsFrame σ V l)))
      [sphMap.rho σ .seedLo, (layerC1 l).eval (sphMap.rho σ), (layerC2 l).eval (sphMap.rho σ),
        sphMap.rho σ (.enc l 0), sphMap.rho σ (.enc l 1), sphMap.rho σ (.lside l)]
      [sphMap.rho σ (.lleaf l 0), sphMap.rho σ (.lleaf l 1), sphMap.rho σ (.lbit l)] := by
  obtain ⟨ha, hr⟩ := sph_call_words hb hl
  obtain ⟨fn, hf, hp, hbody⟩ := hV _ _ _ (sph_call_rel hb hl)
  rw [Finds.find (P := P) (f := fn_idx% «sp_wots») (fn := Fn.«sp_wots».core)] at hf
  cases hf
  have e : V fn_idx% «sp_wots» ((sphCallOf l).1.map σ) ((sphCallOf l).2.map σ) =
      sphWotsFrame σ V l := rfl
  rw [e] at hp hbody
  have h := sp_wots_sound hbody
  rw [hp, ha, hr] at h
  exact h

end
end LeanVM.Guest.B1.Sig
