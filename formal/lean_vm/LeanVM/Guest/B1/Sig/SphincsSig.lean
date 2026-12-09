/-
  LeanVM.Guest.B1.Sig.SphincsSig

  The leanSPHINCS signature `verify_sig_lean_sphincs` checks, read off its names' words and the
  frames of its three `sp_wots` calls.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinksOwn
public import LeanVM.Guest.B1.Sig.SpWotsLinks3
public import LeanVM.Guest.B1.Sig.SpWotsSem
public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.Data.NameStrings

/-!
# The signature `verify_sig_lean_sphincs` checks

`sphincsSigOf σ V` reads the signature off `verify_sig_lean_sphincs`'s valuation `σ`, through its
names' words `sphMap.rho σ` (`SphincsLinks`), and off the frames the frame map `V` names for its
three calls of `sp_wots`, through theirs (`spMap.rho`, `SpWotsLinks`); it mentions no hash. An
18-byte value is the value of its name's two cells (`valueOf`); a path's window takes the arm its
hinted word names (`logG`), and a value hinted in an arm is read in that arm.

* the randomizer `R`: `rand`;
* FORS tree `c`'s opening (`sphForsOpening`): its secret, hinted in the arm of its first window,
  and at each height `z` the sibling hinted in the arm of `z`'s window (`pathWin`);
* layer `l`'s signature (`sphLayerOf`): its counter, its four bytes hinted in the exponent, the
  first the most significant (`sphCounter`); its chain values, the chain starts the frame of its
  call of `sp_wots` hints in the arms its groups take (`spChainOf`); its path, as FORS's.

The frame of layer `l`'s call is the one at the words of the call's arguments and returns in
`σ` (`sphCallOf`, read off the body's piece that is the call).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- The window of a path's level `z`: three levels a window, the last window the rest. -/
def pathWin (z : ℕ) : ℕ := min (z / 3) 2

/-- The arms window `w` of a path of height `h` dispatches on. -/
def winArms (h w : ℕ) : ℕ := 2 ^ winBits h w

/-- **FORS tree `c`'s opening**, off the names' words `ρ`: its secret in the arm of its first
window, the sibling at height `z` in the arm of `z`'s window. -/
noncomputable def sphForsOpening (ρ : SphName → E) (c : ℕ) : Sphincs.ForsTreeOpening where
  secret := valueOf (ρ (.fsec c (logG (ρ (.fwin c 0)) 16) 0))
    (ρ (.fsec c (logG (ρ (.fwin c 0)) 16) 1))
  path z := valueOf (ρ (.fsib c z.val (logG (ρ (.fwin c (pathWin z.val))) 16) 0))
    (ρ (.fsib c z.val (logG (ρ (.fwin c (pathWin z.val))) 16) 1))

/-- **Layer `l`'s counter**: its four bytes, hinted as the exponents of their marks, the first the
most significant. -/
noncomputable def sphCounter (ρ : SphName → E) (l : ℕ) : Sphincs.EncodingCounter :=
  BitVec.ofNat 32 (logG (ρ (.ctr l 0)) 256 * 2 ^ 24 + logG (ρ (.ctr l 1)) 256 * 2 ^ 16 +
    logG (ρ (.ctr l 2)) 256 * 2 ^ 8 + logG (ρ (.ctr l 3)) 256)

/-- Layer `l`'s sibling at height `z`, in the arm of `z`'s window. -/
noncomputable def sphLayerSib (ρ : SphName → E) (l z : ℕ) : Sphincs.Digest :=
  valueOf (ρ (.lsib l z (logG (ρ (.lwin l (pathWin z))) (winArms (layerHeightN l) (pathWin z))) 0))
    (ρ (.lsib l z (logG (ρ (.lwin l (pathWin z))) (winArms (layerHeightN l) (pathWin z))) 1))

/-- **Chain `i`'s start in `sp_wots`'s frame `w`**: hinted in the arm its group takes. -/
noncomputable def spChainOf (w : Val) (i : ℕ) : Sphincs.Digest :=
  valueOf (spMap.rho w (.start i (spArm (spMap.rho w) (i / 3)) 0))
    (spMap.rho w (.start i (spArm (spMap.rho w) (i / 3)) 1))

/-- **Layer `l`'s call of `sp_wots`**: its arguments' and its returns' values, read off the body's
piece that is the call (`32 + 3 l`). -/
noncomputable def sphCallOf (l : ℕ) : List V × List V :=
  match sphP (32 + 3 * l) with
  | [.call _ a r] => (a, r)
  | _ => ([], [])

/-- The frame of layer `l`'s call of `sp_wots`, at its arguments' and returns' words. -/
noncomputable def sphWotsFrame (σ : Val) (V : FrameMap) (l : ℕ) : Val :=
  V fn_idx% «sp_wots» ((sphCallOf l).1.map σ) ((sphCallOf l).2.map σ)

/-- **Layer `l`'s one-time signature and path**, its chain values off the frame of its call. -/
noncomputable def sphLayerOf (σ : Val) (V : FrameMap) (l : Sphincs.Layer) :
    Sphincs.LayerSignature l where
  counter := sphCounter (sphMap.rho σ) l.val
  chainValues i := spChainOf (sphWotsFrame σ V l.val) i.val
  authenticationPath j := sphLayerSib (sphMap.rho σ) l.val j.val

/-- **The leanSPHINCS signature `verify_sig_lean_sphincs` checks**, read off its valuation `σ` and
the frame map `V`. -/
noncomputable def sphincsSigOf (σ : Val) (V : FrameMap) : Sphincs.SignatureFields where
  randomizer := valueOf (sphMap.rho σ (.rand 0)) (sphMap.rho σ (.rand 1))
  forsOpening c := sphForsOpening (sphMap.rho σ) c.val
  layers l := sphLayerOf σ V l

/-! ## The names' words at their owners -/

/-- Whether the value `k` owns the name `x`, a `Bool` the kernel evaluates. -/
def ownsAt {X : Type} [DecidableEq X] (m : Map X) (k : ℕ) (x : X) : Bool :=
  match m.e k with
  | (.v y, true) => decide (y = x)
  | _ => false

theorem ownsAt_spec {X : Type} [DecidableEq X] {m : Map X} {k : ℕ} {x : X}
    (h : ownsAt m k x = true) : m.e k = (.v x, true) := by
  unfold ownsAt at h
  split at h
  · rename_i y he
    rw [he, of_decide_eq_true h]
  · cases h

/-- A name's word is its owner's, `verify_sig_lean_sphincs`'s. -/
theorem sph_rho_at (σ : Val) {k : ℕ} {x : SphName} (h : ownsAt sphMap k x = true) :
    sphMap.rho σ x = σ (.n k) :=
  Map.rho_owner sph_distinct σ (ownsAt_spec h)

/-- A name's word is its owner's, `sp_wots`'s. -/
theorem sp_rho_at (w : Val) {k : ℕ} {x : SpName} (h : ownsAt spMap k x = true) :
    spMap.rho w x = w (.n k) :=
  Map.rho_owner sp_distinct w (ownsAt_spec h)

end
end LeanVM.Guest.B1.Sig
