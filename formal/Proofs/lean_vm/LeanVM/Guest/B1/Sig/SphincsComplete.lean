/-
  LeanVM.Guest.B1.Sig.SphincsComplete

  `verify_lean_sphincs` inline in `main_loop3`, and its layers' calls of `sp_layer`, completely: a
  verifying signature's honest words make their statements hold, popping its hints.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsPops
public import LeanVM.Guest.B1.Sig.SphincsHints
public import LeanVM.Guest.B1.Sig.Frame
public import LeanVM.Core.Memory.Regions
import LeanVM.Guest.B1.Sig.SphincsLinksAll
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.Tower
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3
-- Read by the decided facts; they also keep `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop3.Core
public import LeanVM.Guest.Pack.sp_layer.Core

/-!
# `verify_lean_sphincs`, completely

`sphSeg` reads two values it does not define, the claim's pointer `sphSigner` and the window table
`sphBb`, and defines values numbered `sphLo ..< sphHi` (`sph_frame`, decided). So names `ρ`
satisfying `sphincsRef`, the pointer's and the table's words theirs, complete it
(`sphincs_complete_of_sat`) wherever the call relation reads `sp_layer` as `spLayerR`: the
valuation taking `sphMap.sig ρ` on `sphLo ..< sphHi` and `σ` elsewhere (`sphPatch`).

The check pops the signature's hints (`sphSegPops`, `verify_lean_sphincs_complete`) when the names'
runs spell them (`HonestPops`), each layer's call's entries spliced in (`spLayerPops`).

Each call of the check (`sph_seg_calls`) is on the words its argument terms take, returning into
its leaf's. The check's four loads of the window table, at the digest's hinted bytes, are at its
words below `256` when those bytes are exponents below `256` (`sph_tab_words`). `sp_layer` loads
only the window table, at its counter's bytes (`sl_atoms_ok`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The segment's values -/

/-- A value `sphSeg` may name: the claim's pointer, the window table, or one numbered
`sphLo ..< sphHi`. -/
def sphValOk (v : V) : Bool :=
  v == sphSigner || v == sphBb || (v.path == [] && v.tag == 0 && sphLo ≤ v.idx && v.idx < sphHi)

/-- **The values of `sphSeg`**: the claim's pointer, the window table, and those it defines. -/
theorem sph_frame : (Stmt.valsList sphSeg).all sphValOk = true := by
  rw [← valsAllB_eq]; decide +kernel

/-- The pointer and the table lie below the values the segment defines. -/
theorem sph_pre_lo : sphSigner.idx < sphLo ∧ sphBb.idx < sphLo := by decide

/-- The valuation taking `sphMap.sig ρ` on `sphLo ..< sphHi` and `σ` elsewhere. -/
noncomputable def sphPatch (σ : Val) (ρ : SphName → E) : Val := fun v =>
  if v.path = [] ∧ v.tag = 0 ∧ sphLo ≤ v.idx ∧ v.idx < sphHi then sphMap.sig ρ v else σ v

theorem sphPatch_in {σ : Val} {ρ : SphName → E} {k : ℕ} (h1 : sphLo ≤ k) (h2 : k < sphHi) :
    sphPatch σ ρ (.n k) = sphMap.sig ρ (.n k) :=
  ite_eq_left ⟨rfl, rfl, h1, h2⟩

theorem sphPatch_out {σ : Val} {ρ : SphName → E} {v : V} (h : v.idx < sphLo) : sphPatch σ ρ v = σ v :=
  ite_eq_right fun ⟨_, _, h1, _⟩ => by omega

/-- **`verify_lean_sphincs` is complete, given names satisfying its commands**: where `C` reads
`sp_layer` as `spLayerR`, with the pointer's and the table's words the names', the statements hold
of `sphPatch σ ρ`, which changes `σ` only on `sphLo ..< sphHi`. -/
theorem sphincs_complete_of_sat {C : CallRel} {rd : Reader} {σ : Val} {ρ : SphName → E}
    (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets)
    (hs : Cmd.SatList rd ρ sphincsRef) (hsg : ρ .signer = σ sphSigner) (hbb : ρ .bb = σ sphBb) :
    Completes C rd sphLo sphHi sphSeg σ (fun σ' => σ' = sphPatch σ ρ) := by
  refine ⟨sphPatch σ ρ, fun v hv => ?_, rfl, fun next kret hn => ?_⟩
  · refine ite_eq_right fun ⟨h1, h2, h3, h4⟩ => hv v.idx h3 h4 ?_
    cases v
    simp_all [V.n]
  · have hb := sphincs_bwd_layer (C := C) (rest := []) (next := next) (kret := kret) hC hs
      (by rw [Stmt.HoldsList]; exact hn)
    rw [List.append_nil] at hb
    refine (holdsList_congr sphSeg (fun v hv => ?_) next kret).mp hb
    have hok := List.all_eq_true.mp sph_frame v hv
    simp only [sphValOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with (rfl | rfl) | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
    · rw [sphPatch_out sph_pre_lo.1, ← hsg]
      exact sphincs_sig_signer
    · rw [sphPatch_out sph_pre_lo.2, ← hbb]
      exact sphincs_sig_bb
    · obtain ⟨p, t, k⟩ := v
      simp only at h1 h2 h3 h4
      subst h1 h2
      exact (sphPatch_in h3 h4).symm

/-! ## The calls -/

/-- A call's argument or returned value: read through the map as its term, or the window table. -/
noncomputable def sphArgOk (v : V) (t : Tm SphName) : Bool :=
  valOk sphMap sphLo sphHi v t || (v == sphBb && t.eqb (.v .bb))

/-- Values reading as terms, in turn. -/
noncomputable def sphArgsOk (vs : List V) (ts : List (Tm SphName)) : Bool :=
  vs.length == ts.length && (vs.zip ts).all fun q => sphArgOk q.1 q.2

/-- The segment's three calls: `sp_layer` on layer `l`'s argument terms, into its leaf. -/
noncomputable def sphCallsChk : Bool :=
  (callsOf sphSeg).length == 3 && (List.range 3).all fun l =>
    match (callsOf sphSeg)[l]? with
    | some (f, a, r) => f == fn_idx% «sp_layer» && sphArgsOk a (spLayerArgs l) &&
        sphArgsOk r ((spLayerRetNames l).map .v)
    | none => false

theorem sph_calls_chk : sphCallsChk = true := by decide +kernel

theorem sphArgsOk_map {σ' : Val} {ρ : SphName → E}
    (hσ : ∀ k, sphLo ≤ k → k < sphHi → σ' (.n k) = sphMap.sig ρ (.n k)) (hb : σ' sphBb = ρ .bb) :
    ∀ {vs : List V} {ts : List (Tm SphName)}, sphArgsOk vs ts = true → vs.map σ' = ts.map (Tm.eval ρ)
  | [], [], _ => rfl
  | v :: vs, t :: ts, h => by
    simp only [sphArgsOk, List.length_cons, beq_iff_eq, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hl, h1, h2⟩ := h
    rw [List.map_cons, List.map_cons, sphArgsOk_map hσ hb (vs := vs) (ts := ts)
      (by simp only [sphArgsOk, Bool.and_eq_true, beq_iff_eq]; exact ⟨hl, h2⟩)]
    refine congrArg (· :: _) ?_
    simp only [sphArgOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with h1 | ⟨rfl, h1⟩
    · exact valOk_sound h1 ρ hσ
    · rw [Tm.eqb_sound h1, hb]
      rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [sphArgsOk] at h

/-- **The segment's calls at any names' words**: layer `l`'s call of `sp_layer`, entered, on its
arguments' words, returning into its leaf's. -/
theorem sph_seg_calls {σ σ' : Val} {ρ : SphName → E} (hσ' : σ' = sphPatch σ ρ) (hbb : ρ .bb = σ sphBb)
    {es : List Ev} (hw : walk σ' sphSeg = .fall es) :
    (calls es).map (fun c => (c.f, c.args.map σ', c.rets.map σ', c.taken)) = (List.range 3).map fun l =>
      (fn_idx% «sp_layer», (spLayerArgs l).map (Tm.eval ρ), [ρ (.leaf l 0), ρ (.leaf l 1)], true) := by
  have hσ : ∀ k, sphLo ≤ k → k < sphHi → σ' (.n k) = sphMap.sig ρ (.n k) := fun k h1 h2 => by
    rw [hσ', sphPatch_in h1 h2]
  have hb : σ' sphBb = ρ .bb := by rw [hσ', sphPatch_out sph_pre_lo.2, hbb]
  rw [calls_chkS sphSeg sphEx sph_chk hw, List.map_map]
  have hc := sph_calls_chk
  simp only [sphCallsChk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hl, hc⟩ := hc
  refine List.ext_getElem (by simp [hl]) fun l h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h2
  have hl' := hc l h2
  rw [List.getElem?_eq_getElem (by omega)] at hl'
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  generalize (callsOf sphSeg)[l] = c at hl'
  obtain ⟨f, a, r⟩ := c
  simp only [Bool.and_eq_true, beq_iff_eq] at hl'
  obtain ⟨⟨rfl, ha⟩, hr⟩ := hl'
  rw [sphArgsOk_map hσ hb ha, sphArgsOk_map hσ hb hr]
  rfl

/-! ## The window table's loads -/

/-- The window table's four pointers in the check, `tabs · junk[j]` of the digest's hinted bytes,
`j` in the order of the loads. -/
def sphTabPtrs : List ℕ :=
  [val% «main_loop3» "s3.i4:verify_lean_sphincs.s90#0", val% «main_loop3» "s3.i4:verify_lean_sphincs.s90#5",
    val% «main_loop3» "s3.i4:verify_lean_sphincs.s90#11", val% «main_loop3» "s3.i4:verify_lean_sphincs.s90#18"]

theorem sph_tab_terms :
    ((sphMap.e (val% «main_loop3» "s3.i4:verify_lean_sphincs.s90#0")).1.eqb (.mul (.v .bb) (.v (.junk 2))) &&
      (sphMap.e (val% «main_loop3» "s3.i4:verify_lean_sphincs.s90#5")).1.eqb (.mul (.v .bb) (.v (.junk 3))) &&
      (sphMap.e (val% «main_loop3» "s3.i4:verify_lean_sphincs.s90#11")).1.eqb (.mul (.v .bb) (.v (.junk 4))) &&
      (sphMap.e (val% «main_loop3» "s3.i4:verify_lean_sphincs.s90#18")).1.eqb (.mul (.v .bb) (.v (.junk 1)))) =
      true := by decide +kernel

/-- **The window table's pointers at names' words** are the table's words below `256` when the
digest's hinted bytes `junk[1]` to `junk[4]` are exponents below `256`. -/
theorem sph_tab_words {ρ : SphName → E} (hj : ∀ j, 1 ≤ j → j ≤ 4 → ∃ v < 256, ρ (.junk j) = gen ^ v) :
    ∀ k ∈ sphTabPtrs, ∃ v < 256, sphMap.sig ρ (.n k) = ρ .bb * gen ^ v := by
  have h := sph_tab_terms
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, h1⟩ := h
  intro k hk
  simp only [sphTabPtrs, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · obtain ⟨v, hv, e⟩ := hj 2 (by omega) (by omega)
    exact ⟨v, hv, by show (sphMap.e _).1.eval _ = _; rw [Tm.eqb_sound h2, Tm.eval, Tm.eval, Tm.eval, e]⟩
  · obtain ⟨v, hv, e⟩ := hj 3 (by omega) (by omega)
    exact ⟨v, hv, by show (sphMap.e _).1.eval _ = _; rw [Tm.eqb_sound h3, Tm.eval, Tm.eval, Tm.eval, e]⟩
  · obtain ⟨v, hv, e⟩ := hj 4 (by omega) (by omega)
    exact ⟨v, hv, by show (sphMap.e _).1.eval _ = _; rw [Tm.eqb_sound h4, Tm.eval, Tm.eval, Tm.eval, e]⟩
  · obtain ⟨v, hv, e⟩ := hj 1 (by omega) (by omega)
    exact ⟨v, hv, by show (sphMap.e _).1.eval _ = _; rw [Tm.eqb_sound h1, Tm.eval, Tm.eval, Tm.eval, e]⟩

/-- What `sp_layer` loads: the window table at a counter byte's exponent. -/
noncomputable def slLoad : Atom → Bool
  | .load _ ⟨path, tag, idx⟩ off => path.isEmpty && tag == 0 && off == 0 &&
      (List.range 4).any fun j => (slMap.e idx).1.eqb (.mul (.v .bb) (.v (.ctr j)))
  | _ => true

theorem sl_atoms_ok : (atomsOf Fn.«sp_layer».core.body.dropLast).all slLoad = true := by decide +kernel

theorem loadAddr?_some {σ : Val} {e : Ev} {A : K} (h : Ev.loadAddr? σ e = some A) :
    ∃ d p off, e = .atom (.load d p off) ∧ A = (σ p).limb 0 * addressOfIndex off := by
  unfold Ev.loadAddr? at h
  split at h
  · rename_i d p off
    exact ⟨d, p, off, rfl, (Option.some.inj h).symm⟩
  · cases h

/-- `x`'s low limb times `a`. -/
theorem limb0_mul_ofK (x : E) (a : K) : (x * ofK a).limb 0 = x.limb 0 * a := by
  conv_lhs => rw [Value.eq_ofLimbs x]
  rw [Value.ofLimbs_mul_ofK, Value.ofLimbs_limb0]

/-! ## `sp_layer`'s call -/

/-- **Layer `l`'s call of `sp_layer` at names satisfying its reference function**: a valuation of
its body on the call's arguments' words, under which the body holds returning the returned terms'
words, popping `slPops`, calling nothing, and loading only the window table at its counter's
bytes' exponents, below `256`, when its digits are `g^{d i}` and its counter's bytes exponents
below `256`. -/
theorem sp_layer_complete_loads {C : CallRel} {rd : Reader} {ρl : LName → E} {d : ℕ → ℕ}
    (hsat : Cmd.SatList rd ρl spLayerRef.body) (hd : ∀ i < spV, d i < 16 ∧ ρl (.dig i) = gpow (d i))
    (hctr : ∀ j < 4, ∃ v < 256, ρl (.ctr j) = gen ^ v) :
    ∃ σl : Val, Fn.«sp_layer».core.params.map σl = spLayerRef.params.map ρl ∧
      Stmt.HoldsList C rd σl Fn.«sp_layer».core.body False (· = spLayerRef.rets.map (Tm.eval ρl)) ∧
      ∃ es vs, walk σl Fn.«sp_layer».core.body = .ret es vs ∧ calls es = [] ∧
        evPops rd σl es = slPops ρl ∧
        ∀ A ∈ loadAddrs σl es, ∃ v < 256, A = (ρl .bb).limb 0 * addressOfIndex v := by
  obtain ⟨h1, h2, es, vs, hwd, hw, hc, hp⟩ := sp_layer_complete (C := C) hsat hd
  refine ⟨slMap.sig ρl, h1, h2, es, vs, hw, hc, hp, ?_⟩
  intro A hA
  obtain ⟨e, he, hA⟩ := List.mem_filterMap.mp hA
  obtain ⟨d, ⟨path, tag, idx⟩, off, rfl, rfl⟩ := loadAddr?_some hA
  have hok := List.all_eq_true.mp sl_atoms_ok _ (atoms_chkS _ _ sl_chk hwd _ he)
  simp only [slLoad, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.any_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, j, hj, ht⟩ := hok
  have e1 : slMap.sig ρl ⟨[], 0, idx⟩ = ρl .bb * ρl (.ctr j) := by
    show (slMap.e idx).1.eval ρl = _
    rw [Tm.eqb_sound ht]
    rfl
  obtain ⟨v, hv, ev⟩ := hctr j hj
  refine ⟨v, hv, ?_⟩
  rw [e1, ev, show (gen : E) ^ v = ofK (addressOfIndex v) from Value.gen_pow_eq_ofK _, limb0_mul_ofK,
    show addressOfIndex 0 = 1 from pow_zero _, mul_one]

/-! ## The check, complete -/

/-- **`verify_lean_sphincs` is complete at names satisfying its commands whose runs are `pops`**:
where `C` reads `sp_layer` as `spLayerR`, the statements hold of `sphPatch σ ρ`, which changes `σ`
only on `sphLo ..< sphHi`; under any valuation agreeing with it below `sphHi` they pop `pops`, the
layers' calls splicing in `k0`, `k1`, `k2`, when the names' runs spell `pops` (`hp`) and the FORS and
index windows are exponents below their arm counts. -/
theorem verify_lean_sphincs_complete_of {C : CallRel} {rd : Reader} {σ : Val} {ρ : SphName → E}
    {k0 k1 k2 pops : List Pop} (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets)
    (hs : Cmd.SatList rd ρ sphincsRef) (hsg : ρ .signer = σ sphSigner) (hbb : ρ .bb = σ sphBb)
    (hfw : ∀ i < 2 * spTrees, ∃ k < spArms, ρ (.fw i) = gpow k)
    (hwin : ∀ j < 5, ∃ k < spWinArms j, ρ (.win j) = gpow k) (hp : expPops ρ sphEx [k0, k1, k2] = pops) :
    Completes C rd sphLo sphHi sphSeg σ fun σ' =>
      σ' = sphPatch σ ρ ∧ ∀ σ'', AgreeBelow sphHi σ' σ'' → SplicePops rd σ'' sphSeg [k0, k1, k2] pops := by
  refine (sphincs_complete_of_sat hC hs hsg hbb).mono le_rfl le_rfl fun σ' h => ⟨h, fun σ'' hag => ?_⟩
  subst h
  rw [← hp]
  exact sphincs_splicePops (fun k h1 h2 => by rw [← hag k h2, sphPatch_in h1 h2]) hfw hwin _ _ _

/-- **`verify_lean_sphincs` is complete at names satisfying its commands whose runs spell a
signature's hints**: the statements hold of `sphPatch σ ρ`; under any valuation agreeing with it
below `sphHi` they pop the signature's hints, the layers' calls splicing in their entries. -/
theorem verify_lean_sphincs_complete {C : CallRel} {rd : Reader} {σ : Val} {ρ : SphName → E}
    {pk : Sphincs.PublicKey} {m : HashSig.Message} {sig : Sphincs.Signature}
    (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets)
    (hs : Cmd.SatList rd ρ sphincsRef) (hsg : ρ .signer = σ sphSigner) (hbb : ρ .bb = σ sphBb)
    (hfw : ∀ i < 2 * spTrees, ∃ k < spArms, ρ (.fw i) = gpow k)
    (hwin : ∀ j < 5, ∃ k < spWinArms j, ρ (.win j) = gpow k) (hp : HonestPops ρ pk m sig) :
    Completes C rd sphLo sphHi sphSeg σ fun σ' =>
      σ' = sphPatch σ ρ ∧ ∀ σ'', AgreeBelow sphHi σ' σ'' →
        SplicePops rd σ'' sphSeg [spLayerPops pk m sig 0, spLayerPops pk m sig 1, spLayerPops pk m sig 2]
          (sphSegPops pk m sig) :=
  verify_lean_sphincs_complete_of hC hs hsg hbb hfw hwin hp

end
end LeanVM.Guest.B1.Sig
