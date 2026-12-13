/-
  Guest.Functions.Sig.SphincsComplete

  `verify_lean_sphincs` inline in `main_loop3`, and its layers' calls of `sp_layer`, completely: a
  verifying signature's honest words make their statements hold, popping its hints.
-/

module

public import Guest.Functions.Sig.SphincsPops
public import Guest.Functions.Sig.SphincsHonestRef
public import Guest.Functions.Sig.ClaimRaw
public import Guest.Functions.Sig.Frame
public import Guest.Memory.Regions
import Guest.Functions.Sig.SphincsLinksAll
import Guest.Value.Bits
import Guest.Value.Tower
import Guest.ValRef
import Guest.Data.ValNames.main_loop3
-- Read by the decided facts; they also keep `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.main_loop3.Core
public import Guest.Pack.sp_layer.Core

/-!
# `verify_lean_sphincs`, completely

`sphSeg` reads two values it does not define, the claim's pointer `sphSigner` and the window table
`sphBb`, and defines values numbered `sphLo ..< sphHi` (`sph_frame`, decided). So names `ρ`
satisfying `sphincsRef`, the pointer's and the table's words theirs, complete it
(`sphincs_complete_of_sat`) wherever the call relation reads `sp_layer` as `spLayerR`: the
valuation taking `sphMap.sig ρ` on `sphLo ..< sphHi` and `σ` elsewhere (`sphPatch`).

A verifying signature's honest words (`sphHonest`) satisfy `sphincsRef` (`sphincsRef_honest`), so
`verify_lean_sphincs_complete`: the statements hold and pop the signature's entries in the guest's
order (`sphSegPops`, the hints stream by stream: `sphSegPops_sameStreams`), each layer's call
splicing in its own (`spLayerPops`). Each call (`sph_seg_calls`) is on the words its argument terms
take, and `sp_layer` is complete there (`sp_layer_honest`), loading only the window table's first
`256` words. The check's own two loads of the window table are there too (`sphHonest_tab`).
-/

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core Common.Parameters
open Common.Parameters
open Common.Parameters (eOfNat)
open LeanVM.Guest.Ref LeanVM.Guest.Memory LeanVM.Protocol.Verifier


@[expose] public section

/-! ## The segment's values -/

/-- A value `sphSeg` may name: the claim's pointer, the window table, or one numbered
`sphLo ..< sphHi`. -/
def sphValOk (v : V) : Bool :=
  v == sphSigner || v == sphBb || (v.path == [] && v.tag == 0 && sphLo ≤ v.idx && v.idx < sphHi)

/-- **The values of `sphSeg`**: the claim's pointer, the window table, and those it defines. -/
theorem sph_frame : (Stmt.valsList sphSeg).all sphValOk = true := by
  decide +kernel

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

/-! ## The honest check -/

section Honest

variable {rd : Reader} {pk : Sphincs.PublicKey} {m : HashSig.Message} {sig : Sphincs.Signature}

/-- **`verify_lean_sphincs` is complete**: where `C` reads `sp_layer` as `spLayerR`, on a memory
holding its first `256` words, the window table at `sphBb` and, at the pointer, the claim of `(pk, m)`
(`spRaw` of its cells, `spRaw_cells`), when `sig` verifies `m` under `pk`, its statements hold of
`sphPatch` of the honest words, which changes `σ` only on `sphLo ..< sphHi`; under any valuation
agreeing with it below `sphHi` they pop `sphSegPops`, the layers' calls splicing in `spLayerPops`. -/
theorem verify_lean_sphincs_complete {C : CallRel} {σ : Val}
    (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets) (hm : MemOK rd 256)
    (hbb : ByteBits rd (σ sphBb))
    (hc : ClaimAt rd (σ sphSigner) (Node.LeanSphincsClaim.toClaim (pk, m)))
    (hv : Sphincs.verifyWithKeccak pk m sig = true) :
    Completes C rd sphLo sphHi sphSeg σ fun σ' =>
      σ' = sphPatch σ (sphHonest rd (σ sphBb) (σ sphSigner) pk m sig) ∧
        ∀ σ'', AgreeBelow sphHi σ' σ'' → SplicePops rd σ'' sphSeg
          [spLayerPops pk m sig 0, spLayerPops pk m sig 1, spLayerPops pk m sig 2] (sphSegPops pk m sig) := by
  rw [← spRaw_cells] at hc
  refine (sphincs_complete_of_sat hC (sphincsRef_honest hm hbb hc hv) rfl rfl).mono le_rfl le_rfl
    fun σ' h => ⟨h, fun σ'' hag => ?_⟩
  subst h
  rw [← sphSegPops_honest (rd := rd) (bb := σ sphBb) (p := σ sphSigner)]
  exact sphincs_splicePops (fun k h1 h2 => by rw [← hag k h2, sphPatch_in h1 h2])
    (fun i hi => ⟨_, shFw_lt hi, rfl⟩) (fun j hj => ⟨_, shWin_lt hj, rfl⟩) _ _ _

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

/-- **The segment's calls at the honest words**: layer `l`'s call of `sp_layer`, entered, on its
arguments' words, returning into its leaf's. -/
theorem sph_seg_calls {σ σ' : Val} (hσ' : σ' = sphPatch σ (sphHonest rd (σ sphBb) (σ sphSigner) pk m sig))
    {es : List Ev} (hw : walk σ' sphSeg = .fall es) :
    (calls es).map (fun c => (c.f, c.args.map σ', c.rets.map σ', c.taken)) = (List.range 3).map fun l =>
      (fn_idx% «sp_layer», (spLayerArgs l).map (Tm.eval (sphHonest rd (σ sphBb) (σ sphSigner) pk m sig)),
        [sphHonest rd (σ sphBb) (σ sphSigner) pk m sig (.leaf l 0),
          sphHonest rd (σ sphBb) (σ sphSigner) pk m sig (.leaf l 1)], true) := by
  set ρ := sphHonest rd (σ sphBb) (σ sphSigner) pk m sig
  have hσ : ∀ k, sphLo ≤ k → k < sphHi → σ' (.n k) = sphMap.sig ρ (.n k) := fun k h1 h2 => by
    rw [hσ', sphPatch_in h1 h2]
  have hb : σ' sphBb = ρ .bb := by rw [hσ', sphPatch_out sph_pre_lo.2]; rfl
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

/-- The window table's two pointers in the check, `tabs · e` of its two `byte_value`s. -/
def sphTabPtrs : List ℕ :=
  [val% «main_loop3» "s3.i4:verify_lean_sphincs.s27.i0:byte_value.s1#0",
    val% «main_loop3» "s3.i4:verify_lean_sphincs.s27.i2:byte_value.s1#0"]

theorem sph_tab_terms :
    ((sphMap.e (val% «main_loop3» "s3.i4:verify_lean_sphincs.s27.i0:byte_value.s1#0")).1.eqb
        (.mul (.v .bb) (.v (.rand 1))) &&
      (sphMap.e (val% «main_loop3» "s3.i4:verify_lean_sphincs.s27.i2:byte_value.s1#0")).1.eqb
        (.mul (.v .bb) (.v (.rand 2)))) = true := by decide +kernel

/-- **The window table's pointers at the honest words** are the table's words below `256`: `R`'s
last two bytes. -/
theorem sphHonest_tab {bb p : E} :
    ∀ k ∈ sphTabPtrs, ∃ v < 256, sphMap.sig (sphHonest rd bb p pk m sig) (.n k) = bb * gen ^ v := by
  have h := sph_tab_terms
  simp only [Bool.and_eq_true] at h
  intro k hk
  simp only [sphTabPtrs, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · refine ⟨_, ((shR sig).getD 16 0).toNat_lt, ?_⟩
    show (sphMap.e _).1.eval _ = _
    rw [Tm.eqb_sound h.1]
    rfl
  · refine ⟨_, ((shR sig).getD 17 0).toNat_lt, ?_⟩
    show (sphMap.e _).1.eval _ = _
    rw [Tm.eqb_sound h.2]
    rfl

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

/-- **Layer `l`'s call of `sp_layer` at the honest words**: a valuation of its body on the call's
arguments, under which the body holds returning the layer's leaf's words, popping `spLayerPops`,
calling nothing, loading only the window table's first `256` words. -/
theorem sp_layer_honest {C : CallRel} {bb p : E} (hm : MemOK rd 256) (hbb : ByteBits rd bb)
    (hv : Sphincs.verifyWithKeccak pk m sig = true) {l : ℕ} (hl : l < 3) :
    ∃ σl : Val, Fn.«sp_layer».core.params.map σl = (spLayerArgs l).map (Tm.eval (sphHonest rd bb p pk m sig)) ∧
      Stmt.HoldsList C rd σl Fn.«sp_layer».core.body False
        (· = [sphHonest rd bb p pk m sig (.leaf l 0), sphHonest rd bb p pk m sig (.leaf l 1)]) ∧
      ∃ es vs, walk σl Fn.«sp_layer».core.body = .ret es vs ∧ calls es = [] ∧
        evPops rd σl es = spLayerPops pk m sig l ∧
        ∀ A ∈ loadAddrs σl es, ∃ v < 256, A = bb.limb 0 * addressOfIndex v := by
  set ρ := sphHonest rd bb p pk m sig
  set D := shD pk m sig l
  obtain ⟨hsat, hret⟩ := sph_layer_honest (p := p) hm hbb hv hl
  set ρl := slHonest rd D ((spLayerArgs l).map (Tm.eval ρ))
  obtain ⟨h1, h2, es, vs, hwd, hw, hc, hp⟩ := sp_layer_complete (C := C) hsat (d := D.d) fun i _ => ⟨SlData.d_lt i, rfl⟩
  have hP : D.P.length = 18 := length_shP
  have hsig : 652 ≤ D.sig.length := by
    have := length_shPart (σ := sig) hl
    show 652 ≤ (shPart sig l).length
    split_ifs at this <;> omega
  have hpar : spLayerRef.params.map ρl = (spLayerArgs l).map (Tm.eval ρ) := by
    simp only [spLayerRef, spLayerParams, spLayerArgs, List.map_cons, List.map_nil]
    rfl
  have hk : [ρ (.leaf l 0), ρ (.leaf l 1)] = spLayerRef.rets.map (Tm.eval ρl) := hret
  rw [← hk] at h2
  refine ⟨slMap.sig ρl, h1.trans hpar, h2, es, vs, hw, hc, hp.trans (slPops_honest hP hsig), ?_⟩
  intro A hA
  obtain ⟨e, he, hA⟩ := List.mem_filterMap.mp hA
  obtain ⟨d, ⟨path, tag, idx⟩, off, rfl, rfl⟩ := loadAddr?_some hA
  have hok := List.all_eq_true.mp sl_atoms_ok _ (atoms_chkS _ _ sl_chk hwd _ he)
  simp only [slLoad, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.any_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, j, -, ht⟩ := hok
  have e1 : slMap.sig ρl ⟨[], 0, idx⟩ = ρl .bb * ρl (.ctr j) := by
    show (slMap.e idx).1.eval ρl = _
    rw [Tm.eqb_sound ht]
    rfl
  refine ⟨(D.ctr.getD j 0).toNat, (D.ctr.getD j 0).toNat_lt, ?_⟩
  rw [e1, show ρl (.ctr j) = ofK (addressOfIndex (D.ctr.getD j 0).toNat) from Value.gen_pow_eq_ofK _,
    limb0_mul_ofK, show addressOfIndex 0 = 1 from pow_zero _, mul_one]
  rfl

end Honest

end
end LeanVM.Guest.Functions.Sig
