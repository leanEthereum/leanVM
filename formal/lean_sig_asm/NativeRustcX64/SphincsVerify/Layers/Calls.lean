module

public import NativeRustcX64.Code.Sphincs.WotsLeaf.Names
public import NativeRustcX64.Code.Sphincs.TreeFold.Names

public import NativeRustcX64.SphincsVerify.Spec
public import NativeRustcX64.SphincsVerify.Parse.Call

/-!
# Calls of `wots_leaf` and `tree_fold` from the frame (x86-64)

`wots_block` and `tree_block`: execute a block in a frame state ending in a call, discharge the
callee's precondition from the frame's offsets (the buffers inside the frame, apart where the
contract asks), and continue at the return address with the callee's postcondition in the shape
`Run.CallOut` and `Saved` give (`wots_leaf`: `91` bytes at `o`; `tree_fold`: `18` bytes at `o`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  NativeRustcX64.SphincsVerifyProof.Parse LeanVM.Protocol.KeccakHash

public section

variable (r : Run) [Host]

set_option linter.constructorNameAsVariable false in
/-- **A block of the frame, then `wots_leaf(o, sd, kk, g, c, sg)`** with the buffers inside the frame. -/
theorem wots_block (hp : Placed code r.k) (hpre : r.Pre) (hl : LayerCallees)
    {ds : List Directive} {jd jn : Nat} (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn)
    {k : List (Reg64 × Sym)} {bd : List (Sym × Nat)} {S' : SState}
    (hx : exec ds (fS k bd) = some (S', .call NativeRustcX64.Sphincs.WotsLeaf.entryLabel))
    (hfw : Run.frameWrites S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8)))
    {m : MachineData} (hF : r.Frame m)
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)) k)
    (hbd : AllOf (fun p ↦ (p.1.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)).toNat < p.2) bd)
    {o sd kk g sg : Nat} (ho : o + 91 ≤ 25736) (hsd : sd + 18 ≤ 25784) (hkk : kk + 24 ≤ 25784)
    (hg : g + 18 ≤ 25784) (hsg : sg + 1296 ≤ 25784)
    (h1 : o + 91 ≤ sd ∨ sd + 18 ≤ o) (h2 : o + 91 ≤ kk ∨ kk + 24 ≤ o) (h3 : o + 91 ≤ g ∨ g + 18 ≤ o)
    (h4 : o + 91 ≤ sg ∨ sg + 1296 ≤ o) (h5 : sd + 18 ≤ kk ∨ kk + 24 ≤ sd)
    (h6 : sd + 18 ≤ g ∨ g + 18 ≤ sd) (h7 : kk + 24 ≤ g ∨ g + 18 ≤ kk) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec) S' m₁ →
      Run.RegIs m₁ .rdi (r.off o) ∧ Run.RegIs m₁ .rsi (r.off sd) ∧ Run.RegIs m₁ .rdx (r.off kk) ∧
      Run.RegIs m₁ .rcx (r.off g) ∧ Run.RegIs m₁ .r9 (r.off sg) ∧
      ∀ m₂, r.Frame m₂ → Saved m₁ m₂ → r.AtCall m₁ →
        SameOutside m₁.dmem m₂.dmem (r.CallOut m₁ o 91 wotsLeafStack) →
        (Sphincs.wotsLeaf (bytesOf m₁.dmem (r.off sd) 18) (keyOfMem m₁.dmem (r.off kk))
            (bytesOf m₁.dmem (r.off g) 18) (UInt32.ofNat (reg m₁ .r8).toNat)
            (digestsOfMem m₁.dmem (r.off sg) 72) = none → BytesAt m₂.dmem (r.off o) [0]) →
        (∀ x leaf, Sphincs.wotsLeaf (bytesOf m₁.dmem (r.off sd) 18) (keyOfMem m₁.dmem (r.off kk))
            (bytesOf m₁.dmem (r.off g) 18) (UInt32.ofNat (reg m₁ .r8).toNat)
            (digestsOfMem m₁.dmem (r.off sg) 72) = some (x, leaf) →
          BytesAt m₂.dmem (r.off o) (1 :: (x ++ leaf))) →
        Eventually (step1 Host.exe) R ⟨m₂, r.pc jn⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc jd⟩ := by
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc jn).toBitVec
  have hk' : ds.IsInfixAt (Host.prog) (r.k + jd) := hb.trans hp.1 (by rintro rfl; cases hx)
  refine exec_then hk' hx hwf (fun _ _ ↦ by rw [← hjn, Nat.add_assoc]; rfl)
    (r.match_frame hpre hF hk trivial hbd trivial) fun st hm₁ hpc ↦ ?_
  have hc₁ := Run.AtCall.of_match r hpre hF hm₁ hwf hrsp hfw
  obtain ⟨h0, hs, hkr, hgr, h9, hcont⟩ := h st.data hm₁
  refine call_then hpc hl.1 ?_ fun st₂ hpc₂ hsp₂ hQ ↦ ?_
  · simp only [WotsLeafPre]
    rw [show reg st.data .rdi = r.off o from h0, show reg st.data .rsi = r.off sd from hs,
      show reg st.data .rdx = r.off kk from hkr, show reg st.data .rcx = r.off g from hgr,
      show reg st.data .r9 = r.off sg from h9]
    have hN : wotsLeafStack ≤ wotsLeafStack := le_rfl
    obtain ⟨mo, wo⟩ := r.frame_mapped hpre hc₁.2.2.2 (a := o) (n := 91) (by omega)
    obtain ⟨ms, ws⟩ := r.frame_mapped hpre hc₁.2.2.2 (a := sd) (n := 18) (by omega)
    obtain ⟨mk, wk⟩ := r.frame_mapped hpre hc₁.2.2.2 (a := kk) (n := 24) (by omega)
    obtain ⟨mg, wg⟩ := r.frame_mapped hpre hc₁.2.2.2 (a := g) (n := 18) (by omega)
    obtain ⟨msg, wsg⟩ := r.frame_mapped hpre hc₁.2.2.2 (a := sg) (n := 1296) (by omega)
    refine ⟨r.stackOk hpre hc₁ hN, r.rcAt hpre hc₁ hN, mo, wo, ms, ws, mk, wk, mg, wg, msg, wsg,
      r.apart_off_below hpre hc₁ (by omega) hN, r.apart_off_below hpre hc₁ (by omega) hN,
      r.apart_off_below hpre hc₁ (by omega) hN, r.apart_off_below hpre hc₁ (by omega) hN,
      r.apart_off_below hpre hc₁ (by omega) hN,
      r.apart_off hpre (by omega) (by omega) h1, r.apart_off hpre (by omega) (by omega) h2,
      r.apart_off hpre (by omega) (by omega) h3, r.apart_off hpre (by omega) (by omega) h4,
      r.apart_off hpre (by omega) (by omega) h5, r.apart_off hpre (by omega) (by omega) h6,
      r.apart_off hpre (by omega) (by omega) h7, ?_⟩
    apply r.gotAt hpre hc₁ hN (List.Sublist.refl _)
    intro l hl' p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl <;>
      exact r.got_apart_off hpre hl' (by omega)
  · obtain ⟨hpost, hout, hS⟩ := hQ
    obtain ⟨m₂, pc⟩ := st₂
    simp only at hpc₂
    subst hpc₂
    rw [Nat.add_assoc, hjn]
    simp only at hpost
    rw [show reg st.data .rdi = r.off o from h0] at hout
    have hout' : SameOutside st.data.dmem m₂.dmem (r.CallOut st.data o 91 wotsLeafStack) := hout
    rw [show reg st.data .rdi = r.off o from h0, show reg st.data .rsi = r.off sd from hs,
      show reg st.data .rdx = r.off kk from hkr, show reg st.data .rcx = r.off g from hgr,
      show reg st.data .r9 = r.off sg from h9] at hpost
    refine hcont m₂ (r.frame_of_call hpre hc₁ hS hsp₂ (by omega) le_rfl hout') hS hc₁ hout'
      (fun hW ↦ ?_) (fun x leaf hW ↦ ?_)
    · rw [hW] at hpost
      exact hpost
    · rw [hW] at hpost
      exact hpost

set_option linter.constructorNameAsVariable false in
/-- **A block of the frame, then `tree_fold(o, sd, kk, l, p, n)`** with the buffers inside the frame. -/
theorem tree_block (hp : Placed code r.k) (hpre : r.Pre) (hl : LayerCallees)
    {ds : List Directive} {jd jn : Nat} (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn)
    {k : List (Reg64 × Sym)} {bd : List (Sym × Nat)} {S' : SState}
    (hx : exec ds (fS k bd) = some (S', .call NativeRustcX64.Sphincs.TreeFold.entryLabel))
    (hfw : Run.frameWrites S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8)))
    {m : MachineData} (hF : r.Frame m)
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)) k)
    (hbd : AllOf (fun p ↦ (p.1.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)).toNat < p.2) bd)
    {o sd kk l p n : Nat} (hn1 : 1 ≤ n) (hn2 : n ≤ 10) (ho : o + 18 ≤ 25736) (hsd : sd + 18 ≤ 25784)
    (hkk : kk + 24 ≤ 25784) (hlf : l + 18 ≤ 25784) (hpp : p + 18 * n ≤ 25784)
    (h1 : o + 18 ≤ sd ∨ sd + 18 ≤ o) (h2 : o + 18 ≤ kk ∨ kk + 24 ≤ o)
    (h3 : o + 18 ≤ p ∨ p + 18 * n ≤ o) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec) S' m₁ →
      Run.RegIs m₁ .rdi (r.off o) ∧ Run.RegIs m₁ .rsi (r.off sd) ∧ Run.RegIs m₁ .rdx (r.off kk) ∧
      Run.RegIs m₁ .rcx (r.off l) ∧ Run.RegIs m₁ .r8 (r.off p) ∧ (reg m₁ .r9).toNat = n ∧
      ∀ m₂, r.Frame m₂ → Saved m₁ m₂ → r.AtCall m₁ →
        SameOutside m₁.dmem m₂.dmem (r.CallOut m₁ o 18 treeFoldStack) →
        BytesAt m₂.dmem (r.off o) (Sphincs.treeFold (bytesOf m₁.dmem (r.off sd) 18)
          (keyOfMem m₁.dmem (r.off kk)) (bytesOf m₁.dmem (r.off l) 18)
          (digestsOfMem m₁.dmem (r.off p) n)) →
        Eventually (step1 Host.exe) R ⟨m₂, r.pc jn⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc jd⟩ := by
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc jn).toBitVec
  have hk' : ds.IsInfixAt (Host.prog) (r.k + jd) := hb.trans hp.1 (by rintro rfl; cases hx)
  refine exec_then hk' hx hwf (fun _ _ ↦ by rw [← hjn, Nat.add_assoc]; rfl)
    (r.match_frame hpre hF hk trivial hbd trivial) fun st hm₁ hpc ↦ ?_
  have hc₁ := Run.AtCall.of_match r hpre hF hm₁ hwf hrsp hfw
  obtain ⟨h0, hs, hkr, hlr, hpr, hnr, hcont⟩ := h st.data hm₁
  have hN : treeFoldStack ≤ wotsLeafStack := by decide
  refine call_then hpc hl.2 ?_ fun st₂ hpc₂ hsp₂ hQ ↦ ?_
  · simp only [TreeFoldPre]
    rw [show reg st.data .rdi = r.off o from h0, show reg st.data .rsi = r.off sd from hs,
      show reg st.data .rdx = r.off kk from hkr, show reg st.data .rcx = r.off l from hlr,
      show reg st.data .r8 = r.off p from hpr, hnr]
    obtain ⟨mo, wo⟩ := r.frame_mapped hpre hc₁.2.2.2 (a := o) (n := 18) (by omega)
    obtain ⟨ms, ws⟩ := r.frame_mapped hpre hc₁.2.2.2 (a := sd) (n := 18) (by omega)
    obtain ⟨mk, wk⟩ := r.frame_mapped hpre hc₁.2.2.2 (a := kk) (n := 24) (by omega)
    obtain ⟨ml, wl⟩ := r.frame_mapped hpre hc₁.2.2.2 (a := l) (n := 18) (by omega)
    obtain ⟨mp, wp⟩ := r.frame_mapped hpre hc₁.2.2.2 (a := p) (n := 18 * n) (by omega)
    refine ⟨hn1, hn2, r.stackOk hpre hc₁ hN, r.rcAt hpre hc₁ hN, mo, wo, ms, ws, mk, wk, ml, wl, mp, wp,
      r.apart_off hpre (by omega) (by omega) h1, r.apart_off hpre (by omega) (by omega) h2,
      r.apart_off hpre (by omega) (by omega) h3,
      r.apart_off_below hpre hc₁ (by omega) hN, r.apart_off_below hpre hc₁ (by omega) hN,
      r.apart_off_below hpre hc₁ (by omega) hN, r.apart_off_below hpre hc₁ (by omega) hN,
      r.apart_off_below hpre hc₁ (by omega) hN, ?_⟩
    apply r.gotAt hpre hc₁ hN (List.Sublist.refl _)
    intro l' hl' p' hp'
    simp only [List.mem_singleton] at hp'
    subst hp'
    exact r.got_apart_off hpre hl' (by omega)
  · obtain ⟨hpost, hout, hS⟩ := hQ
    obtain ⟨m₂, pc⟩ := st₂
    simp only at hpc₂
    subst hpc₂
    rw [Nat.add_assoc, hjn]
    simp only at hpost
    rw [show reg st.data .rdi = r.off o from h0] at hout
    have hout' : SameOutside st.data.dmem m₂.dmem (r.CallOut st.data o 18 treeFoldStack) := hout
    rw [show reg st.data .rdi = r.off o from h0, show reg st.data .rsi = r.off sd from hs,
      show reg st.data .rdx = r.off kk from hkr, show reg st.data .rcx = r.off l from hlr,
      show reg st.data .r8 = r.off p from hpr, hnr] at hpost
    exact hcont m₂ (r.frame_of_call hpre hc₁ hS hsp₂ (by omega) hN hout') hS hc₁ hout' hpost

end

end NativeRustcX64.SphincsVerifyProof.Layers
