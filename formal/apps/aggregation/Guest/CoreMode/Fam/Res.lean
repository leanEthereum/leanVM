/-
  Guest.CoreMode.Fam.Res

  `ExecGaps.res` reduced to the residuals at the honest frames (the assembly, `ExecGaps.ofR`, in `ResGaps.lean`): at each state of the tree track, its
  top frame an honest instance of the certificate's function at the state's offset, whose frame holds
  what the completeness check reads.
-/

module

public import Guest.EndExecX
public import Guest.Mode.ResFam
public import Guest.BytecodeLevel.CplSpec
import Guest.Bridge.FrameMap
public import Guest.Data.NameStrings
import Guest.EndExecEntry
import Guest.ExecDecodable
import Guest.Bytecode
import Mathlib.Tactic.NormNum

/-!
# The residuals at the honest frames

`TopAt A r K i e j`: the frame `e` is the top frame of a state of the tree track along `r`'s run at
offset `i` of certificate `K`'s code: an honest instance of `K`'s function (index `j`), on its path,
its frame holding what the completeness check reads (`FrameHolds`) and within `2^62`, the
instruction at `i`, an `XOR` or a `MUL`, holding on the reference at its frame (`ROp`), and the
path's rest from the frame's position.

`ResTop Ks A`: each residual at such a frame holds of the reference there. `res_of_top`: `ResTop`
gives `ExecGaps.res` for `X = XOf Y`: `trackAt_X` puts a state of the
tracks at a track state of its own pc and frame, whose top frame `RefOk.frames` makes an honest
instance; the functions lying one after another (`consecutive_entry`), it is `K`'s function; and the
reference's step gives the instruction (`ref_xor`, `ref_mul`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Guest.Memory LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Mode LeanVM.Guest.Core
  LeanVM.Guest.Memory Common.Parameters
open LeanVM.Guest.BytecodeLevel (idxOf entryOf FrameHolds plumbOf fsN fn_of_idx)
open LeanVM.Guest.Bridge (FnAl ProgAl AtPc Ent entOf alOf)
open LeanVM.Prover.Exec

@[expose] public section

/-- **An honest frame at an offset of a certificate**: the top frame `e` of a state of the tree track
along `r`'s run at offset `i` of `K`'s code, a `node` instance of `K`'s function (index `j`) on its
path, its frame holding what the completeness check reads and within `2^62`, and the instruction at
`i` holding on the reference at its frame. -/
structure TopAt (A : FnId → FnAl) (r : Ref) (K : Mode.Cert) (i : ℕ) (e : Ent) (j : ℕ) : Prop where
  inst : e.I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T
  node : ∃ f bufs kids, e.I.t = .node f e.σ bufs kids
  idx : idxOf e.I.t.name = some j
  entry : entryOf e.I.t.name = K.F.entry
  fn : coreOf j = e.fn
  path : ∃ vs, walk e.σ e.fn.body = .ret (e.pre ++ e.es) vs ∧
    FrameHolds r.img j e.I.fp e.σ (e.pre ++ e.es) vs e.I.kidFps e.I.hdr
  fb : e.I.fp + fsN j ≤ 2 ^ 62
  at' : AtPc (entOf A) (alOf A) e (K.F.entry + i)
  op : ∀ ins, K.code[i]? = some ins → ROp (refMem r.img) e.I.fp ins
  /-- The path from the frame's position. -/
  rest : ∃ vs, walk e.σ e.pos = .ret e.es vs

/-- **The residuals at the honest frames**: at each honest frame at an offset of a certificate, each
residual there whose bases have words holds of the reference at the frame. -/
def ResTop (Ks : List Mode.Cert) (A : FnId → FnAl) : Prop :=
  ∀ r : Ref, r.Ok → ∀ K ∈ Ks, ∀ i < K.code.length, ∀ e j, TopAt A r K i e j →
    ∀ x ∈ (K.F.res.get i).getD [], RIn (refMem r.img) e.I.fp x → RRes (refMem r.img) e.I.fp x

/-- **`ExecGaps.res` from the honest frames**, for the tracks' invariant `XOf Y`. -/
theorem res_of_top {Ks : List Mode.Cert} {Km : Mode.Cert} {E0 : Mode.Env} {A : FnId → FnAl}
    {Y : Ref → St → Prop} (certs : ModeCerts Ks Km E0) (hKs : ∀ K ∈ Ks, K.F.entry ≠ 0)
    (hP : ProgAl guestProgram coreProgram A) (hmain : entOf A fn_idx% «main» = End.mainEntry) (hJ : JumpCellsAt A)
    (hL : AlLayout A) (h : ResTop Ks A) : ∀ r, r.Ok → ResRef guestProgram r.img r.n Ks (XOf Y r) := by
  intro r hr K hK s i hX hs hon hi hpc x hx hin
  have hon' : OnRun (XOf Y) r s := ⟨hX, hs, hon⟩
  obtain ⟨f, hf, hcode, hentry, -⟩ := certs.fn K hK
  have hif : i < f.instructionCount := by
    rw [← CompiledFunction.length_code (CompiledFunction.wellChunked_of_mem hf), ← hcode]; exact hi
  have hge : proLen ≤ s.steps := by
    rcases hX.1 with ⟨hlt, hpcs, -⟩ | ⟨hge, -⟩
    · have := consecutive_entry functions_consecutive _ f0_mem f hf (by rw [f0_entry']; omega)
        (by rw [f0_entry']; show f.entryPc < 0 + proLen; omega)
      rw [f0_entry'] at this
      exact absurd (hentry.trans this) (hKs K hK)
    · exact hge
  have hpcf := guest_pc_lt hf hif
  obtain ⟨done, e0, st, htr⟩ := trackAt_X hP hmain hJ hL hr hon' hge (by omega)
  obtain ⟨e, st', hst, hE, hfp, hat⟩ := htr.top
  obtain ⟨rd, hH, hXh⟩ := hr.honest
  obtain ⟨hI, j, _, _, vs, hj, hIt, hfn, hw, hF⟩ :=
    htr.frames hr.name hH hXh.covers e (by rw [hst]; exact List.mem_cons_self)
  -- the frame's function is `K`'s
  have hent : entryOf e.I.t.name = K.F.entry := by
    obtain ⟨off, hpcoff, p, hal, -⟩ := hat
    obtain ⟨cf, hcf, hcent, hcentry, hlen⟩ := hL _ _ hE.find
    obtain ⟨ins, hins⟩ := hP.code_at hE.find hal
    have hoff : off < cf.instructionCount := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hins).1 hlen
    rw [hcent] at hpcoff
    have heq : cf.entryPc = f.entryPc := by
      rcases le_total cf.entryPc f.entryPc with h1 | h1
      · exact (consecutive_entry functions_consecutive cf hcf f hf h1 (by omega)).symm
      · exact consecutive_entry functions_consecutive f hf cf hcf h1 (by omega)
    rw [hcentry, heq, hentry]
  -- the frame's bound
  have hfb : e.I.fp + fsN j ≤ 2 ^ 62 := by
    obtain ⟨_, -, -, -, -, -, hfs, -⟩ := fn_of_idx hj
    have h2 := hH.cells.two_le e.I hI
    have hwi := honest_within_node hI hIt (by omega)
    have hle := le_two_pow_logMem (r.T.total BytecodeLevel.fs)
    have h28 : 2 ^ logMem (r.T.total BytecodeLevel.fs) ≤ 2 ^ 28 :=
      Nat.pow_le_pow_right (by norm_num) (logMemorySize_le_28 (e := r.exec) hr.size)
    rw [hfs] at hwi
    have : (2 : ℕ) ^ 28 ≤ 2 ^ 62 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  -- the instruction at `i` on the reference
  obtain ⟨C, hC⟩ := ctx_of_complete (prog := guestProgram) (adv := r.adv) guest_decodable
  have hop := ((progOk_of certs hC).ok K hK).ops i hi
  rw [← hpc] at hop
  have hκ := logMemorySize_le_28 (e := r.exec) hr.size
  have hrop : ∀ ins, K.code[i]? = some ins → ROp (refMem r.img) e.I.fp ins := fun ins hins ↦ by
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hins
    rw [hins] at hop
    rw [hfp]
    cases ins with
    | xor a b c => exact ref_xor hκ hC hs hon hop
    | mul a b c => exact ref_mul hκ hC hs hon hop
    | _ => trivial
  have ht : TopAt A r K i e j :=
    ⟨hI, hE.node, hj, hent, hfn, ⟨vs, hw, hF⟩, hfb, hpc ▸ hat, hrop, hE.path.elim fun vs' h ↦ ⟨vs', h.2⟩⟩
  rw [← hfp] at hin ⊢
  exact h r hr K hK i hi e j ht x hx hin

/-! ## By family -/

section

variable {A : FnId → FnAl} {r : Ref} {K : Mode.Cert} {i : ℕ} {e : Ent} {j : ℕ}

/-- A name is no fact. -/
theorem rres_name {M : ℕ → E} {fp o : ℕ} : RRes M fp (.name o) := trivial

end

/-! ## Termination facts at entered instances -/

/-- **The termination facts of the entered honest instances**, at `node`s only. A
loop's final, untaken tail call is a `phantom` instance whose frame holds its arguments, the counter
at its bound, so the facts fail at every instance. -/
def TermNode (Ks : List Mode.Cert) : Prop :=
  ∀ r : Ref, r.Ok → ∀ K ∈ Ks, ∀ I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T,
    (∃ f σ bufs kids, I.t = .node f σ bufs kids) → entryOf I.t.name = K.F.entry → ∀ p ∈ K.F.sig.term,
      RIn (refMem r.img) I.fp (.lt p.1 p.2) → RRes (refMem r.img) I.fp (.lt p.1 p.2)

/-- **A frame of the tracks at a function's entry is an entered instance of it** (the instance a
`node`). -/
theorem entryNode_X {Ks : List Mode.Cert} {Km : Mode.Cert} {E0 : Mode.Env} {Y : Ref → St → Prop}
    {A : FnId → FnAl} (certs : ModeCerts Ks Km E0) (hKs : ∀ K ∈ Ks, K.F.entry ≠ 0)
    (hP : ProgAl guestProgram coreProgram A) (hmain : entOf A fn_idx% «main» = End.mainEntry) (hJ : JumpCellsAt A)
    (hL : AlLayout A) {r : Ref} (hr : r.Ok) {K : Mode.Cert} (hK : K ∈ Ks) {s : St} (hon : OnRun (XOf Y) r s)
    (hpc : s.pc = K.F.entry) :
    ∃ I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T, (∃ f σ bufs kids, I.t = .node f σ bufs kids) ∧
      entryOf I.t.name = K.F.entry ∧ I.fp = s.fp := by
  obtain ⟨f, hf, -, hentry, -⟩ := certs.fn K hK
  have hfb := consecutive_bounds functions_consecutive f hf
  have hge : proLen ≤ s.steps := by
    rcases hon.1.1 with ⟨hlt, hpcs, -⟩ | ⟨hge, -⟩
    · have := consecutive_entry functions_consecutive _ f0_mem f hf (by rw [f0_entry']; omega)
        (by rw [f0_entry']; show f.entryPc < 0 + proLen; omega)
      rw [f0_entry'] at this
      exact absurd (hentry.trans this) (hKs K hK)
    · exact hge
  have hcode := codeLen_lt
  obtain ⟨_, _, _, h⟩ := trackAt_X hP hmain hJ hL hr hon hge
    (by rw [hpc, hentry, guest_logSize]; omega)
  obtain ⟨e, st', hst, hE, hfp, hat⟩ := h.top
  obtain ⟨g, bufs, kids, hn⟩ := hE.node
  refine ⟨e.I, hE.mem, ⟨g, e.σ, bufs, kids, hn⟩, ?_, hfp⟩
  rw [← hpc]
  exact (entry_of_atPc hP hL hE hat).2 f hf (by rw [hpc, hentry])

/-- **`TermRef` from the entered instances.** -/
theorem termRef_of_node {Ks : List Mode.Cert} {Km : Mode.Cert} {E0 : Mode.Env} {Y : Ref → St → Prop}
    {A : FnId → FnAl} (certs : ModeCerts Ks Km E0) (hKs : ∀ K ∈ Ks, K.F.entry ≠ 0)
    (hP : ProgAl guestProgram coreProgram A) (hmain : entOf A fn_idx% «main» = End.mainEntry) (hJ : JumpCellsAt A)
    (hL : AlLayout A) (hT : TermNode Ks) : TermRef Ks (XOf Y) := fun r hr K hK s hon hpc p hp hin ↦ by
  obtain ⟨I, hI, hn, he, hfp⟩ := entryNode_X certs hKs hP hmain hJ hL hr hK hon hpc
  rw [← hfp] at hin ⊢
  exact hT r hr K hK I hI hn he p hp hin

end

end LeanVM.Guest.EndExec
