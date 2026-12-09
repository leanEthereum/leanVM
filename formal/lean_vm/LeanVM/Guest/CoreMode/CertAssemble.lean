
module

import LeanVM.Guest.EndExecParts
import all LeanVM.Guest.Data.Functions
import LeanVM.Guest.ExecDecodable
public import LeanVM.Guest.Data.Pows
public import LeanVM.Guest.CoreMode.GlueG
public import LeanVM.Guest.CoreMode.LenFlat
public import LeanVM.Guest.CoreMode.Sig.G1
public import LeanVM.Guest.EndExecPro
public import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.Checked.PowTree
import LeanVM.Guest.Bytecode
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Bool

/-!
# What each certificate contributes

The certificates are assembled pack by pack (`CoreMode/GenCert/<group>.lean`, `scripts/core-mode/certs.py`)
into `ModeCerts` (`CoreMode/Assemble.lean`). Each certificate contributes facts of its own: `CertSt`,
decided by the kernel or by `rfl` (its length, its program, a loop's tail call and runs, its termination
facts' cells); `fnSpec_core`, its frame interface (`FnSpec`) from the core route's; `FnLink`, its code a function of the
guest's table; `SigsIn`, each callee signature its environment holds a certificate's (as a list, `Trie.entries`,
`CoreMode/Contracts.lean`), and `nodupB` decides that a list of entries has no duplicate, as a bit set.
-/

namespace LeanVM.Guest.Mode

open LeanVM.Guest LeanVM.Guest.Exec

@[expose] public section

/-! ## Per certificate -/

/-- The certificate's facts the kernel decides: its length, a code, an entry past `__jump_tables`'s, the guest's jump table and
halting pc, its termination facts' cells. -/
noncomputable def staticB (K : Cert) : Bool :=
  K.F.len == K.code.length && 0 < K.code.length && 0 < K.F.entry && K.E.jtLo == CoreMode.jtLo &&
    K.E.jtHi == CoreMode.jtHi && K.E.halt == CoreMode.haltPc && termFr K.F.sig

/-- `staticB` with the code's length `n` given. -/
noncomputable def staticBN (K : Cert) (n : ℕ) : Bool :=
  K.F.len == n && 0 < n && 0 < K.F.entry && K.E.jtLo == CoreMode.jtLo &&
    K.E.jtHi == CoreMode.jtHi && K.E.halt == CoreMode.haltPc && termFr K.F.sig

/-- **`staticB` of a certificate whose code is chunks flattened**, its length their lengths summed by the recursor
(`CoreMode.lenFlat`): what the kernel evaluates instead of the flattened list's length. -/
theorem staticB_of_flat {E : Env} {F : Fun} {L : List (List OffsetInstruction)}
    (h : staticBN ⟨E, F, L.flatten⟩ (CoreMode.lenFlat L) = true) : staticB ⟨E, F, L.flatten⟩ = true := by
  rw [CoreMode.lenFlat_eq] at h
  exact h

/-- **A certificate's static facts**: `staticB`, and the guest's powers and jump table. -/
structure CertSt (K : Cert) : Prop where
  b : staticB K = true
  pows : K.E.pows = Data.powTree
  jt : K.E.jt = Data.jtTrie

/-- **A certificate's code is a guest function's**, its operands small. -/
def FnLink (K : Cert) : Prop :=
  (∃ f ∈ Data.functions, K.code = f.code ∧ K.F.entry = f.entryPc) ∧ K.code.all offSmall = true

theorem staticB_spec {K : Cert} (h : staticB K = true) :
    K.F.len = K.code.length ∧ 0 < K.code.length ∧ 0 < K.F.entry ∧ K.E.jtLo = CoreMode.jtLo ∧ K.E.jtHi = CoreMode.jtHi ∧
      K.E.halt = CoreMode.haltPc ∧ termFr K.F.sig = true := by
  simpa only [staticB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] using h

/-- **A function on the core route meets its frame interface**: its core data among `T` at its entry, its
interface, the heap contracts' table agreeing with it, and its ties to the program's core data. -/
theorem fnSpec_core {tab : List CoreMode.HcEnt} {E0 : Env} {T : List CoreMode.CFun} {K : Cert} {Cf : CoreMode.CFun}
    (hT : Cf ∈ T) (he : Cf.frame.entry = K.F.entry) (hs : FnSpecC K Cf) (hb : CoreMode.ctB tab K Cf = true)
    (hl : CoreMode.CtLink E0 T K Cf) : FnSpec tab E0 T K :=
  ⟨Cf, hT, he, hs, hb, hl⟩

/-- A callee's signature at entry `p.1` is `p.2`, a certificate's among `Ks`, not `main`'s. -/
def SigIn (Ks : List Cert) (p : ℕ × Sig) : Prop :=
  ∃ K' ∈ Ks, K'.F.entry = p.1 ∧ K'.F.sig = p.2 ∧ K'.F.main = false

/-- Every callee signature of `K`'s environment is a certificate's among `Ks`. -/
def SigsIn (Ks : List Cert) (K : Cert) : Prop := ∀ p ∈ K.E.sigs.entries, SigIn Ks p

/-- A list's facts, element by element. -/
theorem fa_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (t : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x :=
  List.forall_mem_cons.2 ⟨h, t⟩

theorem fa_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h ↦ absurd h List.not_mem_nil

/-- **A function's code from the table**: function `j` is `c`, and the certificate's code and entry
are its. -/
theorem fnLink_of {K : Cert} {c f : CompiledFunction} (hf : f ∈ Data.functions) (hc : f = c)
    (hcode : K.code = c.code) (hentry : K.F.entry = c.entryPc) : FnLink K := by
  subst hc
  refine ⟨⟨f, hf, hcode, hentry⟩, ?_⟩
  have := List.all_eq_true.1 functions_offSmall f hf
  rw [hcode, CompiledFunction.code, List.all_eq_true]
  intro x hx
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
  exact List.all_eq_true.1 (List.all_eq_true.1 this l hl) x hx

/-! ## No duplicate entry -/

/-- No element of the list twice, nor in the bit set `s`. -/
def nodupB : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, s => !s.testBit a && nodupB l (s ||| 2 ^ a)

theorem nodupB_sound : ∀ {l : List ℕ} {s : ℕ}, nodupB l s = true → l.Nodup ∧ ∀ a ∈ l, s.testBit a = false
  | [], _, _ => ⟨List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  | a :: l, s, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨ha, ih⟩ := nodupB_sound h.2
    have hb : ∀ b ∈ l, b ≠ a ∧ s.testBit b = false := fun b hb ↦ by
      have := ih b hb
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
      refine ⟨fun e ↦ ?_, this.1⟩
      subst e
      rw [Nat.testBit_two_pow_self] at this
      exact absurd this.2 (by decide)
    refine ⟨List.nodup_cons.2 ⟨fun hm ↦ (hb a hm).1 rfl, ha⟩, fun b hb' ↦ ?_⟩
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact h.1
    · exact (hb b hb').2

/-- **Entries tell certificates apart** when no entry repeats. -/
theorem uniq_of_nodupB {Ks : List Cert} (h : nodupB (Ks.map (·.F.entry)) 0 = true) :
    ∀ K ∈ Ks, ∀ K' ∈ Ks, K.F.entry = K'.F.entry → K = K' :=
  fun _ hK _ hK' he ↦ List.inj_on_of_nodup_map (nodupB_sound h).1 hK hK' he

/-! ## `main` -/

/-- An instruction is a return, `JUMP` to the header's return cell. -/
def isRet : OffsetInstruction → Bool
  | .jump _ 0 1 => true
  | _ => false

theorem not_ret_of {code : List OffsetInstruction} (h : code.all (fun ins ↦ !isRet ins) = true) :
    ∀ (i c : ℕ), code[i]? ≠ some (OffsetInstruction.jump c 0 1) := fun i c hi ↦ by
  have := List.all_eq_true.1 h _ (List.mem_of_getElem? hi)
  simp [isRet] at this

/-- The jump table's targets are below `2^62`. -/
theorem jt_lt_of {t : Trie ℕ} (h : t.entries.all (fun p ↦ decide (p.2 < 2 ^ 62)) = true) :
    ∀ d e, t.get d = some e → e < 2 ^ 62 := fun _ _ he ↦ by
  simpa using List.all_eq_true.1 h _ (Trie.mem_entries he)

end

end LeanVM.Guest.Mode

/-!
# `ModeCerts` from each certificate's facts

`modeCerts_of`: the certificates `Ks` are closed (`EndExec.ModeCerts`) for `main`'s `Km` and the
guest's program `guestE0` once each contributes its facts (`CertSt`, `FnSpec`, `FnLink`,
`SigsIn`), no entry repeats (`nodupB`), and `main` is among them, never returning, with no
termination fact. `mainOk_guest`: `main`'s certificate starts as the prologue leaves it.
-/

namespace LeanVM.Guest.Mode

open LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.EndExec

@[expose] public section

/-- The guest's program as every certificate's environment has it, but the signatures. -/
noncomputable def guestE0 : Env := ⟨Data.powTree, Data.jtTrie, CoreMode.jtLo, CoreMode.jtHi, .nil, CoreMode.haltPc⟩

theorem jt_guest : ∀ d e, Data.jtTrie.get d = some e → e < 2 ^ 62 := jt_lt_of (by decide +kernel)

/-- **The certificates closed**, from each one's facts. -/
theorem modeCerts_of {Ks : List Cert} {Km : Cert} {tab : List CoreMode.HcEnt} {T : List CoreMode.CFun}
    (hT : ∀ Cf ∈ T, CoreMode.CfOk Cf) (hst : ∀ K ∈ Ks, CertSt K) (hw : ∀ K ∈ Ks, FnSpec tab guestE0 T K)
    (hfn : ∀ K ∈ Ks, FnLink K) (hsig : ∀ K ∈ Ks, SigsIn Ks K) (hu : nodupB (Ks.map (·.F.entry)) 0 = true)
    (hm : Km ∈ Ks) (hmF : Km.F.main = true) (hmR : Km.code.all (fun i ↦ !isRet i) = true)
    (hmT : Km.F.sig.term = []) (hmc : CoreMode.hcNone tab Km.F.entry = true)
    (hms : ∀ Cf ∈ T, Cf.frame.entry = Km.F.entry → Cf.sm Cf.fn.id = none ∧ Cf.frame.tsig.none = true) :
    ModeCerts Ks Km guestE0 where
  fn K hK := by
    obtain ⟨⟨f, hf, hc, he⟩, hs⟩ := hfn K hK
    exact ⟨f, hf, hc, he, hs⟩
  spec := ⟨tab, T, hT, hw, hmc, hms⟩
  ne K hK := (staticB_spec (hst K hK).b).2.1
  uniq := uniq_of_nodupB hu
  sigs K hK t G hG := hsig K hK (t, G) (Trie.mem_entries hG)
  env K hK := by
    obtain ⟨-, -, -, h1, h2, h3, -⟩ := staticB_spec (hst K hK).b
    exact ⟨(hst K hK).pows, (hst K hK).jt, h1, h2, h3⟩
  pows := PowTree.ok_of_okW Checked.powTree_ok
  jt := jt_guest
  halt := by show CoreMode.haltPc = _; rw [guest_logSize]; decide
  main := hm
  mainF := hmF
  mainRet := not_ret_of hmR
  mainTerm := hmT
  termFr K hK := (staticB_spec (hst K hK).b).2.2.2.2.2.2

/-- No certificate's entry is `__jump_tables`'s (`entryNode_X`). -/
theorem entry_ne_zero {Ks : List Cert} (hst : ∀ K ∈ Ks, CertSt K) : ∀ K ∈ Ks, K.F.entry ≠ 0 :=
  fun K hK ↦ Nat.pos_iff_ne_zero.1 (staticB_spec (hst K hK).b).2.2.1

/-- **`main`'s certificate starts as the prologue leaves it.** -/
theorem mainOk_guest {Km : Cert} (hsig : Km.F.sig = Fn.«main».csig) (hent : Km.F.entry = Data.f0.instructionCount) :
    MainOk Km guestE0 :=
  mainOk_of hsig hent rfl rfl rfl rfl

end

end LeanVM.Guest.Mode
