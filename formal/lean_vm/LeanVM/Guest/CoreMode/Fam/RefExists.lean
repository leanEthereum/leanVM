/-
  LeanVM.Guest.CoreMode.Fam.RefExists

  Every node within the budget has a reference run (`refRunExists_of`), from what is still owed (`RefOpen`): `main`'s
  tree's `KECCAK` decoration and free entries, its heap's token owners and plain reads (`TreeOpen`, from `main`'s
  completeness) and the hints' frame destinations.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefExistsLem
public import LeanVM.Guest.CoreMode.Fam.RefHintHeap
public import LeanVM.Guest.CoreMode.Fam.RefFree
public import LeanVM.Guest.CoreMode.Fam.RefFreeEnts
public import LeanVM.Guest.EndExecGaps
public import LeanVM.Guest.Memory.HonestMain
public import LeanVM.Guest.Memory.RetokScope
public import LeanVM.Guest.Memory.RetokPlain
import LeanVM.Guest.CoreMode.Fam.RefCursor
import LeanVM.Guest.CoreMode.Fam.RefTypedTrace
import LeanVM.Guest.CoreMode.Fam.RefValid
import LeanVM.Guest.CoreMode.Fam.RefValidT
import LeanVM.Guest.ExecDecodable
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.Memory.HonestX
import LeanVM.Guest.Memory.HonestRead
import LeanVM.Prover.ExecuteComplete
import LeanVM.Semantics.Lemmas
import LeanVM.Guest.Bytecode
import LeanVM.Guest.SoundBase
import LeanVM.Guest.JumpTable
import LeanVM.Guest.B2C.FrameAll
import LeanVM.Guest.B2C.Cells
import LeanVM.Guest.CoreMode.Fam.RefOpenTok

/-!
# The reference run exists

`ref0_exists`'s construction from `main`'s tree `t` (`refOf`), re-tokened by the token words of its chains with its
shadow (`refRetok_exists`), is a reference run (`Ref.Ok`): the two images give the token map (`TwoImg`,
`refTok_two`), the tree's decoration each `KECCAK` step's output (`kRef_of_kSpec`), the run's `KECCAK` steps in the
chains' order the table's rows (`validOfTok`, `validTOfValid`).

What is still owed (`RefOpen`): `main`'s completeness with its tree's open facts (`MainCompleteQ TreeOpen`: the
tree's `KECCAK` decoration with its free entries, its token loads covered by owners, no plain read meeting a token
cell) and the hints' frame destinations off the frame kinds (`hintFrames`, a static check). From them: the heap's
tokens agreeing, missing the header words, each creator continued once (`treeOpen_tok`) and earlier
(`refOpen_before`), the program using each token value at most once on a path (`coreProgram_tokAffine`); the hints'
heap runs writing no cell where the reference and its shadow differ (`hintHeap_ref`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover.Exec
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Guest.B1 (LowDef)
open LeanVM.Guest.B1.Main (LConsistent Layout MemL)

@[expose] public section

section

open LeanVM.Guest.B2C

/-! ## The hints' destinations -/

/-- The frame offsets of `n` cells from offset `off` of a destination on the stack. -/
def stackRun : BitsDest → ℕ → ℕ → ℕ → Prop
  | .stack base, off, n, x => ∃ k < n, x = base + off + k
  | .heap _, _, _, _ => False

/-- **The frame offsets a hint writes** (`Mode.HintDests` on the stack). -/
def FrameDest : Prover.Exec.Hint → ℕ → Prop
  | .alloc ptr _, x | .allocDyn ptr _, x | .allocArm ptr _ _, x | .allocFrames ptr _ _ _ _, x
  | .cellAddress ptr _, x | .log2Ceil _ ptr _ _, x | .inverse _ ptr, x => x = ptr
  | .witnessStack _ base len, x | .fieldLimbs _ base len, x => stackRun (.stack base) 0 len x
  | .bitDecompose _ bits nbits, x | .bitDecomposeExp _ bits nbits, x => stackRun bits 0 nbits x
  | .windowsExp _ dest pos _ _ count, x => stackRun dest pos count x
  | .digitDecomposeExp _ dst _ ndigits _ _ _, x => stackRun dst 0 ndigits x
  | _, _ => False

/-- A cell a hint writes is a frame offset's or one of its heap run's. -/
theorem dests_split {s : St} {hh : Prover.Exec.Hint} {c : ℕ} (h : Mode.HintDests s hh c) :
    (∃ x, FrameDest hh x ∧ c = s.fp + x) ∨
      ∃ ptr lo len b k, HeapRun hh = some (ptr, lo, len) ∧ PtrAt s (s.fp + ptr) b ∧ k < len ∧ c = b + lo + k := by
  have hst : ∀ {base off n : ℕ}, Mode.HintDests.DestCell s (.stack base) off n c →
      ∃ x, stackRun (.stack base) off n x ∧ c = s.fp + x := by
    intro base off n ⟨b, hb, k, hk, hc⟩
    simp only [DestOk] at hb
    exact ⟨base + off + k, ⟨k, hk, rfl⟩, by omega⟩
  have hhp : ∀ {ptr off n : ℕ}, Mode.HintDests.DestCell s (.heap ptr) off n c →
      ∃ b k, PtrAt s (s.fp + ptr) b ∧ k < n ∧ c = b + off + k := by
    intro ptr off n ⟨b, ⟨b', hb', e⟩, k, hk, hc⟩
    exact ⟨b, k, e ▸ hb', hk, hc⟩
  cases hh with
  | alloc | allocDyn | allocArm | allocFrames | cellAddress | log2Ceil | inverse =>
    exact Or.inl ⟨_, rfl, h⟩
  | witnessStack _ base len | fieldLimbs _ base len => exact Or.inl (hst h)
  | witnessHeap _ ptr lo len =>
    obtain ⟨b, k, hb, hk, hc⟩ := hhp h
    exact Or.inr ⟨ptr, lo, len, b, k, rfl, hb, hk, hc⟩
  | bitDecompose _ bits nbits | bitDecomposeExp _ bits nbits =>
    cases bits with
    | stack base => exact Or.inl (hst h)
    | heap ptr =>
      obtain ⟨b, k, hb, hk, hc⟩ := hhp h
      exact Or.inr ⟨ptr, 0, nbits, b, k, rfl, hb, hk, hc⟩
  | windowsExp _ dest pos _ _ count =>
    cases dest with
    | stack base => exact Or.inl (hst h)
    | heap ptr =>
      obtain ⟨b, k, hb, hk, hc⟩ := hhp h
      exact Or.inr ⟨ptr, pos, count, b, k, rfl, hb, hk, hc⟩
  | digitDecomposeExp _ dst _ ndigits _ _ _ =>
    cases dst with
    | stack base => exact Or.inl (hst h)
    | heap ptr =>
      obtain ⟨b, k, hb, hk, hc⟩ := hhp h
      exact Or.inr ⟨ptr, 0, ndigits, b, k, rfl, hb, hk, hc⟩
  | _ => exact h.elim

/-- The executor's tables hold a hint list at each pc of the program. -/
theorem hints_size {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} (h : Ctx.of prog adv = .ok C) :
    C.hints.size = 2 ^ prog.logSize := by
  simp only [Ctx.of, bind_ok, pure_ok] at h
  obtain ⟨ops, -, rfl⟩ := h
  have : ∀ (l : List (ℕ × List Prover.Exec.Hint)) (a : Array (List Prover.Exec.Hint)),
      (l.foldl (fun hs (q : ℕ × List Prover.Exec.Hint) ↦ hs.setIfInBounds q.1 q.2) a).size = a.size := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons q l ih => intro a; rw [List.foldl_cons, ih, Array.size_setIfInBounds]
  exact (this _ _).trans (Array.size_replicate ..)

/-- **The hints' frame destinations are no kinded cells**: at each pc of a function, every frame offset its hints
write is off the function's frame kinds (`kindsJ`), the prologue's off `main`'s. -/
def HintFrames (C : Ctx) : Prop :=
  (∀ i < Data.f0.instructionCount, ∀ hh ∈ (C.hints[i]?).getD [], ∀ x, FrameDest hh x → kindsJ 1 x = false) ∧
    ∀ j, 1 ≤ j → j < nFns → ∀ p < (fnOf j).instructionCount,
      ∀ hh ∈ (C.hints[(fnOf j).entryPc + p]?).getD [], ∀ x, FrameDest hh x → kindsJ j x = false

/-- **The hints write no cell where the reference and a second image differ**: their frame destinations off the
frame kinds (`HintFrames`), the two agreeing elsewhere in a frame (`DiffCells`), and their heap runs agreeing. -/
theorem hints_two {r : Ref} (hr : r.OkPre)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram)) {κ2 : ℕ}
    {img2 : MemoryImage κ2} (hD : DiffCells r img2) {adv : Advice} {C : Ctx} (hC : Ctx.of guestProgram adv = .ok C)
    (hF : HintFrames C)
    (hH : ∀ s : St, (∀ c v, s.mem.get c = some v → refMem r.img c = v) →
      (∃ k < r.n, run guestProgram r.img k Registers.initial = some ⟨g ^ s.pc, g ^ s.fp⟩) →
      ∀ hh ∈ (C.hints[s.pc]?).getD [], ∀ ptr lo len, HeapRun hh = some (ptr, lo, len) → ∀ b,
        PtrAt s (s.fp + ptr) b → ∀ k < len, img2.read (g ^ (b + lo + k)) = r.img.read (g ^ (b + lo + k))) :
    ∀ s : St, (∀ c v, s.mem.get c = some v → refMem r.img c = v) →
      (∃ k < r.n, run guestProgram r.img k Registers.initial = some ⟨g ^ s.pc, g ^ s.fp⟩) →
      ∀ hh ∈ (C.hints[s.pc]?).getD [], ∀ c, Mode.HintDests s hh c → img2.read (g ^ c) = r.img.read (g ^ c) := by
  intro s hag hon hh hmem c hd
  rcases dests_split hd with ⟨x, hx, rfl⟩ | ⟨ptr, lo, len, b, k, hrn, hp, hk, rfl⟩
  · obtain ⟨k, hk, hrg⟩ := hon
    have hpcs : s.pc < 2 ^ 19 := by
      have hs := hints_size hC
      rw [guest_logSize] at hs
      by_contra hn
      rw [Array.getElem?_eq_none (by omega), Option.getD_none] at hmem
      exact List.not_mem_nil hmem
    have h63 : (2 : ℕ) ^ 19 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    rcases (Ref.trace hr hrun).1 k hk _ hrg with ⟨i, hi, hRi⟩ | ⟨I, hI, f, σ, bufs, kids, ht, j, hj, p, hp, hRp⟩
    · obtain ⟨hpcE, hfpE⟩ := Registers.mk.inj hRi
      have hi19 := guest_pc_lt End.f0_mem hi
      rw [End.f0_entry, Nat.zero_add, guest_logSize] at hi19
      have hpi : s.pc = i := gpow_inj (by omega) (by omega) hpcE
      rw [hpi] at hmem
      have hkx := hF.1 i hi hh hmem x hx
      obtain ⟨I0, hI0, hIt0, hI00, -⟩ := root_inst (P := coreProgram) (fs := fs) (H := H) (hdr := r.hdr) (T := r.T)
      obtain ⟨rd, hHon, -⟩ := hr.honest
      have hn := hr.name
      have ht0 : ∃ σ0 bufs0 kids0, I0.t = .node (fn_idx% «main») σ0 bufs0 kids0 := by
        rw [hIt0]
        cases hT : r.T with
        | node f0 σ0 b0 k0 => rw [hT] at hn; exact ⟨σ0, b0, k0, by rw [← hn]; rfl⟩
        | phantom f0 σ0 => rw [hT] at hHon; exact hHon.valid.elim
      obtain ⟨σ0, bufs0, kids0, ht0⟩ := ht0
      have := agree_cell hr hD hI0 ht0 B2C.idxOf_main hkx
      rw [hI00, Nat.zero_add] at this
      rw [pow_add, hfpE, one_mul]
      exact this
    · obtain ⟨hpcE, hfpE⟩ := Registers.mk.inj hRp
      obtain ⟨n0, rfl, -, -, -, -, -, -, h1, h2⟩ := fn_of_idx hj
      have hmemF := End.fnOf_mem h2
      have hwc := CompiledFunction.wellChunked_of_mem hmemF
      rw [CompiledFunction.length_code hwc] at hp
      have hlt := guest_pc_lt hmemF hp
      rw [guest_logSize] at hlt
      have hpi : s.pc = (fnOf (n0 + 1)).entryPc + p := gpow_inj (by omega) (by omega) hpcE
      rw [hpi] at hmem
      have hkx := hF.2 (n0 + 1) h1 h2 p hp hh hmem x hx
      have := agree_cell hr hD hI ht hj hkx
      rw [pow_add, hfpE, addressOfIndex, ← pow_add]
      exact this
  · exact hH s hag hon hh hmem ptr lo len hrn b hp k hk

/-! ## What is still owed -/

/-- **`main`'s completeness with a fact `Q` of its tree**: `Budget.MainCompletePE` at the deployed budget, the tree
also meeting `Q` on the reader it is valid on. -/
def MainCompleteQ (Q : Digest256 → NodeStatement → NodeWitness → Tree → Reader → Prop) : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    refBudget.size (work s w) ≤ 2 ^ 30 →
    ∃ (N : ℕ) (L : Layout), LConsistent L ∧ (∀ q ∈ L, 2 ≤ q.1 ∧ q.1 + q.2.length ≤ N) ∧
      N ≤ 2 ^ 30 ∧ N ≤ refBudget.words.eval (work s w) ∧
      ∀ rd, LowDef (logMem N) rd → MemL rd L → rd 1 = some (hdrOf (statementDigest iv s)).1 →
        rd g = some (hdrOf (statementDigest iv s)).2 →
          ∃ t : Tree, t.name = fn_idx% «main» ∧ t.Valid coreProgram rd [] [] ∧ t.BufsOk coreProgram ∧
            t.Placed coreProgram fs cert (0, t.block fs coreProgram.loop) ∧ t.total fs = N ∧
            t.LoadsIn coreProgram fs cert (fun i => i < 2) (0, t.block fs coreProgram.loop) ∧
            (∀ op, cnt t op ≤ (refBudget.instrs op).eval (work s w)) ∧
            SameStreams (t.pops coreProgram rd) (Hints.honestPushes bytecode iv s w) ∧
            t.Every (ExactAt coreProgram rd) ∧ Q iv s w t rd

/-- **What `main`'s tree owes the reference**, on the reader it is valid on: a `KECCAK` decoration (`Tree.KSpec`, per
family) whose free entries are the honest pushes the hints before them pop (`FreeEnts`); its token loads covered by
owners (`TokCover`: each owner's accesses in its buffers, agreeing, each stored cell read at most once); every data
load, hint word or `frameAddr` run cell in the header words or in the tree's own data off its token cells
(`PlainIn`). -/
structure TreeOpen (iv : Digest256) (s : NodeStatement) (w : NodeWitness) (t : Tree) (rd : Reader) : Prop where
  kspec : ∃ (Hs : K → KeccakState) (d : KDec),
    t.KSpec coreProgram guestTk Hs d (fun _ => zeroState) (fun _ => zeroState) ∧
      FreeEnts iv s w t rd d
  cover : t.TokCover coreProgram guestTk
  plain : t.PlainIn coreProgram guestTk (· < 2)

/-- **What `ref_exists` still rests on**: `main`'s completeness with its tree's open facts (per family); the hints'
frame destinations off their functions' frame kinds (static). -/
structure RefOpen : Prop where
  main : MainCompleteQ TreeOpen
  hintFrames : ∀ iv s w C, Ctx.of guestProgram (honestAdvice iv s w) = .ok C → HintFrames C

/-! ## `main`'s block -/

/-- A node's block holds at least its frame's two header words. -/
theorem two_le_block {t : Tree} {rd : Reader} {args rets : List E} (hv : t.Valid coreProgram rd args rets) :
    2 ≤ t.block fs coreProgram.loop := by
  cases t with
  | node f σ bufs kids =>
    rw [block_node]
    exact le_trans (two_le_fs f) (Nat.le_add_right _ _)
  | phantom => exact hv.elim

/-! ## The source -/

/-- **`main`'s tree is a source**, meeting `Q`. -/
theorem refSrc_mainQ {Q : Digest256 → NodeStatement → NodeWitness → Tree → Reader → Prop} (hM : MainCompleteQ Q)
    {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hrel : NodeRelation bytecode iv s w) (hlim : GuestLimits s w) (hok : ChildrenOk bytecode iv w)
    (hbs : refBudget.size (work s w) ≤ 2 ^ 30) :
    ∃ (t : Tree) (M : MemoryImage (logMem (t.total fs))), RefSrc iv s w t M ∧ Q iv s w t (Reader.freeOf M.read) := by
  obtain ⟨N, L, hcons, hin, hN, hNb, hrelL⟩ := hM iv s w hrel hlim hok hbs
  set hdr := hdrOf (statementDigest iv s) with hhdr
  have h64 : logMem N < 64 := by have := logMem_le_maxLogMem hN; unfold maxLogMem at this; omega
  set M := B1.Main.imageOf (logMem N) L hdr with hM
  have hlow : LowDef (logMem N) (Reader.freeOf M.read) := ⟨rfl, fun i hi => by
    rw [show (Reader.freeOf M.read) (addressOfIndex i) = M.read (addressOfIndex i) from rfl,
      MemoryImage.read_gpow h64 M ⟨i, hi⟩]; rfl⟩
  have hL := B1.Main.memL_imageOf h64 hcons (fun q hq => ⟨(hin q hq).1,
    le_trans (hin q hq).2 (le_two_pow_logMem N)⟩) hdr
  obtain ⟨hh0, hh1⟩ := B1.Main.imageOf_hdr h64 (le_trans (by decide) (twentyThree_le_logMem N)) L hdr
  have e0 : (1 : K) = Parameters.addressOfIndex 0 := by simp [Parameters.addressOfIndex]
  have e1 : Parameters.g = Parameters.addressOfIndex 1 := by simp [Parameters.addressOfIndex]
  obtain ⟨t, hn, hv, hb, hp, ht, hl, hcntT, hss, hex, hQ⟩ :=
    hrelL (Reader.freeOf M.read) hlow hL (by rw [e0]; exact hh0) (by rw [e1]; exact hh1)
  subst ht
  exact ⟨t, M,
    { rel := hrel
      lim := hlim
      kids := hok
      name := hn
      valid := hv
      bufsOk := hb
      placed := hp
      loads := hl
      hdr := ⟨hh0, hh1⟩
      size := hN
      words := hNb
      cnt := hcntT
      bs := hbs
      exact := hex
      pops := hss }, hQ⟩

/-! ## The re-tokened reference -/

variable {r0 : Ref}

/-- **The re-tokened reference's tree is the twin of `r0`'s tree re-tokened.** -/
theorem twoRef_twin_self (hr0 : RefOut r0) (hok : r0.T.TokHeapOk coreProgram guestTk) (W : ℕ → E) :
    (r0.T.retok coreProgram guestTk W).Twin (TV guestTk W W (twoN guestTk r0) tT) (twoRef guestTk r0 W).T :=
  retok_twin_twoRef coreProgram_tokTyped coreProgram_keccakUses hr0 hok W

/-- **A re-tokened reference's occurrences hold their tokens** (`OccTok`). -/
theorem occTok_twoRef (hr0 : RefOut r0) (hok : r0.T.TokHeapOk coreProgram guestTk)
    (h01 : (r0.T.retokOut coreProgram guestTk).H (addressOfIndex 0) = none ∧
      (r0.T.retokOut coreProgram guestTk).H (addressOfIndex 1) = none) (W : ℕ → E) :
    OccTok W (retokCont r0)
      (treeOccs (0, (twoRef guestTk r0 W).T.block fs coreProgram.loop) (twoRef guestTk r0 W).T) := by
  have hout := twoRef_ok coreProgram_tokTyped hr0 hok h01 W
  have htw := twoRef_twin_self hr0 hok W
  have ho := occTok_retok coreProgram_tokTyped coreProgram_keccakKinds hr0.valid W
  rw [twin_block htw]
  refine occTok_same (treeOccs_same coreProgram_tokTyped _ _ _ htw) (fun o ho hm => ?_) ho
  rw [← twin_block htw] at ho
  obtain ⟨b, -, ⟨p, ins', -, -, hK, -⟩, -⟩ := forall₂_mem ((twoRef guestTk r0 W).trace hout.ok hout.run).2 o ho
  obtain ⟨m0, m1, m2, m3, m4, m5, run', b8, tok', out', -, -, -, -, -, -, -, hw2⟩ := hK
  exact hw2 hm

/-! ## The reference run -/

/-- `Ref.OkPre` reads no row. -/
theorem Ref.OkPre.withRows {r : Ref} (h : r.OkPre) (R : List (Registers K × Vector UInt8 18)) :
    ({ r with rows := R } : Ref).OkPre :=
  ⟨h.rel, h.lim, h.kids, h.tree, h.name, h.honest, h.hintWords, h.extra, h.pops⟩

/-- **A built reference re-tokened is a reference run** (`Ref.Ok`, with its rows): its heap's tokens agreeing and
missing the header words, its continued creators earlier and continued once, its tree decorated, the decoration's
free entries the run's, the hints' frame destinations off the frame kinds. -/
theorem refOk_of_retok (hr0 : RefOut r0) (hok : r0.T.TokHeapOk coreProgram guestTk)
    (h01 : (r0.T.retokOut coreProgram guestTk).H (addressOfIndex 0) = none ∧
      (r0.T.retokOut coreProgram guestTk).H (addressOfIndex 1) = none)
    (hb : ∀ j w, retokCont r0 j = some w → w < j)
    (hl : ∀ j j' w, retokCont r0 j = some w → retokCont r0 j' = some w → j = j')
    {Hs : K → KeccakState} {d : KDec}
    (hK : r0.T.KSpec coreProgram guestTk Hs d (fun _ => zeroState) (fun _ => zeroState))
    (hfree : ∀ C, Ctx.of guestProgram (refRetok r0).adv = .ok C → ∀ j e,
      ((refRetok r0).T.kEnts coreProgram d)[j]? = some (some e) →
        ∃ S i, KfAt (refRetok r0).T (refRetok r0).rd0 j S i ∧ e = streamEntry C S i)
    (hF : ∀ C, Ctx.of guestProgram r0.adv = .ok C → HintFrames C) :
    ∃ r : Ref, r.iv = r0.iv ∧ r.s = r0.s ∧ r.w = r0.w ∧ r.Ok := by
  have hTT := coreProgram_tokTyped
  have hU := coreProgram_keccakUses
  obtain ⟨-, -, -, -, hout, hκ, ⟨ν, hT⟩, hrelI, hdiff, hinj, -, hlen, hframes, hin0, hin1⟩ :=
    refRetok_exists hr0 hok h01 armsTok_guest extra_notKinded hb hl
  have hN30 : twoN guestTk r0 ≤ 2 ^ 30 := hlen ▸ keccakSteps_le hout.size
  have hksz : (ksOf (twoN guestTk r0) (retokCont r0)).size = twoN guestTk r0 := by simp [ksOf]
  obtain ⟨C, hC⟩ := ctx_of_complete (adv := (refRetok r0).adv) Mode.guest_decodable
  -- the shadow
  have hout2 := twoRef_ok hTT hr0 hok h01 fun j => retokW r0 j + 1
  have hTwo : TwoImg guestProgram C (retokW r0) (twoN guestTk r0) (refRetok r0).img (shadowImg r0) (refRetok r0).n
      (retokCont r0) :=
    { rel := hrelI
      inj := hinj
      small := hκ
      run1 := hout.run
      run2 := ⟨_, hout2.run⟩
      len := hlen
      frames := hframes
      step := twoImg_step hout.ok hκ hout.run hC hdiff
      ktok := ktok_of_traces hC hout.run hout2.run ((refRetok r0).trace hout.ok hout.run).2
        ((twoRef guestTk r0 fun j => retokW r0 j + 1).trace hout2.ok hout2.run).2 (occTok_twoRef hr0 hok h01 _)
        (occTok_twoRef hr0 hok h01 _) hlen hb
      before := hb
      linear := hl
      final := fun pc fp hR ins tok out imm fl hop =>
        final_unlinked hC (Option.some.inj (hR.symm.trans hout.run)) hop
      input := ⟨hin0, hin1⟩ }
  -- the token map and the table
  have hret : RetokOk (refRetok r0) (tauOf (retokW r0) (twoN guestTk r0) (refRetok r0).img (shadowImg r0))
      (ksOf (twoN guestTk r0) (retokCont r0)) := fun c w hc => (tauOf_some hc).2.1
  have hexact := kRef_of_kSpec hTT hU hK rfl hr0.valid hok hT hout.valid hout.ok hC hout.run hκ
    (runTyped_two hC hTwo) hret (chainOk_ksOf hb hl) (by rw [hksz]; exact hN30) (hksz.trans hlen.symm)
    (fun c w hc => by rw [hksz]; exact (tauOf_some hc).1)
    (fun j e o he ho hf v hv => vTrace_of_kfAt hout.ok hC hout.run (hfree C hC) he ho hf hv)
    (kCells_lt hout.ok hC hout.run hκ)
  have hRT := refTok_two hC hTwo hexact (hints_two hout.ok hout.run hdiff hC (hF C hC) (hintHeap_ref hr0 hok h01 C hC))
  -- the reference with its rows
  obtain ⟨R, hR⟩ : ∃ R, R = orderRows (ksRef guestProgram C (refRetok r0).img
      (tauOf (retokW r0) (twoN guestTk r0) (refRetok r0).img (shadowImg r0))
      (vTrace C (refPcs guestProgram (refRetok r0).img (refRetok r0).n)) (refRetok r0).n)
      (keccakStepsInRun guestProgram (refRetok r0).img (refRetok r0).n Registers.initial) := ⟨_, rfl⟩
  have hpre := hout.ok.withRows R
  obtain ⟨rdh, -, hX⟩ := hout.ok.honest
  have hvalid := validOfTok ({ refRetok r0 with rows := R } : Ref) C _ _ _ hC hRT
    (hX.publicBoundary (prog := guestProgram)) hout.run (by rw [hlen]; exact hN30) hκ
    (keccakImgRun hout.ok hC hout.run hκ) (retokOk_two hC hTwo (ksOf_continues _ _) (fun _ _ => rfl) _) hR
  refine ⟨{ refRetok r0 with rows := R }, rfl, rfl, rfl,
    { rel := hpre.rel
      lim := hpre.lim
      kids := hpre.kids
      tree := hpre.tree
      name := hpre.name
      honest := hpre.honest
      valid := hvalid.1
      validT := validTOfValid _ hout.valid hvalid.1 (keccakAtomsAt hpre hvalid.1)
      size := ?_
      hintWords := hpre.hintWords
      extra := hpre.extra
      pops := hpre.pops
      tok := ⟨tauOf (retokW r0) (twoN guestTk r0) (refRetok r0).img (shadowImg r0),
        refS (refRetok r0) (ksOf (twoN guestTk r0) (retokCont r0))
          (vTrace C (refPcs guestProgram (refRetok r0).img (refRetok r0).n)) (r0.T.kSpecO coreProgram d),
        fun C' hC' => ?_⟩ }⟩
  · have e1 := End.committedSize_eq_sizeOf (n := (refRetok r0).T.total fs) (refRetok r0).img (refRetok r0).n R
    have e2 := End.committedSize_eq_sizeOf (n := (refRetok r0).T.total fs) (refRetok r0).img (refRetok r0).n []
    have hs0 : (⟨_, (refRetok r0).img, (refRetok r0).n, []⟩ : Execution guestProgram).committedSize ≤ 2 ^ 30 :=
      hout.size
    change (⟨_, (refRetok r0).img, (refRetok r0).n, R⟩ : Execution guestProgram).committedSize ≤ 2 ^ 30
    rw [e1]; rw [e2] at hs0
    exact hs0
  · have e : C' = C := by
      have := hC'.symm.trans hC
      injection this
    subst e
    exact ⟨hRT, freeHinted_guest hC _⟩

/-- **Every node within the budget has a reference run**, from what is still owed. -/
theorem refRunExists_of (h : RefOpen) : RefRunExists := by
  intro iv s w hrel hlim hokc hbs
  obtain ⟨t, M, hsrc, hQ⟩ := refSrc_mainQ h.main hrel hlim hokc hbs
  have hr0 : RefOut (refOf iv s w t M) := refOf_spec hsrc
  have hT0 : (refOf iv s w t M).T = t.retemp coreProgram fs (tempNu coreProgram fs cert H C
      (refOf iv s w t M).hdr t fun x u => (x, u) ∈ refX (refOf iv s w t M).hdr t M)
      (0, t.block fs coreProgram.loop) := rfl
  have hbd : t.block fs coreProgram.loop + t.total fs ≤ 2 ^ 64 - 1 := by
    have := block_le_total (fs := fs) (lp := coreProgram.loop) t
    have h30 := hsrc.size
    have : (2 : ℕ) ^ 30 + 2 ^ 30 ≤ 2 ^ 64 - 1 := by norm_num
    omega
  have h2 := two_le_block hsrc.valid
  have hpl := plain_of_plainIn hsrc.valid hsrc.bufsOk hsrc.placed (by simp) (by simp only; omega) hQ.cover
    (fun i hi => by simp only; omega) hQ.plain
  obtain ⟨hok, hdr, hlin⟩ := treeOpen_tok coreProgram_tokAffine hsrc.valid hsrc.bufsOk hsrc.placed hbd h2 hQ.cover hpl
  obtain ⟨hR, hH, hcont⟩ := refOpen_retemp t _ hsrc.valid _ (0, t.block fs coreProgram.loop) hok
  rw [← hT0] at hR hH hcont
  obtain ⟨Hs, d, hK, hfree⟩ := hQ.kspec
  have hK0 : (refOf iv s w t M).T.KSpec coreProgram guestTk Hs d (fun _ => zeroState) (fun _ => zeroState) := by
    rw [hT0]; exact Tree.KSpec.retemp coreProgram_fresh t _ hK
  exact refOk_of_retok hr0 hR (by rw [hH]; exact hdr) (refOpen_before coreProgram_tokAffine _ _ hr0.valid hR)
    (by unfold retokCont; rw [hcont]; exact hlin) hK0 (fun _ hC => kfEnts_ref hfree hC)
    (h.hintFrames _ _ _)

end

end

end LeanVM.Guest.EndExec
