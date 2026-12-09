/-
  LeanVM.Guest.CoreMode.Fam.RefBuild

  A node's reference run from any tree of `main` valid on a memory image: its temporaries re-chosen
  (`tempNu`), its honest memory extended by its hints' heap words, meeting `Ref.OkPre`, its run halting
  within `2^30` committed cells (`refOf`, `refOf_spec`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefTable
public import LeanVM.Guest.Budget.DeployedBudget
public import LeanVM.Guest.Budget.ClosedDefs
public import LeanVM.Guest.Memory.DischargeE
import LeanVM.Guest.B1.Main.HintsX
import LeanVM.Guest.Bridge.RetempPops
import LeanVM.Guest.Bridge.PairEvery
import LeanVM.Guest.B2C.B2Final
import LeanVM.Guest.B2C.KFacts
import LeanVM.Guest.B2C.KRetemp
import LeanVM.Guest.B2C.Table
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.Memory.GuestHints
import LeanVM.Guest.Memory.HonestRead

/-!
# A reference from a tree

`RefSrc`: a tree `t` of `main` valid on the free reader of a memory image `M` of its size, placed, its
loads in its data or the header words, which `M` holds, exact there and popping the honest pushes, within
the budget. `refOf` re-chooses its temporaries by `tempNu` (`honestX_retempE_of`) and takes the honest
memory of the result extended by the hints' heap words read off `M` and the hint-only cells' words, its
run's length the least that halts. `refOf_spec` gives `Ref.OkPre`, the halting run, the committed size and
the facts a further re-choice of the tree reads (`RefOut`): `RefPre` with the tree and its memory left
open.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

section

open LeanVM.Guest.End LeanVM.Guest.B2C

/-- The deployed budget. -/
noncomputable abbrev refBudget : Budget := Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)

/-- **A tree to build a reference from**: `main`'s tree valid on the free reader of the image `M` of its
size, placed, its loads in its data or the header words `M` holds, exact there and popping the honest
pushes, within the budget at the node's work. -/
structure RefSrc (iv : Digest256) (s : NodeStatement) (w : NodeWitness) (t : Tree)
    (M : MemoryImage (logMem (t.total fs))) : Prop where
  rel : NodeRelation bytecode iv s w
  lim : GuestLimits s w
  kids : ChildrenOk bytecode iv w
  name : t.name = fn_idx% «main»
  valid : t.Valid coreProgram (Reader.freeOf M.read) [] []
  bufsOk : t.BufsOk coreProgram
  placed : t.Placed coreProgram fs cert (0, t.block fs coreProgram.loop)
  loads : t.LoadsIn coreProgram fs cert (fun i => i < 2) (0, t.block fs coreProgram.loop)
  hdr : M.read (addressOfIndex 0) = some (hdrOf (statementDigest iv s)).1 ∧
    M.read (addressOfIndex 1) = some (hdrOf (statementDigest iv s)).2
  size : t.total fs ≤ 2 ^ 30
  words : t.total fs ≤ refBudget.words.eval (work s w)
  cnt : ∀ op, cnt t op ≤ (refBudget.instrs op).eval (work s w)
  bs : refBudget.size (work s w) ≤ 2 ^ 30
  exact : t.Every (ExactAt coreProgram (Reader.freeOf M.read))
  pops : SameStreams (t.pops coreProgram (Reader.freeOf M.read)) (Hints.honestPushes bytecode iv s w)

/-- The words the reference's memory adds to the honest writes of a tree on `M`: its heap hint words read
off `M` and its hint-only cells' words. -/
noncomputable def refX (hdr : E × E) (t : Tree) {κ : ℕ} (M : MemoryImage κ) : List Write :=
  readerWrites M.read (hintWords coreProgram fs H hdr t) ++ extraWrites coreProgram fs H hdr t refExtra

/-- **The reference's tree** from a tree on `M`: its temporaries re-chosen by `tempNu` with `refX`. -/
noncomputable def refT (hdr : E × E) (t : Tree) {κ : ℕ} (M : MemoryImage κ) : Tree :=
  t.retemp coreProgram fs (tempNu coreProgram fs cert H C hdr t fun x w => (x, w) ∈ refX hdr t M)
    (0, t.block fs coreProgram.loop)

open Classical in
/-- The least number of steps after which the guest's run on `L` halts, `0` if none. -/
noncomputable def haltN {κ : ℕ} (L : MemoryImage κ) : ℕ :=
  if h : ∃ n, run guestProgram L n Registers.initial = some (Registers.final guestProgram) then Nat.find h else 0

/-- **The reference built from a tree on `M`.** -/
noncomputable def refOf (iv : Digest256) (s : NodeStatement) (w : NodeWitness) (t : Tree) {κ : ℕ}
    (M : MemoryImage κ) : Ref :=
  ⟨iv, s, w, refT (hdrOf (statementDigest iv s)) t M, refX (hdrOf (statementDigest iv s)) t M,
    haltN (honestX coreProgram fs H C (hdrOf (statementDigest iv s)) (refT (hdrOf (statementDigest iv s)) t M)
      (refX (hdrOf (statementDigest iv s)) t M)), []⟩

/-- **What is built**: `Ref.OkPre`, the run halting, the committed size, and the reference tree valid,
exact, placed and within the budget on the reference's own memory. -/
structure RefOut (r : Ref) : Prop where
  ok : r.OkPre
  run : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram)
  size : r.exec.committedSize ≤ 2 ^ 30
  valid : r.T.Valid coreProgram r.rd0 [] []
  exact : r.T.Every (ExactAt coreProgram r.rd0)
  bufsOk : r.T.BufsOk coreProgram
  placed : r.T.Placed coreProgram fs cert (0, r.T.block fs coreProgram.loop)
  loads : r.T.LoadsIn coreProgram fs cert (fun i => i < 2) (0, r.T.block fs coreProgram.loop)
  tsize : r.T.total fs ≤ 2 ^ 30
  words : r.T.total fs ≤ refBudget.words.eval (work r.s r.w)
  cnt : ∀ op, cnt r.T op ≤ (refBudget.instrs op).eval (work r.s r.w)
  bs : refBudget.size (work r.s r.w) ≤ 2 ^ 30

theorem haltN_spec {κ : ℕ} {L : MemoryImage κ} {n : ℕ}
    (h : run guestProgram L n Registers.initial = some (Registers.final guestProgram)) :
    run guestProgram L (haltN L) Registers.initial = some (Registers.final guestProgram) := by
  classical
  have he : ∃ n, run guestProgram L n Registers.initial = some (Registers.final guestProgram) := ⟨n, h⟩
  unfold haltN
  simp only [he, dite_true]
  exact Nat.find_spec he

/-- **A source meets the discharge's hypotheses** on its memory, and its heap hints lie in its data. -/
theorem refSrc_discharge {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {t : Tree}
    {M : MemoryImage (logMem (t.total fs))} (h : RefSrc iv s w t M) :
    DischargeHyps coreProgram fs cert H C (hdrOf (statementDigest iv s)) t (fun i => i < 2) M
      (Reader.freeOf M.read) [] [] ∧
    t.HintsIn coreProgram fs cert (fun i => i < 2) (0, t.block fs coreProgram.loop) := by
  set hdr := hdrOf (statementDigest iv s) with hhdr
  have hN := h.size
  have h64 : logMem (t.total fs) < 64 := by have := logMem_le_maxLogMem hN; unfold maxLogMem at this; omega
  have hn := h.name
  have hv := h.valid
  have hb := h.bufsOk
  have hp := h.placed
  have hl := h.loads
  have hhint := B1.Main.main_hintsIn (logMem_le_maxLogMem hN) hn hv hb hp hl
  have hkf := kFactsAll hdr t hn
  have hd : DischargeHyps coreProgram fs cert H C hdr t (fun i => i < 2) M (Reader.freeOf M.read) [] [] :=
    { fresh := coreProgram_fresh
      read_eq := rfl
      valid := hv
      bufsOk := hb
      placed := hp
      loads := hl
      region := fun i hi => Or.inl hi
      hdr_read := h.hdr
      size := hN
      addr := B1.Main.dischargeAddr h64 hv hp fun I hI f σ bufs kids hIt p r rs ha k hk' => by
        have hcl := (hkf.run I hI f σ bufs kids hIt p r rs ha k hk').1
        have hoff := (hkf.cells.off I hI _ hcl).2
        have hw := honest_within (P := coreProgram) hI (by have := hkf.cells.two_le I hI; omega)
        have := le_two_pow_logMem (t.total fs)
        omega
      cells := hkf.cells
      cells' := hkf.cells'
      cert_lt := hkf.cert_lt
      cert_inj := hkf.cert_inj
      run := hkf.run
      tmp := hkf.tmp
      keep := hkf.keep }
  exact ⟨hd, hhint⟩

/-- **The reference built from a tree meets `Ref.OkPre`**, its run halting within the budget. -/
theorem refOf_spec {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {t : Tree}
    {M : MemoryImage (logMem (t.total fs))} (h : RefSrc iv s w t M) : RefOut (refOf iv s w t M) := by
  set hdr := hdrOf (statementDigest iv s) with hhdr
  have hN := h.size
  have h64 : logMem (t.total fs) < 64 := by have := logMem_le_maxLogMem hN; unfold maxLogMem at this; omega
  have hn := h.name
  have hv := h.valid
  have hb := h.bufsOk
  have hp := h.placed
  have hl := h.loads
  obtain ⟨hd, hhint⟩ := refSrc_discharge h
  obtain ⟨hν, hX, hsub, hrd, -⟩ := honestX_retempE_of hd (extraFresh_guest hdr t) hhint
  set T := refT hdr t M with hT
  set X := refX hdr t M with hXd
  set img := honestX coreProgram fs H C hdr T X with himg
  have hTe : T = t.retemp coreProgram fs (tempNu coreProgram fs cert H C hdr t fun x w => (x, w) ∈ X)
      (0, t.block fs coreProgram.loop) := rfl
  have hname : T.name = fn_idx% «main» := by rw [hTe, name_retemp]; exact hn
  have hw : T.total fs ≤ refBudget.words.eval (work s w) := by rw [hTe, total_retemp]; exact h.words
  have hc : ∀ op, cnt T op ≤ (refBudget.instrs op).eval (work s w) := fun op => by
    rw [hTe, cntRetemp coreProgram_fresh]; exact h.cnt op
  have hreach := (reach_jumpTables (jumpTables_cover hν.toHonest hX.covers hname)).trans
    (b2_completeL b2Hyps _ _ _ hname hν _ hX.covers)
  obtain ⟨n, hrun⟩ := hreach
  rw [show (⟨addressOfIndex 0, 1⟩ : Registers K) = Registers.initial by rw [addressOfIndex, pow_zero]; rfl] at hrun
  have hrun' := haltN_spec hrun
  -- the reference memory reads `M` at every heap hint word of `t`
  have hagree : ∀ a ∈ hintWords coreProgram fs H hdr t, M.read a = img.read a := fun a ha => by
    obtain ⟨v, hv'⟩ := hrd a ha
    have := hX.read_X (List.mem_append_left _ (List.mem_map_of_mem (f := fun a => (a, (M.read a).getD 0)) ha))
    rw [hv', Option.getD_some] at this
    rw [hv']; exact this.symm
  have hHA : t.Every (HeapAgree coreProgram (Reader.freeOf M.read) (Reader.freeOf img.read)) :=
    every_of_insts (fs := fs) (lp := coreProgram.loop) (H := H) t (0, t.block fs coreProgram.loop) hdr
      fun I hI f σ bufs kids hIt x hx => hagree x (List.mem_flatMap.mpr ⟨I, hI, by
      unfold Inst.hintAddrs; rw [hIt]; exact hx⟩)
  have hnr := every_noRead (fun f fn hf => ⟨_, chkH_calleesR (chkH_find hf).2⟩) hv
  have hvT : T.Valid coreProgram (Reader.freeOf img.read) [] [] := Covers.valid hX.toHonest hX.covers
  have hbT : T.BufsOk coreProgram := bufsOk_retemp coreProgram_fresh t _ hv hb
  have hpT : T.Placed coreProgram fs cert (0, T.block fs coreProgram.loop) := by
    rw [hTe, block_retemp]; exact placed_retemp coreProgram_fresh t _ hv hp
  have hlT : T.LoadsIn coreProgram fs cert (fun i => i < 2) (0, T.block fs coreProgram.loop) := by
    rw [hTe, block_retemp]; exact loadsIn_retemp coreProgram_fresh t _ _ hv hl
  have hhT := B1.Main.main_hintsIn (M := img) (by rw [hTe, total_retemp]; exact logMem_le_maxLogMem hN) hname hvT
    hbT hpT hlT
  have hexT : T.Every (ExactAt coreProgram (Reader.freeOf img.read)) :=
    Bridge.every_exact_retemp coreProgram_fresh t _ (every_exactAt_agree hnr hHA h.exact)
  refine
    { ok :=
        { rel := h.rel
          lim := h.lim
          kids := h.kids
          tree := ⟨T, fun _ _ σ v => σ v, hvT, hbT, hpT, hlT, hhT, hexT, (retemp_keep T _).symm⟩
          name := hname
          honest := ⟨_, hν, hX⟩
          hintWords := fun a ha => by
            obtain ⟨v, hv'⟩ := hrd a (hsub ha)
            exact ⟨v, (hagree a (hsub ha)).symm.trans hv', (hagree a (hsub ha)).symm.trans hv'⟩
          extra := extra_read hd (extraFresh_guest hdr t) hX extraUses_guest
          pops := by
            show SameStreams (T.pops coreProgram (Reader.freeOf img.read)) _
            have hP : T.pops coreProgram (Reader.freeOf img.read) = t.pops coreProgram (Reader.freeOf M.read) :=
              (Bridge.pops_retemp coreProgram_fresh t _).trans (pops_agree t hHA).symm
            rw [hP]
            exact h.pops }
      run := hrun'
      size := ?_
      valid := hvT
      exact := hexT
      bufsOk := hbT
      placed := hpT
      loads := hlT
      tsize := by show T.total fs ≤ _; rw [hTe, total_retemp]; exact hN
      words := hw
      cnt := hc
      bs := h.bs }
  · show Execution.committedSize ⟨_, _, haltN img, []⟩ ≤ 2 ^ 30
    rw [committedSize_eq_sizeOf]
    exact (sizeOf_mono hw fun op =>
      (b2_countL b2Hyps _ _ _ hname hν _ hX.covers _ hrun' op).trans (hc op)).trans h.bs

end

end

end LeanVM.Guest.EndExec
