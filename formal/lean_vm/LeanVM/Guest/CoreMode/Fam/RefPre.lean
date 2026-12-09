/-
  LeanVM.Guest.CoreMode.Fam.RefPre

  A node's reference run before its `KECCAK` table: the honest memory of a re-choice of the
  temporaries of `main`'s tree, extended by its hints' heap words, meeting `Ref.OkPre`, its run
  halting within `2^30` committed cells.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefTable
public import LeanVM.Guest.Budget.DeployedBudget
public import LeanVM.Guest.Budget.ClosedDefs
import LeanVM.Guest.Budget.ClosedPE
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
# The reference run of a node, before its table

B1 (`Budget.mainCompletePE_deployed`) gives a tree `t` of `main` valid on its image `M`, exact and popping
the honest pushes there. The reference re-chooses its temporaries (`T`, `honestX_retempE`) and takes the
honest memory of `T` extended by the hints' heap words read off `M` (`Ref.img`). `T` is valid on it
(`Covers.valid`); `M` and the reference memory agree at every heap hint word of `t`, and no `log2Ceil`
of the guest reads heap bits (`chkH_calleesR`), so `t` is exact and pops the same on the reference
memory (`every_exactAt_agree`, `pops_agree`), and so is `T`. `T` is its own re-choice
(`retemp_keep`), the tree `Ref.OkPre` names.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Guest.B1 (LowDef)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

section

open LeanVM.Guest.End LeanVM.Guest.B2C

/-- **Every node within the budget has a reference meeting `Ref.OkPre`**, its run halting within `2^30`
committed cells, given the exactness still open (`Budget.MainExactHyp`). -/
theorem refPre_exists (hE : Budget.MainExactHyp) :
    ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      (Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30 →
      ∃ r : Ref, r.iv = iv ∧ r.s = s ∧ r.w = w ∧ r.rows = [] ∧ r.OkPre ∧
        run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram) ∧
        r.exec.committedSize ≤ 2 ^ 30 := by
  intro iv s w hrel hlim hok hbs
  obtain ⟨N, L, hcons, hin, hN, hNb, hrelL⟩ := Budget.mainCompletePE_deployed hE iv s w hrel hlim hok hbs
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
  obtain ⟨t, hn, hv, hb, hp, ht, hl, hcntT, hss, hex⟩ :=
    hrelL (Reader.freeOf M.read) hlow hL (by rw [e0]; exact hh0) (by rw [e1]; exact hh1)
  have hhint := B1.Main.main_hintsIn (logMem_le_maxLogMem hN) hn hv hb hp hl
  subst ht
  have hkf := kFactsAll hdr t hn
  have hd : DischargeHyps coreProgram B2C.fs B2C.cert B2C.H B2C.C hdr t (fun i => i < 2) M
      (Reader.freeOf M.read) [] [] :=
    { fresh := coreProgram_fresh
      read_eq := rfl
      valid := hv
      bufsOk := hb
      placed := hp
      loads := hl
      region := fun i hi => Or.inl hi
      hdr_read := ⟨hh0, hh1⟩
      size := hN
      addr := B1.Main.dischargeAddr h64 hv hp fun I hI f σ bufs kids hIt p r rs ha k hk' => by
        have hcl := (hkf.run I hI f σ bufs kids hIt p r rs ha k hk').1
        have hoff := (hkf.cells.off I hI _ hcl).2
        have hw := honest_within (P := coreProgram) hI (by have := hkf.cells.two_le I hI; omega)
        have := le_two_pow_logMem (t.total B2C.fs)
        omega
      cells := hkf.cells
      cells' := hkf.cells'
      cert_lt := hkf.cert_lt
      cert_inj := hkf.cert_inj
      run := hkf.run
      tmp := hkf.tmp
      keep := hkf.keep }
  obtain ⟨ν, hν, hX, hsub, hrd⟩ := honestX_retempE hd (extraFresh_guest hdr t) hhint
  set T := t.retemp coreProgram B2C.fs ν (0, t.block B2C.fs coreProgram.loop) with hT
  set X := readerWrites M.read (hintWords coreProgram B2C.fs B2C.H hdr t) ++
    extraWrites coreProgram B2C.fs B2C.H hdr t refExtra with hXd
  set img := honestX coreProgram B2C.fs B2C.H B2C.C hdr T X with himg
  have hname : T.name = fn_idx% «main» := by rw [hT, name_retemp]; exact hn
  have hw : T.total B2C.fs ≤ (Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).words.eval (work s w) := by
    rw [hT, total_retemp]; exact hNb
  have hc : ∀ op, cnt T op ≤
      ((Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).instrs op).eval (work s w) := fun op => by
    rw [hT, cntRetemp coreProgram_fresh]; exact hcntT op
  have hreach := (reach_jumpTables (jumpTables_cover hν.toHonest hX.covers hname)).trans
    (b2_completeL b2Hyps _ _ _ hname hν _ hX.covers)
  obtain ⟨n, hrun⟩ := hreach
  rw [show (⟨addressOfIndex 0, 1⟩ : Registers K) = Registers.initial by rw [addressOfIndex, pow_zero]; rfl] at hrun
  -- the reference memory reads `M` at every heap hint word of `t`
  have hagree : ∀ a ∈ hintWords coreProgram B2C.fs B2C.H hdr t, M.read a = img.read a := fun a ha => by
    obtain ⟨v, hv'⟩ := hrd a ha
    have := hX.read_X (List.mem_append_left _ (List.mem_map_of_mem (f := fun a => (a, (M.read a).getD 0)) ha))
    rw [hv', Option.getD_some] at this
    rw [hv']; exact this.symm
  have hHA : t.Every (HeapAgree coreProgram (Reader.freeOf M.read) (Reader.freeOf img.read)) :=
    every_of_insts (fs := B2C.fs) (lp := coreProgram.loop) (H := B2C.H) t (0, t.block B2C.fs coreProgram.loop) hdr
      fun I hI f σ bufs kids hIt x hx => hagree x (List.mem_flatMap.mpr ⟨I, hI, by
      unfold Inst.hintAddrs; rw [hIt]; exact hx⟩)
  have hnr := every_noRead (fun f fn hf => ⟨_, chkH_calleesR (chkH_find hf).2⟩) hv
  have hvT : T.Valid coreProgram (Reader.freeOf img.read) [] [] := Covers.valid hX.toHonest hX.covers
  have hbT : T.BufsOk coreProgram := bufsOk_retemp coreProgram_fresh t _ hv hb
  have hpT : T.Placed coreProgram B2C.fs B2C.cert (0, T.block B2C.fs coreProgram.loop) := by
    rw [hT, block_retemp]; exact placed_retemp coreProgram_fresh t _ hv hp
  have hlT : T.LoadsIn coreProgram B2C.fs B2C.cert (fun i => i < 2) (0, T.block B2C.fs coreProgram.loop) := by
    rw [hT, block_retemp]; exact loadsIn_retemp coreProgram_fresh t _ _ hv hl
  have hhT := B1.Main.main_hintsIn (M := img) (by rw [hT, total_retemp]; exact logMem_le_maxLogMem hN) hname hvT
    hbT hpT hlT
  let r0 : Ref := ⟨iv, s, w, T, X, n, []⟩
  refine ⟨r0, rfl, rfl, rfl, rfl, ?_, hrun, ?_⟩
  · exact
      { rel := hrel
        lim := hlim
        kids := hok
        tree := ⟨T, fun _ _ σ v => σ v, hvT, hbT, hpT, hlT, hhT,
          Bridge.every_exact_retemp coreProgram_fresh t _ (every_exactAt_agree hnr hHA hex), (retemp_keep T _).symm⟩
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
          exact hss }
  · show Execution.committedSize ⟨_, _, n, []⟩ ≤ 2 ^ 30
    rw [committedSize_eq_sizeOf]
    exact (sizeOf_mono hw fun op =>
      (b2_countL b2Hyps _ _ _ hname hν _ hX.covers n hrun op).trans (hc op)).trans hbs

end

end

end LeanVM.Guest.EndExec
