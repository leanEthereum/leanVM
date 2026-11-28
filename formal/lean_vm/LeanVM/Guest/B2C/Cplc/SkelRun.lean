/-
  LeanVM.Guest.B2C.Cplc.SkelRun

  The run along the completeness skeleton's walk: where the run is at a walk state, what one
  instance assumes, and how each control statement moves the run.
-/

module

public import LeanVM.Guest.B2C.Cplc.Walked
public import LeanVM.Guest.B2C.Cplc.SkelCnt
public import LeanVM.Guest.B2C.Cplc.SoundSegRun
public import LeanVM.Guest.B2C.Cplc.SoundPc
public import LeanVM.Guest.B2C.Cplc.SoundRow
public import LeanVM.Guest.B2C.CplSpec
public import LeanVM.Guest.B2C.CplSem
public import LeanVM.Guest.CheckSound
import Mathlib.Data.List.GetD

/-!
# The run along the skeleton

`RunH` is what the run of one instance of function `j` at frame `fp` assumes: its code fetched, its
segments and offsets checked (`SegFacts`, `OffJust`), the facts of every taken block in force,
what the completeness check reads of the frame (`FrameHolds`), its callees' runs (`KidsRun`), and
`X` the skeleton's view of `j`. `AtSt st b`: the run went from the entry to the start of `st`'s
segment within the bound `b`, or, when a chained `match` comes next, to where its table jump goes.

Each control statement's step moves the run (`call_run`, `dispatch_run`, ...): its segment runs
(`seg_used`), its exit jumps, a callee runs by `KidsRun` and returns to the next segment.
-/

namespace LeanVM.Guest.B2C.Cplc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Memory
open LeanVM.Guest.Check

@[expose] public section

/-! ## Callees' counts -/

/-- The counts of the callees of the first `n` calls. -/
def kSum (ck : List (Opcode → ℕ)) (n : ℕ) (op : Opcode) : ℕ := ((ck.take n).map (· op)).sum

theorem kSum_succ (ck : List (Opcode → ℕ)) (n : ℕ) (op : Opcode) :
    kSum ck (n + 1) op = kSum ck n op + (ck.getD n 0) op := by
  unfold kSum
  rcases Nat.lt_or_ge n ck.length with h | h
  · rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le h, List.getD_eq_default _ _ h]
    simp

theorem kSum_le_sum (ck : List (Opcode → ℕ)) (n : ℕ) (op : Opcode) : kSum ck n op ≤ (ck.map (· op)).sum := by
  unfold kSum
  conv_rhs => rw [← List.take_append_drop n ck]
  rw [List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-! ## Calls on a path -/

theorem calls_at {ebef rest : List Ev} {ev : Ev} {c : Call} (hc : ev.call? = some c) :
    (calls (ebef ++ ev :: rest))[(calls ebef).length]? = some c := by
  simp [calls, List.filterMap_append, hc]

theorem calls_append_one {ebef : List Ev} {ev : Ev} {c : Call} (hc : ev.call? = some c) :
    (calls (ebef ++ [ev])).length = (calls ebef).length + 1 := by
  simp [calls, List.filterMap_append, hc]

theorem calls_append_none {ebef : List Ev} {ev : Ev} (hc : ev.call? = none) : calls (ebef ++ [ev]) = calls ebef := by
  simp [calls, List.filterMap_append, hc]

theorem idx_coreOf {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) : idxOf (coreOf j).name = some j := by
  have hl : j - 1 < coreProgram.length := by
    have := coreProgram_length
    have : nFns = fn_count% := rfl
    omega
  have hc : coreOf j = coreProgram[j - 1] := by unfold coreOf; exact nth_eq hl
  unfold idxOf Core.Program.indexOf?
  rw [hc]
  have : coreProgram.findIdx? (·.name == coreProgram[j - 1].name) = some (j - 1) := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hl, by simp, fun k hk he ↦ ?_⟩
    have hn := coreProgram_names_nodup
    have hk' : k < (coreProgram.map (·.name)).length := by simp; omega
    have hj' : j - 1 < (coreProgram.map (·.name)).length := by simp; omega
    have := (List.Nodup.getElem_inj_iff hn (hi := hk') (hj := hj')).mp (by simpa using he)
    omega
  rw [this]
  simp only [Option.map_some, Option.some.injEq]
  omega

/-! ## What one instance's run assumes -/

section Hyp

variable {κ : ℕ}

/-- **What the run of an instance of function `j` at frame `fp` assumes**, `X` the skeleton's view of
`j` and `f` its compiled code: the code fetched at the entry, its segments and offsets checked, the
facts of every taken block in force, the frame's cells (`FrameHolds`), the callees' runs, the path
of `σ` returning, and `X` as the generator builds it. -/
structure RunH (L : MemoryImage κ) (X : SX) (f : CompiledFunction) (j fp : ℕ) (σ : Val) (es : List Ev) (vs : List V)
    (kfps : List ℕ) (hdr : E × E) (ck : List (Opcode → ℕ)) : Prop where
  fetch : Fetches guestProgram X.D.entry f.chunks.flatten
  segs : SegFacts X.D Data.powTree X.fs f.chunks.flatten
  just : ∀ i < f.chunks.flatten.length, OffJust X.D Data.powTree f i
  len : f.chunks.flatten.length < 2 ^ 20
  /-- The facts of a taken block are in force; an ancestor of a taken block is taken. -/
  force : ∀ B, Taken X.D.L σ (coreOf j).body B → InForce L fp X.D Data.powTree B
  anc : ∀ b B, anc X.D b B = true → Taken X.D.L σ (coreOf j).body B → Taken X.D.L σ (coreOf j).body b
  main0 : X.D.main = true → fp = 0
  frame : FrameHolds L j fp σ es vs kfps hdr
  kids : KidsRun L σ es kfps ck
  jt : JTHolds glob L
  tab : ∀ q ∈ Memory.tableCells, L.read (addressOfIndex q.1) = some q.2
  hev : ∀ e ∈ es, e.Holds L.read σ
  walk : walk σ (coreOf j).body = .ret es vs
  j1 : 1 ≤ j
  jn : j < nFns
  /-- A loop helper's last call is its closing one (`lastCall_of`). -/
  lastCall : (coreOf j).loop = true → ∀ c, (calls es).getLast? = some c → c.f = (coreOf j).name
  pin : pinOk X = true
  vc : vcOk X.vc (certOf j).locs = true
  tabs : tabsOk X = true
  last : lastOkS (coreOf j).body = true
  hP : X.P = plumbOf j
  hacs : X.acs = listElementOrDefault Data.cplArms j []
  hmain : X.main = (j == 1)
  hcs : X.cs = (certOf j).callees
  hname : X.name = (coreOf j).name
  hnargs : X.nargs = (coreOf j).params.length
  hnret : X.nret = (certOf j).nret
  hfs : X.fs = fsN j
  hentry : X.entry = (fnOf j).entryPc
  hnx : X.nx = nxOf j
  henv : X.env = (certOf j).facts.env.map (·.1)
  hta : X.ta = tailArgs (coreOf j)
  hpmax : X.pmax = cOfL (plumbOf j).pmax
  hG : X.G = glob.restrict X.cs

end Hyp

/-! ## Where the run is -/

section At

variable {κ : ℕ} (L : MemoryImage κ)

/-- **The run reaches `R`** from the function's entry at frame `fp`, within `b` instructions of each
opcode. -/
def Reach (X : SX) (fp : ℕ) (R : Registers K) (b : Opcode → ℕ) : Prop :=
  ∃ c, RunC guestProgram L (sReg X.D fp 0) R c ∧ ∀ op, c op ≤ b op

/-- **The run is at the walk's state `st`** within `b`: at the start of its segment; or, a chained
`match` coming next, where the last arms' table jump went (the table at `st.cn >>> 16` read through
the selector cell `st.cn % 2^16`). -/
def AtSt (X : SX) (fp : ℕ) (st : SkSt) (b : Opcode → ℕ) : Prop :=
  (st.ch = false → Reach L X fp (sReg X.D fp (sStart (segR X.D st.si))) b) ∧
  (st.ch = true → ∃ p w, rd L fp (bits st.cn 0 16) = some p ∧ IsInK p ∧
    L.read (p.limb 0 * addressOfIndex (st.cn >>> 16)) = some w ∧ Reach L X fp ⟨w.limb 0, addressOfIndex fp⟩ b)

/-- The bound at counts `c`: the skeleton's counts, the separately counted arms passed `x`, the first
`n` callees'. -/
def bnd (ck : List (Opcode → ℕ)) (c : ℕ) (x : Opcode → ℕ) (n : ℕ) (op : Opcode) : ℕ := cnt c op + x op + kSum ck n op

variable {L}

theorem Reach.mono {X : SX} {fp : ℕ} {R : Registers K} {b b' : Opcode → ℕ} (h : Reach L X fp R b)
    (hb : ∀ op, b op ≤ b' op) : Reach L X fp R b' := by
  obtain ⟨c, hr, hc⟩ := h
  exact ⟨c, hr, fun op ↦ (hc op).trans (hb op)⟩

theorem Reach.step {X : SX} {fp : ℕ} {R R' : Registers K} {b : Opcode → ℕ} {c' : Opcode → ℕ} (h : Reach L X fp R b)
    (hr : RunC guestProgram L R R' c') : Reach L X fp R' (b + c') := by
  obtain ⟨c, hr0, hc⟩ := h
  exact ⟨c + c', hr0.trans hr, fun op ↦ by simp only [Pi.add_apply]; have := hc op; omega⟩

theorem atSt_of {X : SX} {fp : ℕ} {st : SkSt} {b : Opcode → ℕ} (hch : st.ch = false)
    (h : Reach L X fp (sReg X.D fp (sStart (segR X.D st.si))) b) : AtSt L X fp st b :=
  ⟨fun _ ↦ h, fun h' ↦ by rw [hch] at h'; cases h'⟩

end At

/-! ## The checks' facts -/

section Facts

variable {X : SX}

theorem inFr_mem : ∀ {cs : List ℕ}, inFr X cs = true → ∀ c ∈ cs, 2 ≤ c ∧ c < X.fs
  | [], _, c, hc => absurd hc List.not_mem_nil
  | d :: cs, h, c, hc => by
    have h' : (Nat.ble 2 d && Nat.blt d X.fs && inFr X cs) = true := h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h'
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨h'.1.1, h'.1.2⟩
    · exact inFr_mem h'.2 c hc

theorem pin_spec (h : pinOk X = true) :
    (X.main = true ∨ X.D.fs = X.fs) ∧ X.D.entry = X.entry ∧ X.D.main = X.main := by
  simp only [pinOk, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

theorem entryOf_core {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) : entryOf (coreOf j).name = (fnOf j).entryPc := by
  unfold entryOf
  rw [idx_coreOf h1 h2]

/-- **A callee the skeleton accepts**, by its entry `e`: a function other than `main`, its name `f`. -/
theorem calleeOk_spec (hG : X.G = glob.restrict X.cs) {f : String} {na nr e : ℕ} (h : calleeOk X f na nr e = true) :
    ∃ j', 2 ≤ j' ∧ j' < nFns ∧ (fnOf j').entryPc = e ∧ f = (coreOf j').name := by
  unfold calleeOk at h
  cases hs : calleeSig X e with
  | none => rw [hs] at h; cases h
  | some js =>
    rw [hs] at h
    dsimp only at h
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at h
    unfold calleeSig at hs
    obtain ⟨j', hf, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    have hcs : X.cs.contains j' = true := List.contains_iff_mem.mpr hm
    have hsg : X.G.sig j' = glob.sig j' := by rw [hG]; simp only [Glob.restrict, hcs, Bool.cond_true]
    have hg : X.G.good j' = glob.good j' := by rw [hG]; simp only [Glob.restrict, hcs, Bool.true_and]
    rw [hg, hsg, Bool.and_eq_true, Nat.beq_eq] at hp
    obtain ⟨hp1, hp2⟩ := hp
    simp only [glob, good, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hp1
    refine ⟨j', hp1.1, hp1.2, hp2, ?_⟩
    rw [h.1.1, hsg]
    rfl

/-- **A call site the skeleton accepts** is the call's `siteOf`. -/
theorem siteOkS_spec {j : ℕ} (hP : X.P = plumbOf j) {args rets : List V} {q r t : ℕ}
    (h : siteOkS X args rets q r t = true) (c : Call) (ha : c.args = args) (hr : c.rets = rets) :
    ∃ s, siteOf j c = some s ∧ s.q = q ∧ s.r = r ∧ s.tgt = t := by
  have he : siteS X args rets = siteOf j c := by unfold siteS siteOf; rw [hP, ha, hr]
  unfold siteOkS at h
  rw [he] at h
  cases hs : siteOf j c with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    dsimp only at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨s, rfl, h.1.1, h.1.2, h.2⟩

end Facts

/-! ## Segments and callees -/

section Seg

variable {κ : ℕ} {L : MemoryImage κ} {X : SX} {f : CompiledFunction} {j fp : ℕ} {σ : Val} {es : List Ev}
  {vs : List V} {kfps : List ℕ} {hdr : E × E} {ck : List (Opcode → ℕ)}

/-- A call on the path, other than to the function itself, is not a loop's last. -/
theorem RunH.notLast (H : RunH L X f j fp σ es vs kfps hdr ck) {n : ℕ} {c : Call} (hc : (calls es)[n]? = some c)
    (hf : c.f ≠ (coreOf j).name) : (coreOf j).loop = true → n + 1 < (calls es).length := by
  intro hl
  have hlt : n < (calls es).length := (List.getElem?_eq_some_iff.mp hc).1
  refine lt_of_le_of_ne hlt fun he ↦ hf (H.lastCall hl c ?_)
  rw [List.getLast?_eq_getElem?, ← he, Nat.add_sub_cancel]
  exact hc

/-- **Call `n` on the path, entered, at site `s`**, not a loop's last: its callee frame pointer cell
holds the callee's frame, and the callee runs from its entry there back to the site's return pc in
this frame. -/
theorem RunH.kid_ret (H : RunH L X f j fp σ es vs kfps hdr ck) {n : ℕ} {c : Call} (hci : (calls es)[n]? = some c)
    (ht : c.taken = true) {s : Site} (hs : siteOf j c = some s) (hq : 2 ≤ s.q ∧ s.q < fsN j)
    (hnl : (coreOf j).loop = true → n + 1 < (calls es).length) :
    ∃ kfp, rd L fp s.q = some (ofK (addressOfIndex kfp)) ∧
      RunC guestProgram L ⟨addressOfIndex (entryOf c.f), addressOfIndex kfp⟩ ⟨addressOfIndex s.r, addressOfIndex fp⟩
        (ck.getD n 0) := by
  have hlen : n < kfps.length := by rw [H.frame.len]; exact (List.getElem?_eq_some_iff.mp hci).1
  have hk := List.getElem?_eq_getElem hlen
  refine ⟨kfps[n], ?_, ?_⟩
  · have := (H.frame.site n c kfps[n] s hci hk hs).1 hq.1 hq.2
    rw [gpow_addC] at this
    exact this
  · obtain ⟨-, hkid⟩ := H.kids
    obtain ⟨⟨rr, hrr, hrun⟩, -⟩ := hkid n c kfps[n] hci hk ht
    obtain ⟨h0, h1, -, -⟩ := H.frame.kid n c kfps[n] hci hk
    have hhdr : kidHdr j fp hdr es n = (ofK (addressOfIndex s.r), ofK (addressOfIndex fp)) := by
      unfold kidHdr
      rw [hci]
      dsimp only
      split_ifs with hh
      · have := hnl hh.1
        omega
      · rw [hs]
    rw [hhdr, gpow_addC] at h0 h1
    unfold retRegs at hrr
    rw [h0, h1] at hrr
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, limb0] at hrr
    subst hrr
    exact hrun

/-- **A segment left by control statement `c`'s `JUMP` runs**, its block taken: to its stop, counted
as its record says with the `JUMP`, then where `ExitRun` says for the record. -/
theorem seg_used (H : RunH L X f j fp σ es vs kfps hdr ck) {si c : ℕ} (hs : si < X.D.T.nseg)
    (hT : Taken X.D.L σ (coreOf j).body (sBlk (segR X.D si)))
    (hu : UsedBy X.D Data.powTree X.fs f.chunks.flatten si c) :
    ∃ cr oc od of, RunC guestProgram L (sReg X.D fp (sStart (segR X.D si))) (sReg X.D fp (sStop (segR X.D si))) cr ∧
      (∀ op, cr op + jOne op = cnt (sCnt (segR X.D si)) op) ∧
      ExitRun guestProgram L fp X.D X.fs (segR X.D si) (gv Local.ctlW X.D.T.ctls c) true oc od of := by
  have hF := H.force _ hT
  obtain ⟨hle, hB, -⟩ := H.segs.seg si hs
  have hJ' : ∀ i, sStart (segR X.D si) ≤ i → i < sStop (segR X.D si) → OffJust X.D Data.powTree f i := fun i h1 h2 ↦ by
    obtain ⟨_, hins, -⟩ := hB i h1 h2
    exact H.just i (List.getElem?_eq_some_iff.mp hins).1
  have hR := body_run H.fetch hB hJ' hF (sStop (segR X.D si) - sStart (segR X.D si)) (by omega)
  rw [show sStart (segR X.D si) + (sStop (segR X.D si) - sStart (segR X.D si)) = sStop (segR X.D si) by omega] at hR
  obtain ⟨_, _, _, hins, -⟩ := id hu
  obtain ⟨oc, od, of, -, he⟩ := exit_run H.fetch hu (H.just _ (List.getElem?_eq_some_iff.mp hins).1) hF hR.2 H.main0
  exact ⟨_, oc, od, of, hR.1, fun op ↦ by rw [cnt_sCnt]; exact exit_counts hu H.len op, he⟩

/-- **The segment the walk ends a control statement in is the statement's**: its record `r` at the
walk's cursor, the segment's block taken. -/
theorem RunH.used (H : RunH L X f j fp σ es vs kfps hdr ck) {st : SkSt} {k kd x r : ℕ} (h : exitAt X st k kd = some (x, r))
    (hT : Taken X.D.L σ (coreOf j).body st.B) (hs : st.si < X.D.T.nseg) (hk : k ≠ Local.exFall) (hkd0 : kd ≠ 0)
    (hkd : kd ≠ ctlChained) :
    x = segR X.D st.si ∧ r = gv Local.ctlW X.D.T.ctls st.ci ∧ sExit x = k ∧ cKind r = kd ∧
      Taken X.D.L σ (coreOf j).body (sBlk x) ∧ UsedBy X.D Data.powTree X.fs f.chunks.flatten st.si st.ci := by
  obtain ⟨rfl, rfl, hex, hkr, han, -, hanc, -, -⟩ := exitAt_spec h
  refine ⟨rfl, rfl, hex, hkr, H.anc _ _ hanc hT, H.segs.usedBy hs (by rw [hex]; exact hk) (fun h0 ↦ ?_)
    (by rw [hkr]; exact hkd) han⟩
  rw [h0] at hkr
  exact hkd0 (by rw [← hkr]; rfl)

end Seg

/-! ## Exits -/

section Exits

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {fp : ℕ} {D : CD} {fs x r oc od of : ℕ}

theorem exitRun_call (h : ExitRun prog L fp D fs x r true oc od of) (hx : sExit x = Local.exCall) :
    ∃ q, rd L fp (cQ r) = some q ∧ IsInK q ∧
      ((cKind r = ctlCall ∧ RunC prog L (sReg D fp (sStop x)) ⟨addressOfIndex (cTgt r), q.limb 0⟩ jOne) ∨
       (cKind r = ctlCallIf ∧ oc = cSel r ∧ ∀ c, rd L fp oc = some c → IsInK c →
        RunC prog L (sReg D fp (sStop x)) (if c = 0 then sReg D fp (sStop x + 1) else ⟨addressOfIndex (cTgt r), q.limb 0⟩)
          jOne)) := by
  rcases h with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨-, -, -, rfl, q, hq, hqK, h⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
  all_goals first
    | exact ⟨q, hq, hqK, h⟩
    | exact absurd (hx.symm.trans hk) (by decide)

theorem exitRun_tcall (h : ExitRun prog L fp D fs x r true oc od of) (hx : sExit x = Local.exTCall) :
    ∃ d q, rd L fp (cTgt r) = some d ∧ IsInK d ∧ rd L fp (cQ r) = some q ∧ IsInK q ∧
      RunC prog L (sReg D fp (sStop x)) ⟨d.limb 0, q.limb 0⟩ jOne := by
  rcases h with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨-, -, -, -, rfl, rfl, d, q, h⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ |
    ⟨hk, -⟩
  all_goals first
    | exact ⟨d, q, h⟩
    | exact absurd (hx.symm.trans hk) (by decide)

end Exits

/-! ## Calls -/

section Call

variable {κ : ℕ} {L : MemoryImage κ} {X : SX} {f : CompiledFunction} {j fp : ℕ} {σ : Val} {es : List Ev}
  {vs : List V} {kfps : List ℕ} {hdr : E × E} {ck : List (Opcode → ℕ)}

/-- **A call**: its segment runs to the call, the callee runs and returns to the next segment; one
callee more counted. -/
theorem call_run (H : RunH L X f j fp σ es vs kfps hdr ck) {st st' : SkSt} {q : ℕ} {g : String} {args rets : List V}
    (h : ctlStep X st q (.call g args rets) = some st') (hT : Taken X.D.L σ (coreOf j).body st.B)
    (hsn : st.si < X.D.T.nseg) {ebef rest : List Ev} (hes : es = ebef ++ Ev.call g args rets :: rest)
    {x : Opcode → ℕ} (hp : AtSt L X fp st (bnd ck st.c x (calls ebef).length)) :
    AtSt L X fp st' (bnd ck st'.c x ((calls ebef).length + 1)) := by
  obtain ⟨-, hsk⟩ := ctlStep_spec h
  obtain ⟨x0, r, c, hx, hc, h1, -, h3, -, h6, h7, h8, h9, -, rfl⟩ := call_spec hsk
  obtain ⟨rfl, rfl, hex, hkd, hTx, hu⟩ := H.used hx hT hsn (by decide) (by decide) (by decide)
  have hch := (exitAt_spec hx).2.2.2.2.2.2.2.1
  obtain ⟨cr, oc, od, of, hrun, hcnt, hex'⟩ := seg_used H hsn hTx hu
  obtain ⟨qv, hqv, -, hcase⟩ := exitRun_call hex' hex
  rcases hcase with ⟨-, hjmp⟩ | ⟨hk2, -⟩
  swap
  · rw [hkd] at hk2; exact absurd hk2 (by decide)
  have hci : (calls es)[(calls ebef).length]? = some ⟨g, args, rets, true⟩ := by rw [hes]; exact calls_at rfl
  obtain ⟨j', hj2, hjn, hent, hgn⟩ := calleeOk_spec H.hG h6
  obtain ⟨s, hs, hsq, hsr, -⟩ := siteOkS_spec H.hP h8 ⟨g, args, rets, true⟩ rfl rfl
  have hQ := inFr_mem h9 _ List.mem_cons_self
  have hnl := H.notLast hci (fun he ↦ by
    have he' : g = (coreOf j).name := he
    rw [H.hname, ← he'] at h7
    simp at h7)
  obtain ⟨kfp, hq, hkr⟩ := H.kid_ret hci rfl hs ⟨by rw [hsq]; exact hQ.1, by rw [hsq, ← H.hfs]; exact hQ.2⟩ hnl
  rw [hsq, hqv] at hq
  cases hq
  rw [limb0] at hjmp
  have hent' : entryOf g = cTgt (gv Local.ctlW X.D.T.ctls st.ci) := by
    rw [hgn, entryOf_core (by omega) hjn, hent]
  change RunC guestProgram L ⟨addressOfIndex (entryOf g), addressOfIndex kfp⟩ _ _ at hkr
  rw [hent', hsr] at hkr
  have hR : (⟨addressOfIndex (X.entry + cR (gv Local.ctlW X.D.T.ctls st.ci)), addressOfIndex fp⟩ : Registers K) =
      sReg X.D fp (sStart (segR X.D (st.si + 1))) := by
    unfold sReg; rw [h1, ← h3, (pin_spec H.pin).2.1]
  refine atSt_of rfl ?_
  rw [← hR]
  refine (((hp.1 hch).step hrun).step hjmp).step hkr |>.mono fun op ↦ ?_
  simp only [Pi.add_apply, bnd]
  rw [cnt_cAdd hc, kSum_succ]
  have := hcnt op
  omega

end Call

/-! ## Joins, values, dispatches and conditional calls -/

section More

theorem sJoin_spec {x J : ℕ} (h : sJoin x = J + 1) :
    (sExit x = Local.exGoto ∧ sTgt x = J) ∨ (sExit x = Local.exFall ∧ sStop x = J) := by
  unfold sJoin at h
  rw [natSeq_eq] at h
  cases h1 : Nat.beq (sExit x) Local.exGoto
  · rw [h1, Bool.cond_false] at h
    cases h2 : Nat.beq (sExit x) Local.exFall
    · rw [h2, Bool.cond_false] at h; cases h
    · rw [h2, Bool.cond_true, Nat.add_eq] at h
      exact .inr ⟨Nat.eq_of_beq_eq_true h2, by omega⟩
  · rw [h1, Bool.cond_true, Nat.add_eq] at h
    exact .inl ⟨Nat.eq_of_beq_eq_true h1, by omega⟩

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {fp : ℕ} {D : CD} {fs x r oc od of : ℕ} {used : Bool}

theorem exitRun_goto (h : ExitRun prog L fp D fs x r used oc od of) (hx : sExit x = Local.exGoto) :
    RunC prog L (sReg D fp (sStop x)) (sReg D fp (sTgt x)) jOne := by
  rcases h with ⟨-, -, h⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
  all_goals first
    | exact h
    | exact absurd (hx.symm.trans hk) (by decide)

theorem exitRun_fall (h : ExitRun prog L fp D fs x r used oc od of) (hx : sExit x = Local.exFall) : False := by
  rcases h with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ <;>
    exact absurd (hx.symm.trans hk) (by decide)

variable {X : SX} {f : CompiledFunction} {j : ℕ} {σ : Val} {es : List Ev}
  {vs : List V} {kfps : List ℕ} {hdr : E × E} {ck : List (Opcode → ℕ)}

/-- **A segment leaving to the join `J`** (a jump or a fall), its block taken: it runs from its start
to `J`, within its record's counts. -/
theorem seg_join (H : RunH L X f j fp σ es vs kfps hdr ck) {si J : ℕ} (hs : si < X.D.T.nseg)
    (hT : Taken X.D.L σ (coreOf j).body (sBlk (segR X.D si))) (hJ : sJoin (segR X.D si) = J + 1) :
    ∃ cr, RunC guestProgram L (sReg X.D fp (sStart (segR X.D si))) (sReg X.D fp J) cr ∧
      ∀ op, cr op ≤ cnt (sCnt (segR X.D si)) op := by
  obtain ⟨hR, -, hcase⟩ := seg_run H.fetch (H.segs.seg si hs) H.len H.just (H.force _ hT) H.main0
  rcases sJoin_spec hJ with ⟨hg, rfl⟩ | ⟨hf, rfl⟩
  · rcases hcase with ⟨⟨hf, -⟩, -⟩ | ⟨hcnt, r, used, oc, od, of, hE, -⟩
    · exact absurd (hf.symm.trans hg) (by decide)
    · exact ⟨_, hR.trans (exitRun_goto hE hg), fun op ↦ by
        rw [cnt_sCnt, ← hcnt op]; exact le_rfl⟩
  · rcases hcase with ⟨-, hcnt⟩ | ⟨-, r, used, oc, od, of, hE, -⟩
    · exact ⟨_, hR, fun op ↦ by rw [cnt_sCnt, ← hcnt op]⟩
    · exact (exitRun_fall hE hf).elim

/-- **A value the path names, at its cell in the frame**, holds its word. -/
theorem RunH.val_rd (H : RunH L X f j fp σ es vs kfps hdr ck) {v : V} (hv : v ∈ namedOf (coreOf j).params es vs)
    (hin : 2 ≤ vcell X v ∧ vcell X v < X.fs) : rd L fp (vcell X v) = some (σ v) := by
  have hc : vcell X v = cellJ j v := by unfold vcell; rw [vcOk_sound H.vc]; rfl
  rw [hc] at hin ⊢
  have := H.frame.val v hv hin.1 (by rw [← H.hfs]; exact hin.2)
  rw [gpow_addC] at this
  exact this

/-- A dispatch's target cell holds its callee's entry. -/
theorem RunH.site_tgt (H : RunH L X f j fp σ es vs kfps hdr ck) {n : ℕ} {c : Call} (hci : (calls es)[n]? = some c)
    {s : Site} (hs : siteOf j c = some s) (ht : 2 ≤ s.tgt ∧ s.tgt < fsN j) :
    rd L fp s.tgt = some (ofK (addressOfIndex (entryOf c.f))) := by
  have hlen : n < kfps.length := by rw [H.frame.len]; exact (List.getElem?_eq_some_iff.mp hci).1
  have := (H.frame.site n c kfps[n] s hci (List.getElem?_eq_getElem hlen) hs).2 (by omega) ht.1 ht.2
  rw [gpow_addC] at this
  exact this

/-- **A dispatch** to the callee `g` the path picks: its segment jumps through its target cell, the
callee returns to the next segment; one callee more counted. -/
theorem dispatch_run (H : RunH L X f j fp σ es vs kfps hdr ck) {st st' : SkSt} {q : ℕ} {v : V} {gs : List String}
    {args rets : List V} (h : ctlStep X st q (.dispatch v gs args rets) = some st')
    (hT : Taken X.D.L σ (coreOf j).body st.B) (hsn : st.si < X.D.T.nseg) {g : String} (hg : g ∈ gs)
    {ebef rest : List Ev} (hes : es = ebef ++ Ev.call g args rets :: rest)
    {x : Opcode → ℕ} (hp : AtSt L X fp st (bnd ck st.c x (calls ebef).length)) :
    AtSt L X fp st' (bnd ck st'.c x ((calls ebef).length + 1)) := by
  obtain ⟨-, hsk⟩ := ctlStep_spec h
  obtain ⟨x0, r, c, hx, hc, h1, -, -, -, h5, -, -, -, -, -, -, hfs, h8, h9, -, rfl⟩ := dispatch_spec hsk
  obtain ⟨rfl, rfl, hex, -, hTx, hu⟩ := H.used hx hT hsn (by decide) (by decide) (by decide)
  have hch := (exitAt_spec hx).2.2.2.2.2.2.2.1
  obtain ⟨cr, oc, od, of, hrun, hcnt, hex'⟩ := seg_used H hsn hTx hu
  obtain ⟨d, qv, hd, -, hqv, -, hjmp⟩ := exitRun_tcall hex' hex
  have hci : (calls es)[(calls ebef).length]? = some ⟨g, args, rets, true⟩ := by rw [hes]; exact calls_at rfl
  obtain ⟨s, hs, hsq, hsr, hst⟩ := siteOkS_spec H.hP h8 ⟨g, args, rets, true⟩ rfl rfl
  have hfr := inFr_mem h9
  have hTg := hfr _ List.mem_cons_self
  have hQ := hfr _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnl := H.notLast hci (fun he ↦ by
    have he' : g = (coreOf j).name := he
    have := List.all_eq_true.mp hfs g hg
    rw [H.hname, ← he'] at this
    simp at this)
  obtain ⟨kfp, hq, hkr⟩ := H.kid_ret hci rfl hs ⟨by rw [hsq]; exact hQ.1, by rw [hsq, ← H.hfs]; exact hQ.2⟩ hnl
  have hd' := H.site_tgt hci hs ⟨by rw [hst]; exact hTg.1, by rw [hst, ← H.hfs]; exact hTg.2⟩
  rw [hsq, hqv] at hq
  rw [hst, hd] at hd'
  cases hq
  cases hd'
  rw [limb0, limb0] at hjmp
  change RunC guestProgram L ⟨addressOfIndex (entryOf g), addressOfIndex kfp⟩ _ _ at hkr
  rw [hsr] at hkr
  have hR : (⟨addressOfIndex (X.entry + cR (gv Local.ctlW X.D.T.ctls st.ci)), addressOfIndex fp⟩ : Registers K) =
      sReg X.D fp (sStart (segR X.D (st.si + 1))) := by
    unfold sReg; rw [h1, ← h5, (pin_spec H.pin).2.1]
  refine atSt_of rfl ?_
  rw [← hR]
  refine (((hp.1 hch).step hrun).step hjmp).step hkr |>.mono fun op ↦ ?_
  simp only [Pi.add_apply, bnd]
  rw [cnt_cAdd hc, kSum_succ]
  have := hcnt op
  omega

/-- **A conditional call of another function**: its segment branches on its condition; taken, the
callee runs and returns to the return point; not taken, the next segment leaves to it. One callee
more counted (a call not taken sets up its frame). -/
theorem callIf_run (H : RunH L X f j fp σ es vs kfps hdr ck) {st st' : SkSt} {q : ℕ} {cv : V} {g : String}
    {args : List V} (h : ctlStep X st q (.callIf cv g args) = some st')
    (hk : cKind (gv Local.ctlW X.D.T.ctls st.ci) ≠ ctlTail) (hT : Taken X.D.L σ (coreOf j).body st.B)
    (hsn : st.si + 1 < X.D.T.nseg) {ebef rest : List Ev}
    (hes : es = ebef ++ Ev.inK cv :: (if σ cv = 0 then Ev.skip g args else Ev.call g args []) :: rest)
    {x : Opcode → ℕ} (hp : AtSt L X fp st (bnd ck st.c x (calls ebef).length)) :
    AtSt L X fp st' (bnd ck st'.c x ((calls ebef).length + 1)) := by
  obtain ⟨-, hsk⟩ := ctlStep_spec h
  obtain ⟨x0, r, c1, c2, hx, hc1, hc2, h1, h2, h3, h4, -, -, h7, h8, -, h10, h11, h12, h13, -, rfl⟩ :=
    callIf_spec hsk hk
  obtain ⟨rfl, rfl, hex, hkd, hTx, hu⟩ := H.used hx hT (by omega) (by decide) (by decide) (by decide)
  have hch := (exitAt_spec hx).2.2.2.2.2.2.2.1
  obtain ⟨cr, oc, od, of, hrun, hcnt, hex'⟩ := seg_used H (by omega) hTx hu
  obtain ⟨qv, hqv, -, hcase⟩ := exitRun_call hex' hex
  rcases hcase with ⟨hk2, -⟩ | ⟨-, rfl, hbr⟩
  · rw [hkd] at hk2; exact absurd hk2 (by decide)
  set rr := gv Local.ctlW X.D.T.ctls st.ci
  -- the condition
  have hm : Ev.inK cv ∈ es := by rw [hes]; simp
  have hcv := H.val_rd (v := cv) (uses_named hm (by simp [Ev.uses])) (by rw [← h7]; exact inFr_mem h8 _ List.mem_cons_self)
  have hcK : IsInK (σ cv) := H.hev _ hm
  rw [← h7] at hcv
  have hb := hbr _ hcv hcK
  have hR : (⟨addressOfIndex (X.entry + cR rr), addressOfIndex fp⟩ : Registers K) =
      sReg X.D fp (sStart (segR X.D (st.si + 2))) := by
    unfold sReg; rw [h4, (pin_spec H.pin).2.1]
  have hes' : es = (ebef ++ [Ev.inK cv]) ++ (if σ cv = 0 then Ev.skip g args else Ev.call g args []) :: rest := by
    rw [hes]; simp
  have hc0 : calls (ebef ++ [Ev.inK cv]) = calls ebef := calls_append_none rfl
  refine atSt_of rfl ?_
  by_cases h0 : σ cv = 0
  · -- not taken: the next segment leaves to the return point
    simp only [h0, ↓reduceIte] at hb
    obtain ⟨cr2, hrun2, hcnt2⟩ := seg_join H hsn (H.anc _ _ h3 hT) h2
    rw [h1] at hrun2
    have hR' : sReg X.D fp (cR rr) = sReg X.D fp (sStart (segR X.D (st.si + 2))) := by rw [h4]
    rw [← hR']
    refine (((hp.1 hch).step hrun).step hb).step hrun2 |>.mono fun op ↦ ?_
    simp only [Pi.add_apply, bnd]
    rw [cnt_cAdd hc2, cnt_cAdd hc1, kSum_succ]
    have := hcnt op
    have := hcnt2 op
    omega
  · -- taken: the callee runs
    simp only [h0, ↓reduceIte] at hb hes'
    have hci : (calls es)[(calls ebef).length]? = some ⟨g, args, [], true⟩ := by
      rw [hes', ← hc0]; exact calls_at rfl
    obtain ⟨j', hj2, hjn, hent, hgn⟩ := calleeOk_spec H.hG h10
    obtain ⟨s, hs, hsq, hsr, -⟩ := siteOkS_spec H.hP h12 ⟨g, args, [], true⟩ rfl rfl
    have hQ := inFr_mem h13 _ List.mem_cons_self
    have hnl := H.notLast hci (fun he ↦ by
      have he' : g = (coreOf j).name := he
      rw [H.hname, ← he'] at h11
      simp at h11)
    obtain ⟨kfp, hq, hkr⟩ := H.kid_ret hci rfl hs ⟨by rw [hsq]; exact hQ.1, by rw [hsq, ← H.hfs]; exact hQ.2⟩ hnl
    rw [hsq, hqv] at hq
    cases hq
    rw [limb0] at hb
    have hent' : entryOf g = cTgt rr := by rw [hgn, entryOf_core (by omega) hjn, hent]
    change RunC guestProgram L ⟨addressOfIndex (entryOf g), addressOfIndex kfp⟩ _ _ at hkr
    rw [hent', hsr] at hkr
    rw [← hR]
    refine (((hp.1 hch).step hrun).step hb).step hkr |>.mono fun op ↦ ?_
    simp only [Pi.add_apply, bnd]
    rw [cnt_cAdd hc2, cnt_cAdd hc1, kSum_succ]
    have := hcnt op
    omega

end More

end
end LeanVM.Guest.B2C.Cplc
