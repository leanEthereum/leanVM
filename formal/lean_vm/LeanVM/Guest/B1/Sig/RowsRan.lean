/-
  LeanVM.Guest.B1.Sig.RowsRan

  The signature checks' rows (`Fast.XRowsRun`, `Fast.SpRowsRun`) from the run's `KECCAK`
  instructions at their atoms' positions.
-/

module

public import LeanVM.Guest.B1.Sig.SlotRan

/-!
# The rows from the run

`RanAt prog L f σ fp`: every `KECCAK` atom of `f`'s body at a path `σ` takes and the walk follows
(`Located.TakenAtL`, `Located.PathOkL`) ran at `(g^(pcAt f p), fp)`, the instruction there the
offset-form `KECCAK` with the atom's immediate and flags, its operand offsets the frame cells of the
atom's values (what the frame link gives on a located call). `FrameAt L f σ fp`: the frame's words
are `σ`'s.

`x_rows_ran`, `sp_rows_ran`: given those, and the decoder's positions at each slot being `pcAt` of
the slot's path with the walk following it (`XPcsAt`, `SpPcsAt`, what the generated tables give),
the slots' rows run (`Fast.XRowsRun`, `Fast.SpRowsRun`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- **Every `KECCAK` atom of `f` on the path `σ` takes ran at its position, at the frame `fp`.** -/
def RanAt {κ : ℕ} (prog : LeanIsaProgram) (L : MemoryImage κ) (f : FnId) (σ : Val) (fp : K) : Prop :=
  ∀ (p : Located.AtomPath) (msgs : List V) (tok : V) (outs : List V) (imm : ℕ) (flags : KeccakFlags),
    Located.TakenAtL (coreOf f).body σ p → Located.PathOkL (coreOf f).body p = true →
    Located.atomAtL (coreOf f).body p = some (.keccak msgs tok outs imm flags) →
    ∃ (k m0 m1 m2 m3 m4 m5 run b8 tok' out : ℕ),
      prog.fetch (addressOfIndex (Located.pcAt f p)) =
        some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 tok' out imm flags).toLeanIsaInstruction ∧
      SafeReached prog L (k + 1) ⟨addressOfIndex (Located.pcAt f p), fp⟩ ∧
      (∀ c : Fin 9, keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c = Located.locOf f (msgs.getD c default)) ∧
      (flags.linked = true → tok' = Located.locOf f tok) ∧
      (∀ n < outs.length, out + n = Located.locOf f (outs.getD n default))

/-- **The frame `fp`'s cells hold `σ`'s words.** -/
def FrameAt {κ : ℕ} (L : MemoryImage κ) (f : FnId) (σ : Val) (fp : K) : Prop :=
  ∀ v w, L.read (fp * addressOfIndex (Located.locOf f v)) = some w → w = σ v

/-- A `KECCAK` shape is a `KECCAK` command's. -/
theorem cmdShape_keccak {X : Type} {c : Cmd X} (h : CmdShape c) :
    ∃ tmsgs ttok touts imm flags, c = .keccak tmsgs ttok touts imm flags := by
  cases c with
  | keccak tmsgs ttok touts imm flags => exact ⟨tmsgs, ttok, touts, imm, flags, rfl⟩
  | _ => exact h.elim

/-- **A slot's statement at its path, its command's `KECCAK` ran there.** -/
theorem slot_ran {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {f : FnId} {σ : Val} {fp : K}
    {X : Type} [DecidableEq X] {m : Map X} {C : CallRel} {rd : Reader} {kret : List E → Prop}
    {ss : List Stmt} {off : ℕ} (hss : ∀ t, t < ss.length → (coreOf f).body[off + t]? = ss[t]?)
    (hran : RanAt prog L f σ fp) (hfr : FrameAt L f σ fp) {t a i : ℕ} {st : Stmt} {c : Cmd X}
    (hst : SlotStmt ss σ t a i st) (hk : KeyLink m C rd σ kret st c) (hS : CmdShape c)
    {p : Located.AtomPath} (hp : p = ⟨off + t, a, i⟩) (hpok : Located.PathOkL (coreOf f).body p = true) :
    Fast.KeccakRan prog L (Located.pcAt f p) fp (m.rho σ) c := by
  subst hp
  obtain ⟨tmsgs, ttok, touts, imm, flags, rfl⟩ := cmdShape_keccak hS
  obtain ⟨msgs, tok, outs, rfl, hK⟩ := keyLink_keccak_atom hk
  obtain ⟨hat, htk⟩ := slotStmt_atomAt hss hst
  exact keccakRan_of hS hK hfr (hran _ _ _ _ _ _ htk hpok hat)

/-! ## leanXMSS -/

/-- **A running slot's command has a `KECCAK` shape.** -/
theorem x_slot_shape {ρ : XName → E} {s : XSlot} (hs : Fast.xSlotRuns ρ s) : CmdShape (Fast.xSlotCmd ρ s) := by
  cases s with
  | rand => exact cmdShape_xDig
  | chain i =>
    obtain ⟨-, h3⟩ := hs
    have hne : lxChain (i / 4) (xArm ρ (i / 4)) (tokStart (xArm ρ (i / 4)) (i % 4)) i
        (byteDigit (xArm ρ (i / 4)) (i % 4)) ≠ [] := by
      rw [← List.length_pos_iff, lxChain_length _ _ _ _ _ (byteDigit_lt _ _)]
      have := byteDigit_lt (xArm ρ (i / 4)) (i % 4)
      unfold xDigit at h3
      omega
    obtain ⟨c0, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
    have := cmdShape_lxChain_head (show (lxChain (i / 4) (xArm ρ (i / 4)) (tokStart (xArm ρ (i / 4)) (i % 4)) i
        (byteDigit (xArm ρ (i / 4)) (i % 4))).head? = some c0 by rw [hcs]; rfl)
    simpa only [Fast.xSlotCmd, xChainCmd, hcs, List.headD_cons] using this
  | sib z => exact cmdShape_xNode _ _ _

/-- A running slot's path in `main_loop2`'s body. -/
noncomputable def xPathB (s : XSlot) (k : ℕ) : Located.AtomPath :=
  ⟨8 + (xPathS s k).1, (xPathS s k).2.1, (xPathS s k).2.2⟩

/-- **The decoder's positions at the running slots** are their paths' `KECCAK`s, which the walk
follows. -/
def XPcsAt (pcs : Array ℕ) (ρ : XName → E) : Prop :=
  ∀ s, Fast.xSlotRuns ρ s →
    pcs.getD (Fast.xPcIdx s (Fast.xSlotArm ρ s)) 0 = Located.pcAt fn_idx% «main_loop2» (xPathB s (Fast.xSlotArm ρ s)) ∧
      Located.PathOkL (coreOf fn_idx% «main_loop2»).body (xPathB s (Fast.xSlotArm ρ s)) = true

theorem xSeg_at : ∀ t, t < xSeg.length → (coreOf fn_idx% «main_loop2»).body[8 + t]? = xSeg[t]? := by
  intro t ht
  have h8 : xPP = 8 := xPP_eq.1
  have he : xSeg = (((coreOf fn_idx% «main_loop2»).body).drop 8).take (xEndPos - xPP) := by
    rw [← h8]; rfl
  rw [he] at ht ⊢
  rw [List.getElem?_take_of_lt (by simp only [List.length_take] at ht; omega), List.getElem?_drop]

/-- **leanXMSS's rows run**, at a valuation of `main_loop2` whose `xSeg` holds, whose `KECCAK`s ran
at the frame `fp` holding its words. -/
theorem x_rows_ran {κ : ℕ} {L : MemoryImage κ} {R : KeccakRows} (T : KeccakTable guestProgram L R)
    {C : CallRel} {rd : Reader} {σ : Val} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ (xSeg ++ rest) next kret) {fp : K} {pcs : Array ℕ}
    (hran : RanAt guestProgram L fn_idx% «main_loop2» σ fp) (hfr : FrameAt L fn_idx% «main_loop2» σ fp)
    (hpcs : XPcsAt pcs (xMap.rho σ)) :
    Fast.XRowsRun (KeccakTable.tableReader guestProgram L R) (xMap.rho σ) R fp pcs := by
  refine Fast.xRowsRun_of_ran T fun s hs => ?_
  obtain ⟨st, hst, hk⟩ := x_slot_atom hb s hs
  obtain ⟨hpc, hpok⟩ := hpcs s hs
  rw [hpc]
  exact slot_ran xSeg_at hran hfr hst hk (x_slot_shape hs) rfl hpok

/-! ## leanSPHINCS -/

/-- A slot's path in `main_loop3`'s body, at arm `k`: a FORS value's, a top sibling's. -/
noncomputable def spPathB : SpSlot → ℕ → Located.AtomPath
  | .forsSecret ch, k => ⟨9 + (sphPathAt (2 * ch + 0) 0 k).1, (sphPathAt (2 * ch + 0) 0 k).2.1,
      (sphPathAt (2 * ch + 0) 0 k).2.2⟩
  | .forsSib ch z, k =>
    let p := if z < spHalf then sphPathAt (2 * ch + 0) (z + 1) k else sphPathAt (2 * ch + 1) (z - spHalf) k
    ⟨9 + p.1, p.2.1, p.2.2⟩
  | .sib _ z, k =>
    let t := nthPos stmtKey sphSeg (3 + 2 * spTrees + 8)
    ⟨9 + t, k, nthPos stmtKey (armOf sphSeg t k) (z - 8)⟩
  | _, _ => ⟨0, 0, 0⟩

/-- A slot's path in `sp_layer`'s body, at arm `k`: the counter's, a chain's first row's, a node's. -/
noncomputable def slPathB : SpSlot → ℕ → Located.AtomPath
  | .ctr _, _ => ⟨nthPos stmtKey Fn.«sp_layer».core.body 0, 0, 0⟩
  | .chain _ i, k =>
    let t := nthPos stmtKey Fn.«sp_layer».core.body (1 + i / 4)
    ⟨t, k, nthPos stmtKey (armOf Fn.«sp_layer».core.body t k) (xChainN k (i % 4))⟩
  | .sib _ z, k =>
    let t := nthPos stmtKey Fn.«sp_layer».core.body 29
    ⟨t, k, nthPos stmtKey (armOf Fn.«sp_layer».core.body t k) z⟩
  | _, _ => ⟨0, 0, 0⟩

/-- The position of slot `s` at arm `k` is its path's `KECCAK` in `f`, which the walk follows. -/
def PcAt (pcs : Array ℕ) (f : FnId) (path : SpSlot → ℕ → Located.AtomPath) (s : SpSlot) (k : ℕ) : Prop :=
  pcs.getD (Fast.spPcIdx s k) 0 = Located.pcAt f (path s k) ∧
    Located.PathOkL (coreOf f).body (path s k) = true

/-- **The decoder's positions at leanSPHINCS's slots** are their paths' `KECCAK`s, which the walk
follows: `main_loop3`'s and the layers' `sp_layer`'s, at the slots' arms. -/
def SpPcsAt (pcs : Array ℕ) (ρ : SphName → E) (ρl : ℕ → XName → E) : Prop :=
  (∀ ch < spTrees, PcAt pcs fn_idx% «main_loop3» spPathB (.forsSecret ch) (spFw ρ (2 * ch)) ∧
    ∀ z < spHeight, PcAt pcs fn_idx% «main_loop3» spPathB (.forsSib ch z) (Fast.spSibArm ρ ch z)) ∧
  (∀ l < Sphincs.layerCount, PcAt pcs fn_idx% «sp_layer» slPathB (.ctr l) 0 ∧
    (∀ i < Sphincs.chainCount, xDigit (ρl l) i ≠ 3 →
      PcAt pcs fn_idx% «sp_layer» slPathB (.chain l i) (xArm (ρl l) (i / 4))) ∧
    ∀ z < 8, PcAt pcs fn_idx% «sp_layer» slPathB (.sib l z) (xWin (ρl l) 0)) ∧
  ∀ z < 2, PcAt pcs fn_idx% «main_loop3» spPathB (.sib 2 (8 + z)) (spTopH ρ)

theorem sphSeg_at : ∀ t, t < sphSeg.length → (coreOf fn_idx% «main_loop3»).body[9 + t]? = sphSeg[t]? := by
  intro t ht
  have h9 : sphPP = 9 := sphPP_eq.1
  have he : sphSeg = (((coreOf fn_idx% «main_loop3»).body).drop 9).take (sphEndPos - sphPP) := by
    rw [← h9]; rfl
  rw [he] at ht ⊢
  rw [List.getElem?_take_of_lt (by simp only [List.length_take] at ht; omega), List.getElem?_drop]

theorem sl_at : ∀ t, t < Fn.«sp_layer».core.body.length →
    (coreOf fn_idx% «sp_layer»).body[0 + t]? = Fn.«sp_layer».core.body[t]? := by
  intro t _
  rw [Nat.zero_add]
  rfl

/-- **leanSPHINCS's rows run**, at a valuation `σ` of `main_loop3` whose `sphSeg` holds and the
valuations `τ l` of its layers' `sp_layer` calls, whose bodies hold, each one's `KECCAK`s run at
its frame holding its words. -/
theorem sp_rows_ran {κ : ℕ} {L : MemoryImage κ} {R : KeccakRows} (T : KeccakTable guestProgram L R)
    {C : CallRel} {rd : Reader} {σ : Val} {rest : List Stmt} {next : Prop} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) {fp : K}
    (hran : RanAt guestProgram L fn_idx% «main_loop3» σ fp) (hfr : FrameAt L fn_idx% «main_loop3» σ fp)
    {τ : ℕ → Val} {fpl : ℕ → K} {Cl : CallRel} {rdl : Reader} {kl : ℕ → List E → Prop}
    (hbl : ∀ l < Sphincs.layerCount, Stmt.HoldsList Cl rdl (τ l) Fn.«sp_layer».core.body False (kl l))
    (hranl : ∀ l < Sphincs.layerCount, RanAt guestProgram L fn_idx% «sp_layer» (τ l) (fpl l))
    (hfrl : ∀ l < Sphincs.layerCount, FrameAt L fn_idx% «sp_layer» (τ l) (fpl l)) {pcs : Array ℕ}
    (hpcs : SpPcsAt pcs (sphMap.rho σ) (fun l => slMap.rho (τ l))) :
    Fast.SpRowsRun (KeccakTable.tableReader guestProgram L R) (sphMap.rho σ) (fun l => slMap.rho (τ l)) R fp fpl
      pcs := by
  obtain ⟨hpf, hpl, hpt⟩ := hpcs
  refine Fast.spRowsRun_of_ran T (fun ch hch => ⟨?_, fun z hz => ?_⟩) (fun l hl => ⟨?_, fun i hi h3 => ?_,
    fun z hz => ?_⟩) (fun z hz => ?_)
  · obtain ⟨hpc, hpok⟩ := (hpf ch hch).1
    rw [hpc]
    obtain ⟨st, hst, hk⟩ := sph_secret_atom hb hch
    refine slot_ran sphSeg_at hran hfr hst hk ?_ rfl hpok
    have := cmdShape_spForsLow ch (spFw (sphMap.rho σ) (2 * ch)) (n := 0) (Nat.zero_le _) (.eq (nc 0) (nc 0))
    rwa [getD_zero_eq_headD] at this
  · obtain ⟨hpc, hpok⟩ := (hpf ch hch).2 z hz
    rw [hpc]
    obtain ⟨st, hst, hk⟩ := sph_sib_atom hb hch hz
    have hH : spHeight = 2 * spHalf := rfl
    refine slot_ran sphSeg_at hran hfr hst hk ?_ (by simp only [spPathB]; split_ifs <;> rfl) hpok
    unfold spForsSibCmd
    split_ifs
    · exact cmdShape_spForsLow _ _ (by omega) _
    · exact cmdShape_spForsHigh _ _ (by omega) _
  · obtain ⟨hpc, hpok⟩ := (hpl l hl).1
    rw [hpc]
    obtain ⟨st, hst, hk⟩ := sl_ctr_atom (hbl l hl)
    exact slot_ran sl_at (hranl l hl) (hfrl l hl) hst hk cmdShape_spEnc
      (by simp only [slPathB, Nat.zero_add]) hpok
  · obtain ⟨hpc, hpok⟩ := (hpl l hl).2.1 i hi h3
    rw [hpc]
    obtain ⟨st, hst, hk⟩ := sl_chain_atom (hbl l hl) hi h3
    exact slot_ran sl_at (hranl l hl) (hfrl l hl) hst hk (x_slot_shape (s := .chain i) ⟨hi, h3⟩)
      (by simp only [slPathB, Nat.zero_add]) hpok
  · obtain ⟨hpc, hpok⟩ := (hpl l hl).2.2 z hz
    rw [hpc]
    obtain ⟨st, hst, hk⟩ := sl_sib_atom (hbl l hl) hz
    exact slot_ran sl_at (hranl l hl) (hfrl l hl) hst hk (cmdShape_spNode _ _)
      (by simp only [slPathB, Nat.zero_add]) hpok
  · obtain ⟨hpc, hpok⟩ := hpt z hz
    rw [hpc]
    obtain ⟨st, hst, hk⟩ := sph_top_atom hb hz
    exact slot_ran sphSeg_at hran hfr hst hk (cmdShape_spTopArm _ hz _)
      (by simp only [spPathB, Nat.add_sub_cancel_left]) hpok

/-! ## The positions at every slot and arm -/

/-- A slot that runs at arm `k`: the randomizer at `0`, a chain below its top digit, a node. -/
def xSlotAt : XSlot → ℕ → Prop
  | .rand, k => k = 0
  | .chain i, k => i < 72 ∧ byteDigit k (i % 4) ≠ 3
  | .sib z, _ => z < 32

/-- **leanXMSS's positions at every slot and arm.** -/
def XPcsAll (pcs : Array ℕ) : Prop :=
  ∀ s k, k < 256 → xSlotAt s k →
    pcs.getD (Fast.xPcIdx s k) 0 = Located.pcAt fn_idx% «main_loop2» (xPathB s k) ∧
      Located.PathOkL (coreOf fn_idx% «main_loop2»).body (xPathB s k) = true

theorem xPcsAt_of {pcs : Array ℕ} (h : XPcsAll pcs) (ρ : XName → E) : XPcsAt pcs ρ := by
  intro s hs
  cases s with
  | rand => exact h .rand 0 (by omega) rfl
  | chain i => exact h (.chain i) _ (logG_lt _ (by omega)) hs
  | sib z => exact h (.sib z) _ (logG_lt _ (by omega)) hs

/-- **leanSPHINCS's positions at every slot and arm.** -/
def SpPcsAll (pcs : Array ℕ) : Prop :=
  (∀ ch < spTrees, ∀ k < spArms, PcAt pcs fn_idx% «main_loop3» spPathB (.forsSecret ch) k ∧
    ∀ z < spHeight, PcAt pcs fn_idx% «main_loop3» spPathB (.forsSib ch z) k) ∧
  (∀ l < Sphincs.layerCount, PcAt pcs fn_idx% «sp_layer» slPathB (.ctr l) 0 ∧
    (∀ i < Sphincs.chainCount, ∀ k < 256, byteDigit k (i % 4) ≠ 3 →
      PcAt pcs fn_idx% «sp_layer» slPathB (.chain l i) k) ∧
    ∀ z < 8, ∀ k < 256, PcAt pcs fn_idx% «sp_layer» slPathB (.sib l z) k) ∧
  ∀ z < 2, ∀ k < 256, PcAt pcs fn_idx% «main_loop3» spPathB (.sib 2 (8 + z)) k

theorem spPcsAt_of {pcs : Array ℕ} (h : SpPcsAll pcs) (ρ : SphName → E) (ρl : ℕ → XName → E) :
    SpPcsAt pcs ρ ρl := by
  obtain ⟨hf, hl, ht⟩ := h
  refine ⟨fun ch hch => ⟨(hf ch hch _ (logG_lt _ (by decide))).1, fun z hz => ?_⟩, fun l hl' =>
    ⟨(hl l hl').1, fun i hi h3 => (hl l hl').2.1 i hi _ (logG_lt _ (by omega)) h3,
      fun z hz => (hl l hl').2.2 z hz _ (logG_lt _ (by omega))⟩, fun z hz => ht z hz _ (logG_lt _ (by omega))⟩
  unfold Fast.spSibArm
  split_ifs
  · exact (hf ch hch _ (logG_lt _ (by decide))).2 z hz
  · exact (hf ch hch _ (logG_lt _ (by decide))).2 z hz

end
end LeanVM.Guest.B1.Sig
