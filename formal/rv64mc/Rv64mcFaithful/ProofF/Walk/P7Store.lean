/-
  Rv64mcFaithful.ProofF.Walk.P7Store

  **The values' loop's store** (labels 662 to 673): from `C7` at value `j`, the claim
  `{ column: base + j, point, value }` stored at the claims' slot `|claims|`, the counters stepped; to the next
  value's clone (`S674` at `j + 1`) or, past the table's last value, to the next table (`T632`) (`seg662`).

  ## Main definitions

  * `st7`: the claim's six stores

  ## Main results

  * `C7.store7`: the state after the stores, `seg662`
  * `gcb_eq7`, `gcb_le7`, `capIn_ge7`, `rowIn7`, `Fix7.bC7`, `ofNat_succ7`, `ocTables_eq7`
-/

import Rv64mcFaithful.ProofF.Walk.P7Tail
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mcFaithful.ProofF.Walk.Obligations.CutCharges

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Bus.TableSumcheck (RowsAtH)
open LeanVM.Parameters
open LeanVM.Protocol.Verifier (ColumnClaim)

variable {V : Ent} {L : Link} {need : Nat}

/-- `globalColumnBasesRust`'s values. -/
theorem gcb_eq7 : Model.globalColumnBasesRust = [5, 18, 31, 38, 52, 66] := by decide +kernel

/-- `globalColumnBasesRust`'s values are at most `66`. -/
theorem gcb_le7 (t : Nat) : Model.globalColumnBasesRust.getD t 0 ≤ 66 := by
  rw [gcb_eq7]; rcases t with _ | _ | _ | _ | _ | _ | t <;> simp

/-- The claims' capacity inside table `t` holds its values. -/
theorem capIn_ge7 (v : Cut.V) (t : Nat) : Cut.lenT v.bus (v.evs.take t) + nv v t ≤ Cut.capIn v t := by
  unfold Cut.capIn nv; dsimp only; split <;> omega

/-- A word of row `t` of the rows' `Vec` at `a` lies in its buffer's block. -/
theorem rowIn7 {M : MachineState} {a : Word} {rows : List (List E × List E)} {bs : List Hole} {t o : Nat}
    (h : RowsAtH M a rows bs) (ht : t < rows.length) (ho : o < 48) :
    InBlocks bs (M.getMem (a + 8#64) + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o) := by
  obtain ⟨c, ptr, buf, ebs, -, hp, -, hle, -, hpl, hbuf, -, -, rfl⟩ := h
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.VecEVecE.byteSize] at hp hpl hbuf
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hp]
  have e : (ptr + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o).toNat = ptr.toNat + 48 * t + o := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  obtain ⟨b, hb, hm⟩ := Cut.buf_in hbuf (by omega) (by rw [e]; omega) (by rw [e]; omega)
  exact ⟨b, List.mem_append_left _ hb, hm⟩

/-- `Fix7` does not read the claims' blocks. -/
theorem Fix7.bC7 {v : Cut.V} {k : Cut.Bk} {r : Reg → Word} {M : MachineState} {x : List Hole}
    (h : Fix7 V v k r M) : Fix7 V v { k with bC := x } r M :=
  let ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c, d, e, f⟩ := h
  ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c, d, e, f⟩

/-- A word's successor as the successor of its value. -/
theorem ofNat_succ7 (x : Nat) : BitVec.ofNat 64 x + 1#64 = BitVec.ofNat 64 (x + 1) := (BitVec.ofNat_add x 1).symm

/-- **Value `j`'s claim stored** at slot `lenT + j` of the claims' buffer (labels 662 to 667). -/
def st7 (V : Ent) (v : Cut.V) (t j : Nat) (r : Reg → Word) (M : MachineState) : MachineState :=
  claimStores M (M.getMem (Cut.sl V.R0 0x330) + BitVec.ofNat 64 (48 * (Cut.lenT v.bus (v.evs.take t) + j)))
    (BitVec.ofNat 64 (v.evs.getD t ([], [])).1.length) (r .x22)
    (BitVec.ofNat 64 (Model.globalColumnBasesRust.getD t 0 + j)) (r .x20) (r .x23)

/-- `C7`'s charge is the next value's clone's. -/
theorem ocTables_eq7 (v : Cut.V) (t j : Nat) : Cut.ocTables v.bus v.evs t (j + 1) = oc7 v t (j + 1) := by
  simp only [Cut.ocTables, oc7, nv, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_zero]
  omega

/-- **The state after value `j`'s claim's stores**: `Fix7`, the frame and the row's values' pointer kept, the
claims' buffer one claim longer owning the clone's blocks, the heap. -/
theorem C7.store7 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t j : Nat} {bN lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hC : V.on Cut.C7 lv r M v k t j bN) {r' : Reg → Word} (h2 : r' .x2 = V.sp) :
    (V.env.alloc.bottom ≤ (M.getMem (Cut.sl V.R0 0x330)).toNat + 48 * (Cut.lenT v.bus (v.evs.take t) + j) ∧
      (M.getMem (Cut.sl V.R0 0x330)).toNat + 48 * (Cut.lenT v.bus (v.evs.take t) + j) + 48 ≤ V.env.alloc.top ∧
      (M.getMem (Cut.sl V.R0 0x330)).toNat % 8 = 0) ∧
    Fix7 V v k r' (st7 V v t j r M) ∧
      (∀ o, o < 0x620 →
        (st7 V v t j r M).getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o)) ∧
      (st7 V v t j r M).getMem (r .x21 + 32#64) = M.getMem (r .x21 + 32#64) ∧
      Cut.ClaimBuf (st7 V v t j r M) (M.getMem (Cut.sl V.R0 0x330)) (Cut.capIn v t)
        (v.bus.claims ++ Model.tableClaimsRust (v.evs.take t) ++ Cut.rowClaims v t (j + 1)) (k.bC ++ bN) ∧
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv (st7 V v t j r M) (k.toM ++ (k.bC ++ bN)) 8
        (Cut.ocTables v.bus v.evs t (j + 1)) := by
  obtain ⟨hmd, hroot, hrun, ⟨ht, -, h21, hj⟩, hbas, hood, ⟨hcb, -⟩, ⟨-, -, -, -, -, hlimb⟩,
    ⟨-, hel, hbuf, -⟩, htr, hheap⟩ := hC
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hfrn := hO.frn
  have hfr := hmd.fr
  have hev6 := hrun.evsLen
  have hslo := V.env.staticLo.isLt
  obtain ⟨P, hP⟩ : ∃ P, M.getMem (Cut.sl V.R0 0x330) = P := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, Cut.lenT v.bus (v.evs.take t) + j = n := ⟨_, rfl⟩
  unfold st7
  rw [hP, hn]
  rw [hP] at hcb
  have hlen : (v.bus.claims ++ Model.tableClaimsRust (v.evs.take t) ++ Cut.rowClaims v t j).length = n := by
    rw [List.length_append, Cut.claims_length7 v (by omega) t, Cut.rowClaims_length7 v hj.le, hn]
  have hge := capIn_ge7 v t
  unfold nv at hge
  obtain ⟨buf, ebs, hle, hc64, hpl, hbf, -, -, hbs⟩ := id hcb
  simp only [GenF.Layouts.ColumnClaim.byteSize] at hpl hbf
  rcases hbf with ⟨h0, -⟩ | ⟨-, bb, rfl, hba, hbsz⟩
  · omega
  have hal := le_alignSize (48 * Cut.capIn v t)
  have hbbC : bb ∈ k.bC := by rw [hbs]; simp
  have hown : ∀ b ∈ k.bC, b ∈ k.toM ++ k.bC ++ bN := fun b hb =>
    List.mem_append_left _ (List.mem_append_right _ hb)
  obtain ⟨hbl, hbI⟩ := hheap.fresh bb (hown bb hbbC)
  unfold InHeapB at hbI
  have ea : (P + BitVec.ofNat 64 (48 * n)).toNat = P.toNat + 48 * n := toNat_add_ofNat (by omega)
  have hslot : ∀ y : Word, P.toNat + 48 * n ≤ y.toNat ∧ y.toNat < P.toNat + 48 * n + 48 → bb.Mem y.toNat :=
    fun y hy => by simp only [Hole.Mem, Hole.stop]; omega
  set M1 := claimStores M (P + BitVec.ofNat 64 (48 * n)) (BitVec.ofNat 64 (v.evs.getD t ([], [])).1.length) (r .x22)
    (BitVec.ofNat 64 (Model.globalColumnBasesRust.getD t 0 + j)) (r .x20) (r .x23) with hM1
  have hfr0 : FrameW (fun y => P.toNat + 48 * n ≤ y.toNat ∧ y.toNat < P.toNat + 48 * n + 48) M M1 := by
    have := claimStores_frame (M := M) (n := BitVec.ofNat 64 (v.evs.getD t ([], [])).1.length) (q := r .x22)
      (c := BitVec.ofNat 64 (Model.globalColumnBasesRust.getD t 0 + j)) (v0 := r .x20) (v1 := r .x23)
      (show (P + BitVec.ofNat 64 (48 * n)).toNat + 48 ≤ 2 ^ 64 by omega)
    rwa [ea] at this
  have hlvown : ∀ b ∈ k.toM ++ k.bC ++ bN, b ∈ lv := fun b hb => heapAt_mem7 hheap hb
  have hnd := hheap.nodup
  have hD := heapAt_disj7 hheap
  have hbbl := hlvown bb (hown bb hbbC)
  have hnotM : ∀ b ∈ k.toM, ∀ x, b.Mem x → ¬ bb.Mem x := fun b hb x h1 h3 => by
    have e := hD b (hlvown b (List.mem_append_left _ (List.mem_append_left _ hb))) bb hbbl x h1 h3
    subst e
    exact (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 _ hb _ hbbC rfl
  have hnotL : ∀ b ∈ V.live, ∀ x, b.Mem x → ¬ bb.Mem x := fun b hb x h1 h3 => by
    have e := hD b (hheap.perm.symm.subset (List.mem_append_right _ hb)) bb hbbl x h1 h3
    subst e
    exact hbl hb
  have hfw : FrameW (WS V (k.toM ++ V.live) (O7 V.sp)) M M1 := fun y hy => hfr0 y fun hs =>
    hy (.inr (.inr (.inr ⟨by omega, by omega, by
      rintro ⟨b, hb, -, hm⟩
      rcases List.mem_append.1 hb with hb | hb
      · exact hnotM b hb _ hm (hslot y hs)
      · exact hnotL b hb _ hm (hslot y hs)⟩)))
  have hst : V.env.Static M1 := V.env.static_frameW hfr.static hfr0 fun a ha => .inl (by omega)
  have hcd : M1.code = M.code := by simp only [hM1, claimStores, MachineState.code_setMem]
  refine ⟨⟨by omega, by omega, by omega⟩, hO.fix7_keep ⟨hmd, hroot, hrun, hbas, hood, htr⟩ hheap
    (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)) hfw (fun b hb => hb) h2 hst hcd,
    fun o ho => ?_, ?_, ?_, ?_⟩
  · refine claimStores_keep (by omega) ?_
    rw [hO.sl_toNat ho, ea]; omega
  · obtain ⟨b, hb, hm⟩ := rowIn7 (o := 32) hmd.evs.1 (t := t) (by omega) (by omega)
    rw [show Cut.sl V.R0 0x310 + 8#64 = Cut.sl V.R0 0x318 by simp [Cut.sl, BitVec.add_assoc]] at hm
    rw [h21]
    refine claimStores_keep (by omega) fun hs => hnotM b (by simp [hb]) _ hm (hslot _ ?_)
    rw [ea] at hs; exact hs
  · have hDC : ∀ b ∈ k.bC, ∀ b' ∈ k.bC, ∀ x : Nat, b.Mem x → b'.Mem x → b = b' := fun b hb b' hb' =>
      hD b (hlvown b (hown b hb)) b' (hlvown b' (hown b' hb'))
    have hndC : k.bC.Nodup := (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.1
    have hb66 := gcb_le7 t
    have hcl : ColumnClaimAtH M1 (P + BitVec.ofNat 64 (48 * n))
        ⟨Model.globalColumnBasesRust.getD t 0 + j, (v.evs.getD t ([], [])).1,
          (v.evs.getD t ([], [])).2.getD j 0⟩ bN := by
      have hq : (r .x22).toNat + 16 * (v.evs.getD t ([], [])).1.length < 2 ^ 64 ∧
          (v.evs.getD t ([], [])).1.length < 2 ^ 60 ∧ ((v.evs.getD t ([], [])).1.length = 0 ∨
            (r .x22).toNat + 16 * (v.evs.getD t ([], [])).1.length ≤ (P + BitVec.ofNat 64 (48 * n)).toNat ∨
            (P + BitVec.ofNat 64 (48 * n)).toNat + 48 ≤ (r .x22).toNat) := by
        rcases hbuf with ⟨h0, -⟩ | ⟨h0, bq, hbq, hqa, hqs⟩
        · have := (r .x22).isLt; omega
        have hqo : bq ∈ k.toM ++ k.bC ++ bN := List.mem_append_right _ (by rw [hbq]; exact List.mem_singleton_self _)
        obtain ⟨-, hqI⟩ := hheap.fresh bq hqo
        unfold InHeapB at hqI
        have hql := le_alignSize (16 * (v.evs.getD t ([], [])).1.length)
        have hne : bb ≠ bq := (List.nodup_append.1 hnd).2.2 _ (List.mem_append_right _ hbbC) _
          (by rw [hbq]; exact List.mem_singleton_self _)
        refine ⟨by omega, by omega, .inr ?_⟩
        rw [ea]
        by_contra hc
        refine hne (hD bb hbbl bq (hlvown bq hqo) (max bq.addr (P.toNat + 48 * n)) ?_ ?_)
        · simp only [Hole.Mem, Hole.stop]; omega
        · simp only [Hole.Mem, Hole.stop]; omega
      have hcl := claimAt_claimStores (M := M) (a := P + BitVec.ofNat 64 (48 * n)) (q := r .x22)
        (c := BitVec.ofNat 64 (Model.globalColumnBasesRust.getD t 0 + j)) (v0 := r .x20) (v1 := r .x23)
        (v := (v.evs.getD t ([], [])).2.getD j 0) (by omega) hq.2.1 hq.1 hbuf hq.2.2
        (fun i hi => by
          have := hel.2 i (by simpa using hi)
          simpa [GenF.Layouts.E.byteSize] using this) hlimb.symm
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hcl
    have hk : ∀ y : Word, ¬ (P.toNat + 48 * n ≤ y.toNat ∧ y.toNat < P.toNat + 48 * n + 48) →
        M1.getMem y = M.getMem y := fun y hy => hfr0 y hy
    rw [← hlen] at hk hcl
    have := hcb.push7 (by rw [hlen]; omega) hk hDC hndC hcl
    rwa [Cut.rowClaims_succ7 v hj, ← List.append_assoc]
  · have := heapAt_blk7 hheap hfr0 fun a ha => ⟨bb, hown bb hbbC, hslot a ha⟩
    rwa [List.append_assoc] at this

set_option rv_sym.heap true in
/-- **Labels 662 to 673**: value `j`'s claim stored, to `S674` at `j + 1` or to `T632`. -/
theorem seg662 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t j : Nat} {bN lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hC : V.on Cut.C7 lv r M v k t j bN)
    (k674 : j + 1 < nv v t → ∀ r' M', S674 V v { k with bC := k.bC ++ bN } t (j + 1) lv r' M' → At V 1348 r' M')
    (k632 : j + 1 = nv v t → ∀ r' M', T632 V v { k with bC := k.bC ++ bN } t lv r' M' → At V 1264 r' M') :
    At V 1324 r M := by
  have hC0 := hC
  obtain ⟨⟨hlo, hhi, hal⟩, -, hk, h32, hcb', hH⟩ := C7.store7 hO hC0 (r' := r) (hC.md.fr.sp.trans hO.sp_eq)
  obtain ⟨hmd, hroot, hrun, ⟨ht, hc0, h21, hj⟩, hbas, hood, ⟨hcb, hcap⟩, ⟨h24, h19, h18, h25, h9, hlimb⟩,
    ⟨h27, hel, hbuf, hnil⟩, htr, hheap⟩ := hC
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hmd.fr
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hev6 := hrun.evsLen
  have hge := capIn_ge7 v t
  have hb66 := gcb_le7 t
  obtain ⟨-, -, -, hc64, hpl, -⟩ := id hcb
  simp only [GenF.Layouts.ColumnClaim.byteSize] at hpl
  unfold nv at hge k674 k632
  have hslo := V.env.staticLo.isLt
  have hly := V.env.layout
  obtain ⟨a, ea⟩ : ∃ a,
      M.getMem (Cut.sl V.R0 816) + BitVec.ofNat 64 (48 * (Cut.lenT v.bus (v.evs.take t) + j)) = a := ⟨_, rfl⟩
  have eA : M.getMem (Cut.sl V.R0 816) + BitVec.ofNat 64 (48 * (Cut.lenT v.bus (List.take t v.evs) + j) + 24) =
      a + 24#64 := by rw [← ea, BitVec.ofNat_add, BitVec.add_assoc]
  -- the stores' slot in the heap, read by the executor's side goals
  have hat : a.toNat = (M.getMem (Cut.sl V.R0 816)).toNat + 48 * (Cut.lenT v.bus (v.evs.take t) + j) := by
    rw [← ea]; exact toNat_add_ofNat (by omega)
  have key : ∀ o, o + 8 ≤ 48 → o % 8 = 0 → inWindow (a + BitVec.ofNat 64 o) 8 = true ∧
      (a + BitVec.ofNat 64 o).toNat % 8 = 0 ∧
      ∀ m' : MachineState, m'.code = M.code → RiscvZkvm.Rv64.noCodeAt m' (a + BitVec.ofNat 64 o) 8 = true :=
    fun o ho h8 => by
      have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat (by omega)
      have hw : inWindow (a + BitVec.ofNat 64 o) 8 = true := hWs.heap (by omega) (by omega)
      exact ⟨hw, by omega, fun m' hc => (hWs.after hc).noCodeAt hw (by decide)⟩
  have hF : ∀ r' : Reg → Word, r' .x2 = V.sp → Fix7 V v { k with bC := k.bC ++ bN } r' (st7 V v t j r M) :=
    fun r' h => (C7.store7 hO hC0 h).2.1.bC7
  have hst7 : st7 V v t j r M = claimStores M a (BitVec.ofNat 64 (v.evs.getD t ([], [])).1.length) (r .x22)
      (BitVec.ofNat 64 (Model.globalColumnBasesRust.getD t 0 + j)) (r .x20) (r .x23) := by
    unfold st7; rw [ea]
  simp only [hst7, claimStores] at hk h32 hcb' hH hF
  have hlt : t < v.evs.length := by omega
  have hsl : ∀ o, o < 0x620 → ∀ M' : MachineState, (∀ o, o < 0x620 → M'.getMem (V.sp + BitVec.ofNat 64 o) =
      M.getMem (V.sp + BitVec.ofNat 64 o)) → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) :=
    fun o ho M' h => by rw [hO.sl_eq]; exact h o ho
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro h24 (And.intro h19 (And.intro h18 (And.intro h25 (And.intro h9 h27)))))
  rv_introT hR
  rv_symTH hp stop [1264, 1348]
  all_goals simp only [eA, BitVec.add_assoc, BitVec.reduceAdd]
  all_goals simp only [BitVec.add_zero]
  · have e : j + 1 = (v.evs.getD t ([], [])).2.length := by
      have : (v.evs.getD t ([], [])).2.length - j < 2 ^ 64 := by omega
      bv_omega
    obtain ⟨hcT, hlT⟩ := Cut.capT_succ7 v hlt
    simp only [nv] at hlT
    refine k632 e _ _ ⟨hF _ (Tactic.rf_get_x2 ..), ht, ⟨by rw [hsl _ (by decide) _ hk]; exact hc0,
      (Tactic.rf_get_x21 ..).trans (by rw [hsl _ (by decide) _ hk]; exact h21)⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hsl _ (by decide) _ hk, hcT, Cut.tableClaims_succ7 v ht hlt, ← List.append_assoc]
      unfold nv; rw [← e]; exact hcb'
    · rw [hsl _ (by decide) _ hk, hcT]; exact hcap
    · refine (Tactic.rf_get_x24 ..).trans ?_
      rw [hlT, ← e, ← Nat.add_assoc]; exact ofNat_succ7 _
    · rw [← Cut.ocTables_next v.bus v.evs t (by omega), ← e]; exact hH
  · have e : j + 1 < (v.evs.getD t ([], [])).2.length := by
      have : (v.evs.getD t ([], [])).2.length - j < 2 ^ 64 := by omega
      bv_omega
    refine k674 e _ _ ⟨hF _ (Tactic.rf_get_x2 ..), ⟨ht, by rw [hsl _ (by decide) _ hk]; exact hc0,
      (Tactic.rf_get_x21 ..).trans (by rw [hsl _ (by decide) _ hk]; exact h21), e⟩,
      ⟨by rw [hsl _ (by decide) _ hk]; exact hcb', by rw [hsl _ (by decide) _ hk]; exact hcap⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine (Tactic.rf_get_x24 ..).trans ?_
      rw [← Nat.add_assoc]; exact ofNat_succ7 _
    · refine (Tactic.rf_get_x19 ..).trans ?_
      rw [hsl _ (by decide) _ hk, ← ea, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 48 * (Cut.lenT v.bus (List.take t v.evs) + j) + 72 =
          48 * (Cut.lenT v.bus (List.take t v.evs) + (j + 1)) + 24 by omega]
    · refine (Tactic.rf_get_x18 ..).trans ?_
      rw [← Nat.add_assoc]; exact ofNat_succ7 _
    · refine (Tactic.rf_get_x25 ..).trans ?_
      unfold nv
      have : (v.evs.getD t ([], [])).2.length < 2 ^ 64 := by omega
      bv_omega
    · refine (Tactic.rf_get_x9 ..).trans ?_
      simp only [Tactic.rf_get_x21]
      rw [h32, ← BitVec.ofNat_add, show 16 * j + 8 + 16 = 16 * (j + 1) + 8 by omega]
    · rw [← ocTables_eq7]; exact hH

end Rv64mc.ProofF.Walk

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gcb_eq7' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.gcb_eq7

/-- info: 'Rv64mc.ProofF.Walk.gcb_le7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.gcb_le7

/-- info: 'Rv64mc.ProofF.Walk.capIn_ge7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.capIn_ge7

/-- info: 'Rv64mc.ProofF.Walk.rowIn7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.rowIn7

/-- info: 'Rv64mc.ProofF.Walk.Fix7.bC7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Fix7.bC7

/-- info: 'Rv64mc.ProofF.Walk.ofNat_succ7' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ofNat_succ7

/-- info: 'Rv64mc.ProofF.Walk.ocTables_eq7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ocTables_eq7

/-- info: 'Rv64mc.ProofF.Walk.C7.store7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.C7.store7

/-- info: 'Rv64mc.ProofF.Walk.seg662' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg662
