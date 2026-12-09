/-
  LeanVM.Guest.B1.VerifySub.SubKOKids

  `verify_sub`'s `verify_bus_gkr`, `verify_shift` and `verify_keccak` callees at the deployed frame sizes, decorated at
  their states.
-/

module

public import LeanVM.Guest.B1.VerifySub.SubKO
public import LeanVM.Guest.B1.Shift.ShiftKSpecC
public import LeanVM.Guest.B1.KeccakGkr.VkKS
public import LeanVM.Guest.B1.Gkr.VbgKSC
public import LeanVM.Guest.B1.VerifySub.H.ShiftKids
public import LeanVM.Guest.Count.VsWordsOs
import LeanVM.Guest.B1.Shift.RunShape
import LeanVM.Guest.B1.Shift.Layout
import LeanVM.Guest.B1.Shift.ShiftKSpecL
import LeanVM.Guest.B1.Shift.RunShape

/-!
# `verify_bus_gkr`, `verify_shift` and `verify_keccak` in `verify_sub`, decorated

`ChildSegs.vbg_kidK`, `vsKidK_vbg_fs`: `verify_bus_gkr` on the honest child by trees exact and `KSlot` from the bus
challenges' end (`S.s3`) to the tables' start (`S.H.S`) (`verify_bus_gkr_completeAtTBKSO`, its spec states moved to
its token accesses by `Tree.KSpecOnIO.toAccs`).

`vsh_st`: an accepting shift run ends at the sponge after its rounds (`vshSt`), its last word waiting.
`ChildSegs.vsh_kidKP`: `verify_shift` on the honest child by trees exact and `KSlot` from the tables' end (`S.H.S'`)
to the shift's (`S.sSh`), reading in its words or off its token cells (`verify_shift_completeAtBEKS_tr`);
`ChildSegs.vsh_kidK`, `vsKidK_vsh_fs`: without the reads. `ChildSegs.vk_kidK`,
`vsKidK_vk_fs`: `verify_keccak` from there to the third chain's start (`verify_keccak_completeAtBKT_fs`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-- **An accepting shift run ends at the sponge after its rounds**, its last word waiting. -/
theorem vsh_st {S : KeccakState} {tau out input prev xs point : List E} {oc ic : List E × E} {s' : Fs}
    (h : RunsTo (verifyShift tau out input prev) ⟨S, []⟩ xs (point, oc, ic) s') :
    s'.state = vshSt S xs out input prev tau.length := by
  obtain ⟨ms, I, hml, rfl, -, -, -, rfl⟩ := vsh_inv h
  have hMs : vshMs (ms.flatMap (fun m ↦ [m.1, m.2]) ++ [I]) tau.length = ms := by
    rw [vshMs_flat ms [I] (n := tau.length) (by omega), List.take_of_length_le (by omega)]
  have hsw : (vshSw S).pend = [] := by
    rw [vshSw, show shiftWordBits = 6 + 1 from by decide]; exact LeanVM.Guest.B1.squeezeN_pend 6 _
  have hp := LeanVM.Guest.B1.plainRun_pend ms (vshClaimOf (vshRs S) out input prev) (vshSw S) hsw
  rw [vshSt, vshRun, hMs]
  simp [Fs.absorb, hp, rateScalars]

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

variable {cert : FnId → V → ℕ}

/-- **`verify_shift` on the honest child at `B2C.fs`, exact, decorated, reading in its words or off its token
cells** from the tables' end to the shift's. -/
theorem vsh_kidKP (hbl : bytecode.length = 2 ^ 23) (κ : ℕ) (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots)
    (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR LeanVM.Guest.B2C.fs cert κ fn_idx% «verify_shift» ((S.kids bs sqE tk Q).getD 10 noKid pv).Lin
      ((S.kids bs sqE tk Q).getD 10 noKid pv).args ((S.kids bs sqE tk Q).getD 10 noKid pv).Out
      (fun rd t => (t.Every (ExactAt coreProgram rd) ∧ KSlot (S.vsIO.getD 10 fun _ _ => True) t) ∧
        t.PlainIn coreProgram EndExec.guestTk (Main.RegionL ((S.kids bs sqE tk Q).getD 10 noKid pv).Lin) ∧ True)
      3069 := by
  obtain ⟨h9, h24⟩ := S.shift_tau_bounds hbl
  have hcl := S.shiftIn_point_length hbl
  have hst := vsh_st (S.runSh' hbl)
  rw [List.length_take, hcl, Nat.min_self] at hst
  have h := verify_shift_completeAtBEKS_tr (cert := cert) (curE := S.cSh bs) (chiE := vb bs 9) (wdE := S.cL bs)
    (rhoE := vb bs 14) (owE := vb bs 15) (tbE := sqE + winTabAt) κ (fun _ => tk 3) (τ := S.τ) (by omega)
    (by omega) (by omega) (by simp [shiftIn]) (by simp [shiftIn]) (by simp [shiftIn]) (S.runSh' hbl)
    ((vtRes pv).getD 0 0)
  rw [List.take_of_length_le (by omega), ← ofK_addr_mul_gen_pow] at h
  exact h.mono le_rfl fun _ _ ht => ⟨⟨ht.1, ht.2.1.mono (fun _ h => h)
    fun _ _ hio => ⟨hio.1, hio.2.trans hst⟩, tokCover_of_tokOwn ht.2.2.1⟩, ht.2.2.2, trivial⟩

/-- **`verify_shift` on the honest child at `B2C.fs`, exact and decorated** from the tables' end to the shift's. -/
theorem vsh_kidK (hbl : bytecode.length = 2 ^ 23) (κ : ℕ) (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots)
    (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR LeanVM.Guest.B2C.fs cert κ fn_idx% «verify_shift» ((S.kids bs sqE tk Q).getD 10 noKid pv).Lin
      ((S.kids bs sqE tk Q).getD 10 noKid pv).args ((S.kids bs sqE tk Q).getD 10 noKid pv).Out
      (fun rd t => t.Every (ExactAt coreProgram rd) ∧ KSlot (S.vsIO.getD 10 fun _ _ => True) t) 3069 :=
  (S.vsh_kidKP hbl κ bs sqE tk Q pv).mono le_rfl fun _ _ ht => ht.1

/-- **`verify_bus_gkr` on the honest child, exact and decorated** from the bus challenges' end to the tables'
start. -/
theorem vbg_kidK (hbl : bytecode.length = 2 ^ 23) {fs : FnId → ℕ} {κ : ℕ} (hκ : 6 ≤ κ) (W : VsWordsOs fs)
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots) (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_bus_gkr» ((S.kids bs sqE tk Q).getD 8 noKid pv).Lin
      ((S.kids bs sqE tk Q).getD 8 noKid pv).args ((S.kids bs sqE tk Q).getD 8 noKid pv).Out
      (fun rd t => t.Every (ExactAt coreProgram rd) ∧ KSlot (S.vsIO.getD 8 fun _ _ => True) t)
      (Tables.vbgMax fs W.vbg) := by
  have hd := S.d_bounds hbl
  have hrun : RunsTo (Tables.gkrPhase S.d) ⟨S.s3.state, []⟩ S.xsG S.rG S.s4 := by
    rw [← fs_eta (S.s3_pend hbl)]; exact S.runG
  exact (Tables.verify_bus_gkr_completeAtTBKSO (by omega) (by omega) hκ hrun (tk 1) (ptr sqE * gen ^ winTabAt)
    (ptr (vb bs 1)) (cG bs) (vb bs 5) (fun _ ↦ tk 2) (fun _ ↦ 0) W.vbg.hL W.vbg.h8).monoV
    (Tables.vbgBound_le_vbgMax W.vbg (by have : guest_const% COUNT_BITS = 33 := rfl; omega))
    fun _ _ _ hv ht => ⟨ht.1, LeanVM.Guest.B1.Tree.KSpecOnIO.toAccs hv ht.2.1, tokCover_of_tokOwn ht.2.2⟩

/-- **`verify_keccak` on the honest child, exact and decorated** from the shift's end to the third chain's
start. -/
theorem vk_kidK (hbl : bytecode.length = 2 ^ 23) {fs : FnId → ℕ} {κ Bvk : ℕ}
    (hvk : VkCompleteAtBKT fs cert κ Bvk) (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots)
    (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak» ((S.kids bs sqE tk Q).getD 11 noKid pv).Lin
      ((S.kids bs sqE tk Q).getD 11 noKid pv).args ((S.kids bs sqE tk Q).getD 11 noKid pv).Out
      (fun rd t => t.Every (ExactAt coreProgram rd) ∧ KSlot (S.vsIO.getD 11 fun _ _ => True) t) Bvk := by
  obtain ⟨h9, h24⟩ := S.shift_tau_bounds hbl
  have hcl := S.shiftIn_point_length hbl
  obtain ⟨hpl, hil, ⟨cs, hoc, hcsl, hw⟩, hs'⟩ := vsh_shape (S.runSh' hbl)
  rw [List.length_take, hcl, Nat.min_self] at hpl
  rw [List.take_of_length_le (by omega)] at hw
  have hT : S.sh.1.take S.τ = S.sh.1 := List.take_of_length_le (by omega)
  have hrk : RunsTo (verifyKeccak S.τ (S.sh.1.take S.τ) (keccakOutputWeights cs, S.sh.2.1.2)
      (S.sh.2.2.1, S.sh.2.2.2)) ⟨S.sSh.state, [(S.sh.2.2.2, dsObserve)]⟩ S.xsKk (S.kc.2.1, S.kc.2.2) S.s6 := by
    rw [hT, ← hoc, ← hs']
    exact S.runKk
  have h := hvk S.τ S.sSh.state S.sh.1 cs S.sh.2.2.1 S.xsKk S.kc.2.1 S.kc.2.2 S.sh.2.1.2 S.sh.2.2.2
    ((shRes pv).getD 0 0) (tk 4) (ptr (vb bs 1)) S.s6 (S.cK bs) (vb bs 14) (vb bs 15) (vb bs 12) (vb bs 13)
    (sqE + winTabAt) h9 (by omega) (by omega) hcsl hil ⟨⟨_, _, none⟩, rfl, rfl, rfl⟩ hrk
  rw [hT, ← hw] at h
  exact h.mono le_rfl fun _ _ ht => ⟨ht.1.1, ht.2.1, tokCover_of_tokOwn ht.2.2⟩

end ChildSegs

/-- **`verify_bus_gkr` in `verify_sub` at the deployed instance**, decorated at its states. -/
theorem vsKidK_vbg_fs : VsKidK LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 8 fn_idx% «verify_bus_gkr»
    (Tables.vbgMax LeanVM.Guest.B2C.fs LeanVM.Guest.Count.vsWordsOs.vbg) :=
  fun {_} hbl {_ _} S bs sqE tk Q pv => S.vbg_kidK hbl (by norm_num) LeanVM.Guest.Count.vsWordsOs bs sqE tk Q pv

/-- **`verify_shift` in `verify_sub` at the deployed instance**, decorated at its states. -/
theorem vsKidK_vsh_fs :
    VsKidK LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 10 fn_idx% «verify_shift» LeanVM.Guest.Count.vsWordsOs.Bsh :=
  fun {_} hbl {_ _} S bs sqE tk Q pv => S.vsh_kidK hbl 16 bs sqE tk Q pv

/-- **`verify_keccak` in `verify_sub` at the deployed instance**, decorated at its states. -/
theorem vsKidK_vk_fs : VsKidK LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 11 fn_idx% «verify_keccak» vkBound :=
  fun {_} hbl {_ _} S bs sqE tk Q pv => S.vk_kidK hbl (verify_keccak_completeAtBKT_fs (by norm_num)) bs sqE tk Q pv

end
end LeanVM.Guest.B1.VerifySub
