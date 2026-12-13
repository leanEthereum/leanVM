module

public import Guest.DecodeR.Main
public import Guest.EndFinal
public import Guest.Functions.Main.World
import Guest.ValRef
import Guest.Data.ValNames.main
import Guest.Functions.Main.Decode
import Guest.Functions.Bits.Tables
import Guest.Located.ReplayUnfolds
import Guest.Value.Bits

/-!
# The coverage table holds small powers of `g`

On a valid execution, every slot of `main`'s coverage table that the decoder reads holds `g^k`
with `k` below the memory's size (`cover_gpow_valid`): each slot has its writer (`Writers.onto`,
`writers_memAt_gpow`), whose mark is below the table's size, itself an address of the memory
(`n_total_g`, `assert_gpow`). So the lane table answers every logarithm `marksR` takes
(`marksR_words_pow`, `dlR_addressOfIndex`): its fallback is never called.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Guest.Located LeanVM.Ram LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Functions.Main LeanVM.Guest.Functions.Digest LeanVM.Guest.Check
  LeanVM.Guest.Located LeanVM.Ram Cost.Ram
open LeanVM.Protocol.Verifier Common.Parameters

@[expose] public section

/-- **Every slot of the table holds its writer's mark**, a power of `g` below its size. -/
theorem writers_memAt_gpow {rd : Reader} {cover : E} {S : Segs} {X Y : ℕ} {sl : ℕ → ℕ}
    (W : Writers rd cover S X Y sl) {s : ℕ} (hs : s < X + Y) :
    ∃ k < X + Y, memAt rd cover s = gen ^ k := by
  obtain ⟨m, hm, rfl⟩ := W.onto s hs
  exact ⟨S.wmark m, W.wmark_lt hm, memAt_of_load (W.wr m hm)⟩

/-- `main`'s coverage table: each slot below its size `LXS + LSS` holds `g^k`, `k` below it. -/
theorem cover_gpow {C : CallRel} {rd : Reader} {σ : Val} (hm : MemOk rd)
    (hccl : child_claim_list_digest_sound_Spec) (MF : MainFacts C rd σ)
    {s : ℕ} (hs : s < LXS σ + LSS σ) :
    ∃ k < LXS σ + LSS σ, memAt rd (σ (.n (val% «main» "cover"))) s = gen ^ k := by
  obtain ⟨Kr, hK⟩ : ∃ Kr : ℕ → KidRec, ∀ c < lg σ 6, KidOk C rd σ c (Kr c) := by
    choose! Kr hK using kid_rec hm hccl MF
    exact ⟨Kr, hK⟩
  obtain ⟨rx, rs, hrx, hrs⟩ := raw_slots MF
  exact writers_memAt_gpow (writers MF hK hrx hrs) hs

/-- The table's size is below the memory's: `n_total_g` is an address of it. -/
theorem total_lt {C : CallRel} {κ : ℕ} (hκ : κ ≤ 30) {L : MemoryImage κ} {rd : Reader}
    (hrd : rd = L.read) {σ : Val} (MF : MainFacts C rd σ) : LXS σ + LSS σ < 2 ^ κ := by
  obtain ⟨w, hx, hr⟩ := MF.addr 24 (by simp)
  rw [Common.Parameters.addressOfIndex, pow_zero, mul_one] at hr
  rw [hrd] at hr
  obtain ⟨i, hi, -⟩ := (read_some_iff (by omega) L _ _).mp hr
  have hpow : 2 ^ κ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hT := MF.total
  have he : gen ^ (LXS σ + LSS σ) = gen ^ i.val := by
    rw [← hT.1, eq_ofK_limb hx, hi, gen_pow_eq_ofK]
  have := gen_pow_inj (by unfold LXS LSS; omega) (by omega) he
  omega

variable {input : PublicInput} {t : Execution guestProgram}

theorem memOk_valid (hl : WithinLimits t) : MemOk t.memory.read :=
  ⟨t.logMemorySize, hl.1, hl.2.trans (by decide), t.memory, rfl⟩

/-- **`main`'s facts on a valid execution**, at its valuation (`fp = 1`, `main`'s certificate), on
its memory, the decoder's obligations holding. -/
theorem mainFacts_valid (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) (hl : WithinLimits t) :
    MainFacts (Located.RLg t.memory) t.memory.read
      (End.mainValWith t.memory.read) := by
  have hm := memOk_valid hl
  have hV := Located.unfoldsV_replay (End.bytecodeSoundL End.endPending_proved) hv hl
  exact main_facts (unfolds_of_V hV) (Located.rlg_le_rel t.memory) hm
    exponent_tables_holds hD.claimList
    (fun _ h ↦ ⟨_, _, loop2Out_ofV Sig.verify_lean_xmss_sound hV h⟩)
    (fun _ h ↦ ⟨_, _, loop3Out_ofV Sig.verify_lean_sphincs_sound
      (fun _ _ _ _ _ _ _ hV hh ↦ Sig.spLayersAt_of_frames hV hh) hV (hD.layer input t hv) h⟩)
    (End.mainBodyL_of (End.bytecodeSoundL End.endPending_proved) hv hl).1

/-- **On a valid execution, every slot of the coverage table holds `g^k`, `k` below the memory's
size.** -/
theorem cover_gpow_valid (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) (hl : WithinLimits t)
    {s : ℕ} (hs : s < lxSlots (End.mainValWith t.memory.read) +
      lsSlots (End.mainValWith t.memory.read)) :
    ∃ k < 2 ^ t.logMemorySize, memAt t.memory.read
      (End.mainValWith t.memory.read (.n (val% «main» "cover"))) s = gen ^ k := by
  have MF := mainFacts_valid hD hv hl
  have hT := total_lt hl.2 (L := t.memory) rfl MF
  rw [lxSlots_eq MF, lsSlots_eq MF] at hs
  obtain ⟨k, hk, h⟩ := cover_gpow (memOk_valid hl) hD.childClaimList MF hs
  exact ⟨k, by omega, h⟩

/-- The lane table holds `g^k`, `k` below its size: `dlR`'s table branch. -/
theorem get_lanes_addressOfIndex {d : Dict} {N k : ℕ} (hd : PowsOK d tagLanes N) (hk : k < N) :
    d.get (tagKey tagLanes (laneCode (addressOfIndex k))) = k + 1 :=
  (hd _ k).mpr ⟨hk, rfl⟩

/-- The lane table answers the logarithm of `g^k`, `k` below its size. -/
theorem dlR_addressOfIndex {d : Dict} {N k : ℕ} (hd : PowsOK d tagLanes N) (hk : k < N)
    (dl₀ : K → Option ℕ) : dlR d dl₀ (addressOfIndex k) = some k := by
  unfold dlR
  rw [get_lanes_addressOfIndex hd hk]

/-- **The lane table answers every logarithm `marksR` takes**, on a valid execution: each word
it logs (the coverage table's first `nx + ns` slots, `regionsR`'s counts) is `g^k`, `k` below the
memory's size. -/
theorem marksR_words_pow (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) (hl : WithinLimits t) {d : Dict} {N : ℕ}
    (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) (hκ : 2 ^ t.logMemorySize ≤ N)
    {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) :
    ∀ x ∈ wordsFromR d t.memory ((mw cellTabs d t.memory (val% «main» "cover")).limb 0)
        (gLogR d dl₀ (mw cellTabs d t.memory (val% «main» "lx_slots_g")) +
          gLogR d dl₀ (mw cellTabs d t.memory (val% «main» "lean_sphincs_slots_g"))),
      ∃ k < 2 ^ t.logMemorySize, x.limb 0 = addressOfIndex k := by
  have hdR := dlR_spec hd hN hdl
  have hr := rdR_eq hd hN hκ t.memory
  intro x hx
  rw [mw_eq d t.memory, mw_eq d t.memory, mw_eq d t.memory,
    gLogR_eq hdR, gLogR_eq hdR, wordsFromR_eq d t.memory, hr,
    Fast.wordsFrom_eq] at hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨k, hk, h⟩ := cover_gpow_valid hD hv hl (s := s) (List.mem_range.mp hs)
  refine ⟨k, hk, ?_⟩
  change memAt _ _ s = _ at h
  rw [show (t.memory.read ((End.mainValWith t.memory.read (.n (val% «main» "cover"))).limb 0 *
      addressOfIndex s)).getD 0 = memAt t.memory.read
        (End.mainValWith t.memory.read (.n (val% «main» "cover"))) s from rfl, h,
    gen_pow_eq_ofK]
  rfl

/-- **`marksR`'s logarithms take the lane table's branch**, never the fallback: on a valid
execution, the table holds each word it logs. -/
theorem marksR_words_lane (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) (hl : WithinLimits t) {d : Dict} {N : ℕ}
    (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) (hκ : 2 ^ t.logMemorySize ≤ N)
    {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) :
    ∀ x ∈ wordsFromR d t.memory ((mw cellTabs d t.memory (val% «main» "cover")).limb 0)
        (gLogR d dl₀ (mw cellTabs d t.memory (val% «main» "lx_slots_g")) +
          gLogR d dl₀ (mw cellTabs d t.memory (val% «main» "lean_sphincs_slots_g"))),
      ∃ k < 2 ^ t.logMemorySize, d.get (tagKey tagLanes (laneCode (x.limb 0))) = k + 1 := by
  intro x hx
  obtain ⟨k, hk, h⟩ := marksR_words_pow hD hv hl hd hN hκ hdl x hx
  exact ⟨k, hk, by rw [h, get_lanes_addressOfIndex hd (by omega)]⟩

end

end LeanVM.Guest.DecodeR
