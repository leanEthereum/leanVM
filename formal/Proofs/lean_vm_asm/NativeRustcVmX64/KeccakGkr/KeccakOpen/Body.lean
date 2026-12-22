module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Exit
public import NativeRustcVm.Transcript.Update

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model
open NativeRustcVm (Region)

public section

variable [Kraken.Labels] {a : Region} {s : TState} {inst inputWeights : Array EW} {first claim : KeccakClaimW}
  {m0 d d' : MachineData}

abbrev tRegion (m0 : MachineData) : Region := ⟨tA m0, tstateBytes⟩
abbrev oRegion (m0 : MachineData) : Region := ⟨oA m0, NativeRustcVm.KeccakGkr.outBytes⟩

omit [Kraken.Labels] in
public theorem t_mem : tRegion m0 ∈ openWrites m0 := .head _
omit [Kraken.Labels] in
public theorem o_mem : oRegion m0 ∈ openWrites m0 := .tail _ (.head _)

public theorem context (h : PreOk a s inst first claim inputWeights m0) :
    Sumcheck.Ctx m0 (tA m0) a N F :=
  ⟨h.stack, h.rc, ⟨Areas.apart_stack h.areas t_mem, Apart.symm' (Areas.stack_read h.areas (.head _)),
    Areas.apart_read h.areas t_mem (r := rcRegion) (by simp [reads])⟩, h.ts.footprint, by decide⟩

public theorem BodyAt.at (h : PreOk a s inst first claim inputWeights m0) (hb : BodyAt m0 0 d) :
    Sumcheck.At m0 F d :=
  Sumcheck.At.of_frame hb.fr fun i hi ↦ by
    apply read_kept h hb.same (r := rcRegion) (by simp [reads])
    change NativeRustcVm.InRange rcAddr 192 (rcAddr + BitVec.ofNat 64 i)
    exact inRange_off_self hi (by have := h.rc.2.1; omega)

/-- The subregion used as a transcript call's external output. -/
public theorem out_ok (h : PreOk a s inst first claim inputWeights m0) (hb : BodyAt m0 0 d)
    {Sc off' n : Nat} (hSc : F + Sc ≤ N) (hn : 0 < n)
    (hlen : off' + n ≤ NativeRustcVm.KeccakGkr.outBytes) :
    OutOk d (tA m0) a (off (oA m0) off') n Sc := by
  have hw := Areas.ok h.areas (List.mem_append_left _ o_mem)
  have hap := List.rel_of_pairwise_cons (List.Pairwise.of_cons h.areas.2.1) (List.mem_cons_self (a := oRegion m0))
  have ht : NativeRustcVm.Apart (oA m0) NativeRustcVm.KeccakGkr.outBytes (tA m0) tstateBytes := Apart.symm' hap
  have hs := Areas.apart_stack h.areas o_mem
  have ha := Areas.apart_read h.areas o_mem (List.mem_cons_self (a := a))
  have hr := Areas.apart_read h.areas o_mem (r := rcRegion) (by simp [reads])
  have hno : (oA m0).toNat + NativeRustcVm.KeccakGkr.outBytes ≤ 2 ^ 64 := hw.2
  have hbase := toNat_off (b := oA m0) (j := off') (by omega)
  refine (context h).outOk (hb.at h) hSc ⟨mapped_off hw.1 hlen, ?_, ?_, ?_, ?_, ?_⟩
  · unfold NativeRustcX64.NoWrap; omega
  · simp only [NativeRustcX64.Apart, NativeRustcVm.Apart] at ht ⊢; rw [hbase]; omega
  · simp only [NativeRustcX64.Apart, NativeRustcVm.Apart] at ha ⊢; rw [hbase]; omega
  · simp only [NativeRustcX64.Apart, NativeRustcVm.Apart] at hs ⊢; rw [hbase]; omega
  · change NativeRustcVm.Apart (oA m0) NativeRustcVm.KeccakGkr.outBytes rcAddr 192 at hr
    simp only [NativeRustcX64.Apart, NativeRustcVm.Apart] at hr ⊢
    rw [hbase]; omega

public theorem external_out (h : PreOk a s inst first claim inputWeights m0) {w : Region}
    (hw : w ∈ openWrites m0) {q : BitVec 64} (hq : w.Holds q) :
    Out m0 q ∧ ¬ NativeRustcVm.InRange (fbA m0) (F + 8) q := by
  refine ⟨⟨w, .tail _ hw, hq⟩, fun hq' ↦ ?_⟩
  have hn := (Areas.ok h.areas (List.mem_append_left _ hw)).2
  have hs := Areas.apart_stack h.areas hw
  have hf := (context h).fr
  have hstk := (context h).stk
  have hle : F ≤ N := by decide
  rw [inRange_iff' (frame_noWrap h.stack hle), hf] at hq'
  change NativeRustcVm.InRange w.addr w.size q at hq
  rw [inRange_iff' hn] at hq
  unfold NativeRustcVm.Apart at hs
  rw [hstk] at hs
  omega

public theorem external_sub (h : PreOk a s inst first claim inputWeights m0) {o n : Nat}
    (hlen : o + n ≤ NativeRustcVm.KeccakGkr.outBytes) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (off (oA m0) o) n q) :
    Out m0 q ∧ ¬ NativeRustcVm.InRange (fbA m0) (F + 8) q :=
  external_out h o_mem (off_in (Areas.ok h.areas (List.mem_append_left _ o_mem)).2 hlen hq)

omit [Kraken.Labels] in
public theorem protected_tail (hs : StackOk m0 N) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (off (fbA m0) 400) 56 q) :
    NativeRustcVm.InRange (fbA m0) (F + 8) q :=
  off_in (frame_noWrap hs (by decide)) (by decide) hq

public theorem call_external (h : PreOk a s inst first claim inputWeights m0)
    (hb : BodyAt m0 0 d) {Sc : Nat} (hSc : F + Sc ≤ N) (hsv : Saved d d')
    (hsp : rspOf d' = rspOf d + 8#64) {W : BitVec 64 → Prop}
    (hso : NativeRustcVm.SameOutside d.dmem d'.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow d Sc) Sc q ∨ W q))
    (hW : ∀ q, W q → Out m0 q ∧ ¬ NativeRustcVm.InRange (fbA m0) (F + 8) q) : Body m0 d' :=
  hb.call h.stack hSc hsv hsp hso fun q hw ↦ ⟨(hW q hw).1, fun hq ↦ (hW q hw).2 (protected_tail h.stack hq)⟩

omit [Kraken.Labels] in
public theorem call_pure (hs : StackOk m0 N) (hb : BodyAt m0 0 d) {Sc : Nat} (hSc : F + Sc ≤ N)
    (hsv : Saved d d') (hsp : rspOf d' = rspOf d + 8#64)
    (hso : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (stackBelow d Sc) Sc)) :
    Body m0 d' := hb.call (W := fun _ ↦ False) hs hSc hsv hsp
      (fun q hq ↦ hso q fun h ↦ hq (Or.inl h)) nofun

omit [Kraken.Labels] in
public theorem frame_load {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64}
    {o : Nat} {v : BitVec 64} (hw : frameWord m0 d o v) :
    (frameEnv m0 d F rest vs ret).load 0 (o + 8) 8 = v := load_of_wordAt hw

omit [Kraken.Labels] in
public theorem frame_keep {o : Nat} {v : BitVec 64} (hw : frameWord m0 d o v)
    (he : ∀ j, o + 8 ≤ j → j < o + 16 → d'.dmem.get? (off (fbA m0) j) = d.dmem.get? (off (fbA m0) j)) :
    frameWord m0 d' o v := by
  apply bytesAt_congr hw
  intro i hi
  have hi' : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  rw [off_add]
  exact he _ (by omega) (by omega)

public theorem frame_block_keep {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hwf : (frameEnv m0 d F rest vs ret).WF) (hm : Match (frameEnv m0 d F rest vs ret) S d')
    (hwr : writesIn S = true) {o : Nat} (ho : o + 16 ≤ F + 8)
    (hmiss : ∀ w ∈ S.mem, w.r = 0 → w.off + w.n ≤ o + 8 ∨ o + 16 ≤ w.off) {v : BitVec 64}
    (hw : frameWord m0 d o v) : frameWord m0 d' o v :=
  frame_keep hw fun j hj hj' ↦ hm.get?_mem0 hwf (not_written0 hwf hm hwr (by omega) fun w hw hr ↦
    (hmiss w hw hr).elim (fun h ↦ .inl (by omega)) (fun h ↦ .inr (by omega)))

omit [Kraken.Labels] in
public theorem frame_call_keep (hs : StackOk m0 N) (hb : BodyAt m0 0 d) {Sc : Nat} (hSc : F + Sc ≤ N)
    {W : BitVec 64 → Prop}
    (hso : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦ NativeRustcVm.InRange (stackBelow d Sc) Sc q ∨ W q))
    {o : Nat} (ho : o + 16 ≤ F + 8) (hW : ∀ j, o + 8 ≤ j → j < o + 16 → ¬ W (off (fbA m0) j))
    {v : BitVec 64} (hw : frameWord m0 d o v) : frameWord m0 d' o v := by
  have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap hs (by decide)
  refine frame_keep hw fun j hj hj' ↦ hso _ fun h ↦ h.elim ?_ (hW j hj hj')
  intro hi
  have hsp : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  exact (inRange_callee hsp hs.2.1 hs.1 hSc hi).2 (inRange_off_self (by omega) (by omega))

public theorem frame_store {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Match (frameEnv m0 d F rest vs ret) S d') {o : Nat} (ho : o + 16 ≤ F + 8)
    (v : Sym) (hw : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (v, i)) :
    frameWord m0 d' o (v.eval (frameEnv m0 d F rest vs ret)) :=
  wordAt_write hm (r := 0) rfl (by omega) hw

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
