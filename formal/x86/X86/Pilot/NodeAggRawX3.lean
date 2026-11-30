module

public import X86.Pilot.NodeAggRawX2
public import X86.Pilot.NodeAggWalksRaw
import all X86.Pilot.NodeAggWalksRaw
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: a raw leanXMSS claim's copy (287), its memory

Walk `wR287`'s environment (`E287`: the frame, signer `j`'s first 64 bytes `srcX m j`, the claim's 64 bytes in the
block); `turn287`: after either leaf, `Body`, `M273`, the block's pointer, and claims `< j + 1` copied.
-/

namespace X86.Pilot.NodeAggRaw

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- Raw leanXMSS signer `j`'s element. -/
def srcX (m : MachineData) (j : Nat) : BitVec 64 := PushKit.ptrAt m.dmem (rxH m) + BitVec.ofNat 64 (2468 * j)

/-- Walk `wR287`'s environment: the frame, the signer's first 64 bytes, the claim's in the block. -/
abbrev E287 (k : Nat) (m : MachineData) (st : MachineState) (j : Nat) (P : BitVec 64) : Env :=
  Env.ofMachine st.data [(R0 m, 1424), (srcX m j, 64), (P + BitVec.ofNat 64 (64 * j), 64)] (fun _ => 0)
    (Host.addrOf (k + 287)).toBitVec

/-- **The raw leanXMSS block** holding signer `j`: its capacity past `j`, mapped, not wrapping, its range. -/
theorem rawX (hpre : Pre K Kc F m) {j : Nat} (hj : j < nRx m) :
    j < PushKit.capAt m.dmem (rxH m) ∧ PushKit.capAt m.dmem (rxH m) * 2468 < 2 ^ 63 ∧
      Mapped m.dmem (PushKit.ptrAt m.dmem (rxH m)) (PushKit.capAt m.dmem (rxH m) * 2468) ∧
      NoWrap (PushKit.ptrAt m.dmem (rxH m)) (PushKit.capAt m.dmem (rxH m) * 2468) ∧
      blkR m.dmem (rxH m) 2468 = (PushKit.ptrAt m.dmem (rxH m), PushKit.capAt m.dmem (rxH m) * 2468) := by
  have hv := hpre.vecs.1
  have hle := hv.le
  have hc := hv.capOk
  unfold nRx at hj
  have h0 : PushKit.capAt m.dmem (rxH m) ≠ 0 := by omega
  obtain ⟨-, -, hM, hN, -, -⟩ := hv.own h0
  refine ⟨by omega, hc, hM, hN, ?_⟩
  unfold blkR PushKit.blkAt
  rw [ite_eq_right h0]

theorem srcX_nat (hpre : Pre K Kc F m) {j : Nat} (hj : j < nRx m) :
    (srcX m j).toNat = (PushKit.ptrAt m.dmem (rxH m)).toNat + 2468 * j := by
  obtain ⟨a, -, -, n, -⟩ := rawX hpre hj
  unfold NoWrap at n
  exact toNat_add_ofNat _ _ (by omega)

/-- A byte of signer `j`'s first 64 is in a raw block. -/
theorem srcX_raw (hpre : Pre K Kc F m) {j : Nat} (hj : j < nRx m) {i : Nat} (hi : i < 64) :
    InAny (rawBlks m) (srcX m j + BitVec.ofNat 64 i) := by
  obtain ⟨a, -, -, n, e⟩ := rawX hpre hj
  have hs := srcX_nat hpre hj
  unfold NoWrap at n
  refine ⟨blkR m.dmem (rxH m) 2468, by simp [rawBlks], ?_⟩
  rw [e, inRange_iff n, toNat_add_ofNat _ _ (by omega), hs]
  constructor <;> omega

theorem env287 (hpre : Pre K Kc F m) {j : Nat} {st : MachineState} (hA : At k K m 287 (IRawX m j) st)
    {P : BitVec 64} (hP : PushKit.ptrAt st.data.dmem (fa m 928) = P) : (E287 k m st j P).WF := by
  have hB := hA.bd
  have hj := hA.inv.2.1
  have hb := hA.inv.2.2.mem.vblk (by omega)
  rw [hP] at hb
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hB.ko
  obtain ⟨hjc, hc, hM, hN, e⟩ := rawX hpre hj
  have hsn := srcX_nat hpre hj
  have hbn := hb.nw
  unfold NoWrap at hbn hN
  have hS := part_ok hM (by unfold NoWrap; omega) hB.ko (b := srcX m j) (n := 64) (by omega) (by omega)
  have hDn : (P + BitVec.ofNat 64 (64 * j)).toNat = P.toNat + 64 * j := toNat_add_ofNat _ _ (by omega)
  have hD := part_ok hb.map hb.nw (Kept.refl _) (b := P + BitVec.ofNat 64 (64 * j)) (n := 64) (by omega) (by omega)
  have h0 : (blkR m.dmem (rxH m) 2468).2 ≠ 0 := by rw [e]; dsimp only; omega
  obtain ⟨-, aW, aA⟩ := raw_ap hpre _ (by simp [rawBlks]) h0
  rw [e] at aW aA
  have aP0 := apart_fresh hb.fr (r0_map hpre (Kept.refl m.dmem)).1 hb.nw (by omega) (by decide : 0 < 1424)
  have aPx := apart_fresh hb.fr hM hb.nw (by omega) (by omega)
  unfold Apart at aW aA aP0 aPx
  dsimp only at aW aA
  env_with [hR, hS, hD] [h1, h2, h3, hw, hr, h8, aW, aA, aP0, aPx, hbn, hN, hsn, hDn, hj, hjc]

theorem match287 (hpre : Pre K Kc F m) {j : Nat} {st : MachineState} (hA : At k K m 287 (IRawX m j) st)
    {P : BitVec 64} (hP : PushKit.ptrAt st.data.dmem (fa m 928) = P) : Match (E287 k m st j P) R287 st.data := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hL := hA.inv.2.2
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hA.bd.rsp.trans (r0_g m).symm
  have hax : st.data.regs.get64 .rax = R0 m + BitVec.ofNat 64 768 := hL.rax.trans (r0_fa m 736).symm
  have hcx : st.data.regs.get64 .rcx = R0 m + BitVec.ofNat 64 432 := hL.rcx.trans (r0_fa m 400).symm
  have h15 : st.data.regs.get64 .r15 = srcX m j + BitVec.ofNat 64 32 := by
    rw [hL.r15, srcX, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  have hdx : st.data.regs.get64 .rdx = P + BitVec.ofNat 64 (64 * j) := hL.rdx.trans (by rw [hP])
  match_with using [R287] [hrsp, hax, hcx, h15, hdx] [hr, hal, h1, h2]

/-- A turn's bytes: the staging bytes, or the claim's 64 bytes at `Q`. -/
def CpJ (m : MachineData) (Q : BitVec 64) (q : BitVec 64) : Prop := CpF m q ∨ InRange Q 64 q

/-- **After a turn** (either leaf of `wR287`): `Body`, `M273`, the block's pointer, claims `< j + 1` copied. -/
theorem turn287 (hpre : Pre K Kc F m) {j : Nat} {st : MachineState} (hA : At k K m 287 (IRawX m j) st)
    {P : BitVec 64} (hP : PushKit.ptrAt st.data.dmem (fa m 928) = P) {S : SState} {st1 : MachineState}
    (hm1 : Match (E287 k m st j P) S st1.data)
    (ww : writesWithin S [(0, 416, 448), (0, 736, 800), (2, 0, 64)] = true) (cp : copyOk S.mem 2 0 1 0 64 = true)
    (sp : S.reg .rsp = some (.ptr 0 32)) :
    Body K m st1 ∧ M273 m st1.data.dmem ∧
      PushKit.ptrAt st1.data.dmem (fa m 928) = P ∧
      RawAt m st1.data.dmem P (PushKit.ptrAt m.dmem (rxH m)) 2468 (j + 1) := by
  have hB := hA.bd
  have hj := hA.inv.2.1
  have hL := hA.inv.2.2
  have hb := hL.mem.vblk (by omega)
  have hwf := env287 hpre hA hP
  have hM0 := hL.mem
  have hraw := hL.raw
  rw [hP] at hb hraw
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hbn := hb.nw
  unfold NoWrap at hbn
  have hQn : (P + BitVec.ofNat 64 (64 * j)).toNat = P.toNat + 64 * j := toNat_add_ofNat _ _ (by omega)
  have hf : SameOutside st.data.dmem st1.data.dmem (CpJ m (P + BitVec.ofNat 64 (64 * j))) := by
    refine (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb', a, c⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [Env.ofMachine_regions] at hb' <;> cases hb'
    · exact .inl (.inl ⟨by dsimp only at a; omega, by dsimp only at c; omega⟩)
    · exact .inl (.inr ⟨by dsimp only at a; omega, by dsimp only at c; omega⟩)
    · refine .inr ?_
      dsimp only at a c
      rw [inRange_iff (by omega)]
      exact ⟨a, c⟩
  have hX : ∀ q, CpJ m (P + BitVec.ofNat 64 (64 * j)) q → CpX m P (64 * nRx m) q := fun q h =>
    h.imp id fun h => ⟨by omega, by
      rw [inRange_iff (by omega), hQn] at h
      rw [inRange_iff (by omega)]
      omega⟩
  have hk : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hM1 : M273 m st1.data.dmem := m273_keep hpre hM0 (by rw [hP]; exact hf.mono hX) hk
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => cp_reg hpre (fun _ => ⟨hb.ag, hb.nw⟩) i hi (hX _ hx)
  have hfr : ∀ q, InRange (P + BitVec.ofNat 64 (64 * j)) 64 q → m.dmem.get? q = none := fun q h => by
    rw [inRange_iff (by omega), hQn] at h
    exact in_blk (P := fun q => m.dmem.get? q = none) hb.fr (by rw [inRange_iff (by omega)]; omega)
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp).trans ((eval_ptr rfl 32).trans (r0_g m))
  have hB1 : Body K m st1 := body_new hpre hB hf (fun q h => h.elim (fun h => .inl (by unfold CpF at h; omega))
    fun h => .inr (.inr (hfr q h))) hk hm1.df hsp1 fun q _ => hlv q
  refine ⟨hB1, hM1, ?_, ?_⟩
  · rw [← hP]; unfold PushKit.ptrAt; rw [fa_add]
    exact cp_word hpre (fun _ => hb.fr) (hf.mono hX) (by omega) (by omega)
  · intro t ht i hi
    by_cases htj : t < j
    · rw [hf _ fun h => h.elim (fun h => ?_) fun h => ?_]
      · exact hraw t htj i hi
      · have := cpF_some hpre h
        rw [in_blk (P := fun q => m.dmem.get? q = none) hb.fr (q := P + BitVec.ofNat 64 (64 * t + i))
          (by rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]; omega)] at this
        exact absurd this (by decide)
      · rw [inRange_iff (by omega), hQn, toNat_add_ofNat _ _ (by omega)] at h
        omega
    · rw [show t = j by omega]
      have hc := hm1.copy cp (d := 2) (dOff := 0) (s := 1) (sOff := 0) (n := 64)
        (bd := P + BitVec.ofNat 64 (64 * j)) (szd := 64) rfl (by omega) (bs := srcX m j) (szs := 64) rfl hi
      simp only [Nat.zero_add, Env.ofMachine_mem0] at hc
      rw [add_ofNat_add, hc, hB.raw _ (srcX_raw hpre hj hi), srcX, ← add_ofNat_add]
      obtain ⟨-, -, hM, -, -⟩ := rawX hpre hj
      have := hM (2468 * j + i) (by have := (rawX hpre hj).1; omega)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp this
      rw [hy]
      rfl

end

end X86.Pilot.NodeAggRaw
