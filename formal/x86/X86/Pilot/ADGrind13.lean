module

public import X86.Pilot.ADGrind12
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: after `powers` (`A252`, `pw_after`, `step245`)
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- After `powers` (252): its vector at 256, `nc` powers of the challenge; RBX `nc`, R14 the vector. -/
structure A252 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 252)
  bd : Body K m st
  ws : WordsAt st.data.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsT m)
  hp : Heap K m st.data.dmem (hs3 m) [(word st.data.dmem (fa m 264), 16 * nc m)]
  sm : SumsAt m st.data.dmem
  fs : FsAt m st.data.dmem (gl (inOf m) n).1
  r14 : st.data.regs.get64 .r14 = fa m 256
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (nc m)
  ms : vecV st.data.dmem (fa m 232) = [ofW (BitVec.ofNat 64 n)]
  cs : vecV st.data.dmem (fa m 56) = []
  lwl : lenAt st.data.dmem (fa m 104) = 1024 * nc m
  lw : vecV st.data.dmem (fa m 104) = List.replicate (1024 * nc m) 0
  pcap : word st.data.dmem (fa m 256) = BitVec.ofNat 64 (nc m)
  plen : word st.data.dmem (fa m 272) = BitVec.ofNat 64 (nc m)
  pw : ∀ t < nc m, word128 st.data.dmem (word st.data.dmem (fa m 264) + BitVec.ofNat 64 (16 * t)) =
    FieldPowers.powF gS (gl (inOf m) n).2 t
  pnw : NoWrap (word st.data.dmem (fa m 264)) (16 * nc m)
  pmap : Mapped st.data.dmem (word st.data.dmem (fa m 264)) (16 * nc m)

/-- **After `powers`**: `A252` from the walk's facts and `powers`' contract. -/
theorem pw_after (hpre : Pre K Kc m) {k n : Nat} {st st1 st2 : MachineState} (hA : A245 k K m n st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)])) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m) (hdi1 : reg st1.data .rdi = fa m 256)
    (hcx1 : reg st1.data .rcx = BitVec.ofNat 64 (nc m)) (hx : FieldPowers.xOf st1.data = (gl (inOf m) n).2)
    (hg1 : FieldPowers.gOf st1.data = gS) (h14 : st1.data.regs.get64 .r14 = fa m 256)
    (hbx : st1.data.regs.get64 .rbx = BitVec.ofNat 64 (nc m)) (hpc2 : st2.pc = Host.addrOf (k + 252))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : FieldPowers.Post st1.data st2.data) :
    A252 k K m n st2 := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨hcap, hlen, hz0, hnz, hf2, hsv2⟩ := hq
  have hO : FieldPowers.outOf st1.data = fa m 256 := hdi1
  have hN : FieldPowers.nOf st1.data = nc m := by
    unfold FieldPowers.nOf; rw [hcx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nc_lt m)]
  have hBk : FieldPowers.blk st1.data st2.data = word st2.data.dmem (fa m 264) := by
    unfold FieldPowers.blk; rw [hO, fa_off]
  rw [hBk, hO, hN] at hf2
  rw [hO] at hcap hlen
  rw [hN, hBk] at hz0 hnz
  have hfresh : ∀ i < 16 * nc m, st1.data.dmem.get? (word st2.data.dmem (fa m 264) + BitVec.ofNat 64 i) = none :=
    fun i hi => (hnz (by omega)).2.2.1.2.1 i hi
  have hW96 : (MallocKit.W 96 st1.data).toNat = (R0 m).toNat - (stack + 96) := by
    unfold MallocKit.W; rw [hsp1, toNat_below (by omega)]
  obtain ⟨f0, -, -⟩ := fa_win hpre (o := 256) (n := 24) (by decide)
  have hYc : ∀ q, (InRange (fa m 256) 24 q ∨ InRange (word st2.data.dmem (fa m 264)) (16 * nc m) q ∨
      InRange base size q ∨ InRange (MallocKit.W 96 st1.data) (stack + 96) q) →
      ((R0 m).toNat + 264 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 288) ∨ st1.data.dmem.get? q = none ∨
        InRange base size q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := fun q h => by
    rcases h with h | h | h | h
    · rw [inRange_iff (by omega), f0] at h; exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl (fresh_in hfresh h))
    · exact .inr (.inr (.inl h))
    · rw [inRange_iff (by omega), hW96] at h; exact .inr (.inr (.inr ⟨by omega, by omega⟩))
  have hko1 := hA.bd.ko.trans hk1
  have hnY : ∀ q, (st1.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬((R0 m).toNat + 264 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 288) →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) →
      ¬(InRange (fa m 256) 24 q ∨ InRange (word st2.data.dmem (fa m 264)) (16 * nc m) q ∨ InRange base size q ∨
        InRange (MallocKit.W 96 st1.data) (stack + 96) q) := fun q a b c e h => by
    rcases hYc q h with h | h | h | h
    · exact c h
    · rw [h] at a; exact absurd a (by decide)
    · exact b h
    · exact e h
  have hwY : ∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      ¬((R0 m).toNat + 264 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 288) →
      ¬(InLim m [(0, 0, 8)] q ∨ (InRange (fa m 256) 24 q ∨ InRange (word st2.data.dmem (fa m 264)) (16 * nc m) q ∨
        InRange base size q ∨ InRange (MallocKit.W 96 st1.data) (stack + 96) q)) := fun q a b c h => by
    rcases h with ⟨p, hp, x, y⟩ | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at y; omega
    · obtain ⟨nb, hm1⟩ := win_ok hpre hko1 (q := q) (by omega) b
      exact hnY q hm1 nb c (by omega) h
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  -- The heap's elements, through the walk and `powers`.
  have hH1 : Heap K m st1.data.dmem (hs3 m) [] := heap_lo hpre hA.hp hf1
    (fun q h => ⟨by have := hlim q h; omega, by have := hlim q h; omega⟩) (fun v hv i hi hx => by
      have := hlim _ hx
      simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact sv_win hpre ⟨by omega, by omega⟩ i hi rfl
      · rw [fa_off, fa_nat hpre (by omega)] at this; omega
      · rw [fa_off, fa_nat hpre (by omega)] at this; omega
      · rw [fa_off, fa_nat hpre (by omega)] at this; omega) hk1
  have hel : ∀ v ∈ hs3 m, ∀ i < 16 * lenAt st1.data.dmem v,
      ¬(InLim m [(0, 0, 8)] (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        (InRange (fa m 256) 24 (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange (word st2.data.dmem (fa m 264)) (16 * nc m) (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange base size (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange (MallocKit.W 96 st1.data) (stack + 96) (ptrAt st1.data.dmem v + BitVec.ofNat 64 i))) :=
    fun v hv i hi h => by
    obtain ⟨hm1, nb, hout⟩ := elem_ok hpre hH1 hv hi
    rcases h with h | h
    · have := hlim _ h; omega
    · exact hnY _ hm1 nb (by omega) (by omega) h
  -- The headers.
  have hsm1 := sums_win hpre hA.sm hf1 fun q h => ⟨by have := hlim q h; omega, by have := hlim q h; omega⟩
  have hhd : ∀ v ∈ hs3 m, ∀ i < 24,
      ¬(InLim m [(0, 0, 8)] (v + BitVec.ofNat 64 i) ∨ (InRange (fa m 256) 24 (v + BitVec.ofNat 64 i) ∨
        InRange (word st2.data.dmem (fa m 264)) (16 * nc m) (v + BitVec.ofNat 64 i) ∨
        InRange base size (v + BitVec.ofNat 64 i) ∨
        InRange (MallocKit.W 96 st1.data) (stack + 96) (v + BitVec.ofNat 64 i))) := fun v hv i hi h => by
    simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · have hvn := hpre.sNw
      unfold NoWrap at hvn
      have e : (sv m + BitVec.ofNat 64 i).toNat = (sv m).toNat + i := toNat_add_ofNat _ _ (by omega)
      have hin : InRange (sv m) 24 (sv m + BitVec.ofNat 64 i) := by rw [inRange_iff hvn, e]; omega
      obtain ⟨hm0, -, hnb⟩ := sums_byte hpre (.inl hin)
      have hs1 : (st1.data.dmem.get? (sv m + BitVec.ofNat 64 i)).isSome := by rw [hsm1 _ (.inl hin)]; exact hm0
      have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
        (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
      unfold Apart at aSW
      rcases h with h | h
      · have := hlim _ h; omega
      · exact hnY _ hs1 hnb (by rw [e]; omega) (by rw [e]; omega) h
    · exact hwY _ (by rw [faI_nat hpre (by omega)]; omega) (by rw [faI_nat hpre (by omega)]; omega)
        (by rw [faI_nat hpre (by omega)]; omega) h
    · exact hwY _ (by rw [faI_nat hpre (by omega)]; omega) (by rw [faI_nat hpre (by omega)]; omega)
        (by rw [faI_nat hpre (by omega)]; omega) h
    · exact hwY _ (by rw [faI_nat hpre (by omega)]; omega) (by rw [faI_nat hpre (by omega)]; omega)
        (by rw [faI_nat hpre (by omega)]; omega) h
  have hf12 := hf1.trans hf2
  have hhw : ∀ v ∈ hs3 m, ∀ o, o ≤ 16 →
      word st2.data.dmem (v + BitVec.ofNat 64 o) = word st.data.dmem (v + BitVec.ofNat 64 o) := fun v hv o ho =>
    hf12.word fun i hi hx => by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hhd v hv _ (by omega) hx
  have hhw1 : ∀ v ∈ hs3 m, ∀ o, o ≤ 16 →
      word st2.data.dmem (v + BitVec.ofNat 64 o) = word st1.data.dmem (v + BitVec.ofNat 64 o) := fun v hv o ho =>
    hf2.word fun i hi hx => by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hhd v hv _ (by omega) (.inr hx)
  have hlvP : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q hq => by
    by_cases hn0 : nc m = 0
    · exact (hz0 hn0).2 q
    · refine (hnz hn0).2.2.2.2.2 q fun he => ?_
      have := hfresh 0 (by omega)
      rw [BitVec.add_zero, ← he] at this
      rw [this] at hq
      exact absurd hq (by decide)
  have hold : ∀ u ∈ hs3 m, VecAt st2.data.dmem u 16 ∧ blkR st2.data.dmem u 16 = blkR st1.data.dmem u 16 :=
    fun u hu => by
    have hu1 := hH1.vec u hu
    refine vec_keep hu1 (hhw1 u hu) (fun hc0 => hlvP _ ?_) hsv2.2.1
    have := (hu1.own hc0).2.2.1 0 (by have := hu1.capOk; omega)
    rwa [BitVec.add_zero] at this
  have hpnw : NoWrap (word st2.data.dmem (fa m 264)) (16 * nc m) := by
    by_cases hn0 : nc m = 0
    · rw [hn0]; unfold NoWrap; have := (word st2.data.dmem (fa m 264)).isLt; omega
    · exact (hnz hn0).2.2.1.1
  have hH2 : Heap K m st2.data.dmem (hs3 m) [(word st2.data.dmem (fa m 264), 16 * nc m)] :=
    heap_ex hpre hH1 hko1 hold hfresh hpnw (fun h0 => (hnz (by omega)).2.2.1.2.2.2)
      (fun h0 => (hnz (by omega)).2.2.2.2.1)
  -- What every cut keeps.
  have hYb : ∀ q, (InLim m [(0, 0, 8)] q ∨ (InRange (fa m 256) 24 q ∨
      InRange (word st2.data.dmem (fa m 264)) (16 * nc m) q ∨ InRange base size q ∨
      InRange (MallocKit.W 96 st1.data) (stack + 96) q)) →
      Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none := fun q h => by
    rcases h with h | h
    · have := hlim q h; exact .inl (lo_nat hpre (by omega) (by omega))
    · rcases hYc q h with h | h | h | h
      · exact .inl (lo_nat hpre (by omega) (by omega))
      · refine .inr (.inr (.inl ?_))
        cases hq : st.data.dmem.get? q with
        | none => rfl
        | some b => have := hk1 q (by rw [hq]; rfl); rw [h] at this; exact absurd this (by decide)
      · exact .inr (.inl h)
      · exact .inl ⟨h.1, by omega⟩
  have hB2 : Body K m st2 := body_alloc (pc := st2.pc) hpre hA.bd hf12 hYb (hk1.trans hsv2.2.1)
    (hsv2.2.2.trans hdf1) (by rw [hsp2, hsp1, ← r0_8]) fun q hq => (hlvP q (hk1 q hq)).trans
      (live_eq hf1 (fun i hi hx => win_reg hpre (by have := hlim _ hx; omega) (by have := hlim _ hx; omega) i hi rfl) q)
  -- The vectors.
  have hvk : ∀ v ∈ hs3 m, vecV st2.data.dmem v = vecV st.data.dmem v := fun v hv => by
    have e1 : vecV st1.data.dmem v = vecV st.data.dmem v := vecV_keep hf1
      (fun i hi hx => hhd v hv i hi (.inl hx)) fun i hi hx => by
        obtain ⟨-, -, hout⟩ := elem_ok hpre hA.hp hv hi
        have := hlim _ hx; omega
    rw [← e1]
    exact vecV_keep hf2 (fun i hi hx => hhd v hv i hi (.inr hx)) fun i hi hx => hel v hv i hi (.inr hx)
  have hws : WordsAt st2.data.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsT m) := by
    refine hA.ws.keep hf12 fun p hp i hi hx => ?_
    have hp1 : 32 ≤ p.1 ∧ p.1 ≤ 168 := by
      simp only [wsT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 8 + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    exact hwY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) hx
  have hl104 : lenAt st2.data.dmem (fa m 104) = 1024 * nc m := by
    unfold lenAt; rw [hhw (fa m 104) (by simp [hs3]) 16 (by decide)]; exact hA.lwl
  refine ⟨hpc2, hB2, hws, hH2, sums_alloc hpre hA.sm hf12 hYb, fsAt_keep hA.fs hf12 fun i hi hx => hwY _
    (by rw [fs_nat hpre hi]; omega) (by rw [fs_nat hpre hi]; omega) (by rw [fs_nat hpre hi]; omega) hx,
    by rw [hsv2.1 .r14 rfl]; exact h14, by rw [hsv2.1 .rbx rfl]; exact hbx,
    by rw [hvk _ (by simp [hs3])]; exact hA.ms, by rw [hvk _ (by simp [hs3])]; exact hA.cs, hl104,
    by rw [hvk _ (by simp [hs3])]; exact vecV_zero hA.lwl hA.lw0, by rw [hcap, hcx1], ?_, fun t ht => ?_, hpnw, ?_⟩
  · rw [show fa m 272 = fa m 256 + BitVec.ofNat 64 16 from (fa_off m 256 16).symm, hlen, hcx1]
  · rw [(hnz (by omega)).2.2.2.1 t ht, hg1, hx]
  · by_cases hn0 : nc m = 0
    · rw [hn0]; intro i hi; omega
    · exact (hnz hn0).2.2.1.2.2.1

/-- **`powers`** (245 to 252). -/
theorem step245 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : A245 k K m n st) : Eventually stepX (A252 k K m n) st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 252)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 240 := hA.r14.trans (r0_fa m rfl).symm
  have hm : Match E S245 st.data := by match_with using [S245] [hrsp, hr14] []
  ok_split w245_ok with k245 hbx hcx hdx hsi hdi hsp h14 r0 hww hrg
  walk_open hp w245 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 256 := (reg_of hm1 hdi).trans ((eval_ptr rfl 264).trans (r0_fa m rfl))
  have hnl : (Sym.load 0 1016 8).eval E = BitVec.ofNat 64 (nc m) := nc_load hpre hA.bd
  have hcx1 : reg st1.data .rcx = BitVec.ofNat 64 (nc m) := (reg_of hm1 hcx).trans hnl
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
  have hx : FieldPowers.xOf st1.data = (gl (inOf m) n).2 := by
    show pair (st1.data.regs.get64 .rdx) (st1.data.regs.get64 .rsi) = _
    rw [reg_of hm1 hdx, reg_of hm1 hsi]
    show pair (st.data.regs.get64 .rbx) (st.data.regs.get64 .r13) = _
    rw [hA.rbx, hA.r13]
    rfl
  have mT : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  have hg1 : FieldPowers.gOf st1.data = gS := by
    show word128 st1.data.dmem FieldMul.tableAddr = gS
    have hw : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) =
        word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) := fun o ho => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hE1.ro _ mT _ (by show o + i < 16; omega)
    have h0 := hw 0 (by decide)
    rw [BitVec.add_zero] at h0
    unfold word128
    rw [hw 8 (by decide), h0]
    exact ADEqT.gOf_eq hpre.img
  have hn16 : 16 * (reg st1.data .rcx).toNat ≤ 9223372036854775800 := by
    have hnc := hpre.c2
    have hnp := hpre.n32
    rw [hcx1, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mod_le _ _)) (by omega_only [hnc, hnp])
  refine call_leaf hpc1 hc.pw (pw_pre hpre hE1 hsp1 (o := 256) (by decide) hdi1 hn16)
    fun st2 hpc2 hsp2 hq => .done _ ?_
  exact pw_after hpre hA hf1 hk1 hm1.df hsp1 hdi1 hcx1 hx hg1
    ((reg_of hm1 h14).trans ((eval_ptr rfl 264).trans (r0_fa m rfl))) ((reg_of hm1 hbx).trans hnl) hpc2 hsp2 hq

end

end

end X86.Pilot.ADGrind
