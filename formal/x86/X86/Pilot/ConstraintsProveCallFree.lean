module

public import X86.Pilot.ConstraintsProveCall

/-!
# `constraints::prove`: what a cut keeps through `free` of an owned block

`free(r)` (and a callee freeing an owned block `r`) writes as a call does (`CallX`) and the block's bytes, keeps data
memory outside the block and the registry except at the block's base. Through it: `Body` (`body_free`) and the other
owned blocks (`heap_free`); the transcript's bytes and its vectors' blocks miss owned blocks (`Heap.ps`, `Heap.pc`).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.ConstraintsProveDefs X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProvePs
open X86.Pilot.StackOpenDefs (PsBytes at')

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHostV] in
/-- A vector whose header words are kept, its block's registry entry and data memory kept. -/
theorem vec_keep' {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (h0 : word d' v = word d v)
    (h8 : word d' (v + BitVec.ofNat 64 8) = word d (v + BitVec.ofNat 64 8))
    (h16 : word d' (v + BitVec.ofNat 64 16) = word d (v + BitVec.ofNat 64 16))
    (hlv : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hM : capAt d v ≠ 0 → Mapped d' (ptrAt d v) (capAt d v * e)) : VecAt d' v e := by
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [h0]
  have hp : ptrAt d' v = ptrAt d v := h8
  have hl : lenAt d' v = lenAt d v := by unfold lenAt; rw [h16]
  refine ⟨by rw [hl, hc]; exact h.le, by rw [hc]; exact h.capOk, fun hc0 => ?_⟩
  rw [hc] at hc0 ⊢
  rw [hp]
  obtain ⟨a, b, -, d1, e1, f⟩ := h.own hc0
  exact ⟨a, (hlv hc0).trans b, hM hc0, d1, e1, f⟩

omit [XHostV] [AllocModel] in
/-- A nonempty range's first byte. -/
theorem self_in {a : BitVec 64} {n : Nat} (h : n ≠ 0) : InRange a n a := by
  unfold InRange; simp only [BitVec.sub_self, BitVec.toNat_zero]; omega

omit [XHostV] [AllocModel] in
/-- An `OldFree` byte is not data memory at the entry off the prover state's old blocks. -/
theorem old_not {q : BitVec 64} (h : OldFree m q) (hd : (m.dmem.get? q).isSome) (hp : ¬PsBlocks m q) : False := by
  rcases h with h | h
  · rw [h] at hd; exact absurd hd (by simp)
  · exact hp h

/-- **What every cut keeps, through a call freeing an owned block `r`**: its writes `CallX` or in the block, data
memory kept outside the block, the registry outside the block's base; it may also write the slot. -/
theorem body_free (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {bs : List (BitVec 64 × Nat)}
    (hH : Heap K m st.data.dmem bs) {r : BitVec 64 × Nat} (hr : r ∈ bs) (hr0 : r.2 ≠ 0) {d' : MachineData}
    {pc : Int64} {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem X)
    (hX : ∀ q, X q → CallX K m st.data.dmem q ∨ InRange r.1 r.2 q ∨ InRange (outP m) 48 q)
    (hk : KeptOut st.data.dmem d'.dmem (InRange r.1 r.2))
    (hlv : ∀ q, q ≠ r.1 → live d'.dmem q = live st.data.dmem q) (hdf : d'.df = st.data.df)
    (hsp : rspOf d' = G m) (hbp : reg d' .rbp = SA m + 40#64) : Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, h2, h3, hw, hs, -⟩ := geo hpre
  obtain ⟨pA, pN⟩ := ps_stack hpre
  have pN' := pN
  unfold NoWrap at pN'
  have hnX : ∀ q, (st.data.dmem.get? q).isSome → ¬InRange base size q → ¬Lo K m q → ¬InRange r.1 r.2 q →
      ¬InRange (outP m) 48 q → ¬X q :=
    fun q a b c e o hx => (hX q hx).elim (callX_not (fun _ h => h) a b c) fun h => h.elim e o
  have hps : ∀ q, PsBytes st.data.dmem (psP m) q → d'.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf q (hnX q (hB.psD q hq).1 (hB.psD q hq).2 (hB.psSt q hq) (hH.ps r hr q hq) (hB.psO q hq))
  have hpw : ∀ o, o + 8 ≤ 280 → word d'.dmem (psP m + BitVec.ofNat 64 o) =
      word st.data.dmem (psP m + BitVec.ofNat 64 o) := fun o ho => word_congr fun i hi => hps _ (.inl (by
    rw [inRange_iff pN, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega))
  -- The transcript's vectors' blocks miss `r`.
  have hcap : ∀ (v : BitVec 64) (e : Nat), 0 < e → VecAt st.data.dmem v e → capAt st.data.dmem v ≠ 0 →
      (∀ q, InRange (ptrAt st.data.dmem v) (e * capAt st.data.dmem v) q → ¬InRange r.1 r.2 q) →
      live d'.dmem (ptrAt st.data.dmem v) = live st.data.dmem (ptrAt st.data.dmem v) ∧
        Mapped d'.dmem (ptrAt st.data.dmem v) (capAt st.data.dmem v * e) := fun v e he hv hc0 hmiss => by
    obtain ⟨-, -, hm, hnw, -, -⟩ := hv.own hc0
    have hpos : 0 < capAt st.data.dmem v * e := Nat.mul_pos (Nat.pos_of_ne_zero hc0) he
    refine ⟨hlv _ fun he' => hmiss _ (self_in (by rw [Nat.mul_comm]; omega)) (by rw [he']; exact self_in hr0),
      fun i hi => hk _ (fun hin => hmiss _ ?_ hin) (hm i hi)⟩
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [Nat.mul_comm]; omega), toNat_add_ofNat _ _ (by omega)]
    rw [Nat.mul_comm]
    omega
  have hv : ∀ o e, 0 < e → o + 24 ≤ 280 → VecAt st.data.dmem (at' (psP m) o) e →
      (∀ q, InRange (ptrAt st.data.dmem (at' (psP m) o)) (e * capAt st.data.dmem (at' (psP m) o)) q →
        ¬InRange r.1 r.2 q) → VecAt d'.dmem (at' (psP m) o) e :=
    fun o e he ho h hmiss => vec_keep' h (hpw o (by omega))
      (by simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpw (o + 8) (by omega))
      (by simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpw (o + 16) (by omega))
      (fun hc0 => (hcap _ e he h hc0 hmiss).1) (fun hc0 => (hcap _ e he h hc0 hmiss).2)
  refine ⟨hsp, hbp, hB.saves.keep hf fun p hp i hi hx => ?_, hdf.trans hB.df, ?_, fun q hn hq => ?_, ?_,
    ⟨hv 232 16 (by decide) (by decide) hB.psOk.stream fun q hq => hH.pc r hr q (.inl hq),
      hv 256 24 (by decide) (by decide) hB.psOk.merkle fun q hq => hH.pc r hr q (.inr hq)⟩,
    fun q hq => hB.psSt q ((psBytes_congr hps q).mp hq), fun q hq => by
      have hq' := (psBytes_congr hps q).mp hq
      exact ⟨by rw [hps q hq']; exact (hB.psD q hq').1, (hB.psD q hq').2⟩,
    fun q hq => hB.psO q ((psBytes_congr hps q).mp hq), (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).1,
    (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).2.1, (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).2.2.1,
    (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).2.2.2.1, (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).2.2.2.2⟩
  · have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (SA m).toNat + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    have hWS : (W K m).toNat + 48 ≤ (SA m).toNat := by omega
    have hb := stk_byte hpre hB (q := SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ⟨by omega, by omega⟩
    refine hnX _ hb.1 hb.2 (fun ⟨_, b⟩ => by rw [e] at b; omega) (fun hin => ?_) (fun hin => ?_) hx
    · have hA := blk_wr hH hr (w := Stack K m) (by simp [wrL]) hr0 (by show stack + K + 8 ≠ 0; omega)
      have hnw := (hH.map r hr).2
      unfold Apart at hA
      unfold NoWrap at hnw
      rw [inRange_iff hnw, e] at hin
      simp only [Stack] at hA
      omega
    · have hA : Apart (outP m) 48 (W K m) (stack + K + 8) :=
        Sep.ap hpre.wSep (i := 0) (j := 1) (by decide) (by simp [wrL]) (by simp [wrL])
          (by show stack + K + 8 ≠ 0; omega)
      have onw : NoWrap (outP m) 48 := (hpre.wMap (outP m, 48) (by simp)).2
      unfold Apart at hA
      rw [inRange_iff onw, e] at hin
      unfold NoWrap at onw
      omega
  · refine (hB.fr.trans hf).mono fun q h => h.elim id fun hx => ?_
    rcases hX q hx with (h | h | h) | h | h
    · refine .inl ⟨Stack K m, by simp [wrL], ?_⟩
      obtain ⟨a, b⟩ := h
      show InRange (W K m) (stack + K + 8) q
      rw [inRange_iff (by omega)]
      omega
    · exact .inl ⟨(base, size), by simp [wrL], h⟩
    · exact Classical.byContradiction fun hw => hw (.inr (.inl ((hB.fr q hw).symm.trans h)))
    · exact .inr (blk_new hH hr h)
    · exact .inl ⟨(outP m, 48), by simp [wrL], h⟩
  · exact hk q (fun hin => old_not (blk_new hH hr hin) hq hn) (hB.ko q hn hq)
  · intro q hq hn
    rw [hlv q fun he => old_not (blk_new hH hr (by rw [he]; exact self_in hr0)) hq hn]
    exact hB.lv q hq hn

omit [XHostV] in
/-- **The other owned blocks, through a call freeing the first one.** -/
theorem heap_free {st : MachineState} (hB : Body K m st) {r : BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)}
    (hH : Heap K m st.data.dmem (r :: bs)) (hr0 : r.2 ≠ 0) {d' : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d' X)
    (hX : ∀ q, X q → CallX K m st.data.dmem q ∨ InRange r.1 r.2 q ∨ InRange (outP m) 48 q)
    (hk : KeptOut st.data.dmem d' (InRange r.1 r.2)) (hlv : ∀ q, q ≠ r.1 → live d' q = live st.data.dmem q) :
    Heap K m d' bs := by
  have hr : r ∈ r :: bs := List.mem_cons_self
  have hps : ∀ q, PsBytes st.data.dmem (psP m) q → d'.get? q = st.data.dmem.get? q := fun q hq =>
    hf q fun hx => (hX q hx).elim (callX_not (fun _ h => h) (hB.psD q hq).1 (hB.psD q hq).2 (hB.psSt q hq))
      fun h => h.elim (hH.ps r hr q hq) (hB.psO q hq)
  have hsep := List.pairwise_cons.mp hH.sep
  -- An owned block in `bs` misses `r`.
  have hmiss : ∀ r' ∈ bs, ∀ q, InRange r'.1 r'.2 q → ¬InRange r.1 r.2 q := fun r' hr' q h1 h2 => by
    have n1 := (hH.map r' (List.mem_cons_of_mem _ hr')).2
    have n2 := (hH.map r hr).2
    unfold NoWrap at n1 n2
    have hr0 : r.2 ≠ 0 := by intro h0; unfold InRange at h2; omega
    have hr0' : r'.2 ≠ 0 := by intro h0; unfold InRange at h1; omega
    have hA := hsep.1 r' (List.mem_append_left _ hr') hr0 hr0'
    unfold Apart at hA
    rw [inRange_iff n1] at h1
    rw [inRange_iff n2] at h2
    omega
  refine ⟨(List.pairwise_cons.mp hH.sep).2, fun r' hr' => hH.new r' (List.mem_cons_of_mem _ hr'), fun r' hr' => ?_,
    fun r' hr' hn => ?_, fun r' hr' q hq => hH.ps r' (List.mem_cons_of_mem _ hr') q ((psBytes_congr hps q).mp hq),
    fun r' hr' q hq => hH.pc r' (List.mem_cons_of_mem _ hr') q ((psCap_congr hps q).mp hq),
    fun r' hr' => hH.rg r' (List.mem_cons_of_mem _ hr')⟩
  · obtain ⟨hm, hnw⟩ := hH.map r' (List.mem_cons_of_mem _ hr')
    refine ⟨fun i hi => hk _ (hmiss r' hr' _ ?_) (hm i hi), hnw⟩
    unfold NoWrap at hnw
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [hlv _ fun he => hmiss r' hr' r'.1 (self_in hn) (by rw [he]; exact self_in hr0)]
    exact hH.live r' (List.mem_cons_of_mem _ hr') hn

end

end

end X86.Pilot.ConstraintsProveKit
