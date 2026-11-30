module

public import X86.Pilot.LeafBalanceL779Kit
public import X86.Pilot.LeafBalanceLayerChi
public import X86.Pilot.LeafBalanceLayerPs

/-!
# `prove_balance`: a call to `free` from the body

An owned block `(p, n)` freed by a call from the frame's base (RSP `B - 8`) after a walk that wrote `FW m lim` in the
frame: `free`'s precondition (`freePre`), and after it (`afterFree`) what every cut keeps (`Body`), the bytes written
(`FrX`: the walk's, the block, the registry, `free`'s window below the frame), the registry kept at every other
byte (`LiveK`), the other owned blocks kept (`Own.erase`). `Own.sub`: `Own` of a sublist.
-/

namespace X86.Pilot.LeafBalanceFree

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes PSOk)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

omit [XHost] in
/-- **`Own` of a sublist.** -/
theorem Own.sub {d : DataMem} {rs rs' : List (BitVec 64 × Nat)} (h : Own K m d rs) (hs : rs'.Sublist rs) :
    Own K m d rs' :=
  ⟨fun r hr => h.live r (hs.subset hr), fun r hr => h.new r (hs.subset hr),
    h.sep.sublist (hs.append_right _), fun r hr => h.ps r (hs.subset hr), fun r hr => h.pc r (hs.subset hr)⟩

omit [XHost] in
/-- The owned blocks around one are apart from it. -/
theorem Own.around {d : DataMem} {A B' : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat}
    (h : Own K m d (A ++ (p, n) :: B')) : ∀ r ∈ A ++ B', SepR r (p, n) := by
  have hs := h.sep
  rw [List.append_assoc, List.pairwise_append, List.cons_append, List.pairwise_cons] at hs
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hs.2.2 r hr (p, n) (List.mem_cons_self ..)
  · exact sepR_symm (hs.2.1.1 r (List.mem_append_left _ hr))

omit [XHost] [AllocModel] in
/-- A byte of a range is the range's base plus its offset. -/
theorem at_off {p q : BitVec 64} : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- The bytes a free's step writes: the walk's in the frame, the block, the registry, `free`'s window. -/
def FrX (m : MachineData) (lim : List (Nat × Nat × Nat)) (p : BitVec 64) (n : Nat) (d1 : MachineData)
    (q : BitVec 64) : Prop :=
  FW m lim q ∨ InRange p n q ∨ InRange base size q ∨ InRange (win d1) stack q

/-- `free`'s window below a call from the frame's base: in the stack, below the frame. -/
theorem win_bw (hpre : Pre C I K m) (hK : 32 ≤ K) {d1 : MachineData} (hs1 : (rspOf d1).toNat = (B m).toNat - 8)
    {q : BitVec 64} (hq : InRange (win d1) (stack + 8) q) : BW K m q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hw : (win d1).toNat = (B m).toNat - 8 - stack := by
    unfold win; rw [toNat_below (by omega), hs1]
  rw [X86.Sym.inRange_iff (show (win d1).toNat + (stack + 8) ≤ 2 ^ 64 by omega), hw] at hq
  refine ⟨?_, by omega⟩
  rw [inStack_iff hpre, g4, g5]
  omega

/-- **`free`'s precondition** at a call from the frame's base: an owned live block, not null. -/
theorem freePre (hpre : Pre C I K m) (hK : 32 ≤ K) {st : MachineState} (hbd : Body K m st)
    {rs : List (BitVec 64 × Nat)} (hown : Own K m st.data.dmem rs) {p : BitVec 64} {n : Nat} (hr : (p, n) ∈ rs)
    (hn : n ≠ 0) (hB : Apart p n base size) {lim : List (Nat × Nat × Nat)} (hlim : limFix lim = true)
    {d1 : MachineData} (hf1 : SameOutside st.data.dmem d1.dmem (FW m lim)) (hk1 : Kept st.data.dmem d1.dmem)
    (hs1 : (rspOf d1).toNat = (B m).toNat - 8) (hdi : reg d1 .rdi = p) (hdf : d1.df = st.data.df) :
    FreePre d1 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨sNw, sG⟩ := LeafBalanceStepKit.stack_ok hpre
  have hw : (win d1).toNat = (B m).toNat - 8 - stack := by
    unfold win; rw [toNat_below (by omega), hs1]
  obtain ⟨wM, wN⟩ := stack_part hpre hbd (b := win d1) (n := stack + 8) (by rw [hw, g4]; omega)
    (by rw [hw, g4, g5]; omega)
  have hl1 : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (fwF_stack hpre hK hlim hx) (inRange_add base_nw hi)
  obtain ⟨o1, o2, o3⟩ := hown.live _ hr hn
  have hS := Own.apart hown hr hn (b := Stack K m) (by simp) (by simp only [Stack]; omega)
  refine ⟨⟨by rw [hs1]; omega, wM.of_kept hk1, wN, ?_, hdf.trans (hbd.df.trans hpre.stk.df)⟩, .inr ⟨n, ?_⟩⟩
  · exact (LeafBalanceLayer.apart_in sG.symm (by rw [hw, g4]; omega) (by rw [hw, g4, g5]; omega)).symm
  · rw [hdi]
    refine ⟨by rw [hl1]; exact o1, o2.of_kept hk1, o3, hB, ?_⟩
    exact LeafBalanceLayer.apart_in hS (by rw [hw, g4]; omega) (by rw [hw, g4, g5]; omega)

omit [XHost] in
/-- A vector's block's entry kept from the registry kept at data memory, its block agreeing. -/
theorem vecLive {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (he : 0 < e)
    (hb : Ag d d' (ptrAt d v) (capAt d v * e)) (hl : LiveK d d') :
    capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v) := fun hc => by
  obtain ⟨-, o2, o3, -⟩ := h.own hc
  have hn : 0 < capAt d v * e := Nat.mul_pos (Nat.pos_of_ne_zero hc) he
  have hs : (d.get? (ptrAt d v)).isSome := by have := o3 0 hn; rwa [BitVec.add_zero] at this
  have hs' : (d'.get? (ptrAt d v)).isSome := by have := hb.mapped o3 0 hn; rwa [BitVec.add_zero] at this
  exact hl _ hs hs' (by rw [o2]; simp)

omit [XHost] in
/-- **The prover state's vectors** through a change keeping their headers, their blocks and the registry. -/
theorem psOk_ag {d d' : DataMem} {p : BitVec 64} (h : PSOk d p)
    (hh : ∀ q, InRange (at' p 232) 48 q → d'.get? q = d.get? q) (hb : ∀ q, PsCap d p q → d'.get? q = d.get? q)
    (hl : LiveK d d') : PSOk d' p := by
  have e : at' (at' p 232) 24 = at' p 256 := by simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have c1 := StackOpenPs.word_in (o := 0) (by decide) hh
  have c2 := StackOpenPs.word_in (o := 24) (by decide) hh
  obtain ⟨p1, l1⟩ := StackOpenPs.hdr_in (o := 0) (by decide) hh
  obtain ⟨p2, l2⟩ := StackOpenPs.hdr_in (o := 24) (by decide) hh
  rw [LeafBalancePsKit.at_zero'] at c1 p1 l1
  rw [e] at c2 p2 l2
  have b1 : Ag d d' (ptrAt d (at' p 232)) (capAt d (at' p 232) * 16) := fun q hq => hb q (.inl (by
    rw [Nat.mul_comm]; exact hq))
  have b2 : Ag d d' (ptrAt d (at' p 256)) (capAt d (at' p 256) * 24) := fun q hq => hb q (.inr (by
    rw [Nat.mul_comm]; exact hq))
  exact ⟨vecAt_move h.stream (by decide) c1 p1 (Nat.le_of_eq l1) (vecLive h.stream (by decide) b1 hl) b1
      fun hc => (h.stream.own hc).2.2.2.2.2,
    vecAt_move h.merkle (by decide) c2 p2 (Nat.le_of_eq l2) (vecLive h.merkle (by decide) b2 hl) b2
      fun hc => (h.merkle.own hc).2.2.2.2.2⟩

omit [XHost] [AllocModel] in
/-- A byte apart from a nonempty range. -/
theorem notIn_of_sep {r b : BitVec 64 × Nat} (h : SepR r b) (hr : NoWrap r.1 r.2) (hb : NoWrap b.1 b.2)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) (hb0 : b.2 ≠ 0) : ¬InRange b.1 b.2 q := by
  have h0 : r.2 ≠ 0 := by unfold InRange at hq; omega
  exact LeafBalanceStepKit.apart_notIn (h h0 hb0) hr hb hq

/-- **After `free`**: what every cut keeps, the bytes written, the registry, the other owned blocks and the
transcript kept. -/
theorem afterFree (hpre : Pre C I K m) (hK : 32 ≤ K) {st : MachineState} (hbd : Body K m st)
    {A B' : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat} (hown : Own K m st.data.dmem (A ++ (p, n) :: B'))
    (hn : n ≠ 0) (hp0 : p ≠ 0) {lim : List (Nat × Nat × Nat)} (hlim : limFix lim = true) {d1 : MachineData}
    (hf1 : SameOutside st.data.dmem d1.dmem (FW m lim)) (hk1 : Kept st.data.dmem d1.dmem)
    (hs1 : (rspOf d1).toNat = (B m).toNat - 8) (hdi : reg d1 .rdi = p) (hrbp1 : reg d1 .rbp = reg st.data .rbp)
    (hdf1 : d1.df = st.data.df) {st2 : MachineState} (hq : FreePost d1 st2.data) (hrsp2 : rspOf st2.data = B m) :
    Body K m st2 ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg d1 r) ∧
      SameOutside st.data.dmem st2.data.dmem (FrX m lim p n d1) ∧
      LiveK st.data.dmem st2.data.dmem ∧ Own K m st2.data.dmem (A ++ B') ∧
      (∀ r ∈ A ++ B', Ag st.data.dmem st2.data.dmem r.1 r.2) ∧
      ∀ q, PsBytes st.data.dmem (psR m) q → st2.data.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨sNw, sG⟩ := LeafBalanceStepKit.stack_ok hpre
  have hmem : (p, n) ∈ A ++ (p, n) :: B' := List.mem_append_right _ (List.mem_cons_self ..)
  have hl1 : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (fwF_stack hpre hK hlim hx) (inRange_add base_nw hi)
  obtain ⟨o1, o2, o3⟩ := hown.live _ hmem hn
  have hlp : live d1.dmem (reg d1 .rdi) = some n := by rw [hdi, hl1]; exact o1
  obtain ⟨hgone, -, hlo, hfr, hsv⟩ := hq.2 n hlp (by rw [hdi]; exact hp0)
  rw [hdi] at hgone hlo hfr hsv
  have hrbp2 : reg st2.data .rbp = reg st.data .rbp := (hsv.1 .rbp rfl).trans hrbp1
  have hdf2 : st2.data.df = st.data.df := hsv.2.2.trans hdf1
  have hf : SameOutside st.data.dmem st2.data.dmem (FrX m lim p n d1) := hf1.trans hfr
  have hl : LiveK st.data.dmem st2.data.dmem :=
    LiveK.of_free (Nat.pos_of_ne_zero hn) hgone fun q hq => (hlo q hq).trans (hl1 q)
  -- where the written bytes lie
  have hXS : ∀ q, FrX m lim p n d1 q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange p n q ∨
      InRange base size q := fun q hq => by
    rcases hq with h | h | h | h
    · exact .inl (fwF_stack hpre hK hlim h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · refine .inl (win_bw hpre hK hs1 (q := q) ?_).1
      unfold InRange at h ⊢; omega
  have hSb : (Stack K m).2 ≠ 0 := by simp only [Stack]; omega
  -- a byte apart from the stack, the block and the registry is kept
  have hkeep : ∀ q, ¬InRange (Stack K m).1 (Stack K m).2 q → ¬InRange p n q → ¬InRange base size q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 h3 => hf q fun hx => by
    rcases hXS q hx with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  have hBk : ∀ i < n, ¬PsBytes st.data.dmem (psR m) (p + BitVec.ofNat 64 i) := hown.ps _ hmem
  have hBc : ∀ i < n, ¬PsCap st.data.dmem (psR m) (p + BitVec.ofNat 64 i) := hown.pc _ hmem
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    obtain ⟨-, h2, h3⟩ := hbd.psS q hq
    refine hkeep q h2 (fun hb => ?_) h3
    have := hBk _ (by unfold InRange at hb; exact hb)
    rw [at_off] at this
    exact this hq
  have h280 : ∀ q, InRange (psR m) 280 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inl hq))
  have hpcE := LeafBalanceStepKit.psCap_congr (LeafBalanceStepKit.hdr_of_280 h280)
  -- the other owned blocks
  have hsub : (A ++ B').Sublist (A ++ (p, n) :: B') :=
    List.Sublist.append_left (List.sublist_cons_self _ _) _
  have hown' := Own.sub hown hsub
  have hag : ∀ r ∈ A ++ B', Ag st.data.dmem st2.data.dmem r.1 r.2 := fun r hr q hq => by
    have h0 : r.2 ≠ 0 := by unfold InRange at hq; omega
    obtain ⟨-, -, rN⟩ := hown'.live r hr h0
    refine hkeep q ?_ ?_ ?_
    · exact LeafBalanceStepKit.apart_notIn (Own.apart hown' hr h0 (b := Stack K m) (by simp) hSb) rN sNw hq
    · exact notIn_of_sep (b := (p, n)) (Own.around hown r hr) rN o3 hq hn
    · intro hb
      have hs0 : size ≠ 0 := by unfold InRange at hb; omega
      exact LeafBalanceStepKit.apart_notIn (Own.apart hown' hr h0 (b := (base, size)) (by simp) hs0) rN base_nw hq
        hb
  have hownK : Own K m st2.data.dmem (A ++ B') :=
    Own.keep hown' (liveB hl hown' hag) hag (fun q h => ((ConstraintsProvePs.psBytes_congr hpsA q).mp h))
      fun q h => (hpcE q).mp h
  -- the prover state's vectors
  have hpsOk : PSOk st2.data.dmem (psR m) := by
    refine psOk_ag hbd.psOk (LeafBalanceStepKit.hdr_of_280 h280) (fun q hq => ?_) hl
    obtain ⟨h1, h2, -⟩ := hbd.pc q hq
    refine hkeep q h1 (fun hb => ?_) fun hb => ?_
    · have := hBc _ (by unfold InRange at hb; exact hb)
      rw [at_off] at this
      exact this hq
    · rcases hq with hq | hq
      · have hc : capAt st.data.dmem (at' (psR m) 232) ≠ 0 := fun h0 => by unfold InRange at hq; rw [h0] at hq; omega
        obtain ⟨-, -, -, nw, ab, -⟩ := hbd.psOk.stream.own hc
        exact LeafBalanceStepKit.apart_notIn ab nw base_nw (by rw [Nat.mul_comm]; exact hq) hb
      · have hc : capAt st.data.dmem (at' (psR m) 256) ≠ 0 := fun h0 => by unfold InRange at hq; rw [h0] at hq; omega
        obtain ⟨-, -, -, nw, ab, -⟩ := hbd.psOk.merkle.own hc
        exact LeafBalanceStepKit.apart_notIn ab nw base_nw (by rw [Nat.mul_comm]; exact hq) hb
  -- `Body`
  have hBS : ∀ q, InRange p n q → ¬InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    LeafBalanceStepKit.apart_notIn (Own.apart hown hmem hn (b := Stack K m) (by simp) hSb) o3 sNw hq
  have hsvX : ∀ p' ∈ svWs m, ∀ i < 8, ¬FrX m lim p n d1 (SA m + BitVec.ofNat 64 p'.1 + BitVec.ofNat 64 i) := by
    intro p' hp' i hi hx
    have hS := sv_stack hpre p' hp' i hi
    rcases hx with h | h | h | h
    · exact fwF_sv hpre hK hlim p' hp' i hi h
    · exact hBS _ h hS
    · exact LeafBalanceStepKit.stack_notBase hpre hS h
    · exact bw_sv hpre (X := fun q => InRange (win d1) stack q)
        (fun q hq => (win_bw hpre hK hs1 (q := q) (by unfold InRange at hq ⊢; omega)).2) p' hp' i hi h
  have hwsX : ∀ p' ∈ fixW m, ∀ i < 8, ¬FrX m lim p n d1 (B m + BitVec.ofNat 64 p'.1 + BitVec.ofNat 64 i) := by
    intro p' hp' i hi hx
    have hS := fix_stack hpre hK p' hp' i hi
    rcases hx with h | h | h | h
    · exact fwF_fix hpre hK hlim p' hp' i hi h
    · exact hBS _ h hS
    · exact LeafBalanceStepKit.stack_notBase hpre hS h
    · exact bw_fix hpre (X := fun q => InRange (win d1) stack q)
        (fun q hq => (win_bw hpre hK hs1 (q := q) (by unfold InRange at hq ⊢; omega)).2) p' hp' i hi h
  have hnewB : ∀ q, InRange p n q → m.dmem.get? q = none ∨ PsBlk m q := fun q hq => by
    have := hown.new _ hmem _ (by unfold InRange at hq; exact hq)
    exact (at_off (p := p) (q := q)) ▸ this
  have hmk := LeafBalancePsKit.mk_congr (d := st.data.dmem) (d' := st2.data.dmem) (p := psR m) fun q hq =>
    hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inr hq)))
  have hst := LeafBalancePsKit.st_congr (d := st.data.dmem) (d' := st2.data.dmem) (p := psR m) fun q hq =>
    hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inl (.inl hq))))
  have hb2 : Body K m st2 := by
    refine LeafBalanceStepKit.Body.keep hbd (X := FrX m lim p n d1) (fun q hq => ?_) hf (fun q hb hm hs => ?_)
      hsvX hwsX hpsOk ?_ hrsp2 (hrbp2.trans hbd.rbp) (hdf2.trans hbd.df) (fun q hq => ?_)
      (fun q hq => hbd.psV q (hq.elim (fun h => .inl ((hmk q).mp h)) fun h => .inr ((hst q).mp h)))
      (LeafBalanceStepKit.Body.pc_n4 hbd h280).1 (LeafBalanceStepKit.Body.pc_n4 hbd h280).2
      (LeafBalanceStepKit.Body.soMks hbd (LeafBalanceStepKit.hdr_of_280 h280) hmk).1
      (LeafBalanceStepKit.Body.soMks hbd (LeafBalanceStepKit.hdr_of_280 h280) hmk).2
    · rcases hXS q hq with h | h | h
      · exact .inr (.inl h)
      · rcases hnewB q h with h' | h'
        · exact .inr (.inr (.inr (.inl h')))
        · exact .inr (.inr (.inr (.inr (.inr h'))))
      · exact .inr (.inr (.inl h))
    · by_cases hin : InRange p n q
      · rcases hnewB q hin with h' | h'
        · rw [h'] at hm; exact absurd hm (by decide)
        · exact absurd h' hb
      · exact hsv.2.1 q hin (hk1 q hs)
    · rw [← hbd.ground]
      exact word_congr fun i hi => h280 _ (inRange_add hpre.psN (by omega))
    · obtain ⟨h1, h2, h3⟩ := hbd.psS q ((ConstraintsProvePs.psBytes_congr hpsA q).mp hq)
      exact ⟨by rw [hpsA q ((ConstraintsProvePs.psBytes_congr hpsA q).mp hq)]; exact h1, h2, h3⟩
  exact ⟨hb2, hsv.1, hf, hl, hownK, hag, hpsA⟩

end

end

end X86.Pilot.LeafBalanceFree
