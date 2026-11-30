module

public import X86.Pilot.WitPAsB

/-!
# `Witness::prove`'s head: `add_scalar`'s call (342 to 343)

From the call site `A342` (cut 338's state `st`, the call `st1`) by `add_scalar`'s contract (`CallFrame.free`: the
stream's old block freed): what the head keeps (`hk343`), the objects past the call (`kp343`), the blocks they own
(`ob343s`); with the transcript (`trB_send`) cut 343 (`call342`), for the head's model (`headC`), whose output
value is `dot`'s.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' psOf PSOk PsBytes esAt)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.StackOpenModel (Mv)
open X86.Pilot.ConstraintsProveCuts (SBk MBk PsCap)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_ps bd_gone aG stkR nb2 mapped_get none_of_kept)

@[expose] public section

/-- A vector's block is data memory. -/
theorem ownV_data [AllocModel] {m : MachineData} {d : DataMem} {v : BitVec 64} {xs : List V} (h : OwnV m d v xs) :
    ∀ i < (vb d v).2, (d.get? ((vb d v).1 + BitVec.ofNat 64 i)).isSome := fun i hi => by
  have hc0 : capAt d v ≠ 0 := fun h0 => by simp only [vb, h0, Nat.zero_mul] at hi; omega
  exact (h.1.own hc0).2.2.1 i hi

/-- A vector's block by its words is data memory. -/
theorem ownS_data [AllocModel] {m : MachineData} {d : DataMem} {c p n : BitVec 64} {xs : List V}
    (h : OwnS m d c p n xs) : ∀ i < c.toNat * 16, (d.get? (p + BitVec.ofNat 64 i)).isSome := fun i hi => by
  have hc0 : c.toNat ≠ 0 := fun h0 => by rw [h0] at hi; omega
  exact (h.1.own hc0).2.2.1 i hi

theorem e1464 (m : MachineData) : at' (ab m 1440) 24 = ab m 1464 := by
  unfold ab
  rw [ConstraintsProvePs.at_at']

section
variable [XHost] [AllocModel]

/-- **The caller's words miss `add_scalar`'s writes.** -/
theorem asWs {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) (fz : FsZ m st.data.dmem) (cs : CS m 8 st st1) :
    ∀ p ∈ svWs m, ∀ j < 8, ¬AsX m st.data.dmem st1.data (PB m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj hx
  have gm := geo hpre (by omega)
  have h0 := gm.h0
  have h8 := gm.h8
  have pb := gm.pb
  have hp48 : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (PB m + BitVec.ofNat 64 (p.1 + j)).toNat = (PB m).toNat + (p.1 + j) :=
    toNat_add_ofNat _ _ (by omega_only [pb, h8, hp48, hj])
  have hst : InRange (Stack K m).1 (Stack K m).2 (PB m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine stack_in hpre (by omega) (b := PB m + BitVec.ofNat 64 (p.1 + j)) (n := 1)
      (by rw [e]; omega_only [pb, h0, hp48, hj]) (by rw [e]; omega_only [pb, h0, hp48, hj]) ?_
    have := StackOpenPs.inR (a := PB m + BitVec.ofNat 64 (p.1 + j)) (o := 0) (n := 1) (by decide)
    rwa [BitVec.add_zero] at this
  rcases hx with hx | hx | hx
  · exact hcWs hK hpre bd cs (o := 32) (n := 0) (w := stack + 384) ⟨by decide, by decide, by omega_only [hK]⟩ p hp
      j hj hx
  · exact nb2 hpre.psS hpre.psN (stkR hpre (by omega)).2.1 (StackOpenPs.inR_shift (o := 24) hx (by decide)) hst
  · exact stk_notS (by omega) hpre fz.2.2.1 hst hx

/-- **What the head keeps**, back from `add_scalar`. -/
theorem hk343 {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 st2 : MachineState} (A : A342 C R K k m seg rl st st1) (h : AsC m st st1 st2.data)
    (bd2 : Body K m st2) (sep2 : ∃ dg, Sep K m dg st2.data.dmem) (fz2 : FsZ m st2.data.dmem)
    (hrbp : reg st2.data .rbp = reg st.data .rbp) : HK K m seg rl st2 := by
  have q := A.a.q
  have bd := q.hk.bd
  have fz := q.hk.fz
  have kf : ∀ x, 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x hx =>
    as_fw hK hpre bd fz h hx
  have o784 : NPs m st.data.dmem (vb st.data.dmem (at' (B m) 784)).1 (vb st.data.dmem (at' (B m) 784)).2 :=
    q.hk.onp _ (List.mem_cons_self ..)
  have o808 : NPs m st.data.dmem (vb st.data.dmem (at' (B m) 808)).1 (vb st.data.dmem (at' (B m) 808)).2 :=
    q.hk.onp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hn : ∀ o, NPs m st.data.dmem (vb st.data.dmem (at' (B m) o)).1 (vb st.data.dmem (at' (B m) o)).2 →
      ∀ x, InRange (ptrAt st.data.dmem (G m + BitVec.ofNat 64 (32 + o)))
        (capAt st.data.dmem (G m + BitVec.ofNat 64 (32 + o)) * 16) x → ¬SBk st.data.dmem (psP m) x :=
    fun o hno x hx => nps_sbk hno (by
      show InRange (ptrAt st.data.dmem (at' (B m) o)) (capAt st.data.dmem (at' (B m) o) * 16) x
      rw [aG]; exact hx)
  have sgv := q.hk.seg
  have rlv := q.hk.rl
  rw [aG] at sgv rlv
  refine ⟨bd2, sep2, q.hk.sgL, q.hk.rlL, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrbp.trans q.hk.rbp, fz2,
    ?_⟩
  · rw [aG]; exact as_own hK hpre bd fz h (by decide) (by decide) sgv (hn 784 o784)
  · rw [aG]; exact as_own hK hpre bd fz h (by decide) (by decide) rlv (hn 808 o808)
  · exact (kf 32 (by decide)).trans q.hk.sg
  · exact (kf 552 (by decide)).trans q.hk.sl
  · exact (kf 80 (by decide)).trans q.hk.args.ps
  · exact (kf 336 (by decide)).trans q.hk.args.self
  · exact (kf 184 (by decide)).trans q.hk.args.depth
  · exact (kf 136 (by decide)).trans q.hk.args.seg
  · exact (kf 160 (by decide)).trans q.hk.args.inst
  · exact (kf 208 (by decide)).trans q.hk.args.cmp
  · exact (kf 192 (by decide)).trans q.hk.args.cmn
  · rw [old_eq fun o ho => by rcases ho with rfl | rfl | rfl | rfl <;> exact kf _ (by decide)]
    intro r hr
    simp only [old, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact nps_as hK hpre q.hk.sep fz h o784 (ownV_data q.hk.seg)
    · exact nps_as hK hpre q.hk.sep fz h o808 (ownV_data q.hk.rl)

/-- **The objects past `add_scalar`.** -/
theorem kp343 {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 st2 : MachineState} (A : A342 C R K k m seg rl st st1) (h : AsC m st st1 st2.data)
    (hrbx : reg st2.data .rbx = reg st.data .rbx) : K343 m seg rl st2 := by
  have q := A.a.q
  have bd := q.hk.bd
  have fz := q.hk.fz
  have kf : ∀ x, 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x hx =>
    as_fw hK hpre bd fz h hx
  have ob := q.ob
  have n8224 : NPs m st.data.dmem (vb st.data.dmem (ab m 8224)).1 (vb st.data.dmem (ab m 8224)).2 :=
    ob.ps _ (List.mem_cons_self ..)
  have n128 : NPs m st.data.dmem (fw m st.data.dmem 128) ((fw m st.data.dmem 416).toNat * 16) :=
    ob.ps _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have n1440 : NPs m st.data.dmem (vb st.data.dmem (ab m 1440)).1 (vb st.data.dmem (ab m 1440)).2 :=
    ob.ps _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have n1464 : NPs m st.data.dmem (vb st.data.dmem (ab m 1464)).1 (vb st.data.dmem (ab m 1464)).2 :=
    ob.ps _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have hn : ∀ o, NPs m st.data.dmem (vb st.data.dmem (at' (B m) o)).1 (vb st.data.dmem (at' (B m) o)).2 →
      ∀ x, InRange (ptrAt st.data.dmem (G m + BitVec.ofNat 64 (32 + o)))
        (capAt st.data.dmem (G m + BitVec.ofNat 64 (32 + o)) * 16) x → ¬SBk st.data.dmem (psP m) x :=
    fun o hno x hx => nps_sbk hno (by
      show InRange (ptrAt st.data.dmem (at' (B m) o)) (capAt st.data.dmem (at' (B m) o) * 16) x
      rw [aG]; exact hx)
  obtain ⟨c1, c2, c3⟩ := q.kp.kp.claim
  rw [e1464] at c2
  have c1' := c1
  have c2' := c2
  unfold ab at c1' c2'
  rw [aG] at c1' c2'
  have e16 : ab m 8224 + BitVec.ofNat 64 16 = ab m 8240 := by
    unfold ab at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨⟨(kf 544 (by decide)).trans q.kp.kp.o544, (kf 536 (by decide)).trans q.kp.kp.t536, ?_, ?_, ?_⟩, ?_,
    (kf 120 (by decide)).trans q.kp.n120, hrbx.trans q.kp.rbx⟩, ?_⟩
  · show OwnV m st2.data.dmem (at' (B m) 1440) _
    rw [aG]
    exact as_own hK hpre bd fz h (by decide) (by decide) c1' (hn 1440 n1440)
  · rw [e1464]
    show OwnV m st2.data.dmem (at' (B m) 1464) _
    rw [aG]
    exact as_own hK hpre bd fz h (by decide) (by decide) c2' (hn 1464 n1464)
  · rw [← c3]
    have e48 : at' (ab m 1440) 48 = G m + BitVec.ofNat 64 (32 + 1488) := by
      unfold ab; rw [ConstraintsProvePs.at_at', aG]
    rw [e48]
    refine StackOpenHead.esAt_congr fun o ho => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact as_word hK hpre bd fz h (by omega) (by omega)
  · rw [kf 416 (by decide), kf 128 (by decide), kf 424 (by decide)]
    exact as_ownS hK hpre h q.kp.wws fun x hx => nps_sbk n128 hx
  · rw [kf 408 (by decide), kf 400 (by decide), kf 528 (by decide)]
    have hO : OwnS m st.data.dmem (fw m st.data.dmem 408) (fw m st.data.dmem 400) (fw m st.data.dmem 528)
        (eqSumsM (shapeOf m) (cmOf m) (instOf m)) := by
      rw [A.a.w408, A.a.w400, A.a.w528, ← e16]
      exact ownS_of q.words
    refine as_ownS hK hpre h hO fun x hx => nps_sbk n8224 ?_
    rw [A.a.w400, A.a.w408] at hx
    exact hx

/-- **The blocks owned past `add_scalar`.** -/
theorem ob343s {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 st2 : MachineState} (A : A342 C R K k m seg rl st st1) (h : AsC m st st1 st2.data) :
    OwnB m st2.data.dmem (old m st2.data.dmem) (ob343 m st2.data.dmem) := by
  have q := A.a.q
  have bd := q.hk.bd
  have fz := q.hk.fz
  have kf : ∀ x, 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x hx =>
    as_fw hK hpre bd fz h hx
  have eold : old m st2.data.dmem = old m st.data.dmem :=
    old_eq fun o ho => by rcases ho with rfl | rfl | rfl | rfl <;> exact kf _ (by decide)
  have eob : ob343 m st2.data.dmem = ob328 m st.data.dmem := by
    unfold ob343 ob328
    rw [kf 400 (by decide), kf 408 (by decide), kf 128 (by decide), kf 416 (by decide),
      vb_fw (kf 1440 (by decide)) (kf 1448 (by decide)), vb_fw (kf 1464 (by decide)) (kf 1472 (by decide)),
      A.a.w400, A.a.w408]
    rfl
  obtain ⟨c1, c2, -⟩ := q.kp.kp.claim
  rw [e1464] at c2
  rw [eold, eob]
  refine ⟨q.ob.sep, q.ob.old, fun r hr => nps_as hK hpre q.hk.sep fz h (q.ob.ps r hr) ?_⟩
  simp only [ob328, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ownV_data q.words
  · exact ownS_data q.kp.wws
  · exact ownV_data c1
  · exact ownV_data c2

/-- **`add_scalar`'s call** (342 to 343), for the head's model. -/
theorem call342 {Wt : Type} {layer : Wt → Shape → Nat → Claim → Tables → Mv (Claim × Tables)}
    {oo : List V → List V → List V → Mv (List V)} {oi : Shape → List (BitVec 64) → Claim → Mv (List V)}
    {R : Rep (headC Wt layer oo oi)} {K k : Nat} (hK : 400 ≤ K)
    (has : Spec (Labels.label addL) AddScalar.Pre AddScalar.Post) {m : MachineData}
    (hpre : Pre (headC Wt layer oo oi) R K m) {seg rl : List V} {st st1 : MachineState}
    (A : A342 (headC Wt layer oo oi) R K k m seg rl st st1) :
    Eventually stepX (H343 (headC Wt layer oo oi) R K k m seg rl) st1 := by
  have q := A.a.q
  have bd := q.hk.bd
  have fz := q.hk.fz
  have pok := q.tr.2
  refine CallFrame.free (env := Env.ofMachine st1.data [] (fun _ => 0) 0) (hcCf hK hpre bd A.cs) ⟨A.pc, A.ret⟩ has
    (asPre hK hpre bd q.tr fz A.cs A.rdi) (X := AsX m st.data.dmem st1.data)
    (Rf := InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data))
    (fun d' hq => ⟨as_fr hK hpre ⟨A.cs, A.rdi, hq⟩, hq.2.2.2.2.2.2⟩) (asWs hK hpre bd fz A.cs)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have h : AsC m st st1 st2.data := ⟨A.cs, A.rdi, hq⟩
  have bd2 := asBody hK hpre bd fz h hsp2 hcf2
  have sep2 := asSep hK hpre bd q.hk.sep fz h bd2
  have hlo : FieldPowers.lo (owOf (headC Wt layer oo oi) m seg rl).2 = reg st1.data .rsi := by
    rw [A.rsi, A.a.rax]; rfl
  have hhi : FieldPowers.hi (owOf (headC Wt layer oo oi) m seg rl).2 = reg st1.data .rdx := by
    rw [A.rdx, A.a.rdx]; rfl
  have hps := as_send hK hpre bd q.hk.sep fz h hlo hhi
  have tr2 := trB_send q.tr A.seg fz.2.1 hps (as_psok hK hpre bd fz pok h)
  have fz2 := as_fz hK hpre bd q.hk.sep fz pok h hps
  have hrk : ∀ r ∈ [Reg64.rbx, .rbp], reg st2.data r = reg st.data r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hcs2 .rbx rfl).trans (A.rk .rbx (by simp))
    · exact (hcs2 .rbp rfl).trans (A.rk .rbp (by simp))
  exact ⟨hpc2, hk343 hK hpre A h bd2 sep2 fz2 (hrk .rbp (by simp)), tr2, kp343 hK hpre A h (hrk .rbx (by simp)),
    (hcs2 .r15 rfl).trans A.r15, ob343s hK hpre A h⟩

/-- **Cut 336 to 343**: the words' capacity at 408, the segments' branch, `add_scalar` when more than one segment. -/
theorem s336 {Wt : Type} {layer : Wt → Shape → Nat → Claim → Tables → Mv (Claim × Tables)}
    {oo : List V → List V → List V → Mv (List V)} {oi : Shape → List (BitVec 64) → Claim → Mv (List V)}
    {R : Rep (headC Wt layer oo oi)} {K k : Nat} (hp : Placed X86.Code.F.Prove.code k) (hK : 400 ≤ K)
    (has : Spec (Labels.label addL) AddScalar.Pre AddScalar.Post) :
    HStep (headC Wt layer oo oi) R K (H336 (headC Wt layer oo oi) R K k) (H343 (headC Wt layer oo oi) R K k) := by
  intro m hpre seg rl st a
  refine Eventually.bind (s336a hp hK hpre a) fun st1 h1 => ?_
  refine Eventually.bind (s338w hp hK hpre h1) fun st2 h2 => ?_
  rcases h2 with h2 | h2
  · exact .done _ h2
  · exact call342 hK has hpre h2

end

end

end X86.Pilot.WitPHead
