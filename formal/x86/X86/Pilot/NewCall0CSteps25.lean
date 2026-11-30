module

public import X86.Pilot.NewCall0CSteps24
import all X86.Pilot.NewCall0CW1661
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers, the challenge stored (1719)

`s1719`: the challenge (RAX, RDX) stored at its slot (R15), the length one up; the next sample (1694) or the layer
done (1727, `layer1_eq`). `vf_store`: a vector's element written and its length one up (`elems_set2`, `ews_set`).
`store1719`: what the loop keeps through the store.
-/

namespace X86.Pilot.NewCall0CSteps25

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1661 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17 X86.Pilot.NewCall0CSteps21 X86.Pilot.NewCall0CSteps23 X86.Pilot.PushKit

@[expose] public section

/-- A walk's frame over region 0's ranges and region 1. -/
theorem fr_blk1 [Labels] {d m' : MachineData} {B p : BitVec 64} {n : Nat} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d [(B, 3392), (p, n)] vars ret) S m')
    (hwf : (Env.ofMachine d [(B, 3392), (p, n)] vars ret).WF)
    (hw : writesWithin S (lim ++ [(1, 0, n)]) = true) (hl : lim.all (fun x => x.1 == 0) = true)
    (hnw : p.toNat + n ≤ 2 ^ 64) :
    SameOutside d.dmem m'.dmem fun q =>
      (∃ x ∈ lim, B.toNat + x.2.1 ≤ q.toNat ∧ q.toNat < B.toNat + x.2.2) ∨ InRange p n q :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨x, hx, b', sz', hbq, h1, h2⟩ => by
    rcases List.mem_append.mp hx with hx | hx
    · have h0 := beq_iff_eq.mp (List.all_eq_true.mp hl x hx)
      have e : some (B, 3392) = some (b', sz') := by rw [← hbq, h0]; rfl
      cases e
      exact .inl ⟨x, hx, h1, h2⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      have e : some (p, n) = some (b', sz') := hbq
      cases e
      dsimp only at h1 h2
      exact .inr (by rw [inRange_iff hnw]; omega)

/-- A slot of 16 bytes inside a block. -/
theorem slot_in {p q : BitVec 64} {N s : Nat} (hnw : p.toNat + N ≤ 2 ^ 64) (hs : 16 * s + 16 ≤ N)
    (h : InRange (p + BitVec.ofNat 64 (16 * s)) 16 q) : InRange p N q := by
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  rw [inRange_iff hnw]
  omega

/-- **Element `j` set** where the bytes written are its own or outside the first `n`. -/
theorem elems_set2 {d d' : DataMem} {p : BitVec 64} {w n j : Nat} (hj : j < n) (hnw : NoWrap p (8 * (w * n)))
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (p + BitVec.ofNat 64 (8 * (w * j))) (8 * w) q ∨ ¬InRange p (8 * (w * n)) q) :
    elems d' p w n = (elems d p w n).set j (elem d' p w j) := by
  apply List.ext_getElem
  · simp [elems]
  · intro t h1 h2
    simp only [elems, List.length_map, List.length_range] at h1
    rw [List.getElem_set]
    split
    · next h => subst h; simp [elems]
    · next h =>
      simp only [elems, List.getElem_map, List.getElem_range]
      unfold elem
      refine List.map_congr_left fun i hi => hf.word fun k hk hin => ?_
      have hi' := List.mem_range.mp hi
      have b1 := bound h1 hi' hk
      have b2 : w * j + w ≤ w * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
      have b3 : t < j → w * t + w ≤ w * j := fun h => by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
      have b4 : j < t → w * j + w ≤ w * t := fun h => by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
      unfold NoWrap at hnw
      rcases hX _ hin with hin | hin
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hin
        rcases Nat.lt_or_gt_of_ne h with h' | h'
        · have := b4 h'; omega
        · have := b3 h'; omega
      · apply hin
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
        omega

/-- The words of a list of field elements with one replaced. -/
theorem ews_set (A B : List E) (w v : E) : (ews (A ++ w :: B)).set A.length [v.1, v.2] = ews (A ++ v :: B) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    unfold ews at ih ⊢
    rw [List.cons_append, List.cons_append, List.map_cons, List.map_cons, List.length_cons, List.set_cons_succ, ih]

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A vector's element written, its length one up**: slot `s` of the vector at 592 (below its length plus one,
inside its capacity) and the frame's length word. -/
theorem vf_store (hpre : Pre m) {st st' : MachineState} (hB : CB m i d0 st) {n s : Nat} {A B : List E} {w v : E}
    (hV : VH m d0 592 n st) (hn : n < capAt st.data.dmem (vA m 592))
    (hel : elems st.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 (n + 1) = ews (A ++ w :: B)) (hA : A.length = s)
    (hf : SameOutside st.data.dmem st'.data.dmem fun q =>
      ((R m).toNat + 608 ≤ q.toNat ∧ q.toNat < (R m).toNat + 616) ∨
        InRange (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s)) 16 q)
    (hl : word st'.data.dmem (R m + BitVec.ofNat 64 608) = BitVec.ofNat 64 (n + 1))
    (ha : word st'.data.dmem (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s)) = v.1)
    (hb : word st'.data.dmem (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s) + BitVec.ofNat 64 8) = v.2)
    (hk : Kept st.data.dmem st'.data.dmem) (hlv : live st'.data.dmem = live st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : VF m d0 592 (A ++ v :: B) st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have h0 : capAt st.data.dmem (vA m 592) ≠ 0 := by omega
  have hF := hV.blk h0
  have hnw := hF.nw
  unfold NoWrap at hnw
  have hc16 := hV.cap
  have hL := congrArg List.length hel
  simp only [elems, ews, List.length_map, List.length_range, List.length_append, List.length_cons] at hL
  have hlen : (A ++ v :: B).length = n + 1 := by
    simp only [List.length_append, List.length_cons]
    omega
  have hs : s < n + 1 := by omega
  have kw : ∀ o, (o = 32 ∨ o = 592 ∨ o = 600) →
      word st'.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) := fun o ho =>
    keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      rw [r_off hpre (by omega)]
      rcases hq with hq | hq
      · omega
      · have := fresh_out hpre hB hF.fresh (slot_in hnw (by omega) hq)
        omega
  have ec : capAt st'.data.dmem (vA m 592) = capAt st.data.dmem (vA m 592) := by
    unfold capAt vA
    rw [kw 592 (by decide)]
  have ep : ptrAt st'.data.dmem (vA m 592) = ptrAt st.data.dmem (vA m 592) := by
    rw [ptr_w, ptr_w]
    exact kw 600 (by decide)
  have e16 : vA m 592 + BitVec.ofNat 64 16 = R m + BitVec.ofNat 64 608 := by
    unfold vA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have el : lenAt st'.data.dmem (vA m 592) = n + 1 := by
    unfold lenAt
    rw [e16, hl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hel' : elems st'.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 (n + 1) =
      (elems st.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 (n + 1)).set s
        (elem st'.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 s) :=
    elems_set2 hs (by unfold NoWrap; omega) hf fun q hq => by
      rcases hq with hq | hq
      · refine .inr fun hi => ?_
        have := fresh_out hpre hB (fun j hj => hF.fresh j (by omega)) hi
        omega
      · exact .inl (by rw [show 8 * (2 * s) = 16 * s by omega]; exact hq)
  have he : elem st'.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 s = [v.1, v.2] := by
    show [word st'.data.dmem (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (8 * (2 * s + 0))),
      word st'.data.dmem (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (8 * (2 * s + 1)))] = _
    rw [show 8 * (2 * s + 0) = 16 * s by omega, show 8 * (2 * s + 1) = 16 * s + 8 by omega,
      show BitVec.ofNat 64 (16 * s + 8) = BitVec.ofNat 64 (16 * s) + BitVec.ofNat 64 8 from BitVec.ofNat_add _ _,
      ← BitVec.add_assoc, ha, hb]
  refine ⟨⟨by rw [el, hlen], by rw [ec, hlen]; omega, by rw [ec]; exact hV.cap, fun _ => ?_, fun _ => ?_,
    fun _ => ?_, fun _ => ?_⟩, ?_⟩
  · rw [ec, ep]
    exact hF.keep hk (congrFun hlv _)
  · rw [ep]
    exact hV.nz h0
  · rw [ec, ep, hbx]
    exact hV.apR h0
  · rw [ec, ep, kw 32 (by decide)]
    exact hV.apH h0
  · rw [ep, hlen, hel', hel, he, ← hA]
    exact ews_set A B w v

/-- **What the samples' loop keeps through the store** of sample `s` at its slot and the length one up. -/
theorem store1719 (hpre : Pre m) {st st1 : MachineState} (hB : CB m i d0 st) (hs : HL m i d0 st)
    {t s l : Nat} {pt : List E} {x : WS} {r : List E × WS} {y : WS} {w : E}
    (hin : LyIn m i d0 t s l pt x r y st) (hH : VH m d0 592 (r.1.length + s) st)
    (hcap : r.1.length + s < capAt st.data.dmem (vA m 592))
    (hel : elems st.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 (r.1.length + s + 1) =
      ews ((smps s y).1 ++ w :: r.1))
    (hT : TM m i (smps (s + 1) y).2 st.data.dmem)
    (hf : SameOutside st.data.dmem st1.data.dmem fun q =>
      ((R m).toNat + 608 ≤ q.toNat ∧ q.toNat < (R m).toNat + 616) ∨
        InRange (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s)) 16 q)
    (hl : word st1.data.dmem (R m + BitVec.ofNat 64 608) = BitVec.ofNat 64 (r.1.length + s + 1))
    (ha : word st1.data.dmem (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s)) =
      (X86.Model.Sponge.sample (smps s y).2.1).2.1)
    (hb : word st1.data.dmem (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s) + BitVec.ofNat 64 8) =
      (X86.Model.Sponge.sample (smps s y).2.1).2.2)
    (hk : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df) (hrsp : rspOf st1.data = SP m)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12) :
    CB m i d0 st1 ∧ HL m i d0 st1 ∧ word st1.data.dmem (vA m 80) = BitVec.ofNat 64 l ∧
      word st1.data.dmem (vA m 56) = BitVec.ofNat 64 (stp l) ∧
      word st1.data.dmem (vA m 104) = BitVec.ofNat 64 (16 * r.1.length) ∧ VF m d0 480 pt st1 ∧ VA m 480 592 st1 ∧
      VF m d0 592 ((smps (s + 1) y).1 ++ r.1) st1 ∧ TM m i (smps (s + 1) y).2 st1.data.dmem := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  obtain ⟨-, -, -, -, h80, h56, h104, hV4, hva⟩ := hin
  have h0 : capAt st.data.dmem (vA m 592) ≠ 0 := by omega
  have hF := hH.blk h0
  have hnw := hF.nw
  unfold NoWrap at hnw
  have hsl : ∀ q, InRange (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s)) 16 q →
      InRange (ptrAt st.data.dmem (vA m 592)) (capAt st.data.dmem (vA m 592) * 16) q :=
    fun q hq => slot_in hnw (by omega) hq
  obtain ⟨hB1, -, hlv⟩ := cb_fresh_fr hpre hB hF (lim := [(0, 608, 616)]) (by decide) (hf.mono fun q hq => by
    rcases hq with hq | hq
    · exact .inl ⟨_, List.mem_singleton_self _, hq.1, hq.2⟩
    · exact .inr (hsl q hq)) hk hdf hrsp
  have hout : ∀ q, (((R m).toNat + 608 ≤ q.toNat ∧ q.toNat < (R m).toNat + 616) ∨
      InRange (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s)) 16 q) →
      ((R m).toNat + 608 ≤ q.toNat ∧ q.toNat < (R m).toNat + 616) ∨ q.toNat < (R m).toNat ∨
        (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
    rcases hq with hq | hq
    · exact .inl hq
    · exact .inr (fresh_out hpre hB hF.fresh (hsl q hq))
  have kw : ∀ o, o + 8 ≤ 608 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
      word st.data.dmem (R m + BitVec.ofNat 64 o) := fun o ho =>
    keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := hout q hq
      rw [r_off hpre (by omega)]
      omega
  have ec : ∀ o, (o = 480 ∨ o = 592) → capAt st1.data.dmem (vA m o) = capAt st.data.dmem (vA m o) ∧
      ptrAt st1.data.dmem (vA m o) = ptrAt st.data.dmem (vA m o) := fun o ho => by
    refine ⟨?_, ?_⟩
    · unfold capAt vA
      rw [kw o (by omega)]
    · rw [ptr_w, ptr_w]
      exact kw (o + 8) (by omega)
  have hva' : VA m 480 592 st1 := by
    unfold VA at hva ⊢
    rw [(ec 480 (.inl rfl)).1, (ec 480 (.inl rfl)).2, (ec 592 (.inr rfl)).1, (ec 592 (.inr rfl)).2]
    exact hva
  refine ⟨hB1, hs.keep hpre hf (fun q hq => ?_) hk (fun q _ => congrFun hlv q) hbx h12,
    (kw 80 (by decide)).trans h80, (kw 56 (by decide)).trans h56, (kw 104 (by decide)).trans h104,
    hV4.keep hpre (by decide) hf (fun q hq => ?_) hk (fun q _ => congrFun hlv q) hbx, hva', ?_,
    hT.keep hpre hf fun q hq => by have := hout q hq; omega⟩
  · rcases hq with hq | hq
    · exact hlok_stk hpre hB hs (by omega) (by omega)
    · have hq' := hsl q hq
      have := fresh_out hpre hB hF.fresh hq'
      exact ⟨apart_nin (hH.apR h0) hF.nw hs.blk.nw hq', apart_nin (hH.apH h0) hF.nw hs.hb.nw hq', by omega⟩
  · rcases hq with hq | hq
    · refine ⟨by omega, by omega, fun h4 hi => ?_⟩
      have := fresh_out hpre hB (hV4.blk h4).fresh hi
      omega
    · have hq' := hsl q hq
      have := fresh_out hpre hB hF.fresh hq'
      exact ⟨by omega, by omega, fun h4 => apart_nin (hva h4 h0).symm hF.nw (hV4.blk h4).nw hq'⟩
  · have e : (smps (s + 1) y).1 ++ r.1 = (smps s y).1 ++ (X86.Model.Sponge.sample (smps s y).2.1).2 :: r.1 := by
      rw [smps_snoc, List.append_assoc, List.singleton_append]
    rw [e]
    exact vf_store hpre hB hH hcap hel (smps_len s y) hf hl ha hb hk hlv hbx

variable [XHost]

/-- **The challenge stored** (1719 to 1694 or 1727). -/
theorem s1719 {k : Nat} (hp : Placed code k) : S1719 k := by
  intro m hpre hc i d0 ts st hm0 hX
  obtain ⟨t, s⟩ := ts
  dsimp only at hX ⊢
  obtain ⟨g0, -, g2, g3, -, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  obtain ⟨l, pt, x, r, y, w, hin, h14, hbp, hH, hcap, hel, h15, hT, hch⟩ := hX.ly
  have hsp : s < stp l := hin.2.2.2.1
  have hl2 : stp l ≤ 2 := by rcases stp_cases l with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  have h0c : capAt st.data.dmem (vA m 592) ≠ 0 := by omega
  have hF := hH.blk h0c
  have hnw := hF.nw
  unfold NoWrap at hnw
  have hc16 := hH.cap
  have hsN : (st.data.regs.get64 .r15).toNat = (ptrAt st.data.dmem (vA m 592)).toNat + 16 * s := by
    rw [h15, toNat_add_ofNat _ _ (by omega)]
  have hnS : (st.data.regs.get64 .r15).toNat + 16 ≤ 2 ^ 64 := by omega
  have hfr : ∀ j < 16, d0.get? (st.data.regs.get64 .r15 + BitVec.ofNat 64 j) = none := fun j hj => by
    rw [h15, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hF.fresh _ (by omega)
  have hmS : Mapped st.data.dmem (st.data.regs.get64 .r15) 16 := by
    rw [h15]
    exact hF.map.shift (by omega)
  have hpR := apart_fresh (by decide) (by decide) hnS hfr (mapR hpre hX.cb.k0).1
  unfold Apart at hpR
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .r15, 16)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hmR, hnR⟩, ⟨hmS, hnS⟩] [hpR]
  have hm : Match E S1719c st.data := by
    have h0 : Match E (init [3392, 16] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      (r := 1) (o := 0) ?_
    show st.data.regs.get64 .r15 = _
    rw [Env.base_eq (b := st.data.regs.get64 .r15) (n := 16) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have l56 : E.load 0 56 8 = BitVec.ofNat 64 (stp l) :=
    (load_eq (r := 0) rfl hmR (by decide)).trans hin.2.2.2.2.2.1
  have hr14 : (Sym.bin .add .W64 (.reg .r14) (.lit 1)).eval E = BitVec.ofNat 64 (s + 1) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [h14, addN]
  have hrbp : (Sym.bin .add .W64 (.reg .rbp) (.lit 1)).eval E = BitVec.ofNat 64 (r.1.length + s + 1) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
    rw [hbp, addN]
  ok_split w1719c_ok with kp0 bp0 r140 sp0 rg0 w608 ws0 ws8 ww0
  walk_open hp w1719c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  all_goals
    have hr0 : w1719c.S0.regions[0]? = some 3392 := by rw [rg0]; rfl
    have hr1 : w1719c.S0.regions[1]? = some 16 := by rw [rg0]; rfl
    have hf1 := fr_blk1 hm1 hwf ww0 (lim := [(0, 608, 616)]) (by decide) hnS
    have hfs : SameOutside st.data.dmem st1.data.dmem fun q =>
        ((R m).toNat + 608 ≤ q.toNat ∧ q.toNat < (R m).toNat + 616) ∨
          InRange (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s)) 16 q := hf1.mono fun q hq => by
      rcases hq with ⟨z, hz, h1, h2⟩ | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        subst hz
        exact .inl ⟨h1, h2⟩
      · rw [h15] at hq
        exact .inr hq
    have hl : word st1.data.dmem (R m + BitVec.ofNat 64 608) = BitVec.ofNat 64 (r.1.length + s + 1) := by
      rw [Sym.Match.word hm1 hwf hr0 rfl (by decide), w608]
      exact hrbp
    have ha : word st1.data.dmem (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s)) =
        (X86.Model.Sponge.sample (smps s y).2.1).2.1 := by
      have e := Sym.Match.word hm1 hwf hr1 rfl (o := 0) (by decide)
      rw [ws0, h15, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
      rw [e]
      exact congrArg Prod.fst hch
    have hb : word st1.data.dmem (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s) + BitVec.ofNat 64 8) =
        (X86.Model.Sponge.sample (smps s y).2.1).2.2 := by
      have e := Sym.Match.word hm1 hwf hr1 rfl (o := 8) (by decide)
      rw [ws8, h15] at e
      rw [e]
      exact congrArg Prod.snd hch
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    have h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp0 (q := .r12) (by simp)
    obtain ⟨hB1, hs1, w80, w56, w104, hV4, hva, hV5, hT1⟩ := store1719 hpre hX.cb hX.hs hin hH hcap hel hT hfs hl
      ha hb (hm1.kept hwf) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)) hbx h12
  · -- the next sample
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.reg .r14) (.lit 1)).eval E) (E.load 0 56 8))) = true at h
    rw [Bool.not_eq_true', hr14, l56] at h
    have hne : s + 1 ≠ stp l := fun e => by
      rw [← e] at h
      simp [CmpOp.apply] at h
    obtain ⟨h1, h2, h3, -⟩ := hin
    exact .done _ (.inl ⟨hpc1, hB1, ⟨hX.lt.1, by omega⟩,
      ⟨l, pt, x, r, y, ⟨h1, h2, h3, by omega, w80, w56, w104, hV4, hva⟩, (reg_of hm1 r140).trans hr14,
      (reg_of hm1 bp0).trans hrbp, hV5, hT1⟩, hX.y4, hX.dp, hs1⟩)
  · -- the layer done
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.reg .r14) (.lit 1)).eval E) (E.load 0 56 8))) = false at h
    rw [Bool.not_eq_false', hr14, l56] at h
    have heq : s + 1 = stp l := by
      have e : BitVec.ofNat 64 (s + 1) = BitVec.ofNat 64 (stp l) := by
        simpa only [CmpOp.apply, low_W64, beq_iff_eq] using h
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    obtain ⟨h1, h2, h3, -⟩ := hin
    have hly : layer1 (cIn m i).z l pt x = some ((smps (s + 1) y).1 ++ r.1, (smps (s + 1) y).2) := by
      rw [layer1_eq, heq]
      change (rscL m i l pt x).bind (fun r => (skL m i l r.2).bind fun y =>
        some ((smps (stp l) y).1 ++ r.1, (smps (stp l) y).2)) = _
      rw [h2, Option.bind_some, h3, Option.bind_some]
    exact .done _ (.inr ⟨hpc1, hB1, hX.lt.1, ⟨l, pt, x, _, _, h1, hly, w80, w56, hV4, hV5, hva, hT1⟩, hX.y4,
      hX.dp, hs1⟩)

end

end X86.Pilot.NewCall0CSteps25
