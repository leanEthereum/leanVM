module

public import X86.Pilot.NewCall0CSteps41
public import X86.Pilot.NewCall0CSteps25
public import X86.Pilot.NewCall0CKit2
import all X86.Pilot.NewCall0CW1869
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the point's copy, element by element (1923)

`s1923`: element `j` of the point (its block at frame 368) copied to the copy's block (frame 1232's); RDX `-(j + 1)`
against RBP `-len`: back to 1923 at `j + 1`, or the copy's length (frame 88) set to `len` and 1932.
-/

namespace X86.Pilot.NewCall0CSteps42

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1869 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.PushKit
  X86.Pilot.NewCall0CSteps39 X86.Pilot.NewCall0CSteps25

@[expose] public section

theorem negsub {j : Nat} :
    BinOp.apply .sub .W64 (-BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = -BitVec.ofNat 64 (j + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

/-- An element of two words. -/
theorem elem2 (d : DataMem) (p : BitVec 64) (j : Nat) :
    elem d p 2 j = [word d (p + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0),
      word d (p + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8)] := by
  have e0 : 8 * (2 * j + 0) = 16 * j + 0 := by omega
  have e1 : 8 * (2 * j + 1) = 16 * j + 8 := by omega
  unfold elem
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [e0, e1, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]

/-- Element `j` of a vector of field elements. -/
theorem elem_of {d : DataMem} {p : BitVec 64} {xs : List E} (h : elems d p 2 xs.length = ews xs) {j : Nat}
    (hj : j < xs.length) : elem d p 2 j = [xs[j].1, xs[j].2] := by
  have := congrArg (fun l => l[j]?) h
  simp only [elems, ews, List.getElem?_map, List.getElem?_range, hj, Option.map_some,
    List.getElem?_eq_getElem hj, Option.some.injEq] at this
  exact this

theorem ews_take {xs : List E} {j : Nat} (hj : j < xs.length) :
    ews (xs.take (j + 1)) = ews (xs.take j) ++ [[xs[j].1, xs[j].2]] := by
  unfold ews
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append]
  rfl

theorem lsym' [Labels] {S : SState} {E : Env} {r o : Nat} {v : Sym} (h : loadSym S.mem r o 8 = v) :
    (loadSym S.mem r o 8).eval E = v.eval E := by
  rw [h]

variable [AllocModel] [XHost]

/-- **From 1923**: element `j` copied; to 1923 at `j + 1` or, the last, the length set and 1932. -/
theorem s1923 {k : Nat} (hp : Placed code k) : S1923 k := by
  intro m hpre hc i d0 j st h0 hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  have hmR0 : Mapped d0 (R m) 3392 := (mapR hpre hX.cb.k0).1
  obtain ⟨pt, hG, hN, hjl, h88, h96, hax, hcx, hdx, hbp⟩ := hX.gs
  have hlt : pt.length < 2 ^ 59 := by
    have h1 := hG.vg.le
    have h2 := hG.vg.cap
    omega
  have hkm : Kept m.dmem st.data.dmem := hX.cb.k0.trans hX.cb.kp
  have hcP : capAt st.data.dmem (vA m 360) ≠ 0 := by have := hG.vg.le; omega
  have hcQ : capAt st.data.dmem (vA m 1232) ≠ 0 := by have := hN.le; omega
  have hFP := hG.vg.blk hcP
  have hFQ := hN.blk hcQ
  have hPQ := hN.apP hcQ hcP
  have hQR := hN.apR hcQ
  have hel := hG.el
  have hPle := hG.vg.le
  have hP16 := hG.vg.cap
  have hQle := hN.le
  have hQ16 := hN.cap
  have hw56 : word st.data.dmem (R m + BitVec.ofNat 64 56) = ptrAt st.data.dmem (vA m 360) := by
    have e := hG.w56
    unfold PushKit.ptrAt
    rw [vA_add]
    exact e
  obtain ⟨P, eP⟩ : ∃ P, ptrAt st.data.dmem (vA m 360) = P := ⟨_, rfl⟩
  obtain ⟨Q, eQ⟩ : ∃ Q, ptrAt st.data.dmem (vA m 1232) = Q := ⟨_, rfl⟩
  obtain ⟨cP, ecP⟩ : ∃ c, capAt st.data.dmem (vA m 360) = c := ⟨_, rfl⟩
  obtain ⟨cQ, ecQ⟩ : ∃ c, capAt st.data.dmem (vA m 1232) = c := ⟨_, rfl⟩
  rw [eP, ecP] at hFP
  rw [eP] at hel hw56
  rw [ecP] at hPle hP16
  rw [eQ, ecQ] at hFQ hQR
  rw [eQ] at hax
  rw [ecQ] at hQle hQ16
  rw [eP, eQ, ecP, ecQ] at hPQ
  have hnwP := hFP.nw
  have hnwQ := hFQ.nw
  unfold NoWrap at hnwP hnwQ
  have hRP : Apart P (cP * 16) (R m) 3392 := apart_fresh hFP.pos (by decide) hFP.nw hFP.fresh hmR0
  have hRQ : Apart Q (cQ * 16) (R m) 3392 := apart_fresh hFQ.pos (by decide) hFQ.nw hFQ.fresh hmR0
  have hRP' := hRP
  have hRQ' := hRQ
  have hPQ' := hPQ
  unfold Apart at hRP' hRQ' hPQ'
  have hPj : (P + BitVec.ofNat 64 (16 * j)).toNat = P.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have hQj : (Q + BitVec.ofNat 64 (16 * j)).toNat = Q.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have hPm : Mapped st.data.dmem (P + BitVec.ofNat 64 (16 * j)) 16 := hFP.map.shift (by omega)
  have hQm : Mapped st.data.dmem (Q + BitVec.ofNat 64 (16 * j)) 16 := hFQ.map.shift (by omega)
  have hPn : NoWrap (P + BitVec.ofNat 64 (16 * j)) 16 := by unfold NoWrap; rw [hPj]; omega
  have hQn : NoWrap (Q + BitVec.ofNat 64 (16 * j)) 16 := by unfold NoWrap; rw [hQj]; omega
  let E := Env.ofMachine st.data [(R m, 3392), (P + BitVec.ofNat 64 (16 * j), 16), (Q + BitVec.ofNat 64 (16 * j), 16)]
    (fun _ => 0) (Host.addrOf (k + 1932)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hmR, hnR⟩, ⟨hPm, hPn⟩, ⟨hQm, hQn⟩] [hPj, hQj, hRP', hRQ', hPQ', hjl, hPle, hQle]
  have hm : Match E S1923c st.data := by
    have h0' : Match E (init [3392, 16, 16] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.r13.trans (eval_ptr rfl 1232).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine ((h0'.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias (r := 1) (o := 8) ?_).withAlias
      (r := 2) (o := 8) ?_
    · show BinOp.apply .add .W64 (E.load 0 56 8) (st.data.regs.get64 .rcx) = _
      rw [load_eq (r := 0) rfl hmR (by decide), Env.base_eq (b := P + BitVec.ofNat 64 (16 * j)) (n := 16) rfl, hw56,
        hcx, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rcx) = _
      rw [Env.base_eq (b := Q + BitVec.ofNat 64 (16 * j)) (n := 16) rfl, hax, hcx,
        show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
      simp only [BinOp.apply, low_W64, ext_W64]
  have hj64 : j + 1 < 2 ^ 64 := by omega
  have hl64 : pt.length < 2 ^ 64 := by omega
  -- element `j` copied, the rest kept
  have post : ∀ {S : SState} (st1 : MachineState) {lim : List (Nat × Nat × Nat)}, Match E S st1.data →
      writesWithin S (lim ++ [(2, 0, 16)]) = true → lim.all (fun x => x.1 == 0) = true → xbLim lim = true →
      (∀ q : BitVec 64, (∃ x ∈ lim, (R m).toNat + x.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + x.2.2) →
        (R m).toNat + 88 ≤ q.toNat ∧ q.toNat < (R m).toNat + 96) →
      S.regions[2]? = some 16 → loadSym S.mem 2 0 8 = .load 1 0 8 → loadSym S.mem 2 8 8 = .load 1 8 8 →
      rspOf st1.data = SP m → st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx →
      CB m i d0 st1 ∧ GS m i d0 pt st1 ∧ NV m d0 pt (j + 1) st1.data.dmem ∧ ptrAt st1.data.dmem (vA m 1232) = Q ∧
        word st1.data.dmem (vA m 96) = word st.data.dmem (vA m 96) := by
    intro S st1 lim hm1 ww hl0 hxb hlim hr2 w0 w8 hsp hbx1
    have hf1 := fr_blk2 hm1 hwf ww hl0 (by rw [hQj]; omega)
    have hk1 := hm1.kept hwf
    have hin : ∀ q, InRange (Q + BitVec.ofNat 64 (16 * j)) 16 q → InRange Q (cQ * 16) q := fun q hq =>
      slot_in hnwQ (by omega) hq
    obtain ⟨hB1, -, hlv1⟩ := cb_fresh_fr hpre hX.cb hFQ hxb (hf1.mono fun q hq => hq.imp id (hin q)) hk1 hm1.df hsp
    have hout : ∀ q, InRange Q (cQ * 16) q → q.toNat < (R m).toNat ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq =>
      fresh_out hpre hX.cb hFQ.fresh hq
    have hY : ∀ q, ((∃ x ∈ lim, (R m).toNat + x.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + x.2.2) ∨
        InRange (Q + BitVec.ofNat 64 (16 * j)) 16 q) →
        (R m).toNat + 88 ≤ q.toNat ∧ q.toNat < (R m).toNat + 96 ∨ InRange Q (cQ * 16) q := fun q hq =>
      hq.imp (hlim q) (hin q)
    have kw : ∀ o, 96 ≤ o → o + 8 ≤ 3392 → word st1.data.dmem (vA m o) = word st.data.dmem (vA m o) :=
      fun o h1 h2 => fw_keep hpre hf1 h2 fun q hq => by
        rcases hY q hq with h | h
        · omega_only [h, h1, h2]
        · have := hout q h
          omega_only [this, h1, h2]
    obtain ⟨hc1, hp1, -⟩ := hdr_eq (m := m) (d := st.data.dmem) (d' := st1.data.dmem) (o := 1232) (o' := 1232)
      (kw 1232 (by decide) (by decide)) (kw 1240 (by decide) (by decide)) (kw 1248 (by decide) (by decide))
    obtain ⟨hc1', hp1', -⟩ := hdr_eq (m := m) (d := st.data.dmem) (d' := st1.data.dmem) (o := 360) (o' := 360)
      (kw 360 (by decide) (by decide)) (kw 368 (by decide) (by decide)) (kw 376 (by decide) (by decide))
    have h344 := kw 344 (by decide) (by decide)
    have hG1 : GS m i d0 pt st1 := hG.keep hpre hf1 (fun q hq => by
        rcases hY q hq with h | h
        · exact gsok_of hpre hX.cb.k0 hkm hG (.inr (.inr ⟨by omega_only [h, g0, g2, g3, hK], by omega_only [h],
            by omega_only [h], by omega_only [h]⟩))
        · have h1 := hout q h
          have h2 := h
          rw [inRange_iff hnwQ] at h2
          refine ⟨by omega_only [h1], by omega_only [h1], fun _ hi => ?_, fun hi => ?_⟩
          · rw [eP, ecP, inRange_iff hnwP] at hi
            omega_only [hi, h2, hPQ']
          · rw [inRange_iff (by have := hG.blk.nw; unfold NoWrap at this; exact this)] at hi
            unfold Apart at hQR
            omega_only [hi, h2, hQR]) hk1 (fun q _ => congrFun hlv1 q) hbx1
    have hr2E : E.regions[2]? = some (Q + BitVec.ofNat 64 (16 * j), 16) := rfl
    have hw0 : word st1.data.dmem (Q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0) =
        word st.data.dmem (P + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0) :=
      (Sym.Match.word hm1 hwf hr2 hr2E (by decide)).trans ((lsym' w0).trans (load_eq (r := 1) rfl hPm (by decide)))
    have hw8 : word st1.data.dmem (Q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) =
        word st.data.dmem (P + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) :=
      (Sym.Match.word hm1 hwf hr2 hr2E (by decide)).trans ((lsym' w8).trans (load_eq (r := 1) rfl hPm (by decide)))
    have hjx : j < pt.length := hjl
    have hels : elems st1.data.dmem Q 2 (j + 1) = ews (pt.take (j + 1)) := by
      rw [elems_push' hf1 fun t ht hq => ?_, elem2, hw0, hw8, ← elem2, elem_of hel hjx, ews_take hjx]
      · have hN' := hN.el
        rw [eQ] at hN'
        rw [hN']
      · have hq' : InRange Q (cQ * 16) (Q + BitVec.ofNat 64 t) := inRange_add hFQ.nw (by omega)
        rcases hq with h | h
        · have := hlim _ h
          have := hout _ hq'
          omega
        · rw [inRange_iff hQn, hQj, toNat_add_ofNat _ _ (by omega)] at h
          omega
    refine ⟨hB1, hG1, ⟨by rw [hc1, ecQ]; exact hQle, by rw [hc1, ecQ]; exact hQ16, fun _ => ?_, fun _ => ?_,
      fun _ _ => ?_, fun _ => ?_, by rw [hp1, eQ]; exact hels⟩, by rw [hp1, eQ], kw 96 (by decide) (by decide)⟩
    · rw [hc1, hp1, eQ, ecQ]
      exact hFQ.keep hk1 (congrFun hlv1 _)
    · rw [hp1]
      exact hN.nz hcQ
    · rw [hc1, hp1, hc1', hp1', eQ, ecQ, eP, ecP]
      exact hPQ
    · rw [hc1, hp1, h344, eQ, ecQ]
      exact hQR
  ok_split w1923c_ok with kp0 cx0 dx0 si0 r130 sp0 a8 a0 rg0 ww0 kp1 cx1 dx1 si1 r131 sp1 b88 b8 b0 rg1 ww1
  walk_open hp w1923c hwf hX.pc hm [hbp, hdx, negsub, BitVec.toNat_neg] [hjl, hj64, hl64] as st1 hm1 hc1 hpc1
  · -- back to 1923 at `j + 1`
    have hne : pt.length ≠ j + 1 := by leaf_only hc1 [hbp, hdx, negsub, BitVec.toNat_neg] [hjl, hj64, hl64]
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    obtain ⟨hB1, hG1, hN1, hp1, h961⟩ := post (lim := []) st1 hm1 ww0 (by decide) (by decide)
      (fun q ⟨_, h, _⟩ => nomatch h)
      (by rw [rg0]; rfl) a0 a8 hsp (reg_all hm1 kp0 (q := .rbx) (by simp))
    have h881 : word st1.data.dmem (vA m 88) = word st.data.dmem (vA m 88) :=
      fw_keep hpre (fr_blk2 (lim := []) hm1 hwf ww0 (by decide) (by rw [hQj]; omega)) (by decide) fun q hq => by
        rcases hq with ⟨_, h, _⟩ | h
        · exact nomatch h
        · have := fresh_out hpre hX.cb hFQ.fresh (slot_in hnwQ (by omega) h)
          omega
    refine .done _ (.inl ⟨hpc1, hB1, by omega, (reg_of hm1 r130).trans (eval_ptr rfl 1232), pt, hG1, hN1, by omega,
      h881.trans h88, by rw [hp1, h961, h96, eQ], by rw [hp1]; exact (reg_all hm1 kp0 (q := .rax) (by simp)).trans hax,
      (reg_of hm1 cx0).trans ?_, (reg_of hm1 dx0).trans ?_, (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hbp⟩)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rcx) = _
      rw [hcx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
      congr 1
      omega
    · show BinOp.apply .sub .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
      rw [hdx, negsub]
  · -- the last: the length set, to 1932
    have heq : pt.length = j + 1 := by leaf_only hc1 [hbp, hdx, negsub, BitVec.toNat_neg] [hjl, hj64, hl64]
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    obtain ⟨hB1, hG1, hN1, hp1, h961⟩ := post (lim := [(0, 88, 96)]) st1 hm1 ww1 (by decide) (by decide)
      (fun q hq => inLim (by decide) hq) (by rw [rg1]; rfl) b0 b8 hsp (reg_all hm1 kp1 (q := .rbx) (by simp))
    have hr0 : w1923c.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    refine .done _ (.inr ⟨hpc1, hB1, (reg_of hm1 r131).trans (eval_ptr rfl 1232), pt, hG1, by rw [heq]; exact hN1,
      (Sym.Match.word hm1 hwf hr0 rfl (by decide)).trans ((lsym b88).trans ?_), by rw [hp1, h961, h96, eQ]⟩)
    show BinOp.apply .sub .W64 (E.load 0 88 8) (BinOp.apply .sub .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1)) = _
    rw [load_eq (r := 0) rfl hmR (by decide), show R m + BitVec.ofNat 64 88 = vA m 88 from rfl, h88, hdx, negsub,
      heq]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega

end

end X86.Pilot.NewCall0CSteps42
