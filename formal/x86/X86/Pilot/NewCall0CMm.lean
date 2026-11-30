module

public import X86.Pilot.NewCall0CSteps26
public import X86.Pilot.Memmove

/-!
# `New_call`: the challenges' vector, `memmove` one slot up

`mm_call`: from a walk's call of `memmove(p + 16 (s + 1), p + 16 s, 16 (n - s))` inside the vector at frame 592
(length `n`, `s < n`, room for one more), the walk writing the frame's 8..16 and 88..96: back at the return with `CB`,
the callee-saved registers, every byte but the walk's, the red zone's and the moved slots' kept, the moved words.
`LTop`: a live block ends below `2 ^ 64` (`memmove` asks it). `ins_elems`: the elements with slot `s` repeated.
-/

namespace X86.Pilot.NewCall0CMm

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1
  X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CKit X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CModel X86.Pilot.PushKit
  X86.Pilot.NewCall0CSteps21 X86.Pilot.NewCall0CSteps25

@[expose] public section

/-- **Slot `s` repeated**: the first `n + 1` elements, slot `j ≤ s` as before, slot `j > s` the one below it. -/
theorem ins_elems {f g : Nat → List (BitVec 64)} {n s : Nat} {A B : List E} {b : E}
    (hL : (List.range n).map f = ews (A ++ b :: B)) (hA : A.length = s)
    (h1 : ∀ j ≤ s, g j = f j) (h2 : ∀ j, s < j → j ≤ n → g j = f (j - 1)) :
    (List.range (n + 1)).map g = ews (A ++ b :: b :: B) := by
  have hn : n = s + 1 + B.length := by
    have := congrArg List.length hL
    simp only [List.length_map, List.length_range, ews, List.length_append, List.length_cons] at this
    omega
  have hq : ∀ j : Nat, ((List.range n).map f)[j]? = (ews (A ++ b :: B))[j]? := fun j => by rw [hL]
  unfold ews at hq ⊢
  subst hA
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map] at hq ⊢
  rcases Nat.lt_or_ge j A.length with hj | hj
  · have e := hq j
    rw [List.getElem?_range (by omega), Option.map_some] at e
    rw [List.getElem?_range (by omega), Option.map_some, h1 j (by omega)]
    rw [List.getElem?_append_left (by omega)] at e ⊢
    exact e
  rcases Nat.eq_or_lt_of_le hj with hj | hj
  · subst hj
    have e := hq A.length
    rw [List.getElem?_range (by omega), Option.map_some] at e
    rw [List.getElem?_range (by omega), Option.map_some, h1 _ (Nat.le_refl _)]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at e ⊢
    exact e
  rcases Nat.lt_or_ge n j with hj' | hj'
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega),
      List.getElem?_eq_none (by simp only [List.length_append, List.length_cons]; omega), Option.map_none,
      Option.map_none]
  · have e := hq (j - 1)
    rw [List.getElem?_range (by omega), Option.map_some] at e
    rw [List.getElem?_range (by omega), Option.map_some, h2 j (by omega) hj']
    rw [List.getElem?_append_right (by omega)] at e ⊢
    rw [show j - A.length = (j - 1 - A.length) + 1 by omega, List.getElem?_cons_succ]
    exact e

/-- A range inside a block. -/
theorem sub_in {p q : BitVec 64} {N a l : Nat} (hnw : p.toNat + N ≤ 2 ^ 64) (hs : a + l ≤ N)
    (h : InRange (p + BitVec.ofNat 64 a) l q) : InRange p N q := by
  by_cases hl : l = 0
  · subst hl
    exact absurd h PushLoopKit.not_in0
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  rw [inRange_iff hnw]
  omega

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem slot_eval (p : BitVec 64) (s : Nat) :
    BinOp.apply .add .W64 p (BinOp.apply .shl .W64 (BitVec.ofNat 64 s) (BitVec.ofNat 64 4)) =
      p + BitVec.ofNat 64 (16 * s) := by
  rw [shl_ofNat s (by decide), show s * 2 ^ 4 = 16 * s by omega]
  simp only [BinOp.apply, low_W64, ext_W64]

section
variable [AllocModel]

/-- A live block ends below `2 ^ 64` (as `ToBytes.LiveTop`). -/
def LTop : Prop :=
  ∀ (d : DataMem) (q : BitVec 64) (n : Nat), live d q = some n → n ≠ 0 → q.toNat + n < 2 ^ 64

end

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `memmove` call** one slot up inside the vector at frame 592, from a walk's leaf. -/
theorem mm_call {k ret : Nat} {env : Env}
    (hmv : Spec (Labels.label X86.Code.F.Memmove.sym) Memmove.Pre Memmove.Post) (htop : LTop)
    (hpre : Pre m) {st st1 : MachineState} (hB : CB m i d0 st) {n s : Nat} (hH : VH m d0 592 n st)
    (hsn : s < n) (hn : n < capAt st.data.dmem (vA m 592))
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 8, 16), (0, 88, 96)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8)
    (hrdi : reg st1.data .rdi = ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s + 16))
    (hrsi : reg st1.data .rsi = ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s))
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 (16 * (n - s)))
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Memmove.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim m [(0, 8, 16), (0, 88, 96)] q ∨
        ((R m).toNat ≤ q.toNat + 32 ∧ q.toNat < (R m).toNat + 8) ∨
        InRange (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s + 16)) (16 * (n - s)) q) →
      SameOutside st1.data.dmem st2.data.dmem (fun q => ((R m).toNat ≤ q.toNat + 32 ∧ q.toNat < (R m).toNat + 8) ∨
        InRange (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s + 16)) (16 * (n - s)) q) →
      Kept st.data.dmem st2.data.dmem → live st2.data.dmem = live st.data.dmem →
      (∀ o, o + 8 ≤ 16 * (n - s) →
        word st2.data.dmem (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s + 16 + o)) =
          word st.data.dmem (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s + o))) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have kG := hpre.kG
  unfold Apart at kG
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  have hc0 : capAt st.data.dmem (vA m 592) ≠ 0 := by omega
  have fb := hH.blk hc0
  have hc16 := hH.cap
  have htp := htop _ _ _ fb.lv (by have := fb.pos; omega)
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hz0 : Mapped d0 (Z m) (stack + KS + 8) := hpre.kMap.of_kept hB.k0
  have hY1 : ∀ q, InLim m [(0, 8, 16), (0, 88, 96)] q →
      (R m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 88 ≤ q.toNat ∧
        q.toNat < (R m).toNat + 96 := fun q hq => inLim_two hq
  generalize hp : ptrAt st.data.dmem (vA m 592) = p at *
  generalize hc : capAt st.data.dmem (vA m 592) = c at *
  have hnw := fb.nw
  unfold NoWrap at hnw
  have hlen : 16 * (n - s) < 2 ^ 64 := by omega
  have hd : Memcpy.dst st1.data = p + BitVec.ofNat 64 (16 * s + 16) := hrdi
  have hs : Memcpy.src st1.data = p + BitVec.ofNat 64 (16 * s) := hrsi
  have hl : Memcpy.len st1.data = 16 * (n - s) := by
    unfold Memcpy.len
    rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  have hzn : (Memcpy.zone st1.data).toNat = (R m).toNat - 32 := by
    unfold Memcpy.zone
    rw [hsp1, toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
    omega_only [g0, g3, hK]
  have hzd0 := part_ok hz0 hpre.kNw (Kept.refl _) (b := Memcpy.zone st1.data) (n := 48)
    (by omega_only [hzn, g0, g2, g3, hK]) (by omega_only [hzn, g0, g2, g3, hK])
  have frs : ∀ a, a + 16 * (n - s) ≤ c * 16 → ∀ j < 16 * (n - s),
      d0.get? (p + BitVec.ofNat 64 a + BitVec.ofNat 64 j) = none := fun a ha j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fb.fresh _ (by omega)
  have hpre1 : Memmove.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hzd0.1.of_kept hk01, hzd0.2, ?_, ?_, ?_, ?_⟩
    · rw [hd, hl]
      exact (fb.map.shift (by omega)).of_kept hk1
    · rw [hd, hl]
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hs, hl]
      exact (fb.map.shift (by omega)).of_kept hk1
    · rw [hs, hl]
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hd, hl, toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hs, hl, toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hd, hl]
      exact apart_fresh (by omega) (by decide) (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (frs _ (by omega)) hzd0.1
    · rw [hs, hl]
      exact apart_fresh (by omega) (by decide) (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (frs _ (by omega)) hzd0.1
    · rw [hsp1, hR8]
      omega_only [g5]
    · exact hdf1.trans (hB.cf.df.trans hpre.df)
  refine call_leaf hpc hmv hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hby, -, hfo, hsv⟩ := hQ
  rw [hd, hl] at hfo
  rw [hd, hs, hl] at hby
  have hblk : ∀ q, InRange (p + BitVec.ofNat 64 (16 * s + 16)) (16 * (n - s)) q → InRange p (c * 16) q :=
    fun q hq => sub_in hnw (by omega) hq
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun q => InLim m [(0, 8, 16), (0, 88, 96)] q ∨
      ((R m).toNat ≤ q.toNat + 32 ∧ q.toNat < (R m).toNat + 8) ∨
      InRange (p + BitVec.ofNat 64 (16 * s + 16)) (16 * (n - s)) q) :=
    (hf1.trans hfo).mono fun q hq => by
      rcases hq with hq | hq | hq
      · exact .inl hq
      · exact .inr (.inr hq)
      · rw [inRange_iff (by omega), hzn] at hq
        exact .inr (.inl (by omega))
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hlv2 : live st2.data.dmem = live st.data.dmem := live_congr fun j hj => hf2 _ fun hq => by
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega)
    rcases hq with hq | hq | hq
    · have := hY1 _ hq
      rw [e] at this
      omega
    · rw [e] at hq
      omega
    · have hrg := fb.rg
      unfold Apart at hrg
      have h' := hblk _ hq
      rw [inRange_iff hnw, e] at h'
      omega
  have hB2 : CB m i d0 st2 := by
    refine cb_move hpre hB hf2 (fun q hq => ?_) (fun q hq o ho => ?_) (hB.kp.trans hk2) (hsv.2.2.trans hdf1)
      (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) fun q _ => congrFun hlv2 q
    · rcases hq with hq | hq | hq
      · have := hY1 _ hq
        exact .inl (r_in_Z hpre (by omega) (by omega))
      · exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
      · exact .inr (.inr (fresh_at fb.fresh (hblk _ hq)))
    · have h832 : (o = 832 ∨ 1072 ≤ o) ∧ o + 8 ≤ 3392 := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      rcases hq with hq | hq | hq
      · have := hY1 _ hq
        omega
      · omega
      · have := fresh_out hpre hB fb.fresh (hblk _ hq)
        omega
  refine cont st2 hpc2 hB2 hsv.1 hf2 (hfo.mono fun q hq => by
      rcases hq with hq | hq
      · exact .inr hq
      · rw [inRange_iff (by omega), hzn] at hq
        exact .inl (by omega)) hk2 hlv2 fun o ho => ?_
  have hmS : Mapped st1.data.dmem (p + BitVec.ofNat 64 (16 * s)) (16 * (n - s)) :=
    (fb.map.shift (by omega)).of_kept hk1
  have hmD : Mapped st2.data.dmem (p + BitVec.ofNat 64 (16 * s + 16)) (16 * (n - s)) :=
    ((fb.map.shift (by omega)).of_kept hk1).of_kept hsv.2.1
  have e := word_of_bytesOf hby hmS hmD ho
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at e
  rw [e]
  refine keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
  have := hY1 q hq
  rw [toNat_add_ofNat _ _ (by omega)]
  refine Classical.byContradiction fun hc' => ?_
  have hin : InRange p (c * 16) q := by
    rw [inRange_iff hnw]
    omega
  have := fresh_out hpre hB fb.fresh hin
  omega

end

end X86.Pilot.NewCall0CMm
