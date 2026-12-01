module

public import X86.Pilot.SdLoop
public meta import X86.Code.F.Statement_statement_digest_33f03de4
public meta import X86.Sym

/-!
# `statement_digest`: the copy and the append

From `T77`: `w77` copies the pair at R14 to `Z + 48` and calls `spec_extend(&bytes, Z + 48, Z + 64)` (`extCallLv`):
the vector holds the next two words' bytes, the registry as `RegOk` says (`call77`, to `A84`); `w84` sets R14 to the
next cursor and jumps to the head (`back84`).
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4 X86.Pilot.SdWalks
open X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.PushKit

@[expose] public section

/-- A byte inside a mapped range. -/
theorem mapped_at {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (hnw : NoWrap a n)
    (h1 : a.toNat ≤ q.toNat) (h2 : q.toNat < a.toNat + n) : (d.get? q).isSome := by
  unfold NoWrap at hnw
  have := hm (q.toNat - a.toNat) (by omega)
  rwa [show a + BitVec.ofNat 64 (q.toNat - a.toNat) = q from
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)] at this

theorem wB_length (w : BitVec 64) : (wB w).length = 8 := by simp [wB]

theorem flatMap_wB_length : ∀ l : List (BitVec 64), (l.flatMap wB).length = 8 * l.length
  | [] => rfl
  | w :: l => by
    rw [List.flatMap_cons, List.length_append, wB_length, flatMap_wB_length l, List.length_cons]
    omega

theorem bsP_length (m : MachineData) (dw : Nat → BitVec 64) {p : Nat} (hp : p ≤ 8 + (nC m + 1)) :
    (bsP m dw p).length = 16 * p := by
  unfold bsP
  rw [flatMap_wB_length, List.length_take, allW_length]
  omega

theorem wsL_off {m : MachineData} {dw : Nat → BitVec 64} {c cw : BitVec 64} {p : Nat × BitVec 64}
    (hp : p ∈ wsL m dw c cw) : p.1 = 24 ∨ p.1 = 32 ∨ p.1 = 40 ∨ (104 ≤ p.1 ∧ p.1 ≤ 280) := by
  simp only [wsL, ws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hp
  rcases hp with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | ⟨t, ht, rfl⟩ <;> simp <;> omega

section
variable [AllocModel]

/-- The callees' window, as a number. -/
theorem wcN {m : MachineData} (g : Geo m) (d : DataMem) :
    (Wc Gv (mH m d)).toNat = (Z m).toNat - (stack + 240) := by
  have hZ := g.hZ; have h0 := g.h0
  show (rspOf m - BitVec.ofNat 64 (stack + 264 + 256)).toNat = _
  rw [toNat_below (by omega)]
  omega

variable [XHostV]

/-- A byte of the frame below the header: in the window, data memory at the head, off the header and the registry. -/
theorem inWin {m : MachineData} (hpre : Pre m) (g : Geo m) {dw : Nat → BitVec 64} {d0 : DataMem} {c cw : BitVec 64}
    (fx : Fx m dw d0 c cw) {q : BitVec 64} (h1 : (Z m).toNat + 8 ≤ q.toNat) (h2 : q.toNat < (Z m).toNat + 72) :
    InRange (Wc Gv (mH m d0)) (stack + Gv.c + 256) q ∧ ((mH m d0).dmem.get? q).isSome ∧
      ¬InRange (V Gv (mH m d0)) 24 q ∧ ¬InRange base size q := by
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0; have e0 := g.e0
  have hw := wcN g d0
  have z72 := zN g (a := 72) (by omega_only [])
  have kG := hpre.kG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at kG
  unfold NoWrap at b0
  obtain ⟨zM, zN0⟩ := kPart g hpre.kMap fx.k0 (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  refine ⟨?_, mapped_at zM zN0 (by omega) (by omega), ?_, ?_⟩
  · show InRange (Wc Gv (mH m d0)) (stack + 264 + 256) q
    rw [inRange_iff (by rw [hw]; omega_only [hZ, h0, e0]), hw]
    omega_only [h1, h2, hZ, h0]
  · rw [vZ, inRange_iff (by rw [z72]; omega_only [hZ, h0, e0]), z72]
    omega
  · rw [inRange_iff b0]
    omega_only [h1, h2, kG, hZ, hK, h0]

/-- Back from the append at directive 84. -/
structure A84 (k : Nat) (m : MachineData) (dw : Nat → BitVec 64) (d0 : DataMem) (c cw : BitVec 64) (p : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 84)
  rsp : rspOf st.data = Z m + BitVec.ofNat 64 16
  rbp : st.data.regs.get64 .rbp = Z m + BitVec.ofNat 64 48
  r13 : st.data.regs.get64 .r13 = Z m + BitVec.ofNat 64 232
  r15 : st.data.regs.get64 .r15 = if p < 8 then Z m + BitVec.ofNat 64 (104 + 16 * (p + 1)) else 0
  r12 : st.data.regs.get64 .r12 = if p < 8 then c else c + BitVec.ofNat 64 (16 * (p - 8 + 1))
  rbx : st.data.regs.get64 .rbx = c + BitVec.ofNat 64 (16 * (nC m + 1))
  mid : Mid Gv (wsL m dw c cw) (mH m d0) (bsP m dw (p + 1)) st.data
  reg : RegOk m c st.data.dmem
  lc : live st.data.dmem c = some (cw.toNat * 16)
  hp : p < 8 + (nC m + 1)

/-- **Back to the head.** -/
theorem back84 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {dw : Nat → BitVec 64}
    {d0 : DataMem} {c cw : BitVec 64} {p : Nat} (fx : Fx m dw d0 c cw) (st : MachineState)
    (hA : A84 k m dw d0 c cw p st) : Eventually stepX (Hd k m dw d0 c cw (p + 1)) st := by
  have g := geo hpre.sp hpre.kNw
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0
  have hal := hpre.al
  obtain ⟨zM, zNw⟩ := kPart g hpre.kMap (fx.k0.trans hA.mid.cf.kept) (b := Z m) (n := 288)
    (by omega_only [hZ, hK, h0]) (by omega_only [hZ, hK, h0, k0])
  let E := Env.ofMachine st.data [(Z m, 288)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨zM, zNw⟩] []
  have hm : Match E S84 st.data := by match_with using [S84] [hA.rsp, hA.rbp] [hZ, hal, h0]
  ok_split w84_ok with a1 a2 a3 a4 a5 a6
  have hww : writesWithin w84.S0 [] = true := by simp only [writesWithin, a5, List.all_nil]
  walk_open hp w84 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q =>
    hm1.sameOutside_within hwf hww q fun ⟨_, hp, _⟩ => by simp at hp
  have hf1' : SameOutside st.data.dmem st1.data.dmem (fun _ => False) := fun q _ => hf1 q
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1' fun _ _ h => h
  have hwd : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun a => hf1'.word fun _ _ h => h
  have hpp : p + 1 ≤ 8 ↔ p < 8 := by omega
  refine .done _ ⟨hpc1, (reg_of hm1 a3).trans (eval_ptr rfl 16), (reg_of hm1 a2).trans (eval_ptr rfl 48),
    (reg_all hm1 a1 (q := .r13) (by simp)).trans hA.r13, ?_, ?_, (reg_all hm1 a1 (q := .rbx) (by simp)).trans hA.rbx,
    Mid.walkX hA.mid hf1' (hm1.kept hwf) hm1.df (fun _ h => h.elim) (fun _ _ _ _ h => h), ?_, by rw [hlv]; exact hA.lc,
    by have := hA.hp; omega⟩
  · rw [reg_of hm1 a4]
    show st.data.regs.get64 .r15 = _
    rw [hA.r15]
    by_cases h8 : p < 8
    · simp only [h8, hpp.mpr h8, ↓reduceIte]
    · simp only [h8, mt hpp.mp h8, ↓reduceIte]
  · rw [reg_all hm1 a1 (q := .r12) (by simp)]
    show st.data.regs.get64 .r12 = _
    rw [hA.r12]
    by_cases h8 : p < 8
    · simp only [h8, hpp.mpr h8, ↓reduceIte]
    · simp only [h8, mt hpp.mp h8, ↓reduceIte, show p - 8 + 1 = p + 1 - 8 by omega]
  · intro q hq
    have := hA.reg q hq
    simp only [capW, ptrW, hlv, hwd] at this ⊢
    exact this

end

end

end X86.Pilot.Sd
