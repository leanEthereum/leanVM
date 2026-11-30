module

public import X86.Pilot.FvPGOpGrowKit

/-!
# `leanvm_fv_prove`'s guest: the fields around `grow_one`

`SlotsOp`: the record's fields where `w92` keeps them across `grow_one` (frame slots, RBX, RBP, R14, R15);
`slots_of`: from `RegsOp` at 92 and `w92`'s call leaf; `SlotsOp.keep`: through `grow_one`; `regs107`: `w107`'s
restores give `RegsOp` again. `noGrow`: the vector not full, 92 to 119 (`A119`).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

/-- **The record's fields across `grow_one`**: in frame slots and callee-saved registers. -/
structure SlotsOp (m d : MachineData) (w : List Nat) : Prop where
  c : (wordN d.dmem (fa m 64) 4).toNat % 256 = w.getD 0 0
  dx : (reg d .rbp).toNat % 2 ^ 32 = w.getD 1 0
  si : (reg d .r15).toNat = w.getD 2 0 + 2 ^ 32 * w.getD 3 0
  di : (word d.dmem (fa m 56)).toNat % 2 ^ 32 = w.getD 4 0
  r8 : w.getD 0 0 = 2 ∨ w.getD 0 0 = 5 → (reg d .r14).toNat % 2 ^ 32 = w.getD 5 0
  b1 : w.getD 0 0 = 3 → (wordN d.dmem (fa m 40) 1).toNat % 256 = w.getD 4 0
  k5 : w.getD 0 0 = 5 → (wordN d.dmem (fa m 40) 1).toNat % 256 = w.getD 11 0 ∧
    (wordN d.dmem (fa m 24) 1).toNat % 256 = (if w.getD 9 0 = 1 then 1 else 0) ∧
    (wordN d.dmem (fa m 16) 1).toNat % 256 = (if w.getD 10 0 = 1 then 1 else 0) ∧
    (wordN d.dmem (fa m 80) 4).toNat % 2 ^ 32 = w.getD 6 0 ∧ (reg d .rbx).toNat % 2 ^ 32 = w.getD 7 0 ∧
    (wordN d.dmem (fa m 96) 4).toNat % 2 ^ 32 = w.getD 8 0

/-- The slots through a change keeping them and the callee-saved registers. -/
theorem SlotsOp.keep {m d d' : MachineData} {w : List Nat} (h : SlotsOp m d w)
    (hn : ∀ o n, (o, n) ∈ [(64, 4), (40, 1), (24, 1), (16, 1), (80, 4), (96, 4)] →
      wordN d'.dmem (fa m o) n = wordN d.dmem (fa m o) n)
    (h56 : word d'.dmem (fa m 56) = word d.dmem (fa m 56))
    (hr : ∀ r, calleeSaved r = true → reg d' r = reg d r) : SlotsOp m d' w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by rw [hn 64 4 (by simp)]; exact h1, by rw [hr .rbp rfl]; exact h2, by rw [hr .r15 rfl]; exact h3,
    by rw [h56]; exact h4, fun e => by rw [hr .r14 rfl]; exact h5 e, fun e => by rw [hn 40 1 (by simp)]; exact h6 e,
    fun e => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h7 e
  rw [hn 40 1 (by simp), hn 24 1 (by simp), hn 16 1 (by simp), hn 80 4 (by simp), hn 96 4 (by simp), hr .rbx rfl]
  exact ⟨a1, a2, a3, a4, a5, a6⟩

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

omit [AllocModel] in
/-- A narrow frame load at a leaf. -/
theorem wNf {d d' : MachineData} {ret : BitVec 64} {S : SState} (hm : Match (E m d ret) S d')
    (hwf : (E m d ret).WF) {o o' n : Nat} (he : o + 16 = o') (ho : o' + n ≤ 19680) (hn : n ≤ 8) :
    wordN d'.dmem (fa m o) n = (loadSym S.mem 0 o' n).eval (E m d ret) := by
  rw [← fa_ptr, he]; exact wN_of hm hwf rfl ho hn

omit [AllocModel] in
/-- A frame word at a leaf. -/
theorem wf {d d' : MachineData} {ret : BitVec 64} {S : SState} (hm : Match (E m d ret) S d')
    (hwf : (E m d ret).WF) (hr : S.regions = [19680]) {o o' : Nat} (he : o + 16 = o') (ho : o' + 8 ≤ 19680) :
    word d'.dmem (fa m o) = (loadSym S.mem 0 o' 8).eval (E m d ret) := by
  rw [← fa_ptr, he]; exact Sym.Match.word hm hwf (by rw [hr]; rfl) rfl ho

/-- **The slots at `w92`'s call** from the registers at 92. -/
theorem slots_of (hpre : Pre K Kn M m) {st : MachineState} (hk : Kept m.dmem st.data.dmem) {w : List Nat}
    (hR : RegsOp st.data w) {ret : BitVec 64} {d1 : MachineData} (hm1 : Match (E m st.data ret) w92.S1 d1) :
    SlotsOp m d1 w := by
  have hwf := E_wf hpre hk ret
  ok_split f92 with s0sp s0m s0rg s0k s1sp s1rg s1di s1k s1bx s1bp s1r14 s1r15 s1ww l40 l32 l56 l96 l112 l80 l72
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hR
  have e : ∀ r, (E m st.data ret).regs r = reg st.data r := fun _ => rfl
  have b8 : ∀ o o' r, o + 16 = o' → o' + 1 ≤ 19680 →
      loadSym w92.S1.mem 0 o' 1 = .un (.bytes 0 1) .W64 (tr .W8 r) →
      (wordN d1.dmem (fa m o) 1).toNat % 256 = (reg st.data r).toNat % 256 := fun o o' r he ho hl => by
    rw [wNf hm1 hwf he ho (by decide), hl, ev_b01, tr, ev_tr, e]
    simp only [Width.bits, Nat.reducePow]
    omega
  have b32 : ∀ o o' r, o + 16 = o' → o' + 4 ≤ 19680 → loadSym w92.S1.mem 0 o' 4 = tr .W32 r →
      (wordN d1.dmem (fa m o) 4).toNat % 2 ^ 32 = (reg st.data r).toNat % 2 ^ 32 := fun o o' r he ho hl => by
    rw [wNf hm1 hwf he ho (by decide), hl, tr, ev_tr, e]
    simp only [Width.bits, Nat.reducePow]
    omega
  have r32 : ∀ r r', w92.S1.reg r = some (tr .W32 r') →
      (reg d1 r).toNat % 2 ^ 32 = (reg st.data r').toNat % 2 ^ 32 := fun r r' hs => by
    rw [show reg d1 r = _ from hm1.regs r _ hs, tr, ev_tr, e]
    simp only [Width.bits, Nat.reducePow]
    omega
  have hc := b32 64 80 .rcx rfl (by decide) l80
  refine ⟨by omega, ?_, ?_, ?_, fun e5 => ?_, fun e3 => ?_, fun e5 => ?_⟩
  · rw [r32 .rbp .rdx s1bp]; exact h2
  · rw [show reg d1 .r15 = _ from hm1.regs .r15 _ s1r15]; exact h3
  · rw [wf hm1 hwf s1rg (o' := 72) rfl (by decide), l72]; exact h4
  · rw [show reg d1 .r14 = _ from hm1.regs .r14 _ s1r14]; exact h5 e5
  · rw [b8 40 56 .r15 rfl (by decide) l56]; exact h6 e3
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h7 e5
    rw [b8 40 56 .r15 rfl (by decide) l56, b8 24 40 .r11 rfl (by decide) l40, b8 16 32 .r14 rfl (by decide) l32,
      b32 80 96 .rbx rfl (by decide) l96, r32 .rbx .r10 s1bx, b32 96 112 .r9 rfl (by decide) l112]
    exact ⟨a1, a2, a3, a4, a5, a6⟩

/-- A narrow frame load in a walk's environment. -/
theorem ldF (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) {o o' n : Nat}
    (he : o + 16 = o') (ho : o' + n ≤ 19680) : (E m d ret).load 0 o' n = wordN d.dmem (fa m o) n := by
  unfold E
  rw [load_eqN rfl (reg0 hpre hk).1 ho, ← he, fa_ptr]

/-- **`w107`'s restores**: the fields in registers again. -/
theorem regs107 (hpre : Pre K Kn M m) {d2 : MachineData} (hk2 : Kept m.dmem d2.dmem) {w : List Nat}
    (hS : SlotsOp m d2 w) {ret : BitVec 64} {d3 : MachineData} (hm3 : Match (E m d2 ret) w107.S0 d3) :
    RegsOp d3 w := by
  ok_split f107 with sp mm rg kp bp bx cx dx si di r8 r9 r10 r11 r14 r15
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS
  have e : ∀ r, (E m d2 ret).regs r = reg d2 r := fun _ => rfl
  have rl : ∀ r o o' n, o + 16 = o' → o' + n ≤ 19680 → w107.S0.reg r = some (.load 0 o' n) →
      reg d3 r = wordN d2.dmem (fa m o) n := fun r o o' n he ho hs =>
    (hm3.regs r _ hs).trans (ldF hpre hk2 ret he ho)
  have rb8 : ∀ r o o', o + 16 = o' → o' + 1 ≤ 19680 → w107.S0.reg r = some (rb r o') →
      (reg d3 r).toNat % 256 = (wordN d2.dmem (fa m o) 1).toNat % 256 := fun r o o' he ho hs => by
    rw [show reg d3 r = _ from hm3.regs r _ hs, rb, ev_rb]
    show ((E m d2 ret).load 0 o' 1).toNat % 256 = _
    rw [ldF hpre hk2 ret he ho]
  have t32 : ∀ r r', w107.S0.reg r = some (tr .W32 r') → (reg d3 r).toNat % 2 ^ 32 = (reg d2 r').toNat % 2 ^ 32 :=
    fun r r' hs => by
      rw [show reg d3 r = _ from hm3.regs r _ hs, tr, ev_tr, e]
      simp only [Width.bits, Nat.reducePow]
      omega
  refine ⟨?_, ?_, ?_, ?_, fun e5 => ?_, fun e3 => ?_, fun e5 => ?_⟩
  · rw [rl .rcx 64 80 4 rfl (by decide) cx]; exact h1
  · rw [t32 .rdx .rbp dx]; exact h2
  · rw [show reg d3 .rsi = _ from hm3.regs .rsi _ si]; exact h3
  · rw [show reg d3 .rdi = _ from hm3.regs .rdi _ di, show (Sym.load 0 72 8).eval (E m d2 ret) = _ from
      E_load hpre hk2 ret (o := 56) (by decide)]; exact h4
  · rw [show reg d3 .r8 = _ from hm3.regs .r8 _ r8]; exact h5 e5
  · rw [rb8 .r15 40 56 rfl (by decide) r15]; exact h6 e3
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h7 e5
    refine ⟨by rw [rb8 .r15 40 56 rfl (by decide) r15]; exact a1, by rw [rb8 .r11 24 40 rfl (by decide) r11]; exact a2,
      by rw [rb8 .r14 16 32 rfl (by decide) r14]; exact a3, by rw [rl .rbx 80 96 4 rfl (by decide) bx]; exact a4,
      by rw [t32 .r10 .rbx r10]; exact a5, by rw [rl .r9 96 112 4 rfl (by decide) r9]; exact a6⟩

end

end

end X86.Pilot.FvPG
