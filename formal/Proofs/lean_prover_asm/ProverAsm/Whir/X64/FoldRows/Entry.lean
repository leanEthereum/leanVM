module

public import ProverAsm.Whir.X64.FoldRows.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.FoldRows.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirLanesFoldRows

/-!
# `fold_rows`: the entry

The entry cut (`Cut2.entry`: the frame, the result, the challenge, the GOT slot and the table) from
`FoldRowsPre` (`entry_at`), and its walk (`entry_step`): `2w = 0` calls `panic_const_div_by_zero`,
a stop entry; else the 64-bit or, both `n` and `2w` below `2^32`, the 32-bit `div` (`d64`, `d32`).
-/

namespace ProverAsm.Whir.X64.FoldRows

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- At a `div`: the runtime at the entry, and for the 32-bit one, `n` and `2w` below `2^32`. -/
def PD [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n w : Nat) (c32 : Bool) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => d.df = false ∧ RtAt rt σ0 m0 σ0 d ∧ (c32 = true → n < 2 ^ 32 ∧ 2 * w < 2 ^ 32)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 176 labs

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 176, 184), (reg m0 .rdi, 24), (reg m0 .r8, 24),
        (gotAddr "malloc", 8), (tabAddr, 16)] := by
  show [(g0 m0 17, 184), (g0 m0 5, 24), (g0 m0 8, 24), (g0 m0 18, 8), (g0 m0 19, 16)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 176 := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 m0 5 = reg m0 .rdi := by
    rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 176 .rdi
  have h8 : g0 m0 8 = reg m0 .r8 := by
    rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 176 .r8
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs]⟩]; rfl
  have h19 : g0 m0 19 = tabAddr := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs]⟩]; rfl
  rw [h17, h5, h8, h18, h19]

/-- A range off the stack is apart from the frame. -/
theorem apart_frame (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S) {b : BitVec 64}
    {n : Nat} (h : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 176) 184 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold Apart at h ⊢
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at h
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
  omega

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨⟨-, -, hmapS⟩, -, -, -⟩, -, -, ⟨-, ⟨hmapT, hnwT, hapT⟩, -, hapRT, -⟩, hmapR, -, -, -, -, -, hr,
    ⟨hall, hpw⟩, hgot, -⟩ := pre_parts hpre
  obtain ⟨⟨hnwR, hapR⟩, -⟩ := hall (reg m0 .rdi, 24) (by simp)
  obtain ⟨⟨hnwC, hapC⟩, -⟩ := hall (reg m0 .r8, 24) (by simp)
  obtain ⟨-, hnwG, hapG, hareas⟩ := hgot.1 "malloc" (by simp)
  have hgR := hareas (reg m0 .rdi, 24) (by simp)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  have hRC : Apart (reg m0 .rdi) 24 (reg m0 .r8) 24 := hpw.1.2
  have hlo := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 176) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 176) 184 := by unfold NoWrap; rw [hlo]; omega
  have hmapC : Mapped m0.dmem (reg m0 .r8) 24 := fun i hi => by
    rw [hr i (by rw [E_toBytes_length]; omega)]; rfl
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 176) 184 := fun i hi => by
    have := hmapS (S - 176 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 176 + i) =
      rspOf m0 - BitVec.ofNat 64 176 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
          toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
        omega] at this
  have hFR := apart_frame hpre hS hapR
  have hFC := apart_frame hpre hS hapC
  have hFG := apart_frame hpre hS hapG
  have hFT := apart_frame hpre hS (by simpa [Statement.stackOf] using hapT)
  rw [Statement.stackOf] at hapT
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact hnwR
    | 2, hb => cases hb; exact hnwC
    | 3, hb => cases hb; exact hnwG
    | 4, hb => cases hb; exact hnwT
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hmapR
    | 2, hb => cases hb; exact hmapC
    | 3, hb => cases hb; exact GotAt.mapped hgot (by simp)
    | 4, hb => cases hb; exact hmapT
  · have hro' : r ∉ [2, 3, 4] := hro
    rw [entry_regions] at hb hb'
    unfold Apart at hFR hFC hFG hFT hgR hRC hapRT
    dsimp only at hFR hFC hFG hFT hgR hRC hapRT
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 3, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 4, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, 3, hb, hb' => cases hb; cases hb'; omega
    | 1, 4, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => simp at hro'
    | 3, _, _, _ => simp at hro'
    | 4, _, _, _ => simp at hro'

omit [Host] in
theorem tab0_byte : ∀ i (h : i < 8),
    shuffleA[i]'(by simp [shuffleA]; omega) = byteOf (BitVec.ofNat 64 tab0) i := by decide

omit [Host] in
theorem tab1_byte : ∀ i (h : i < 8),
    shuffleA[8 + i]'(by simp [shuffleA]; omega) = byteOf (BitVec.ofNat 64 tab1) i := by decide

/-- **At the entry.** -/
theorem entry_at (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S) :
    At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨-, -, hdf, ⟨htb, -⟩, -, -, -, -, -, -, -, -, hgot, -⟩ := pre_parts hpre
  refine At2.entry2 (entry_wf hpre hS) (fun wr hw i hi => ?_) (fun r b n hr i hi => ?_) hdf
  · have hb3 : ((Cut2.entry 176 [(5, 24), (8, 24)] labs labW 214 [2, 3, 4]).envAt k
        (entryG m0 176 labs) m0).base 3 = gotAddr "malloc" := entry_label_base (j := 0) (by decide)
    have hb4 : ((Cut2.entry 176 [(5, 24), (8, 24)] labs labW 214 [2, 3, 4]).envAt k
        (entryG m0 176 labs) m0).base 4 = tabAddr := entry_label_base (j := 1) (by decide)
    simp only [labW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · simp only at hi ⊢
      rw [hb3, Nat.zero_add]
      exact hgot.byte (by simp) hi
    · simp only at hi ⊢
      rw [hb4, Nat.zero_add, htb i (by simp [shuffleA]; omega), tab0_byte i hi]
      rfl
    · simp only at hi ⊢
      rw [hb4, htb (8 + i) (by simp [shuffleA]; omega), tab1_byte i hi]
      rfl
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    obtain ⟨hS0, hS1⟩ := stack_facts hpre
    have hlo := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 176) (by omega)
    match r, hr' with
    | 0, hr =>
      cases hr
      have hfr : (rspOf m0 - BitVec.ofNat 64 176 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 176 + i := by
        rw [toNat_add_ofNat _ _ (by omega), hlo]
      exact (frame_ok hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)).2.2
    | 1, hr => cases hr; exact (res_mine hpre hi).not_out hpre
    | 2, hr => cases hr; exact (chal_mine hpre hi).not_out hpre
    | 3, hr => cases hr; exact (got_mine hpre hi).not_out hpre
    | 4, hr => cases hr; exact (tab_mine hpre hi).not_out hpre

omit [Host] in
/-- `x | y` below `2^32` when the high half is zero. -/
theorem lt_of_or_shr {x y : BitVec 64} (h : (x ||| y) >>> 32 = 0#64) :
    x.toNat < 2 ^ 32 ∧ y.toNat < 2 ^ 32 := by
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or] at h'
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftRight_eq_div_pow] at h'
  have hor : x.toNat ||| y.toNat < 2 ^ 32 := by
    rcases Nat.lt_or_ge (x.toNat ||| y.toNat) (2 ^ 32) with h1 | h1
    · exact h1
    · have := Nat.div_pos h1 (by decide : 0 < 2 ^ 32); omega
  constructor
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hor (Nat.pow_le_pow_right (by decide) hi))
    rw [Nat.testBit_or] at this
    simp only [Bool.or_eq_false_iff] at this
    exact this.1
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hor (Nat.pow_le_pow_right (by decide) hi))
    rw [Nat.testBit_or] at this
    simp only [Bool.or_eq_false_iff] at this
    exact this.2

omit [Host] in
/-- `2w` as the code computes it. -/
theorem w2_toNat (h : 2 * w < 2 ^ 64) {x : BitVec 64} (hx : x.toNat = w) : (x + x).toNat = 2 * w := by
  rw [BitVec.toNat_add, hx, Nat.mod_eq_of_lt (by omega)]; omega

/-- **From the entry to a `div`**, or a stop. -/
theorem entry_step (hp : Placed code k) (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => AtStop st ∨
        (∃ g, At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) d64 (PD rt σ0 m0 rows.length w false) g st (rtRel σ0.own)) ∨
        (∃ g, At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) d32 (PD rt σ0 m0 rows.length w true) g st (rtRel σ0.own)))
      ⟨m0, Host.addrOf k⟩ := by
  have hA := (entry_at (k := k) hpre hS).toRel (rel := rtRel σ0.own)
  obtain ⟨hrt0, -, hdf, -, -, -, hlen, hw, -, hw2, -⟩ := pre_parts hpre
  have hrt : RtAt rt σ0 m0 σ0 m0 := ⟨hrt0.2.1, ⟨hrt0.2.2.1, hrt0.2.2.2.2.1, rfl, rfl⟩, fun a h => .inl h⟩
  have h2 : g0 m0 2 = reg m0 .rcx := by
    rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 176 .rcx
  have h3 : g0 m0 3 = reg m0 .rdx := by
    rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 176 .rdx
  have hstd : Std0 entry = true := by decide +kernel
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · -- the 32-bit `div`
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, envAt_vars'] at hc1
    have hc1' : (reg m0 .rdx ||| (reg m0 .rcx + reg m0 .rcx)) >>> 32 = 0#64 := by
      rw [h2, h3] at hc1; simpa [low, ext, shiftCount, shiftMask] using hc1
    obtain ⟨hn32, hw32⟩ := lt_of_or_shr hc1'
    rw [w2_toNat hw2 hw] at hw32
    rw [hlen] at hn32
    refine .done _ (.inr (.inr ⟨_, hA.next (B := d32) hm hpc (σ := []) (p := 5) (lim := [(0, 0, 176)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, rtAt_frame hpre hS hA hstd hm (lim := [(0, 0, 176)]) (by decide +kernel) (by decide) hrt,
        fun _ => ⟨hn32, hw32⟩⟩⟩))
  · -- the 64-bit `div`
    exact .done _ (.inr (.inl ⟨_, hA.next (B := d64) hm hpc (σ := []) (p := 5) (lim := [(0, 0, 176)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, rtAt_frame hpre hS hA hstd hm (lim := [(0, 0, 176)]) (by decide +kernel) (by decide) hrt,
        fun h => by cases h⟩⟩))

end

end

end ProverAsm.Whir.X64.FoldRows
