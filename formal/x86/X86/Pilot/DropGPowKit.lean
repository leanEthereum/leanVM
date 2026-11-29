module

public import X86.Pilot.DropGPowWalks
public import X86.Pilot.DropCoordKit

/-!
# The drop glue of `GPow`: the points

What every point between walks keeps (`Fx`: RSP at `o` in region 1, RBX, the saves, the return address, `self`, the
box's first 16 bytes, the blocks `L` freed), carried by a walk (`fx_walk`), set by the entry's walk (`fx_entry`), and
extended by a call to `free` (`fx_free`); the exits (`fx_ret`, `fx_tail`).
-/

namespace X86.Pilot.DropGPow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit
open X86.Pilot.DropCoord (SameB same_off)

@[expose] public section

theorem ptOk_spec {S : SState} {o : Nat} (h : ptOk S o = true) :
    S.reg .rsp = some (.ptr 1 (o : Int)) ∧ ∀ q ∈ kept5, S.reg q = some (.reg q) := by
  simp only [ptOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact h

theorem off_notIn {a : BitVec 64} {o i : Nat} (hw : a.toNat + 24 ≤ 2 ^ 64) (ho : 8 ≤ o) (hi : o + i < 24) :
    ¬InRange a 8 (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega

theorem kept5_cs : ∀ q ∈ kept5, calleeSaved q = true := by
  intro q hq
  simp only [kept5, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem kept5_split {q : Reg64} (hq : calleeSaved q = true) (hn : q ≠ .rbx) : q ∈ kept5 := by
  cases q <;> simp_all [calleeSaved, kept5]

section
variable [AllocModel] {m : MachineData}

/-- **A point's facts**: RSP at `o` in region 1, RBX `v`, the other callee-saved registers the caller's, the save of
RBX, the return address, `self` and the box's first 16 bytes kept, the blocks `L` (a prefix) freed. -/
structure Fx (m : MachineData) (o : Nat) (v : BitVec 64) (L : List (BitVec 64 × Nat)) (d : MachineData) : Prop where
  rsp : rspOf d = F m + BitVec.ofNat 64 o
  rbx : reg d .rbx = v
  keep : ∀ q ∈ kept5, reg d q = reg m q
  sv : word d.dmem (F m + BitVec.ofNat 64 8) = reg m .rbx
  ret : SameB m.dmem d.dmem (rspOf m) 8
  self : SameB m.dmem d.dmem (selfOf m) 96
  box : boxOf m ≠ 0 → SameB m.dmem d.dmem (boxOf m) 16
  pre : ∃ r, blocks m = L ++ r
  eff : Eff m d L (W m) K

theorem nums (hpre : Pre m) : (F m).toNat = (rspOf m).toNat - 16 ∧ (W m).toNat = (rspOf m).toNat - K ∧
    (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ stack + 16 = K := by
  have h := hpre.sp; have hl := (rspOf m).isLt; have w := hpre.wNw; unfold NoWrap at w
  have hK : stack + 16 = K := rfl
  have hW : (W m).toNat = (rspOf m).toNat - K := by unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  exact ⟨by unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega, hW, by rw [hW] at w; omega, hK⟩

theorem F_eq (hpre : Pre m) : F m = W m + BitVec.ofNat 64 stack := by
  obtain ⟨hF, hW, hr, hK⟩ := nums hpre
  have := hpre.sp
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), hF, hW]
  omega

theorem box_mem (hb : boxOf m ≠ 0) : (boxOf m, sz m (boxOf m)) ∈ blocks m := by
  unfold blocks boxB; simp only [hb, ↓reduceIte]; simp

/-- A block after the prefix `L`: still live, data memory and as it was. -/
theorem own_at {d : MachineData} {L r : List (BitVec 64 × Nat)} (hpre : Pre m) (hbl : blocks m = L ++ r)
    (he : Eff m d L (W m) K) {b : BitVec 64 × Nat} (hb : b ∈ r) :
    live d.dmem b.1 = some b.2 ∧ Mapped d.dmem b.1 b.2 ∧ SameB m.dmem d.dmem b.1 b.2 := by
  have hbm : b ∈ blocks m := by rw [hbl]; exact List.mem_append_right _ hb
  have hd : ∀ b' ∈ L, b'.1 ≠ b.1 ∧ Apart b'.1 b'.2 b.1 b.2 := fun b' hb' => by
    have h := hpre.dist; rw [hbl, List.pairwise_append] at h; exact h.2.2 b' hb' b hb
  have hL : ∀ b' ∈ L, b' ∈ blocks m := fun b' hb' => by rw [hbl]; exact List.mem_append_left _ hb'
  obtain ⟨-, hl, hm, hn, hg, hw, -⟩ := hpre.own b hbm
  have hS : SameB m.dmem d.dmem b.1 b.2 := fun i hi => he.2.2.1 _ (by
    rintro (⟨b', hb', h⟩ | h | h)
    · exact notIn_of_apart (hd b' hb').2.symm hn (hpre.own b' (hL b' hb')).2.2.2.1 hi h
    · exact notIn_of_apart hg hn base_nw hi h
    · exact notIn_of_apart (hw.mono (Nat.le_refl _) (by unfold K; omega)) hn (hpre.wNw.mono (by omega)) hi h)
  exact ⟨(he.2.1 _ fun b' hb' => (hd b' hb').1.symm).trans hl, fun i hi => by rw [hS i hi]; exact hm i hi, hS⟩

theorem wmap {d : MachineData} {L : List (BitVec 64 × Nat)} (hpre : Pre m) (hL : ∀ b ∈ L, b ∈ blocks m)
    (he : Eff m d L (W m) K) : Mapped d.dmem (W m) (K + 8) :=
  he.mapped hpre.wMap hpre.wNw fun b hb => by
    obtain ⟨-, -, -, hn, -, hw, -⟩ := hpre.own b (hL b hb)
    exact ⟨hn, hw.symm⟩

theorem fx_L {o : Nat} {v : BitVec 64} {L : List (BitVec 64 × Nat)} {d : MachineData} (h : Fx m o v L d) :
    ∀ b ∈ L, b ∈ blocks m := fun b hb => by
  obtain ⟨r, hr⟩ := h.pre; rw [hr]; exact List.mem_append_left _ hb

theorem fx_F (hpre : Pre m) {o : Nat} {v : BitVec 64} {L : List (BitVec 64 × Nat)} {d : MachineData}
    (h : Fx m o v L d) : Mapped d.dmem (F m) 24 := by
  rw [F_eq hpre]; exact (wmap hpre (fx_L h) h.eff).shift (by unfold K; omega)

/-- The box's first 16 bytes at a point, the box nonnull. -/
theorem box_at (hpre : Pre m) (hb : boxOf m ≠ 0) {d : MachineData} (hS : SameB m.dmem d.dmem (boxOf m) 16) :
    Mapped d.dmem (boxOf m) 16 := by
  obtain ⟨-, -, hm, -, -, -, -⟩ := hpre.own _ (box_mem hb)
  have := hpre.box hb
  exact fun i hi => by rw [hS i hi]; exact hm i (by omega)

/-- A walk from a point to a point. -/
theorem fx_walk [Labels] (hpre : Pre m) {o' : Nat} {v v' : BitVec 64} {L : List (BitVec 64 × Nat)}
    {d d' : MachineData} (h : Fx m 8 v L d) {R' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hwf : (Env.ofMachine d ((selfOf m, 96) :: (F m, 24) :: R') vars ret).WF)
    (hm : Match (Env.ofMachine d ((selfOf m, 96) :: (F m, 24) :: R') vars ret) S d')
    (hww : writesWithin S [(1, 0, 8)] = true) (hok : ptOk S o' = true) (hrbx : reg d' .rbx = v') :
    Fx m o' v' L d' := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  obtain ⟨hsp, hk⟩ := ptOk_spec hok
  have s0 := hpre.sNw; have sW := hpre.sW; have hsp0 := hpre.sp; have w0 := hpre.wNw
  unfold NoWrap at s0 w0; unfold Apart at sW
  have hs := hm.sameOutside_range hwf hww (r := 1) (sz := 24) (lo := 0) (hi := 8) rfl
    (by unfold NoWrap; omega) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hs
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl o'), hrbx, fun q hq => (hm.regs q _ (hk q hq)).trans (h.keep q hq),
    ?_, fun i hi => ?_, fun i hi => ?_, fun hb i hi => ?_, h.pre, ?_⟩
  · rw [hs.word fun i hi => off_notIn (by omega) (by omega) (by omega)]; exact h.sv
  · rw [hs _ (by range_omega)]; exact h.ret i hi
  · rw [hs _ (by range_omega)]; exact h.self i hi
  · obtain ⟨-, -, -, hn, -, hw, -⟩ := hpre.own _ (box_mem hb)
    have := hpre.box hb
    dsimp only at hn hw
    unfold NoWrap at hn; unfold Apart at hw; unfold K at hw hW
    rw [hs _ (by range_omega)]; exact h.box hb i hi
  · refine DropFields.Eff.keep h.eff (hs.mono fun q hq => ?_) (hm.kept hwf) hm.df (hpre.wNw.mono (by omega))
      (hpre.wG.mono (by omega) (Nat.le_refl _)) fun b hb => ?_
    · revert hq; range_omega
    · obtain ⟨-, -, -, hn, hg, hw, -⟩ := hpre.own b (fx_L h b hb)
      exact ⟨hn, hg, hw.mono (Nat.le_refl _) (by omega)⟩

/-- The entry's walk to a point: the push, nothing freed. -/
theorem fx_entry [Labels] (hpre : Pre m) {o' : Nat} {d' : MachineData} {S : SState} {ret : BitVec 64}
    (hwf : (Env.ofMachine m [(selfOf m, 96), (F m, 24)] (fun _ => 0) ret).WF)
    (hm : Match (Env.ofMachine m [(selfOf m, 96), (F m, 24)] (fun _ => 0) ret) S d')
    (hreg : S.regions = [96, 24]) (hww : writesWithin S [(1, 0, 16)] = true) (hok : ptOk S o' = true)
    (hsv : loadSym S.mem 1 8 8 = .reg .rbx) (hrbx : S.reg .rbx = some (.ptr 0 0)) : Fx m o' (selfOf m) [] d' := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  obtain ⟨hsp, hk⟩ := ptOk_spec hok
  have s0 := hpre.sNw; have sW := hpre.sW; have hsp0 := hpre.sp; have w0 := hpre.wNw
  unfold NoWrap at s0 w0; unfold Apart at sW
  have hs := hm.sameOutside_range hwf hww (r := 1) (sz := 24) (lo := 0) (hi := 16) rfl
    (by unfold NoWrap; omega) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hs
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl o'), (hm.regs .rbx _ hrbx).trans
    ((eval_ptr rfl 0).trans (BitVec.add_zero _)), fun q hq => hm.regs q _ (hk q hq), ?_, fun i hi => hs _ ?_,
    fun i hi => hs _ ?_, fun hb i hi => hs _ ?_, ⟨blocks m, rfl⟩, Eff.none (hpre.wNw.mono (by omega))
    (hpre.wG.mono (by omega) (Nat.le_refl _)) (hs.mono fun q hq => ?_) (hm.kept hwf) hm.df⟩
  · rw [hm.word hwf (r := 1) (sz := 24) (by rw [hreg]; rfl) rfl (by omega), hsv]; rfl
  · range_omega
  · range_omega
  · obtain ⟨-, -, -, hn, -, hw, -⟩ := hpre.own _ (box_mem hb)
    have := hpre.box hb
    dsimp only at hn hw
    unfold NoWrap at hn; unfold Apart at hw; unfold K at hw hW
    range_omega
  · revert hq; range_omega

/-- **A call to `free`** on the block `b` after the prefix `L`, then the point after it. -/
theorem fx_free [Host] (hfree : Spec (Labels.label "free") FreePre FreePost) (hpre : Pre m) {v : BitVec 64}
    {L r : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} {st : MachineState} {k j : Nat} {env : Env}
    (h : Fx m 0 v L st.data) (hbl : blocks m = L ++ b :: r) (hst : Stop.Ok env k st (.call "free" j))
    (hrdi : reg st.data .rdi = b.1) (hbx : boxOf m ≠ 0 → Apart b.1 b.2 (boxOf m) 16) :
    Eventually (step1 Host.exe) (fun st2 => st2.pc = Host.addrOf (k + j) ∧ Fx m 8 v (L ++ [b]) st2.data) st := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have s0 := hpre.sNw; have sW := hpre.sW; have hsp0 := hpre.sp; have w0 := hpre.wNw; have wg := hpre.wG
  unfold NoWrap at s0 w0; unfold Apart at sW wg
  have hbm : b ∈ blocks m := by rw [hbl]; exact List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨h0, -, -, hn, hg, hw, hsb⟩ := hpre.own b hbm
  obtain ⟨hl, hmp, -⟩ := own_at hpre hbl h.eff (List.mem_cons_self ..)
  have hwm := wmap hpre (fx_L h) h.eff
  have hrsp : rspOf st.data = F m := h.rsp.trans (BitVec.add_zero _)
  have hwin : win st.data = W m := by unfold win; rw [hrsp, F_eq hpre, BitVec.add_sub_cancel]
  have hnb : NoWrap b.1 b.2 := hn
  unfold NoWrap at hn; unfold Apart at hg hw hsb
  have hpreF : FreePre st.data := by
    refine ⟨⟨by rw [hrsp]; omega, ?_, ?_, ?_, h.eff.2.2.2.2.trans hpre.df⟩, .inr ⟨b.2, ?_⟩⟩
    · rw [hwin]; exact hwm.mono (by unfold K; omega)
    · rw [hwin]; exact hpre.wNw.mono (by unfold K; omega)
    · rw [hwin]; exact hpre.wG.mono (by unfold K; omega) (Nat.le_refl _)
    · rw [hrdi]
      refine ⟨hl, hmp, hnb, by unfold Apart; omega, ?_⟩
      rw [hwin]; unfold Apart; unfold K at hw; omega
  have hl0 : live st.data.dmem (reg st.data .rdi) = some b.2 := by rw [hrdi]; exact hl
  have hr0 : reg st.data .rdi ≠ 0 := by rw [hrdi]; exact h0
  refine call_leaf hst hfree hpreF fun st2 hpc2 hsp2 hq => .done _ ⟨hpc2, ?_⟩
  have hef := Eff.ofFree hq hl0 hr0
  rw [hrdi, hwin] at hef
  obtain ⟨-, -, -, -, ⟨hcs, -, -⟩⟩ := hq.2 _ hl0 hr0
  have hs := hef.2.2.1
  have hX : ∀ a : BitVec 64, ∀ n : Nat, NoWrap a n → Apart a n b.1 b.2 → Apart a n base size →
      (a.toNat + n ≤ (W m).toNat ∨ (W m).toNat + stack ≤ a.toNat) → ∀ i < n,
      ¬((∃ b' ∈ [b], InRange b'.1 b'.2 (a + BitVec.ofNat 64 i)) ∨ InRange base size (a + BitVec.ofNat 64 i) ∨
        InRange (W m) stack (a + BitVec.ofNat 64 i)) := fun a n ha hab hag haw i hi => by
    rintro (⟨b', hb', h'⟩ | h' | h')
    · rw [List.mem_singleton] at hb'; subst hb'
      exact notIn_of_apart hab ha hnb hi h'
    · exact notIn_of_apart hag ha base_nw hi h'
    · exact notIn_of_apart (Or.imp id id haw) ha (hpre.wNw.mono (by unfold K; omega)) hi h'
  refine ⟨?_, (hcs _ rfl).trans h.rbx, fun q hq => (hcs q (kept5_cs q hq)).trans (h.keep q hq),
    ?_, fun i hi => ?_, fun i hi => ?_, fun hb i hi => ?_, ?_, ?_⟩
  · rw [hsp2, hrsp]
  · have hF8 : (F m + BitVec.ofNat 64 8).toNat = (F m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
    rw [hs.word (hX _ 8 (by unfold NoWrap; omega) (by unfold Apart; omega) (by unfold Apart; omega)
      (by omega))]
    exact h.sv
  · rw [hs _ (hX _ 8 (by unfold NoWrap; omega) (by unfold Apart; omega) (by unfold Apart; omega) (by omega) i hi)]
    exact h.ret i hi
  · rw [hs _ (hX _ 96 hpre.sNw (Apart.symm hsb) hpre.sG (by omega) i hi)]
    exact h.self i hi
  · obtain ⟨-, -, -, hn', hg', hw', -⟩ := hpre.own _ (box_mem hb)
    have := hpre.box hb
    dsimp only at hn' hg' hw'
    unfold NoWrap at hn'; unfold Apart at hg' hw'
    rw [hs _ (hX _ 16 (by unfold NoWrap; omega) (hbx hb).symm (by unfold Apart; omega) (by unfold K at hw'; omega)
      i hi)]
    exact h.box hb i hi
  · exact ⟨r, by rw [hbl, List.append_assoc]; rfl⟩
  · refine h.eff.trans (hef.widen fun q hq' => ?_) (hpre.wNw.mono (by omega)) (fun b' hb' => ?_)
      fun b' hb' b2 hb2 => ?_
    · rcases Nat.eq_zero_or_pos stack with hs0 | hpos
      · unfold InRange at hq'; omega
      · exact hq'.mono (by unfold K; omega)
    · obtain ⟨-, -, -, hn', hg', hw', -⟩ := hpre.own b' (fx_L h b' hb')
      exact ⟨hn', hg', hw'.mono (Nat.le_refl _) (by omega)⟩
    · rw [List.mem_singleton] at hb2; rw [hb2]
      have hd := hpre.dist
      rw [hbl, List.pairwise_append] at hd
      have := hd.2.2 b' hb' b (List.mem_cons_self ..)
      exact ⟨this.1, hnb, this.2⟩

theorem eff_congr {d d' : MachineData} {L : List (BitVec 64 × Nat)} {WB : BitVec 64} {WN : Nat}
    (he : Eff m d L WB WN) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) : Eff m d' L WB WN := by
  unfold Eff at *; rw [hd, hdf]; exact he

/-- The return. -/
def Ret [Host] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

theorem fx_cs [Labels] {v : BitVec 64} {L : List (BitVec 64 × Nat)} {d : MachineData} {R' : List (BitVec 64 × Nat)}
    {ret : BitVec 64} {S : SState} {st' : MachineState} (h : Fx m 8 v L d) (hF : Mapped d.dmem (F m) 24)
    (hm : Match (Env.ofMachine d ((selfOf m, 96) :: (F m, 24) :: R') (fun _ => 0) ret) S st'.data)
    (hpop : popsOk S 1 [(.rbx, 8)] = true) : ∀ q, calleeSaved q = true → reg st'.data q = reg m q :=
  exit_saved hm (r := 1) rfl hF hpop (fun p hp => by
    rw [List.mem_singleton] at hp; subst hp; exact ⟨by decide, h.sv⟩) fun q hq hn =>
      h.keep q (kept5_split hq fun he => hn (by rw [he]; exact List.mem_singleton_self _))

/-- **The return**: every block freed. -/
theorem fx_ret [Host] (hpre : Pre m) {v : BitVec 64} {L : List (BitVec 64 × Nat)} {d : MachineData}
    (h : Fx m 8 v L d) (hL : L = blocks m) {R' : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    {st' : MachineState} (hwf : (Env.ofMachine d ((selfOf m, 96) :: (F m, 24) :: R') (fun _ => 0) ret).WF)
    (hm : Match (Env.ofMachine d ((selfOf m, 96) :: (F m, 24) :: R') (fun _ => 0) ret) S st'.data)
    (hmem : S.mem = []) (hsp : S.reg .rsp = some (.ptr 1 24)) (hpop : popsOk S 1 [(.rbx, 8)] = true)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 1 16 8).eval
      (Env.ofMachine d ((selfOf m, 96) :: (F m, 24) :: R') (fun _ => 0) ret))) : Ret m st' := by
  have hF := fx_F hpre h
  have hd : st'.data.dmem = d.dmem := hm.dmem_eq hwf hmem
  have h24 : BitVec.ofNat 64 24 = BitVec.ofNat 64 16 + BitVec.ofNat 64 8 := rfl
  refine ⟨exit_ret (r := 1) rfl hF (o := 16) (by decide) ?_ hpc, exit_rsp hm rfl hsp (k := 24) ?_, ?_,
    fx_cs h hF hm hpop⟩
  · rw [show F m + BitVec.ofNat 64 16 = rspOf m from BitVec.sub_add_cancel _ _]; exact word_congr h.ret
  · rw [h24, ← BitVec.add_assoc, show F m + BitVec.ofNat 64 16 = rspOf m from BitVec.sub_add_cancel _ _]
  · rw [← hL]; exact eff_congr h.eff hd hm.df

/-- **The tail jump to `free`** on the last block. -/
theorem fx_tail [Host] (hfree : Spec (Labels.label "free") FreePre FreePost) (hpre : Pre m) {v : BitVec 64}
    {L : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} {d : MachineData} (h : Fx m 8 v L d)
    (hbl : blocks m = L ++ [b]) {R' : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {st' : MachineState}
    (hwf : (Env.ofMachine d ((selfOf m, 96) :: (F m, 24) :: R') (fun _ => 0) ret).WF)
    (hm : Match (Env.ofMachine d ((selfOf m, 96) :: (F m, 24) :: R') (fun _ => 0) ret) S st'.data)
    (hmem : S.mem = []) (hsp : S.reg .rsp = some (.ptr 1 16)) (hpop : popsOk S 1 [(.rbx, 8)] = true)
    (hpc : st'.pc = Labels.label "free") (hrdi : reg st'.data .rdi = b.1) :
    Eventually (step1 Host.exe) (Ret m) st' := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp0 := hpre.sp; have w0 := hpre.wNw; have wg := hpre.wG
  unfold NoWrap at w0; unfold Apart at wg
  have hF := fx_F hpre h
  have hd : st'.data.dmem = d.dmem := hm.dmem_eq hwf hmem
  obtain ⟨d', pc⟩ := st'
  simp only at hpc hd hrdi
  subst hpc
  have he' : Eff m d' L (W m) K := eff_congr h.eff hd hm.df
  have hbm : b ∈ blocks m := by rw [hbl]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨h0, -, -, hn, hg, hw, -⟩ := hpre.own b hbm
  obtain ⟨hl, hmp, -⟩ := own_at hpre hbl he' (List.mem_singleton_self _)
  have hrsp : rspOf d' = rspOf m := (hm.regs .rsp _ hsp).trans ((eval_ptr rfl 16).trans (BitVec.sub_add_cancel _ _))
  have hwin : win d' = W m + BitVec.ofNat 64 16 := by
    apply BitVec.eq_of_toNat_eq
    unfold win
    rw [toNat_add_ofNat _ _ (by omega), hW, BitVec.toNat_sub, BitVec.toNat_ofNat, hrsp]
    have hl := (rspOf m).isLt
    unfold K at hW ⊢
    omega
  have hwm := wmap hpre (fun b' hb' => by rw [hbl]; exact List.mem_append_left _ hb') he'
  have hnb : NoWrap b.1 b.2 := hn
  unfold NoWrap at hn; unfold Apart at hg hw
  have hpreF : FreePre d' := by
    refine ⟨⟨by rw [hrsp]; unfold K at hsp0; omega, ?_, ?_, ?_, hm.df.trans (h.eff.2.2.2.2.trans hpre.df)⟩,
      .inr ⟨b.2, ?_⟩⟩
    · rw [hwin]; exact hwm.shift (by unfold K; omega)
    · rw [hwin]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; unfold K at w0; omega
    · rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; unfold K at wg; omega
    · rw [hrdi]
      refine ⟨hl, hmp, hnb, by unfold Apart; omega, ?_⟩
      rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; unfold K at hw; omega
  have hl0 : live d'.dmem (reg d' .rdi) = some b.2 := by rw [hrdi]; exact hl
  have hr0 : reg d' .rdi ≠ 0 := by rw [hrdi]; exact h0
  refine Eventually.bind (hfree d' hpreF) fun st3 ⟨hpc3, hsp3, hq⟩ => .done _ ⟨?_, ?_, ?_, ?_⟩
  · rw [hpc3]; unfold retOf
    rw [hrsp, loadInt_congr (d := m.dmem) (d' := d'.dmem) fun i hi => by rw [hd]; exact h.ret i hi]
  · rw [hsp3, hrsp]
  · have hef := Eff.ofFree hq hl0 hr0
    rw [hwin, hrdi] at hef
    rw [hbl]
    refine he'.trans (hef.widen fun q hq' => ?_) (hpre.wNw.mono (by omega)) (fun b' hb' => ?_)
      fun b' hb' b2 hb2 => ?_
    · rcases Nat.eq_zero_or_pos stack with hs0 | hpos
      · unfold InRange at hq'; omega
      · exact hq'.widen (by unfold K; omega) (hpre.wNw.mono (by omega)) hpos
    · obtain ⟨-, -, -, hn', hg', hw', -⟩ := hpre.own b' (by rw [hbl]; exact List.mem_append_left _ hb')
      exact ⟨hn', hg', hw'.mono (Nat.le_refl _) (by omega)⟩
    · rw [List.mem_singleton] at hb2; rw [hb2]
      have hdd := hpre.dist
      rw [hbl, List.pairwise_append] at hdd
      have := hdd.2.2 b' hb' b (List.mem_singleton_self _)
      exact ⟨this.1, hnb, this.2⟩
  · intro r hr'
    exact ((hq.2 _ hl0 hr0).2.2.2.2.1 r hr').trans (fx_cs h hF hm hpop r hr')

end

end

end X86.Pilot.DropGPow
