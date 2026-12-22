module

public import NativeRustcVmX64.Whir.GlueLevel.Head

namespace NativeRustcVmX64.Whir.GlueLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm.Transcript NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.GlueLevel NativeRustcVmX64.Whir.Levels
open NativeRustcVm (EWAt BufEWAt BufWordsAt WordAt ewOf InAny Region)
open NativeRustcVm.Layout (Same)
open NativeRustcVmX64.Arrays (inRange_add not_inRange_of_apart)

public section

variable {s : WhirStateW} {p : Array EW} {qs : Array UInt64} {m0 d : MachineData}

private abbrev areas (s : WhirStateW) (m0 : MachineData) :=
  [(pOf m0, 760), (reg m0 .rsi, 24), (slot s m0, 32)]

private theorem areas_ok (c : Ctx s p qs m0) :
    (∀ x ∈ areas s m0, WhirIn m0 x.1 x.2 glueLevelStack) ∧
      (areas s m0).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
  have hpos := c.pos_bound
  have ha := c.inputIn .rsi (by simp)
  have hs := c.stateIn.1.2
  have hlo : (pOf m0).toNat + 760 ≤ (slot s m0).toNat := by
    rw [toNat_off (by unfold NoWrap at hs; omega)]
    dsimp [pos]
    omega
  have hs' : Apart (pOf m0) 760 (slot s m0) 32 := Or.inl hlo
  have ha0 : Apart (pOf m0) 760 (reg m0 .rsi) 24 := by
    have := ha.2; unfold Apart at *; unfold stateBytes at *; omega
  have ha1 : Apart (reg m0 .rsi) 24 (slot s m0) 32 := by
    have := ha.2
    unfold Apart at *
    rw [toNat_off (by unfold NoWrap at hs; omega)]
    omega
  refine ⟨?_, by simp [areas, ha0, hs', ha1]⟩
  intro x hx
  simp only [areas, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · simpa [off] using WhirIn.sub (o := 0) (n := 760) c.stateIn (by native_decide)
  · exact ha.1
  · exact WhirIn.sub c.stateIn (by omega)

private abbrev HeaderWrites (s : WhirStateW) (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (base m0) 16 q ∨ InRange (off (pOf m0) 752) 8 q ∨ InRange (slot s m0) 32 q

private theorem header_sub (c : Ctx s p qs m0) {q : BitVec 64} (h : HeaderWrites s m0 q) :
    InAny (Out m0) q ∨ InRange (stackBelow m0 glueLevelStack) glueLevelStack q := by
  rcases h with h | h | h
  · obtain ⟨j,hj,rfl⟩ := NativeRustcVm.InRange.exists h
    exact .inr (c.frame_range (by omega))
  · exact .inl (out_range.mpr (NativeRustcVm.InRange.of_sub h c.stateIn.1.2 (by native_decide)))
  · exact .inl (out_range.mpr (NativeRustcVm.InRange.of_sub h c.stateIn.1.2 (by have := c.pos_bound; omega)))

private theorem keep_header (c : Ctx s p qs m0) {d d' : DataMem}
    (h : SameOutside d d' (HeaderWrites s m0)) {o n : Nat} (hn : o + n ≤ stateBytes)
    (h1 : o + n ≤ 752 ∨ 760 ≤ o) (h2 : o + n ≤ pos s ∨ pos s + 32 ≤ o) :
    Same d d' (off (pOf m0) o) n := by
  intro j hj
  apply h
  rw [off_add]
  rintro (hh | hh | hh)
  · obtain ⟨i,hi,e⟩ := NativeRustcVm.InRange.exists hh
    exact c.state_stack_apart hn hj (by rw [off_off, e]; exact c.frame_range (by omega))
  · have hn : NativeRustcVm.NoWrap (pOf m0) stateBytes := c.stateIn.1.2
    rw [Sym.inRange_iff (hn.sub (o := 752) (by decide : 752 + 8 ≤ stateBytes)),
      toNat_off (by unfold stateBytes NativeRustcVm.NoWrap at hn; omega),
      toNat_off (by unfold NativeRustcVm.NoWrap at hn; omega)] at hh
    omega
  · have hn : NativeRustcVm.NoWrap (pOf m0) stateBytes := c.stateIn.1.2
    have hb := c.pos_bound
    rw [Sym.inRange_iff (hn.sub (o := pos s) (show pos s + 32 ≤ stateBytes by omega)),
      toNat_off (by unfold NativeRustcVm.NoWrap at hn; omega),
      toNat_off (by unfold NativeRustcVm.NoWrap at hn; omega)] at hh
    omega

private theorem install (c : Ctx s p qs m0) {d d' : DataMem}
    (old : Same m0.dmem d (pOf m0) stateBytes) (hc : SameOutside d d' (HeaderWrites s m0))
    (hlen : WordAt d' (off (pOf m0) 752) (s.glued.size + 1).toUInt64)
    (hlam : EWAt d' (slot s m0) (lam m0))
    (hf : WordAt d' (off (slot s m0) 24) s.alphas.size.toUInt64) :
    WhirStateAt d' (pOf m0) (staged s p qs m0) := by
  have hpos := c.pos_bound
  have hposs : 760 ≤ pos s := by dsimp [pos]; omega
  refine ⟨NativeRustcVm.Layout.EWAt.of_same c.state.claim (n := 24) (fun j hj ↦ ?_) le_rfl,
    NativeRustcVm.Layout.BufEWAt.of_same c.state.alphas (n := 728) (fun j hj ↦ ?_) (by native_decide),
    by simpa [staged] using Nat.succ_le_of_lt c.room, by simpa [staged, gluedOff] using hlen, fun i hi ↦ ?_⟩
  · have h := keep_header c hc (o := 0) (n := 24) (by native_decide) (.inl (by native_decide)) (.inl (by omega))
    rw [off_zero] at h
    exact (h j hj).trans (old j (by unfold stateBytes; omega))
  · have h := keep_header c hc (o := 24) (n := 728) (by native_decide) (.inl (by native_decide)) (.inl (by omega))
    exact (h j hj).trans (old.sub (o := 24) (k := 728) (by native_decide) j hj)
  · have hi' : i ≤ s.glued.size := by simpa [staged, Nat.lt_succ_iff] using hi
    by_cases hlt : i < s.glued.size
    · have h := keep_header c hc (o := 760 + 2576 * i) (n := gluedBytes)
        (by simp only [gluedBytes] at *; dsimp [pos] at hpos; omega) (.inr (by omega))
        (.inl (by dsimp [pos, gluedBytes]; omega))
      have ho := old.sub (o := 760 + 2576 * i) (k := gluedBytes)
        (by simp only [gluedBytes] at *; dsimp [pos] at hpos; omega)
      simpa [staged, Array.getElem_push, hlt, gluedOff, gluedBytes] using
        of_same_glued (c.state.glued i hlt) (fun j hj ↦ (h j hj).trans (ho j hj))
    · have he : i = s.glued.size := by omega
      subst i
      simp only [gluedOff, gluedBytes, Array.getElem_push_eq]
      have hp0 := old.sub (o := pos s + 32) (k := 728) (by omega)
      have hq0 := old.sub (o := pos s + 760) (k := 1816) (by omega)
      have hp1 := keep_header c hc (o := pos s + 32) (n := 728) (by omega) (.inr (by omega)) (.inr le_rfl)
      have hq1 := keep_header c hc (o := pos s + 760) (n := 1816) (by omega) (.inr (by omega)) (.inr (by omega))
      have hpm : Same m0.dmem d' (off (slot s m0) 32) 728 := by
        rw [off_off]; exact fun j hj ↦ (hp1 j hj).trans (hp0 j hj)
      have hqm : Same m0.dmem d' (off (slot s m0) 760) 1816 := by
        rw [off_off]; exact fun j hj ↦ (hq1 j hj).trans (hq0 j hj)
      obtain ⟨hql, hqn, hqw⟩ := c.queries
      refine ⟨hlam, ?_,
        hf, NativeRustcVm.Layout.BufEWAt.of_same c.point hpm (by native_decide), hql,
        NativeRustcVm.Layout.WordAt.of_same hqn hqm (by native_decide),
        NativeRustcVm.Layout.BytesAt.of_same hqw (hqm.sub (o := 8) (k := 1808) (by native_decide))
          (by dsimp only; rw [NativeRustcVm.length_wordsBytes]; unfold queryCap at hql; omega)⟩
      dsimp only
      have := c.state.alphas.1
      simp only [Array.length_toList, stackCap] at this
      omega

private theorem slot_alias (b : BitVec 64) (n : Nat) :
    b + BitVec.ofNat 64 (n * 2576) = off b (760 + 2576 * n) + BitVec.ofInt 64 (-760) := by
  have hz : (760#64 : BitVec 64) + BitVec.ofInt 64 (-760) = 0#64 := rfl
  rw [off, BitVec.ofNat_add, Nat.mul_comm n]
  calc
    b + BitVec.ofNat 64 (2576 * n) =
        b + BitVec.ofNat 64 (2576 * n) + ((760#64 : BitVec 64) + BitVec.ofInt 64 (-760)) := by
      rw [hz, BitVec.add_zero]
    _ = _ := by ac_rfl

variable [Host] {k : Nat}

set_option linter.concreteInstances false in
/-- Install the pending record and compute λ times the out-of-domain value. -/
theorem first (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset))
    (c : Ctx s p qs m0) (h : H1 s m0 st.data) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b2Offset) ∧ H2 s p qs m0 st.data) st := by
  let E := frameEnv m0 st.data 112 (areas s m0) (fun _ ↦ 0)
    (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hwf : E.WF := c.frame h.frame.kept (areas_ok c).1 (areas_ok c).2
  have hM : Match E t1 st.data := by
    refine match_ofMachine ⟨rfl,rfl,rfl,rfl,trivial⟩
      ⟨h.frame.rsp_eval, by simpa [Sym.eval] using h.args .rdi (by simp),
        by simpa [Sym.eval] using h.args .rsi (by simp), trivial⟩ trivial trivial ⟨?_, trivial⟩
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    have hcount := h.count
    change st.data.regs.get64 .r12 = _ at hcount
    rw [Env.ofMachine_regs, hcount, ← BitVec.ofNat_mul]
    simp only [Env.base_ofMachine_eq, areas, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.map_some, Option.getD_some, ofInt_zero64, BitVec.add_zero]
    exact slot_alias (pOf m0) s.glued.size
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf (fun _ _ ↦ rfl) hpc hM
    fun mc hm hpc ↦ ?_
  have fr : Fr m0 0 mc.data := h.frame.of_block hwf hm (by native_decide) slots_le
  have hc : SameOutside st.data.dmem mc.data.dmem (HeaderWrites s m0) := by
    apply block_same hwf hm
    intro w hw b sz j hb hlo hhi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb
    · exact .inl (inRange_add (NativeRustcVm.NoWrap.mono (hwf.noWrap 0 _ _ rfl) (by native_decide)) (by simp at hlo hhi; omega))
    · exact .inr (.inl (by
        have hN : NativeRustcVm.NoWrap (pOf m0) 760 := hwf.noWrap 1 (pOf m0) 760 rfl
        have hj : 752 ≤ j := hlo
        rw [show j = 752 + (j-752) by omega, ← off_off]
        exact inRange_add (hN.sub (by decide : 752 + 8 ≤ 760)) (by change j < 752 + 8 at hhi; omega)))
    · exact .inr (.inr (inRange_add (hwf.noWrap 3 _ _ rfl) (by simp at hlo hhi; omega)))
    · exact .inr (.inr (inRange_add (hwf.noWrap 3 _ _ rfl) (by simp at hlo hhi; omega)))
    · exact .inr (.inr (inRange_add (hwf.noWrap 3 _ _ rfl) (by simp at hlo hhi; omega)))
    · exact .inr (.inr (inRange_add (hwf.noWrap 3 _ _ rfl) (by simp at hlo hhi; omega)))
    · exact .inl (inRange_add (NativeRustcVm.NoWrap.mono (hwf.noWrap 0 _ _ rfl) (by native_decide)) (by simp at hlo hhi; omega))
  have hs : Changes m0 mc.data := fun q hq ↦ (hc q fun hh ↦ hq (header_sub c hh)).trans (h.same q hq)
  have hrdi : reg mc.data .rdi = loc m0 16 := hm.regs .rdi _ rfl
  have hrsi : reg mc.data .rsi = reg m0 .rsi := by simpa [Sym.eval, E, areas] using hm.regs .rsi _ rfl
  have hrdx : reg mc.data .rdx = reg m0 .rdx := (hm.regs .rdx _ rfl).trans (h.args .rdx (by simp))
  have hlen := wordAt_write hm (r := 1) (o := 752) (sz := 760) (v := .bin .add .W64 (.reg .r12) (.lit 1)) rfl (by native_decide) (by native_decide)
  have hcount := h.count
  change st.data.regs.get64 .r12 = _ at hcount
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at hlen
  have hr : E.regs .r12 = countW s := hcount
  rw [hr] at hlen
  have hlen' : WordAt mc.data.dmem (off (pOf m0) 752) (s.glued.size + 1).toUInt64 := by
    change WordAt mc.data.dmem (off (pOf m0) 752) (UInt64.ofBitVec (BitVec.ofNat 64 (s.glued.size + 1)))
    rw [BitVec.ofNat_add]
    exact hlen
  have hp0 : EWAt st.data.dmem (pOf m0) s.claim :=
    NativeRustcVm.Layout.EWAt.of_same c.state.claim h.work (by native_decide)
  have hl0 : EWAt st.data.dmem (reg m0 .rsi) (lam m0) := by
    change EWAt st.data.dmem (reg m0 .rsi) (input m0 .rsi)
    rw [← c.old_input h.same (r := .rsi) (by simp)]
    exact NativeRustcVm.ewAt_of_mapped fun j hj ↦ h.frame.kept _ ((c.inputIn .rsi (by simp)).1.1.1 j hj)
  have hloads := loads (env := E) (r := 2) (o := 0) (x := lam m0) (by simpa [E, areas, off] using hl0)
  have hcl := loads (env := E) (r := 1) (o := 0) (x := s.claim) (by simpa [E, areas, off] using hp0)
  have halpha : E.load 1 24 8 = s.alphas.size.toUInt64.toBitVec := by
    refine load_ofMachine (n := 760) rfl ?_
    exact NativeRustcVm.Layout.WordAt.of_same c.state.alphas.2.1
      (h.work.sub (o := 24) (k := 8) (by native_decide)) (by native_decide)
  have hlu : EWAt mc.data.dmem (slot s m0) (lam m0) := NativeRustcVm.ewAt_iff.mpr ⟨
    by simpa [off, Sym.eval, hloads.1] using wordAt_write hm (r := 3) (o := 0) (v := .load 2 0 8) rfl (by native_decide) (by native_decide),
    by simpa [off, Sym.eval, hloads.2.1] using wordAt_write hm (r := 3) (o := 8) (v := .load 2 8 8) rfl (by native_decide) (by native_decide),
    by simpa [off, Sym.eval, hloads.2.2] using wordAt_write hm (r := 3) (o := 16) (v := .load 2 16 8) rfl (by native_decide) (by native_decide)⟩
  have hfold : WordAt mc.data.dmem (off (slot s m0) 24) s.alphas.size.toUInt64 := by
    simpa [Sym.eval, halpha] using wordAt_write hm (r := 3) (o := 24) (v := .load 1 24 8) rfl (by native_decide) (by native_decide)
  have hbatch : WordAt mc.data.dmem (loc m0 8) (.ofBitVec (reg m0 .rcx)) := by
    have he := h.args .rcx (by simp)
    change E.regs .rcx = _ at he
    simpa [Sym.eval, he] using wordAt_write hm (r := 0) (o := 8) (v := .reg .rcx) rfl (by native_decide) (by native_decide)
  have hwork := install c h.work hc hlen' hlu hfold
  have hmPre : EWMulPre mc.data :=
    ⟨c.callee_stack fr (by native_decide), by rw [hrdi]; exact c.local_in fr (by native_decide) (by native_decide) (by native_decide),
      by rw [hrsi]; exact c.ext_in fr (by native_decide) (by simp),
      by rw [hrdx]; exact c.ext_in fr (by native_decide) (by simp)⟩
  refine call_then hpc hmul hmPre fun d hpc hrsp ⟨hh, hb, sv⟩ ↦ ?_
  rw [hrdi, hrsi, hrdx, c.old_input hs (by simp : Reg64.rsi ∈ [.rsi,.rdx,.rcx]),
    c.old_input hs (by simp : Reg64.rdx ∈ [.rsi,.rdx,.rcx])] at hh
  rw [hrdi] at hb
  obtain ⟨fr', hs', hw'⟩ := c.field_after fr hs (by native_decide) (by native_decide) (by native_decide) hrsp sv hb
  have hr12 := (sv.1 .r12 rfl).trans ((hm.regs .r12 _ rfl).trans h.count)
  have hr15 : reg d.data .r15 = pOf m0 := (sv.1 .r15 rfl).trans (by simpa [Sym.eval, E, areas] using hm.regs .r15 _ rfl)
  have hr14 : reg d.data .r14 = reg m0 .rsi := (sv.1 .r14 rfl).trans (by simpa [Sym.eval, E, areas] using hm.regs .r14 _ rfl)
  have h3 : reg d.data .r13 = s.claim.c0.toBitVec := (sv.1 .r13 rfl).trans ((hm.regs .r13 _ rfl).trans hcl.1)
  have h4 : reg d.data .rbp = s.claim.c1.toBitVec := (sv.1 .rbp rfl).trans ((hm.regs .rbp _ rfl).trans hcl.2.1)
  have h5 : reg d.data .rbx = s.claim.c2.toBitVec := (sv.1 .rbx rfl).trans ((hm.regs .rbx _ rfl).trans hcl.2.2)
  have hbatch' := keep_batch c fr (by native_decide) (by native_decide) (by native_decide) hb hbatch
  exact .done _ ⟨hpc.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b1_next])),
    fr', hs', staged_same c hwork hw',
    hr12, hr15, hr14, hbatch', h3, h4, h5, hh⟩

end
end NativeRustcVmX64.Whir.GlueLevel
