module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Cuts
public import ProverAsm.Bus.X64.LayoutOf.Fn.Contract
public import ProverAsm.Bus.X64.LayoutOf.Body.Entry
import ProverAsm.Heavy

/-!
# `layout_of` from directive 305 on: its cuts and a change of the constants

- `Ctx.ok`: the call of `layout_of` in the kit `Fn`; `Held.toO`: the state of `Body` in the kit;
- `rebase`: a cut of one part is a cut of another part, with other constants.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks Ctx Held fsz byte_of_wordAt inRegions_one inRegions_nil)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts after the change: the labels' addresses at their places. -/
def rebG [Kraken.Labels] (z : Pm) (cs : List (Label × Nat)) (g : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if 18 ≤ j ∧ j < 18 + nlT cs then startG z gsT cs j else g j

end

public section

variable [Host] {rt : Runtime} {S lb lm : Nat} {σ0 σ : RtState} {rows : Vector Nat 6} {m0 : MachineData}

theorem _root_.ProverAsm.Bus.X64.LayoutOf.Body.Ctx.ok (C : Ctx rt S σ0 lb lm rows m0) : (lz rt S σ0 m0).Ok := by
  refine ⟨C.rtPre, C.hS, C.pre.1.2.2.2.2.2.2.2.2.2.1, .rfl, fun a ha ↦ ?_, fun a ha ↦ (inRegions_nil ha).elim⟩
  have ha' := inRegions_one.mp ha
  obtain ⟨h1, h2, h3⟩ := C.res_byte ha'
  refine ⟨h1, ?_, fun h ↦ ?_, h3⟩
  · rintro (h | h | h)
    · exact h2 (.inl h)
    · exact h2 (.inr h)
    · exact inRegions_nil h
  · obtain ⟨⟨hw, hoff⟩, -⟩ := C.pre.1.2.2.2.2.2.1.1 _ List.mem_cons_self
    obtain ⟨s1, s2, -, -⟩ := C.stack
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff s1 s2] at h
    have := (ProverX64V3Clmul.Runtime.inRange_iff hw).mp ha'
    unfold Apart at hoff
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le s1] at hoff
    simp only at this hoff
    omega

/-- **The state of `Body` in the kit `Fn`.** -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Body.Held.toO {bx : List Blk} {P : DataMem → Prop} {d : MachineData}
    (H : Held rt S σ0 m0 bx [] P σ d) :
    HeldO (lz rt S σ0 m0) bx [] P σ d := by
  refine ⟨H.df, H.hole, H.frame.mono (fun a h ↦ h.imp_right fun h ↦ inRegions_one.mpr h) (fun _ h ↦ h.elim), ?_,
    fun b hb a ha ↦ ?_, opIn_nil, fun d' hd ↦ H.box d' fun a ha ↦ hd a ha inRegions_nil⟩
  · have := H.live
    rwa [List.append_nil] at this
  · exact (H.new b (List.mem_append_left _ hb) a ha).imp_right .inl

variable {z : Pm} {k : Nat} {A : Cut2} {cs : List (Label × Nat)} {bd : List (Sym × Nat)} {i ret : Nat}
  {regs : List (Reg64 × Sym)} {ws : List Write} {g : Nat → BitVec 64} {st : MachineState}

/-- **The state at a cut `A` is the state at the same directive with the constants `cs`.** -/
theorem rebase {bl : List Blk} {P : DataMem → Prop} (C : z.Ok) (hF : z.F = 912)
    (hob : ObjOk z obT [1]) (hwl : z.wl = [(reg z.m0 .rdi, 208)]) (hcs : CstOk z obT cs)
    (hbd : ∀ q ∈ bd, (q.1.eval ((eT cs bd).envAt 0 (startG z gsT cs) z.m0)).toNat < q.2)
    (H : HeldO z bl [] P σ st.data) (hfix : Fixed z.m0 z.F g) (hm : Match (A.envAt k g st.data) A.S st.data)
    (hpc : st.pc = Host.addrOf (k + i)) (hck : rebOk A cs bd regs ws = true) :
    AtO z k (nbT cs) [1] (mkT cs bd i ret [] regs [] ws) (fun _ ↦ bl) (fun _ ↦ P) (rebG z cs g) st := by
  obtain ⟨rt, S, F, σ0, m0, wl, gv, r0⟩ := z
  simp only at hF hwl
  subst hF hwl
  generalize hz : (Pm.mk rt S 912 σ0 m0 [(reg m0 .rdi, 208)] gv r0) = z at *
  have hzm : z.m0 = m0 := by rw [← hz]
  have hzF : z.F = 912 := by rw [← hz]
  have hzwl : z.wl = [(reg m0 .rdi, 208)] := by rw [← hz]
  have hgs : ∀ l ∈ gsT, l ∈ runtimeSyms := by decide
  have h0 := AtO.start (k := 0) (syms := gsT) (ret := 0) (ro := [2]) (P := fun _ _ ↦ True) C hob hgs hcs
    (bd := bd) (by rw [hzF]; exact hbd) (by rw [hzF]; decide) fun _ _ ↦ trivial
  rw [show startC z.F obT gsT 0 [2] cs bd = eT cs bd by rw [hzF]; rfl] at h0
  simp only [rebOk, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨h3, hrg⟩, hwd⟩, hb⟩, hrs⟩, hsz⟩, hlb⟩ := hck
  have hrsB : (mkT cs bd i ret [] regs [] ws).rs = (eT cs bd).rs := List.append_nil _
  -- the fixed ghosts
  have hlow : ∀ j ∈ [17, 5, 2], rebG z cs g j = startG z gsT cs j := fun j hj ↦ by
    have hj18 : ¬ (18 ≤ j ∧ j < 18 + nlT cs) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      omega
    unfold rebG
    rw [ite_eq_right hj18]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · have h := congrArg (· - BitVec.ofNat 64 z.F) (hfix.base.trans h0.fixed.base.symm)
      simpa only [BitVec.add_sub_cancel] using h
    · exact (hfix.regs .rdi).trans (h0.fixed.regs .rdi).symm
    · exact (hfix.regs .rcx).trans (h0.fixed.regs .rcx).symm
  have hreg : (mkT cs bd i ret [] regs [] ws).regions (rebG z cs g) = (eT cs bd).regions (startG z gsT cs) := by
    unfold Cut.regions
    rw [hrsB]
    refine List.map_congr_left fun q hq ↦ ?_
    have := (List.all_eq_true.mp hsz q hq)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rw [Prod.mk.injEq]
    refine ⟨this.2.elim (hlow q.1) fun h ↦ ?_, rfl⟩
    unfold rebG
    rw [ite_eq_left h]
  set B := mkT cs bd i ret [] regs [] ws with hB
  set g' := rebG z cs g with hg'
  have hbase : ∀ r, (B.envAt k g' st.data).base r = ((eT cs bd).envAt 0 (startG z gsT cs) z.m0).base r := fun r ↦ by
    show (((B.regions g')[r]?).map (·.1)).getD 0 = ((((eT cs bd).regions (startG z gsT cs))[r]?).map (·.1)).getD 0
    rw [hreg]
  have hbA : ∀ r ≤ 2, (B.envAt k g' st.data).base r = (A.envAt k g st.data).base r := fun r hr ↦ by
    show (((B.regions g')[r]?).map (·.1)).getD 0 = (((A.regions g)[r]?).map (·.1)).getD 0
    have hA : A.rs[r]? = [((17 : Nat), (920 : Nat)), (5, 208), (2, 48)][r]? := by
      rw [← h3, List.getElem?_take_of_lt (by omega)]
    have hBr : B.rs[r]? = [((17 : Nat), (920 : Nat)), (5, 208), (2, 48)][r]? := by
      rw [hrsB]
      have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    rw [Cut.regions_get, Cut.regions_get, hA, hBr]
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    have hl : ∀ j ∈ [17, 5, 2], g' j = g j := fun j hj ↦ by
      have hj18 : ¬ (18 ≤ j ∧ j < 18 + nlT cs) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        omega
      rw [hg']
      unfold rebG
      rw [ite_eq_right hj18]
    rcases this with rfl | rfl | rfl
    · exact hl 17 (by decide)
    · exact hl 5 (by decide)
    · exact hl 2 (by decide)
  have hev : ∀ e : Sym, okSym (nlT cs) e = true → e.eval (B.envAt k g' st.data) = e.eval (A.envAt k g st.data) :=
      fun e he ↦ by
    cases e with
    | var j =>
      have hj := of_decide_eq_true he
      show g' j = g j
      rw [hg']
      unfold rebG
      rw [ite_eq_right (by omega)]
    | ptr r o =>
      show (B.envAt k g' st.data).base r + _ = (A.envAt k g st.data).base r + _
      rw [hbA r (of_decide_eq_true he)]
    | lit n => rfl
    | label l => rfl
    | _ => exact absurd he Bool.false_ne_true
  unfold Cut.envAt at hbase hbA hev
  have hrs' : rsOk z.F (nbT cs) B = true := by rw [hzF]; exact hrs
  have hblk : blks (nbT cs) B g' = [] := by
    refine List.drop_eq_nil_of_le ?_
    rw [hreg]
    unfold Cut.regions
    rw [List.length_map]
    simp only [eT, startC, Cut2.entry, Cut.entry, List.length_cons, List.length_append, List.length_map,
      List.length_mapIdx, gotLabs, nbT]
    omega
  refine AtO.mk C (by rw [hblk]; exact H) hpc ⟨fun r ↦ ?_, ?_, ?_⟩ (Cut2.match_of (fun q hq ↦ ?_) (fun w hw j hj ↦ ?_)
    (fun q hq ↦ ?_) (fun q hq ↦ nomatch hq) (fun q hq ↦ nomatch hq) fun q hq ↦ ?_) hrs' (fun r hr ↦ ?_)
      (by rw [hzF]; exact List.mem_cons_self) (fun a ha ↦ ?_) (fun r hr b n hb' ↦ ?_)
      fun r r2 b b2 n n2 _ _ hr hne hb' hb2 ↦ ?_
  · rw [hg']
    unfold rebG
    rw [ite_eq_right (by have : r.idx < 18 := by cases r <;> decide
                         omega)]
    exact hfix.regs r
  · rw [hg']
    unfold rebG
    rw [ite_eq_right (by omega)]
    exact hfix.ret
  · rw [hg']
    unfold rebG
    rw [ite_eq_right (by omega)]
    exact hfix.base
  · have h := List.all_eq_true.mp hrg q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine Eq.trans ?_ (hev q.2 h.2).symm
    exact hm.regs q.1 q.2 h.1
  · rcases List.mem_append.mp hw with hw | hw
    · simp only [gotWords, List.mem_mapIdx] at hw
      obtain ⟨j', hj', rfl⟩ := hw
      have hl := h0.m.known ⟨1 + 2 + j', 0, 8, .label gsT[j']⟩ (by
        refine List.mem_cons_of_mem _ ?_
        show _ ∈ gotWords _ _
        simp only [gotWords, List.mem_mapIdx]
        exact ⟨j', hj', rfl⟩)
      have hq : (gotLabs gsT ++ cs)[j']? = some (gotLabel gsT[j'], 8) := by
        rw [List.getElem?_append_left (by simpa [gotLabs] using hj'), gotLabs, List.getElem?_map,
          List.getElem?_eq_getElem hj']
        rfl
      have hsG : startG z gsT cs = entryG z.m0 912 (gotLabs gsT ++ cs) := by
        unfold startG
        rw [hzF]
      have hbb : ((eT cs bd).env (startG z gsT cs) z.m0 (Host.addrOf (0 + (eT cs bd).ret)).toBitVec).base
          (1 + 2 + j') = gotAddr gsT[j'] := by
        rw [hsG]
        refine (entry_label_base (fsz := 912) (rest := obT.map fun o ↦ (o.1.idx, o.2)) (labs := gotLabs gsT ++ cs)
          (lw := gotWords (obT.map fun o ↦ (o.1.idx, o.2)).length gsT) (ret := 0)
          (ro := [2] ++ gotRo (obT.map fun o ↦ (o.1.idx, o.2)).length (gsT.length + cs.length)) (bd := bd)
          (m0 := z.m0) (k := 0) (List.getElem?_eq_some_iff.mp hq).1).trans ?_
        rw [(List.getElem?_eq_some_iff.mp hq).2]
        rfl
      simp only at hj ⊢
      rw [hbase, hbb, show 0 + j = j from Nat.zero_add j]
      exact byte_of_wordAt (H.got.1 _ (hgs _ (List.getElem_mem hj'))).1 hj
    · have h := List.all_eq_true.mp hwd w hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [hbA w.r h.1.2, hev w.v h.2]
      exact hm.known w h.1.1 j hj
  · rw [hbase]
    exact h0.m.labels q.1 q.2 (of_decide_eq_true (List.all_eq_true.mp hlb q hq))
  · have h := List.all_eq_true.mp hb q hq
    have h1 := h0.m.bounds q.1 q.2 hq
    unfold fixBound at h
    split at h
    · rename_i r o n e
      rw [e] at h1 ⊢
      simp only [Sym.eval] at h1 ⊢
      rw [hbase]
      exact h1
    · cases h
  · obtain ⟨h1, h2⟩ := h0.p.1 r hr
    exact ⟨h1, fun b hb' ↦ h2 b (by rw [← hreg]; exact hb')⟩
  · rw [hzwl] at ha
    have ha' := inRegions_one.mp ha
    have h1 : (B.regions g')[1]? = some (reg m0 .rdi, 208) := by
      rw [hreg]
      show some (startG z gsT cs 5, 208) = _
      rw [show startG z gsT cs 5 = reg m0 .rdi from (h0.fixed.regs .rdi).trans (by rw [hzm])]
    have hnw : NoWrap (reg m0 .rdi) 208 := h0.wf.noWrap 1 _ _ (by rw [hreg] at h1; exact h1)
    refine ⟨(1, 0, 208), List.mem_cons_of_mem _ List.mem_cons_self, _, _, h1, ?_⟩
    have := (ProverX64V3Clmul.Runtime.inRange_iff hnw).mp ha'
    simp only
    omega
  · rw [hreg] at hb'
    refine ⟨?_, h0.wf.noWrap r b n hb', h0.outer r b n hb' (by exact List.not_mem_nil)⟩
    rw [Cut.regions_get] at hb'
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hb'
    have := List.all_eq_true.mp hsz q (List.mem_of_getElem? hq)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    cases he
    exact this.1
  · rw [hreg] at hb' hb2
    exact h0.wf.disjointOf r r2 b b2 n n2 hr hne hb' hb2

end

end ProverAsm.Bus.X64.LayoutOf.Tail
