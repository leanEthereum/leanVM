module

public import X86.Pilot.LayoutBuildN7Join
public import X86.Pilot.LayoutBuildN7Walks
public import X86.Pilot.LayoutBuildCeStep

/-!
# `cpu::layout::build`: `run_blocks`' dispatch (`Nc7Ok`, given `Nc7Tasks`)

`nc7Ok`: `wN0` (the `callq` at 780), what the dispatch entry knows (`N7D`), `dispatch`'s contract for allocating
families keeping `RegInv` over `n7F`, and back at 781 every slot done (`n7Slot`), its block owned and the blocks apart
from each other and from the buffers (`n7Apart`), `BodyF` and the columns through the slots' writes (`BodyF.keepT`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
  X86.Pilot.DispatchAllocRg X86.Pilot.LayoutBuildN7Walks X86.Cfg
open X86.Code.F.Layout_build (code jumps)
open X86.End (stackWin dispatchLabel)

@[expose] public section

section
variable [AllocModel] [XHost] {D : Nat} {TP : MachineData → Prop} {V : Vals}

/-- **`run_blocks`' dispatch** (780 to 781), `dispatch`'s contract for allocating families keeping `RegInv` and
`run_blocks`' tasks' (`Nc7Tasks`). -/
theorem nc7Ok {k : Nat} (hp : Placed code k) (hdA : ADispatchSpecRg D) (hn7 : Nc7Tasks D TP V) :
    Nc7Ok D TP V k := by
  intro m B T7 st h hA
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hb := hA.bd
  have hk0 := hb.cf.kept
  let E := Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 781)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match E SN st.data := by match_with using [SN] [hrsp] []
  ok_split wN0_ok with a_sp a_ret a_ww a_rg a_k
  walk_open hp wN0 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk01 := hm1.kept hwf
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
  have hsp1 : rspOf st1.data = B0 m := (hm1.regs .rsp _ a_sp).trans (ptr0 rfl)
  have hf8 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 8) := by
    have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 8) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := hf8.mono fun a ha => inMono ha (by omega)
  have kr : ∀ q ∈ ([.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] :
      List Reg64), reg st1.data q = reg st.data q := fun q hq => keepR' hm1 a_k hq
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LFn m B T7)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hb.cf.words p) (hA.fw p), hb.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, fws, LFn]) (by decide)
  have gO := hb.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  obtain ⟨-, kp1, hl1⟩ := memStep h gO hb.gV hb.kp hf1 fun a ha => b0X h ha
  have hX : BodyX m st.data.dmem (InRange (B0 m) 752) := fun a ha => .inl (b0X h ha).1
  have bd1 := BodyF.keep h hb ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1 hX
    (fun b _ _ => hl1 _) kp1
  have qO : Own m st.data.dmem B.Q (8 * qn m) := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have pO : Own m st.data.dmem B.P (8 * B.Pc) := hb.own (B.P, 8 * B.Pc) (by simp [Bufs.listF])
  have hpcB := hb.pc
  have cols1 := ColsP.keep h hA.cols (fun j hj => qO.word hf1 hX (by omega)) (fun x hx => pO.word hf1 hX (by omega))
  have hf := hN.f
  have hb0 := hN.b0
  have hnH : nHeld m < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos (nHeld m) with h0 | h0
    · rw [h0]; decide
    · have := (hA.t7.2 (by omega)).2.2.2.1
      unfold NoWrap at this
      omega
  have keep1 : st1.data.dmem.get? (F m + BitVec.ofNat 64 240) = some 0 := by
    rw [hf8 _ fun hx => ?_]
    · exact hA.keep
    · have b0n' := b0n
      unfold NoWrap at b0n'
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), hf, hb0] at hx
      omega
  have hD : N7D D V m B T7 st1.data := by
    refine ⟨hsp1, (kr .rdx (by simp)).trans hA.rdx, ?_, ?_, fun p hp => cf1.words p (List.mem_append_right _ hp),
      keep1, cols1, bd1, hA.t7.keep (fun _ => hl1 _) hk01, hA.t7d⟩
    · unfold DispatchKit.nOf
      rw [kr .rdi (by simp), hA.rdi, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hnH
    · unfold DispatchKit.callOf
      rw [kr .rsi (by simp), hA.rsi]
      rfl
  -- `dispatch`'s precondition.
  obtain ⟨wStk, wAl, wIn, wWin, wFr, wReg⟩ := dwin7 h hsp1 hk1 n7S_le
  have hn := hD.nn
  have hoq : ∀ s e p, e ≤ nOf st1.data → n7Out T7 s e p →
      InRange T7 (24 * nHeld m) p ∧ m.dmem.get? p = none ∧ ¬InRange base size p ∧ (st1.data.dmem.get? p).isSome :=
    fun s e p he ho => n7_out hD (by rw [← hn]; exact he) ho
  have hP : APreRg D (n7F D V m T7) st1.data := by
    refine ⟨⟨wStk, wAl, hm1.df.trans (hb.cf.df.trans h.df), fun p hp hx => ?_, fun s e p hs he ho => ?_,
      fun s1 e1 s2 e2 p _ hle _ he h1 h2 => n7_disj hD hle (by rw [← hn]; exact he) h1 h2, wReg, fun p hp hx => ?_,
      (hn7 m B T7 st1.data h hD).toA⟩, hn7 m B T7 st1.data h hD⟩
    · rcases hx with hr | ho
      · exact hr.2.1 hp
      · have := (wIn p hp).2.1
        rw [(hoq 0 _ p (Nat.le_refl _) ho).2.1] at this
        exact absurd this (by decide)
    · have ho' : n7Out T7 0 (nOf st1.data) p := by
        have := (hoq s e p he ho).1
        rw [hn]
        unfold n7Out
        simpa using this
      exact ⟨ho', fun hr => hr.2.2.2 (by rw [← hn]; exact ho')⟩
    · rcases hx with hr | ho
      · exact hr.2.2.1 hp
      · exact (hoq 0 _ p (Nat.le_refl _) ho).2.2.1 hp
  have offs : ∀ p ∈ ws m ++ (fws m B ++ LFn m B T7), 16 ≤ p.1 ∧ p.1 ≤ 744 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact wsx_off p (List.mem_append_left _ hp)
    rcases List.mem_append.mp hp with hp | hp
    · exact fwsLT_off (t := 0) (Pd := 0) (pcap := 0) p (List.mem_append_left _ hp)
    · simp only [LFn, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine adispatchRg_step hdA (n7F D V m T7) cf1 hpc1 hP (fun p hp j hj hx => ?_)
    (fun p hp j hj => hk1 _ (frameByteR h (offs p hp) hj).1) fun st2 hpc2 hsp2 hpost _ hcf2 hcs => ?_
  · obtain ⟨hs, hg, -⟩ := frameByteR h (offs p hp) hj
    rcases hx with ho | hw | hr
    · rw [(hoq 0 _ _ (Nat.le_refl _) ho).2.1] at hs
      exact absurd hs (by decide)
    · exact wFr p.1 j (offs p hp).1 (offs p hp).2 hj hw
    · exact hg hr
  -- Back at 781.
  obtain ⟨hj, hfr2, hrk, hsv⟩ := hpost
  have hwin : ∀ p, DispatchKit.Win D (n7F D V m T7) st1.data p → (m.dmem.get? p).isSome :=
    fun p hw => (wIn p (inMono hw (by show D + n7S ≤ D + n7S + 8; omega))).2.1
  have mNone : ∀ a, st1.data.dmem.get? a = none → m.dmem.get? a = none := fun a hn' => by
    rcases hq : m.dmem.get? a with _ | x
    · rfl
    · have := hk1 a (by rw [hq]; rfl)
      rw [hn'] at this
      exact absurd this (by decide)
  have hXT : ∀ a, AX D (n7F D V m T7) st1.data a → (m.dmem.get? a).isSome ∨ InRange base size a ∨
      st1.data.dmem.get? a = none ∨ InRange T7 (24 * nHeld m) a := fun a ha => by
    rcases ha with ho | hw | hr | hn'
    · exact .inr (.inr (.inr (hoq 0 _ a (Nat.le_refl _) ho).1))
    · exact .inl (hwin a hw)
    · exact .inr (.inl hr)
    · exact .inr (.inr (.inl hn'))
  have kp2 : Keep D m st2.data.dmem := ⟨(bd1.kp.fr.trans hfr2).mono fun a ha => ha.elim id fun hx => by
      rcases hx with ho | hw | hr | hn'
      · exact .inr (.inr (hoq 0 _ a (Nat.le_refl _) ho).2.1)
      · exact .inl (wWin a hw)
      · exact .inr (.inl hr)
      · exact .inr (.inr (mNone a hn')), fun q hq => (hrk q (hk1 q hq)).trans (bd1.kp.lv q hq)⟩
  have hlv : ∀ {b : BitVec 64} {n : Nat}, Own m st1.data.dmem b n → n ≠ 0 →
      live st2.data.dmem b = live st1.data.dmem b := fun bO hn0 => by
    have := (bO.2 hn0).2.2.1 0 (by omega)
    rw [BitVec.add_zero] at this
    exact hrk _ this
  have tnw : 24 * nHeld m ≠ 0 → NoWrap T7 (24 * nHeld m) := fun h0 => (hD.t7.2 h0).2.2.2.1
  have bd2 := BodyF.keepT h bd1 ⟨fun p hp => hcf2.words p (List.mem_append_left _ hp), hcf2.df, hcf2.kept⟩
    hsv.2.1 hD.t7d tnw hfr2 hXT (fun b hb' hn0 => hlv (bd1.own b hb') hn0) kp2
  have qO1 : Own m st1.data.dmem B.Q (8 * qn m) := bd1.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have pO1 : Own m st1.data.dmem B.P (8 * B.Pc) := bd1.own (B.P, 8 * B.Pc) (by simp [Bufs.listF])
  have cols2 := ColsP.keep h hD.cols
    (fun j hj => ownWordT qO1 (fun h1 h2 => disj_idx hD.t7d (i := 1) (j := 5) (by simp [Bufs.listF])
      (by simp [Bufs.listF]) (by decide) h1 h2) tnw hfr2 hXT (i := j) (by omega))
    (fun x hx => ownWordT pO1 (fun h1 h2 => disj_idx hD.t7d (i := 3) (j := 5) (by simp [Bufs.listF])
      (by simp [Bufs.listF]) (by decide) h1 h2) tnw hfr2 hXT (i := x) (by omega))
  have keep2 : st2.data.dmem.get? (F m + BitVec.ofNat 64 240) = some 0 := by
    obtain ⟨hs, hg, -⟩ := frameByteR h (o := 240) (i := 0) ⟨by decide, by decide⟩ (by decide)
    rw [BitVec.add_zero] at hs hg
    rw [hfr2 _ fun hx => ?_]
    · exact keep1
    rcases hx with ho | hw | hr | hn'
    · rw [(hoq 0 _ _ (Nat.le_refl _) ho).2.1] at hs
      exact absurd hs (by decide)
    · have := wFr 240 0 (by decide) (by decide) (by decide)
      rw [BitVec.add_zero] at this
      exact this hw
    · exact hg hr
    · rw [keep1] at hn'
      exact absurd hn' (by decide)
  have hS := n7Slot hD hj
  have so : ∀ g < nHeld m, Own m st2.data.dmem (sp7 T7 st2.data.dmem g) (8 * oLen) := fun g hg =>
    have s := hS g hg
    ⟨fun h0 => absurd h0 (by have := oLen_pos; omega),
      fun _ => ⟨s.ne, s.lv, s.map, s.nw, s.rg, fun i hi => mNone _ (s.fresh i hi)⟩⟩
  have sd : Disj (B.listF m ++ (T7, 24 * nHeld m) :: blks (sp7 T7 st2.data.dmem) (nHeld m)) := by
    rw [show B.listF m ++ (T7, 24 * nHeld m) :: blks (sp7 T7 st2.data.dmem) (nHeld m) =
      (B.listF m ++ [(T7, 24 * nHeld m)]) ++ blks (sp7 T7 st2.data.dmem) (nHeld m) by simp]
    refine List.pairwise_append.mpr ⟨hD.t7d, ?_, fun a ha b hb a0 _ => ?_⟩
    · unfold blks
      exact List.pairwise_map.mpr ((List.pairwise_lt_range (n := nHeld m)).imp_of_mem
        fun _ h2 hlt _ _ => n7Apart hD hj hlt (List.mem_range.mp h2))
    · obtain ⟨g, hg, rfl⟩ : ∃ g, g < nHeld m ∧ (sp7 T7 st2.data.dmem g, 8 * oLen) = b := by
        unfold blks at hb
        simpa using hb
      have aO : Own m st1.data.dmem a.1 a.2 := by
        rcases List.mem_append.mp ha with ha | ha
        · exact bd1.own a ha
        · rw [List.mem_singleton] at ha
          subst ha
          exact hD.t7
      have s := hS g hg
      obtain ⟨-, -, am, -, -, -⟩ := aO.2 a0
      refine DispatchKit.apart_of_notIn (by omega) oLen_pos fun p hp hq => ?_
      obtain ⟨j, hj', e⟩ := inRange_rep hq
      have := mapAt am hp
      rw [e, s.fresh j hj'] at this
      exact absurd this (by decide)
  refine .done _ ⟨sp7 T7 st2.data.dmem, hpc2, hsp2.trans (by rw [hsp1]; exact fB hN),
    (hcs .rbx rfl).trans ((kr .rbx (by simp)).trans hA.rbx), (hcs .r12 rfl).trans ((kr .r12 (by simp)).trans hA.r12),
    (hcs .r13 rfl).trans ((kr .r13 (by simp)).trans hA.r13), (hcs .rbp rfl).trans ((kr .rbp (by simp)).trans hA.rbp),
    (hcs .r14 rfl).trans ((kr .r14 (by simp)).trans hA.r14), (hcs .r15 rfl).trans ((kr .r15 (by simp)).trans hA.r15),
    fun p hp => hcf2.words p (List.mem_append_right _ hp), keep2, cols2, bd2, hD.t7.keep (fun hn0 => hlv hD.t7 hn0)
    hsv.2.1, fun g hg => ?_, so, sd⟩
  have s := hS g hg
  exact ⟨s.cap, rfl, s.len, s.val⟩

end

end

end X86.Pilot.LayoutBuild
