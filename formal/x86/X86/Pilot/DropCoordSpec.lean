module

public import X86.Pilot.DropCoordWalkSteps

/-!
# The drop glue of `Vec<Coord>`: the contract

`xstep`: the exit returns (no buffer) or jumps to `free` on the buffer. `spec`: by induction on the depth `N`, the
recursive call's contract the one at depth `N - 1` at the function's own label (the recursion rule of
`X86/Cfg/Rec.lean` with the depth as the measure, each depth its own contract since the stack grows with it); the
loop over the elements by `Sym.loop`.
-/

namespace X86.Pilot.DropCoord

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Ptr_drop_glue_14

@[expose] public section

section
variable [AllocModel] {N : Nat} {m : MachineData}

theorem bufC (hc : capOf m.dmem (selfOf m) ≠ 0) : (pt m, sb m) ∈ blkM (N + 1) m := by
  unfold blkM; rw [blk_succ]; exact List.mem_append_right _ (mem_buf hc)

theorem bufC_dist (hpre : Pre (N + 1) m) (hc : capOf m.dmem (selfOf m) ≠ 0) {b : BitVec 64 × Nat}
    (hb : b ∈ ks N m (ln m)) : b.1 ≠ pt m ∧ Apart b.1 b.2 (pt m) (sb m) := by
  have h := hpre.dist
  unfold blkM at h
  rw [blk_succ, List.pairwise_append] at h
  exact h.2.2 b hb _ (mem_buf hc)

theorem win_eq (hpre : Pre (N + 1) m) {d : MachineData} (hr : rspOf d = rspOf m) :
    win d = W (N + 1) m + BitVec.ofNat 64 (K (N + 1) - stack) := by
  obtain ⟨hFn, hW, hr', hK⟩ := nums hpre
  have := hpre.sp
  apply BitVec.eq_of_toNat_eq
  unfold win
  rw [toNat_add_ofNat _ _ (by omega), hW, BitVec.toNat_sub, BitVec.toNat_ofNat, hr]
  have hl := (rspOf m).isLt
  omega

/-- The return. -/
def Ret [Host] (N : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post (N + 1) m st.data

omit [AllocModel] in
theorem exit_cs [Labels] {d : MachineData} {S : SState} {st : MachineState} {ret : BitVec 64}
    (hc : Com m d) (hF : Mapped d.dmem (F m) 56) (hm : Match (Env.ofMachine d (R1 m) (fun _ => 0) ret) S st.data)
    (hpop : popsOk S 1 saves = true) : ∀ q, calleeSaved q = true → reg st.data q = reg m q := by
  refine exit_saved hm (r := 1) rfl hF hpop (fun p hp => ⟨by have := saves_off p hp; omega, hc.sv p hp⟩)
    fun q hq hn => ?_
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (List.mem_map_of_mem (f := Prod.fst) (show ((.rbx : Reg64), 16) ∈ saves by unfold saves; simp)) hn
  · exact hc.rbp
  · exact absurd (List.mem_map_of_mem (f := Prod.fst) (show ((.r12 : Reg64), 24) ∈ saves by unfold saves; simp)) hn
  · exact hc.r13
  · exact absurd (List.mem_map_of_mem (f := Prod.fst) (show ((.r14 : Reg64), 32) ∈ saves by unfold saves; simp)) hn
  · exact absurd (List.mem_map_of_mem (f := Prod.fst) (show ((.r15 : Reg64), 40) ∈ saves by unfold saves; simp)) hn

/-- **The exit**: the return, or the tail jump to `free` on the buffer. -/
theorem xstep [Host] {k : Nat} (hp : Placed code k) (hpre : Pre (N + 1) m)
    (hfree : Spec (Labels.label "free") FreePre FreePost) {st : MachineState} (h : Xd k N m st) :
    Eventually (step1 Host.exe) (Ret N m) st := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp; have w0 := hpre.wNw; have wg := hpre.wG
  unfold NoWrap at w0; unfold Apart at wg
  have hbs : ∀ b ∈ ks N m (ln m), b ∈ blkM (N + 1) m := fun b hb => ks_sub (Nat.le_refl _) hb
  have hF := fmap hpre h.eff hbs
  have hwf := wf1 (vars := fun _ => 0) (ret := 0) hpre h.com hF
  have hm : Match (Env.ofMachine st.data (R1 m) (fun _ => 0) 0) xS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 8).symm, h.com.r14.trans (eval_p00 rfl).symm,
      h.com.rbx.trans (rbx_eval hpre h.com rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with sp0 sp1 rdi1 pop0 pop1 mem0 mem1 rg0 rg1
  have hcap := cap_eval (d := st.data) (R := R1 m) (vars := fun _ => 0) (ret := 0) rfl (self_map hpre h.com)
    h.com.self
  have hret : word st.data.dmem (F m + BitVec.ofNat 64 48) = word m.dmem (rspOf m) := by
    rw [show F m + BitVec.ofNat 64 48 = rspOf m from BitVec.sub_add_cancel _ _]; exact word_congr h.com.ret
  have hblk : blkM (N + 1) m = ks N m (ln m) ++ bufB m.dmem (selfOf m) := blk_succ _ _ _
  refine walk_then hp wX hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  · have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf mem0
    have hc0 : capOf m.dmem (selfOf m) = 0 := by
      have h1 := hcd.1; dsimp only at h1; rw [hcap] at h1; exact of_decide_eq_true h1
    have h56 : BitVec.ofNat 64 56 = BitVec.ofNat 64 48 + BitVec.ofNat 64 8 := rfl
    refine ⟨exit_ret (r := 1) rfl hF (o := 48) (by decide) hret hpc', exit_rsp hm' rfl sp0 (k := 56) ?_, ?_,
      exit_cs h.com hF hm' pop0⟩
    · rw [h56, ← BitVec.add_assoc, show F m + BitVec.ofNat 64 48 = rspOf m from BitVec.sub_add_cancel _ _]
    · show Eff m st'.data (blkM (N + 1) m) (W (N + 1) m) (K (N + 1))
      rw [hblk]
      simp only [bufB, hc0, ↓reduceIte, List.append_nil]
      exact eff_walk hpre h.eff hbs (SameOutside.of_eq hd _) (fun p hp => by rw [hd]; exact hp) hm'.df
  · obtain ⟨d', pc⟩ := st'
    have hpc'' : pc = Labels.label "free" := hpc'
    subst hpc''
    have hd : d'.dmem = st.data.dmem := hm'.dmem_eq hwf mem1
    have hc0 : capOf m.dmem (selfOf m) ≠ 0 := by
      have h1 := hcd.1; dsimp only at h1; rw [hcap] at h1; exact of_decide_eq_false h1
    have he' : Eff m d' (ks N m (ln m)) (W (N + 1) m) (K (N + 1)) :=
      eff_walk hpre h.eff hbs (SameOutside.of_eq hd _) (fun p hp => by rw [hd]; exact hp) hm'.df
    have hrdi : reg d' .rdi = pt m := (hm'.regs .rdi _ rdi1).trans (rbx_eval hpre h.com rfl)
    have hrsp : rspOf d' = rspOf m := (hm'.regs .rsp _ sp1).trans ((eval_ptr rfl 48).trans (BitVec.sub_add_cancel _ _))
    have hb := bufC (N := N) hc0
    obtain ⟨h0, -, -, hn, hgb, hwb, -⟩ := hpre.own _ hb
    obtain ⟨hl, hmp, -⟩ := own_at hpre he' hbs hb fun b' hb' => bufC_dist hpre hc0 hb'
    dsimp only at h0 hn hgb hwb hl hmp
    have hwin := win_eq hpre hrsp
    have hwm := wmap hpre he' hbs
    have hnb : NoWrap (pt m) (sb m) := hn
    unfold NoWrap at hn; unfold Apart at hgb hwb
    have hpreF : FreePre d' := by
      refine ⟨⟨by rw [hrsp]; omega, ?_, ?_, ?_, hm'.df.trans (h.eff.2.2.2.2.trans hpre.df)⟩, .inr ⟨sb m, ?_⟩⟩
      · rw [hwin]; exact hwm.shift (by omega)
      · rw [hwin]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · rw [hrdi]
        refine ⟨hl, hmp, by unfold NoWrap; omega, by unfold Apart; omega, ?_⟩
        rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    have hl0 : live d'.dmem (reg d' .rdi) = some (sb m) := by rw [hrdi]; exact hl
    have hr0 : reg d' .rdi ≠ 0 := by rw [hrdi]; exact h0
    refine Eventually.bind (hfree d' hpreF) fun st3 ⟨hpc3, hsp3, hq⟩ => .done _ ⟨?_, ?_, ?_, ?_⟩
    · rw [hpc3]; unfold retOf
      rw [hrsp, loadInt_congr (d := m.dmem) (d' := d'.dmem) fun i hi => by rw [hd]; exact h.com.ret i hi]
    · rw [hsp3, hrsp]
    · have hef := Eff.ofFree hq hl0 hr0
      rw [hwin, hrdi] at hef
      show Eff m st3.data (blkM (N + 1) m) (W (N + 1) m) (K (N + 1))
      rw [hblk]
      simp only [bufB, hc0, ↓reduceIte]
      refine he'.trans (hef.widen fun q hq' => ?_) (hpre.wNw.mono (by omega)) (fun b hb' => ?_)
        fun b hb' b2 hb2 => ?_
      · rcases Nat.eq_zero_or_pos stack with hs0 | hpos
        · unfold InRange at hq'; omega
        · exact hq'.widen (by omega) (hpre.wNw.mono (by omega)) hpos
      · obtain ⟨-, -, -, hn', hg', hw', -⟩ := hpre.own b (hbs b hb')
        exact ⟨hn', hg', hw'.mono (Nat.le_refl _) (by omega)⟩
      · rw [List.mem_singleton] at hb2
        subst hb2
        obtain ⟨h1, h2⟩ := bufC_dist hpre hc0 hb'
        exact ⟨h1, hnb, h2⟩
    · intro r hr'
      exact ((hq.2 _ hl0 hr0).2.2.2.2.1 r hr').trans (exit_cs h.com hF hm' pop1 r hr')

/-- **The contract of the drop glue of `Vec<Coord>`**, at every depth `N`: placed anywhere, given `free`'s contract,
it frees every block of the tree (`blk N`), its stack `K N` the only other change. -/
theorem spec [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    ∀ N, Spec (Host.addrOf k) (Pre N) (Post N)
  | 0 => fun _ hpre => (hpre.good : False).elim
  | N + 1 => by
    have hself : Spec (Labels.label sym) (Pre N) (Post N) := Spec.at_entry hp entry_at (spec hp hfree N)
    intro m hpre
    refine Eventually.bind (entry hp hpre) fun st h0 => ?_
    have hloop : Eventually (step1 Host.exe) (Xd k N m) st := by
      rcases h0 with hx | hh
      · exact .done _ hx
      · refine Sym.loop (Q := Xd k N m) (fun j st => (∃ i, j = 2 * (ln m - i) ∧ Hd k N m i st) ∨
          (∃ i, j + 1 = 2 * (ln m - i) ∧ Bd k N m i st)) (fun j st h => ?_) (.inl ⟨0, rfl, hh⟩)
        rcases h with ⟨i, rfl, hH⟩ | ⟨i, hj, hB⟩
        · exact Eventually.mono (head hp hpre hself hH) fun s' hb =>
            .inr ⟨2 * (ln m - i) - 1, by have := hH.lt; omega, .inr ⟨i, by have := hH.lt; omega, hb⟩⟩
        · exact Eventually.mono (bstep hp hpre hB) fun s' h => h.elim
            (fun hh => .inr ⟨2 * (ln m - (i + 1)), by have := hh.lt; omega, .inl ⟨i + 1, rfl, hh⟩⟩) .inl
    exact Eventually.bind hloop fun st' hx => xstep hp hpre hfree hx

end

end

end X86.Pilot.DropCoord
