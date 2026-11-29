module

public import X86.Pilot.Drop5Steps

/-!
# `<Vec<(String, Vec<Vec<E>>)> as Drop>::drop`: the contract

`entry`: the pushes, to the return (no elements) or the outer head. `tstep`: the outer buffer freed or not. `ustep`:
the next element or the return. `elem`: an element, its inner loop by `Sym.loop`; `spec`: the outer loop by
`Sym.loop`.
-/

namespace X86.Pilot.Drop5

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Drop_5
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- The return. -/
def Ret [Host] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

omit [AllocModel] in
theorem F_ret (m : MachineData) : F m + BitVec.ofNat 64 64 = rspOf m := BitVec.sub_add_cancel _ _

omit [AllocModel] in
theorem F_ret8 (m : MachineData) : F m + BitVec.ofNat 64 72 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 72 = BitVec.ofNat 64 64 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, F_ret]

omit [AllocModel] in
theorem exit_cs6 {q : Reg64} (hq : calleeSaved q = true) : q ∈ saves.map Prod.fst := by
  have h := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [saves]

/-- **The entry**: the pushes, then the return (no elements) or element 0's head. -/
theorem entry [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Ret m st ∨ Hd k m 0 st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  have hsp := hpre.sp; have w0 := hpre.wNw; have t0 := hpre.tNw; have tW := hpre.tW
  unfold NoWrap at w0 t0; unfold Apart at tW
  have hF : Mapped m.dmem (F m) 72 := by rw [F_eq hpre]; exact hpre.wMap.shift (by omega)
  have hwf : (Env.ofMachine m [(F m, 72)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨hF, nw (a := F m) (n := 72) (by omega)⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine m [(F m, 72)] (fun _ => 0) 0) eS m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 64).trans (F_ret m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with sp0 mem0 pop0 sp1 rbx1 r141 r151 ww1 sv1 rg0 rg1
  have hn := az_eval (Env.ofMachine m [(F m, 72)] (fun _ => 0) 0) (.reg .rsi)
  have hret : word m.dmem (F m + BitVec.ofNat 64 64) = word m.dmem (rspOf m) := by rw [F_ret]
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hd : st'.data.dmem = m.dmem := hm'.dmem_eq hwf mem0
    have hn0 : nM m = 0 := by have := hcd.1; dsimp only at this; rw [hn] at this; exact of_decide_eq_true this
    refine ⟨exit_ret (r := 0) rfl hF (o := 64) (by decide) hret hpc', exit_rsp hm' rfl sp0 (k := 72) (F_ret8 m), ?_,
      exit_saved hm' (r := 0) rfl hF pop0 (fun p hp => nomatch hp) fun q _ _ => rfl⟩
    show Eff m st'.data (blks m.dmem (pM m) (nM m)) (W m) K
    rw [hn0]
    exact Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) (SameOutside.of_eq hd _)
      (fun p hp => by rw [hd]; exact hp) hm'.df
  · have hn0 : nM m ≠ 0 := by have := hcd.1; dsimp only at this; rw [hn] at this; exact of_decide_eq_false this
    have hs := hm'.sameOutside_range hwf ww1 (r := 0) (sz := 72) (lo := 8) (hi := 64) rfl
      (nw (a := F m) (n := 64) (by omega)) (by decide)
    refine ⟨hpc', ⟨(hm'.regs .rsp _ sp1).trans (eval_ptr rfl 8), ⟨hm'.regs .r14 _ r141, hm'.regs .rbx _ rbx1,
      fun q hq => ?_, fun i hi => hs _ ?_, fun i hi => hs _ ?_⟩, ⟨blkM m, rfl⟩,
      Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) (hs.mono fun q h => ?_)
        (hm'.kept hwf) hm'.df⟩, by omega, hm'.regs .r15 _ r151⟩
    · obtain ⟨h1, h2⟩ := saves_off q hq
      rw [hm'.word hwf (r := 0) (sz := 72) (by rw [rg1]; rfl) rfl (by omega), savesOk_spec sv1 q hq]
      rfl
    · range_omega
    · range_omega
    · revert h; range_omega

/-- **After the inner loop**: the outer buffer's capacity, then nothing or `free` on it. -/
theorem tstep [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {i : Nat} {st : MachineState} (h : Td k m i st) : Eventually (step1 Host.exe) (Ud k m i) st := by
  obtain ⟨hwf, hem, hes⟩ := env1 hpre h.pt h.lt (vars := fun _ => 0) (ret := (Host.addrOf (k + 41)).toBitVec)
  have hm : Match (Env.ofMachine st.data [(F m, 72), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 41)).toBitVec)
      sS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, h.r12.trans (ptr10 rfl).symm, trivial⟩
      trivial trivial trivial
  ok_split wT_ok with m0 c1 r150 r151 rdi1 rg0 rg1
  have hcap := cz_eval (Env.ofMachine st.data [(F m, 72), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 41)).toBitVec)
    1 24
  rw [ld (m := m) rfl hem hes (by omega)] at hcap
  refine walk_then hp wT hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hcd, hpc'⟩ => ?_, trivial⟩
  · have hc0 : capOf m.dmem (vv (eAt (pM m) i)) = 0 := by
      have := hcd.1; dsimp only at this; rw [hcap] at this; exact of_decide_eq_true this
    have hpt := pt_mid hpre h.pt hwf hm' m0
    refine ⟨hpc', ?_, h.lt, (hm'.regs .r15 _ r150).trans h.r15⟩
    show Pt m st'.data (blks m.dmem (pM m) (i + 1))
    rw [blks_succ]
    unfold eblk
    rw [buf_zero hc0, List.append_nil]
    exact hpt
  · have hc0 : capOf m.dmem (vv (eAt (pM m) i)) ≠ 0 := by
      have := hcd.1; dsimp only at this; rw [hcap] at this; exact of_decide_eq_false this
    obtain ⟨hrsp', hc', he', hdf'⟩ := pt_cl hpre h.pt hwf hm' c1
    obtain ⟨r, hL⟩ := pfxT (d := m.dmem) (p := pM m) (n := nM m) h.lt hc0
    have hrdi : reg st'.data .rdi = ptrOf m.dmem (vv (eAt (pM m) i)) := by
      refine (hm'.regs .rdi _ rdi1).trans ?_
      show (Env.ofMachine st.data [(F m, 72), (el m i, 48)] (fun _ => 0) (Host.addrOf (k + 41)).toBitVec).load 1 32 8
        = _
      rw [ld (m := m) rfl hem hes (by omega)]
      unfold ptrOf vv el
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine free_step hfree hpre hL hc' he' hrsp' hrdi hdf' rfl hpc' fun st2 hpc2 hcs hpt => .done _ ⟨hpc2, ?_, h.lt,
      (hcs _ rfl).trans ((hm'.regs .r15 _ r151).trans h.r15)⟩
    show Pt m st2.data (blks m.dmem (pM m) (i + 1))
    rw [blks_succ]
    unfold eblk
    rw [buf_ne hc0]
    have hpt' := hpt
    simp only [List.append_assoc] at hpt'
    exact hpt'

/-- **After the outer buffer**: the next element's head, or the return. -/
theorem ustep [Host] {k : Nat} (hp : Placed code k) (hpre : Pre m) {i : Nat} {st : MachineState} (h : Ud k m i st) :
    Eventually (step1 Host.exe) (fun st' => Hd k m (i + 1) st' ∨ Ret m st') st := by
  have hwf := env0 hpre h.pt (vars := fun _ => 0) (ret := 0)
  obtain ⟨r0, hL0⟩ := h.pt.pfx
  have hF := fmap hpre hL0 h.pt.eff
  have hm : Match (Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0) uS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.pt.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wU_ok with m0 r150 sp1 mem1 pop1 rg0 rg1
  have hcnt := next_eval (E := Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0) h.pt.com.rbx h.r15 h.lt
  refine walk_then hp wU hwf (by walk_ret) h.pc hm ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hne : i + 1 ≠ nM m := by
      have := hcd.1; dsimp only at this; rw [hcnt] at this
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this
    refine ⟨hpc', pt_mid hpre h.pt hwf hm' m0, by have := h.lt; omega, (hm'.regs .r15 _ r150).trans ?_⟩
    show BinOp.apply .add .W64 (reg st.data .r15) (BitVec.ofNat 64 1) = _
    rw [h.r15]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · have heq : i + 1 = nM m := by
      have := hcd.1; dsimp only at this; rw [hcnt] at this; simp only [Bool.not_eq_false', decide_eq_true_eq] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf mem1
    have hret : word st.data.dmem (F m + BitVec.ofNat 64 64) = word m.dmem (rspOf m) := by
      rw [F_ret]; exact word_congr h.pt.com.ret
    refine ⟨exit_ret (r := 0) rfl hF (o := 64) (by decide) hret hpc', exit_rsp hm' rfl sp1 (k := 72) (F_ret8 m), ?_,
      exit_saved hm' (r := 0) rfl hF pop1 (fun p hp => ⟨by have := saves_off p hp; omega, h.pt.com.sv p hp⟩)
        fun q hq hn => absurd (exit_cs6 hq) hn⟩
    show Eff m st'.data (blks m.dmem (pM m) (nM m)) (W m) K
    rw [← heq]
    exact eff_walk hpre hL0 h.pt.eff (SameOutside.of_eq hd _) (fun p hp => by rw [hd]; exact hp) hm'.df

/-- An element: its string, its inner loop, its outer buffer. -/
theorem elem [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {i : Nat} {st : MachineState} (h : Hd k m i st) : Eventually (step1 Host.exe) (Ud k m i) st := by
  refine Eventually.bind (head hp hfree hpre h) fun s1 h1 => Eventually.bind (sstep hp hpre h1) fun s2 h2 => ?_
  have hT : Eventually (step1 Host.exe) (Td k m i) s2 := by
    rcases h2 with ht | hi
    · exact .done _ ht
    · refine Sym.loop (Q := Td k m i) (fun n st => (∃ j, n = 2 * (ln2 m i - j) ∧ Id k m i j st) ∨
        (∃ j, n + 1 = 2 * (ln2 m i - j) ∧ Bd k m i j st)) (fun n st hI => ?_) (.inl ⟨0, rfl, hi⟩)
      rcases hI with ⟨j, rfl, hI⟩ | ⟨j, hj, hB⟩
      · exact Eventually.mono (istep hp hfree hpre hI) fun s' hb =>
          .inr ⟨2 * (ln2 m i - j) - 1, by have := hI.jl; omega, .inr ⟨j, by have := hI.jl; omega, hb⟩⟩
      · exact Eventually.mono (bstep hp hpre hB) fun s' h => h.elim
          (fun hh => .inr ⟨2 * (ln2 m i - (j + 1)), by have := hh.jl; omega, .inl ⟨j + 1, rfl, hh⟩⟩) .inl
  exact Eventually.bind hT fun s3 h3 => tstep hp hfree hpre h3

/-- **The contract of `<Vec<(String, Vec<Vec<E>>)> as Drop>::drop`**: placed anywhere, given `free`'s contract, it
frees every block of the elements (`blkM`), its stack `K` the only other change. -/
theorem spec [Host] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h0 => ?_
  rcases h0 with hr | hh
  · exact .done _ hr
  · refine Sym.loop (Q := Ret m) (fun n st => (∃ i, n = 2 * (nM m - i) ∧ Hd k m i st) ∨
      (∃ i, n + 1 = 2 * (nM m - i) ∧ Ud k m i st)) (fun n st hI => ?_) (.inl ⟨0, rfl, hh⟩)
    rcases hI with ⟨i, rfl, hH⟩ | ⟨i, hi, hU⟩
    · exact Eventually.mono (elem hp hfree hpre hH) fun s' hu =>
        .inr ⟨2 * (nM m - i) - 1, by have := hH.lt; omega, .inr ⟨i, by have := hH.lt; omega, hu⟩⟩
    · exact Eventually.mono (ustep hp hpre hU) fun s' h => h.elim
        (fun hh => .inr ⟨2 * (nM m - (i + 1)), by have := hh.lt; omega, .inl ⟨i + 1, rfl, hh⟩⟩) .inl

end

end

end X86.Pilot.Drop5
