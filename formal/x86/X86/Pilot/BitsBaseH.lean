module

public import X86.Pilot.BitsBaseT

/-!
# `cpu::execute::bits_base`: back from `log_at`

`tailH`: `log_at`'s tag byte; `Err` passed on (`ErrOut`), or `Ok(k)` on to the bounds check (`tailT`) with `s = k`.
-/

namespace X86.Pilot.BitsBase

open X86.Sym X86.Code.F.Execute_bits_base_be8da4c4 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.ExecDlogAt (BoxD)

@[expose] public section

section
variable [AllocModel]

/-- `OkOut` from an earlier memory, the bytes between changed in the window only. -/
theorem OkOut.pre {m : MachineData} {d d1 e : DataMem} {X : BitVec 64 → Prop} (h : SameOutside d d1 X)
    (hX : ∀ q, X q → Wb m q) (hk : Kept d d1) {v : Nat} (ho : OkOut m d1 e v) : OkOut m d e v :=
  ⟨ho.1, ho.2.1, (h.trans ho.2.2.1).mono fun q h => h.elim (fun x => .inl (hX q x)) id, hk.trans ho.2.2.2⟩

/-- `OomOut` from an earlier memory, the bytes between changed in the window only. -/
theorem OomOut.pre {m : MachineData} {d d1 e : DataMem} {X : BitVec 64 → Prop} (h : SameOutside d d1 X)
    (hX : ∀ q, X q → Wb m q) (hXb : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) (hk : Kept d d1)
    (ho : OomOut m d1 e) : OomOut m d e := by
  obtain ⟨h1, ⟨b0, b16, hF, hl, ht⟩, hso, hke, hlv⟩ := ho
  refine ⟨h1, ⟨b0, b16, KWordAt.fresh_of hk hF, hl, ht⟩, (h.trans hso).mono fun q hq => ?_, hk.trans hke,
    fun q hq => (hlv q (hk q hq)).trans (live_eq h hXb q)⟩
  rcases hq with hq | hq | hq | hq | hq
  · exact .inl (hX q hq)
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl hq))
  · by_cases hx : X q
    · exact .inl (hX q hx)
    · exact .inr (.inr (.inr (by rw [← h q hx]; exact hq)))

omit [AllocModel] in
theorem r36 (m : MachineData) : R 112 m + BitVec.ofNat 64 36 = R 80 m + BitVec.ofNat 64 4 := by
  rw [← r80, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [AllocModel] in
theorem r40 (m : MachineData) : R 112 m + BitVec.ofNat 64 40 = R 80 m + BitVec.ofNat 64 8 := by
  rw [← r80, BitVec.add_assoc, ← BitVec.ofNat_add]

variable [XHostV]

/-- **Back from `log_at`**: its `Err` passed on, or its `Ok(k)` bounds-checked. -/
theorem tailH {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 16)) (hsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8)
    (hbx : reg st.data .rbx = outOf m) (h14 : reg st.data .r14 = R 112 m + BitVec.ofNat 64 32)
    (hbp : reg st.data .rbp = lenW m) (hw : WordsAt st.data.dmem (R 112 m) (ws m)) (hks : KS m st.data)
    (hdf : st.data.df = m.df) (hWm : Mapped st.data.dmem (W 648 m) (stack + 688))
    (hOm : Mapped st.data.dmem (outOf m) 16) :
    Eventually stepX (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      HFin m st.data.dmem st'.data.dmem ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧
      st'.data.df = m.df) st := by
  have hFm : Mapped st.data.dmem (R 112 m) 152 := by
    have := (frame_ok hpre.sp hpre.wNw hWm (o := 0) (n := 152) (by decide) (by decide)).1
    rwa [BitVec.add_zero] at this
  have hLm : Mapped st.data.dmem (R 80 m) 4 := by
    have := (frame_ok hpre.sp hpre.wNw hWm (o := 32) (n := 4) (by decide) (by decide)).1
    rwa [r80] at this
  have hKm : Mapped st.data.dmem (R 80 m + BitVec.ofNat 64 4) 4 := by
    have := (frame_ok hpre.sp hpre.wNw hWm (o := 36) (n := 4) (by decide) (by decide)).1
    rwa [r36] at this
  let E := Env.ofMachine st.data [(R 112 m, 152), (outOf m, 16)] (fun _ => 0) 0
  have hwf : E.WF := env_wf hpre hFm hOm rfl
  have hm : Match E SH st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp.trans (eval_ptr rfl 8).symm, hbx.trans (ptr0 rfl).symm, h14.trans (eval_ptr rfl 32).symm, trivial⟩
    trivial trivial trivial
  have htag : ∀ v < 2, wordN st.data.dmem (R 80 m) 4 = BitVec.ofNat 64 v →
      (SBool.cmp .eq .W8 (Sym.load 0 32 1) (.lit 0)).eval E = decide (v = 0) := fun v hv h => by
    refine tagC hv ?_
    rw [eval_load1 (b := R 112 m) (sz := 152) rfl 32, r80]
    have e := byte0_of hLm hv h
    rw [BitVec.add_zero] at e
    rw [e]
  ok_split wH_ok0 with hax0 hbx0 hsp0 hbp0 hww0 hk30 hr0
  ok_split wH_ok1 with hsp1 hpop1 h01 h81 hww1 hr1
  refine walk_then hp wH hwf (by walk_ret) hpc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_, trivial⟩
  · have hz : (SBool.cmp .eq .W8 (Sym.load 0 32 1) (.lit 0)).eval E = true := hc1.1
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf hww0).mono fun _ ⟨_, hp, _⟩ => absurd hp List.not_mem_nil
    have hX : ∀ q, (fun _ => False) q → Wb m q := fun _ h => h.elim
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hax1 : reg st1.data .rax =
        BitVec.ofNat 64 (wordN st.data.dmem (R 80 m + BitVec.ofNat 64 4) 4).toNat := by
      refine (hm1.regs .rax _ hax0).trans ?_
      show E.load 0 36 4 = _
      rw [load_eqN (r := 0) rfl hFm (by decide), r36, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine Eventually.mono (tailT hp hfault hpre hpc1 ((hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 24))
      ((hm1.regs .rbx _ hbx0).trans (ptr0 rfl)) (Nat.lt_trans (wordN4_lt hKm) (by decide)) hax1
      ((hm1.regs .rbp _ hbp0).trans hbp) (hw.keep hf1 fun _ _ _ _ h => h) (hks.walk hm1 hk30)
      (hm1.df.trans hdf) (hWm.of_kept hk1) (hOm.of_kept hk1))
      fun st' ⟨hpc', hsp', hok, hoom, hcs', hdf'⟩ => ⟨hpc', hsp', ⟨fun _ => ⟨fun h => (hok h).pre hf1 hX hk1,
        fun h => (hoom h).pre hf1 hX (fun _ _ h => h) hk1⟩, fun h1 => ?_⟩, hcs', hdf'⟩
    rw [htag 1 (by decide) h1] at hz
    exact absurd hz (by decide)
  · have hz : (SBool.cmp .eq .W8 (Sym.load 0 32 1) (.lit 0)).eval E = false := hc1.1
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m) 16) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hpre.oNw (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hw0 : wordN st1.data.dmem (outOf m) 4 = 1 := by
      have h := (hm1.loadSym hwf (r := 1) (o := 0) (n := 4) rfl (by decide) (by decide)).1
      rw [h01, BitVec.add_zero] at h
      exact ExecLogAt.wordN_eq h
    have hw8 : word st1.data.dmem (outOf m + BitVec.ofNat 64 8) = word st.data.dmem (R 80 m + BitVec.ofNat 64 8) := by
      rw [hm1.word hwf (r := 1) (o := 8) (by rw [hr1]; rfl) rfl (by decide), h81]
      show E.load 0 40 8 = _
      rw [load_eq (r := 0) rfl hFm (by decide), r40]
    exact ⟨exit_ret (r := 0) rfl hFm (o := 112) (by decide) (hw (112, word m.dmem (rspOf m)) (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp1 (k := 120) (by rw [← r_add 112 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ⟨fun h0 => absurd ((htag 0 (by decide) h0).symm.trans hz) (by decide),
        fun _ => ⟨hw0, hw8, hf1.mono fun _ h => .inr h, hm1.kept hwf⟩⟩,
      exit_saved hm1 rfl hFm hpop1 (pops_ok hw) hks, hm1.df.trans hdf⟩

end

end

end X86.Pilot.BitsBase
