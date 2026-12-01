module

public import X86.Pilot.STStreamAlloc
public meta import X86.Code.F.Stream_8ace1ff9
public meta import X86.Sym

/-!
# `Hints::stream`: the miss

`toZ`: from the miss (directive 38), the name's length tested: empty, the dangling 1 in the slot, to 64; else the
call of `__rust_alloc` and `copyStep`. The capacity trap (a length of `2 ^ 63` or more) the precondition excludes.
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STStreamWalks
  X86.Pilot.RustAllocKit X86.Code.F.Stream_8ace1ff9

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The miss**: to directive 64 with the name's copy made. -/
theorem toZ {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 38)) (hN : N m st.data) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 64) ∧ ∃ q, Z m q st'.data) st := by
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -⟩ := geo hpre
  have hA := hN.a
  have hBm : Mapped st.data.dmem (B m) 72 := (frame_ok hpre).1.of_kept hA.cf.kept
  have hBn := (frame_ok hpre).2
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hrsp := hA.rsp
  let E := Env.ofMachine st.data [(B m, 72)] (fun _ => 0) (Host.addrOf (k + 51)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E SN st.data := by match_with using [SN] [hrsp] []
  ok_split wN_ok with z15 z8 zww zsp zk zrg c1si c1di c1sp c1ra c1ww c1k c1rg
  have n63 := hpre.n63
  have h14 : st.data.regs.get64 .r14 = reg m .rdx := hA.r14
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval E = decide (nOf m = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r14))
      (BitVec.ofNat 64 0) = _
    rw [andZ, eqN, h14, BitVec.toNat_ofNat]
    rfl
  have hs : (SBool.not (SBool.msb .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)))).eval E = true := by
    show (!(low .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r14))).msb) = true
    rw [andZ, low_W64, h14, BitVec.msb_eq_decide]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Nat.not_le]
    exact n63
  -- the frame's first 16 bytes written
  have fw : ∀ {d' : MachineData} {S : SState} {lim : List (Nat × Nat × Nat)}, Match E S d' →
      writesWithin S lim = true →
      lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 16)) = true →
      SameOutside m.dmem d'.dmem (InRange (B m) 64) := fun hm' hw hl => by
    have h := hm'.sameOutside_range hwf hw (r := 0) (sz := 72) (lo := 0) (hi := 16) rfl (hBn.mono (by decide)) hl
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact (hA.fr.trans h).mono fun q h => h.elim id fun h => h.mono (by decide)
  refine walk_then hp wN hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => ?_,
    fun st' ⟨hm', hc', hpc'⟩ => ?_, fun st' ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · have e0 : nOf m = 0 := by
      have h := hc'.1
      dsimp only at h
      rw [hz] at h
      simpa using h
    have hf := fw hm' zww (by decide)
    have cf : CallFrame m (B m) (ws m) st'.data := hA.cf.walk hm' hwf zww (r := 0) rfl rfl
      fun q hq hne => by simp only [List.mem_singleton] at hq; subst hq; exact absurd rfl hne
    have hk : ∀ r ∈ pk, reg st'.data r = reg st.data r := fun r hr => reg_all hm' zk hr
    refine .done _ ⟨hpc', 1, (reg_of hm' zsp).trans (eval_ptr rfl 8), (hk .rbx (by simp [pk])).trans hA.rbx,
      (reg_of hm' z15).trans ?_, (hk .r14 (by simp [pk])).trans hA.r14, (hk .r13 (by simp [pk])).trans hA.r13,
      (hk .rbp (by simp [pk])).trans hA.rbp, (hk .r12 (by simp [pk])).trans hA.r12,
      (hm'.word hwf (r := 0) (sz := 72) (by rw [zrg]; rfl) rfl (by decide)).trans (by rw [z8]; rfl), cf.words, cf.df,
      cf.kept, fun _ => ⟨rfl, MallocKit.live_eq hf fun t ht h => ?_⟩, fun h => absurd e0 h,
      hf.mono fun q h => .inr (.inr (B_in hpre h)), hN.none, fun h => absurd e0 h⟩
    · show BitVec.ofNat 64 0 = capW m
      simp only [capW, e0, ↓reduceIte]
      rfl
    · rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, ht])] at h
      omega_only [h, wG, hB, hW, h0, ht]
  · have e0 : nOf m ≠ 0 := by
      have h := hc'.1
      dsimp only at h
      rw [hz] at h
      simpa using h
    have hf := fw hm' c1ww (by decide)
    have cf : CallFrame m (B m) (ws m) st'.data := hA.cf.walk hm' hwf c1ww (r := 0) rfl rfl
      fun q hq hne => by simp only [List.mem_singleton] at hq; subst hq; exact absurd rfl hne
    have hk : ∀ r ∈ (Reg64.r15 :: pk), reg st'.data r = reg st.data r := fun r hr => reg_all hm' c1k hr
    exact copyStep hp hra hmc hpre hpc' ⟨(reg_of hm' c1sp).trans (ptr0 rfl), (reg_of hm' c1di).trans h14,
      reg_of hm' c1si, (hk .rbx (by simp [pk])).trans hA.rbx, (hk .r15 (by simp [pk])).trans hA.r15,
      (hk .r14 (by simp [pk])).trans hA.r14, (hk .r13 (by simp [pk])).trans hA.r13,
      (hk .rbp (by simp [pk])).trans hA.rbp, (hk .r12 (by simp [pk])).trans hA.r12, cf, hf, e0, hN.none⟩
  · exfalso
    have h := hc'.1
    dsimp only at h
    rw [hs] at h
    exact absurd h (by decide)

end

end X86.Pilot.STStream
