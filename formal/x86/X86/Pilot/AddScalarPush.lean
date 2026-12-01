module

public import X86.Pilot.AddScalarCall
public meta import X86.Code.F.Add_scalar_364b598d
public meta import X86.Sym

/-! # `ProverState::add_scalar`: the capacity test, the store's point through `grow_one` when full -/

namespace X86.Pilot.AddScalar

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddScalarWalks
  X86.Code.F.Add_scalar_364b598d

@[expose] public section

theorem eval_ptrS [Labels] {env : Env} {r : Nat} {b : BitVec 64} {sz : Nat} (h : env.regions[r]? = some (b, sz)) :
    (Sym.ptr r (-232)).eval env = b + BitVec.ofInt 64 (-232) := by
  show env.base r + _ = _
  rw [Env.base_eq h]

variable [AllocModel] [XHostV]

/-- The frame words and `self`'s words miss the call's return slot. -/
theorem ret_out {m : MachineData} (hpre : Pre m) :
    (∀ p ∈ ws m, ∀ i < 8, ¬InRange (B m) 8 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) ∧
      ∀ o i, o + i < 232 → ¬InRange (B m) 8 (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, s0, sW, -, -, -, -⟩ := geo hpre
  refine ⟨fun p hp i hi => ?_, fun o i hi => ?_⟩
  · have ho : 16 ≤ p.1 ∧ p.1 ≤ 48 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [hB, hW, h0, w0]),
      toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho, hi])]
    omega_only [ho, hi]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [hB, hW, h0, w0]),
      toNat_add_ofNat _ _ (by omega_only [s0, hi])]
    omega_only [hB, hW, h0, w0, s0, sW, hi]

/-- **The capacity test**: the store's point, through `grow_one` when full. -/
theorem full {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16))
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 11)) (hH : Hd m st) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 16) ∧ St m st') st := by
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, sG, b0, hv⟩ := geo hpre
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre
  obtain ⟨hvM0, hvN⟩ := hdr_ok hpre
  obtain ⟨hV, hv0, hv8, hv16, hl⟩ := hdr_keep hpre hH.fr hH.cf.kept
  have hBm : Mapped st.data.dmem (B m) 56 := hBm0.of_kept hH.cf.kept
  have hvM : Mapped st.data.dmem (vOf m) 24 := hvM0.of_kept hH.cf.kept
  have hrsp := hH.rsp
  have hrbx : reg st.data .rbx = vOf m + BitVec.ofInt 64 (-232) := hH.rbx.trans (self_ptr m).symm
  have vB : (B m).toNat + 56 ≤ (vOf m).toNat ∨ (vOf m).toNat + 24 ≤ (B m).toNat := by
    omega_only [hB, hW, h0, w0, s0, sW, hv]
  have hBn' := hBn
  have hvN' := hvN
  unfold NoWrap at hBn' hvN'
  let E := Env.ofMachine st.data [(B m, 56), (vOf m, 24)] (fun _ => 0) (Host.addrOf (k + 16)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨hvM, hvN⟩] [vB, hBn', hvN']
  have hm : Match E SB st.data := by match_with using [SB] [hrsp, hrbx] []
  ok_split wB_ok with hk0 hbx0 h120 hsp0 hmem0 hr0 hk1 hbx1 h121 hdi1 hsp1 hw1 hww1 hr1
  have hlen8 := hpre.vec.capOk
  have hle := hpre.vec.le
  have hcap : E.load 1 0 8 = BitVec.ofNat 64 (capM m) := by
    rw [load_eq (r := 1) rfl hvM (by decide), BitVec.add_zero, hv0]
    unfold capM capAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlen : E.load 1 16 8 = BitVec.ofNat 64 (lenM m) := by
    rw [load_eq (r := 1) rfl hvM (by decide)]
    unfold lenM lenAt at *
    rw [← hv16, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ht := cap_test (E := E) (a := lenM m) (b := capM m) (by unfold lenM capM capAt at *; omega)
    (by unfold capM capAt at *; omega) hlen hcap
  have hrb : ∀ st' : MachineState, Match E wB.S0 st'.data → reg st'.data .rbx = selfOf m := fun st' hm' =>
    (reg_of hm' hbx0).trans ((eval_ptrS rfl).trans (self_ptr m))
  refine walk_then hp wB hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    trivial⟩
  · have hne : lenM m ≠ capM m := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    have hH' := hH.move (fun q hq => keep_of hm' hk0 hq) (hrb st' hm')
      ((reg_of hm' hsp0).trans ((eval_ptr rfl 8).trans hrsp.symm)) (hm'.dmem_eq hwf hmem0) hm'.df
    exact .done _ ⟨hpc', noGrow hpre hH' ((reg_of hm' h120).trans hlen) hne⟩
  · have hfull : lenM m = capM m := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (B m) 8) := by
      have h := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 56) (lo := 0) (hi := 8) rfl (hBn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    obtain ⟨wo, so⟩ := ret_out hpre
    have hfr1 : SameOutside m.dmem st'.data.dmem (XH m) :=
      (hH.fr.trans hf).mono fun q h => h.elim id fun h => .inr (B_in hpre (inRange_le h (by decide)))
    have hk1' : Kept m.dmem st'.data.dmem := hH.cf.kept.trans (hm'.kept hwf)
    have hsp1' : rspOf st'.data = B m := (reg_of hm' hsp1).trans (ptr0 rfl)
    have hdi : reg st'.data .rdi = vOf m := (reg_of hm' hdi1).trans (ptr0 rfl)
    have hdf : st'.data.df = m.df := hm'.df.trans hH.cf.df
    have hws : WordsAt st'.data.dmem (B m) (ws m) := hH.cf.words.keep hf wo
    have hsw : ∀ o, o + 8 ≤ 232 → word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) =
        word st.data.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho => hf.word fun i hi => so o i (by omega)
    exact call_leaf hpc' hg (callPre hpre hdi hsp1' hfr1 hk1' hdf hfull)
      fun st2 hpc2 hsp2 hq => .done _ ⟨hpc2, afterCall hpre hfull hdi hsp1' hfr1 hk1' hdf hws
        ((reg_of hm' hbx1).trans ((eval_ptrS rfl).trans (self_ptr m))) ((reg_of hm' h121).trans hlen)
        ((keep_of hm' hk1 (by simp)).trans hH.r13) ((keep_of hm' hk1 (by simp)).trans hH.r14)
        ((keep_of hm' hk1 (by simp)).trans hH.r15) ((keep_of hm' hk1 (by simp)).trans hH.rbp)
        (fun j hj => (hsw _ (by omega)).trans (hH.lanes j hj)) ((hsw 224 (by decide)).trans hH.cnt) hsp2 hq⟩

end

end X86.Pilot.AddScalar
