module

public import X86.Pilot.STPushFrame2
public meta import X86.Code.F.Push_e369d0fd
public meta import X86.Sym

/-!
# Pilot: `Hints::push`

The contract (`spec`): the pushes and the entry's header read, the call of `Hints::stream` (its contract at a machine
`AtCall`), the facts at directive 10 (`hitP`, `missP`), then `tail` (the capacity test, `grow_one`, the store).
-/

namespace X86.Pilot.STPush

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STPushWalks
  X86.Code.F.Push_e369d0fd

@[expose] public section

def stL : Label := X86.Code.F.Stream_8ace1ff9.sym

variable [AllocModel] [XHostV]

/-- **The contract of `Hints::push`**: placed anywhere, given `Hints::stream`'s and `grow_one`'s (24-byte elements)
contracts; the bytes it changes are `PFr`'s. -/
theorem spec {k : Nat} (hp : Placed code k) (hs : Spec (Labels.label stL) STStream.Pre STStream.Post)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24)) : Spec (Host.addrOf k) Pre PostF := by
  intro m hpre
  obtain ⟨hB, hW, h0, w0, wG, b0⟩ := geo hpre
  have hW' : (MallocKit.W 328 m).toNat = (rspOf m).toNat - (stack + 328) := hW
  obtain ⟨hBm, hBn⟩ := part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (b := B m) (n := 56)
    (by omega_only [hB, hW', h0]) (by omega_only [hB, hW', hW, h0, w0])
  have hBn' := hBn
  have eN := hpre.eN
  have eW := hpre.eW
  unfold NoWrap at hBn' eN
  unfold Apart at eW
  have be : (B m).toNat + 56 ≤ (eOf m).toNat ∨ (eOf m).toNat + 24 ≤ (B m).toNat := by
    omega_only [eW, hB, hW, h0]
  have hrsp : rspOf m = B m + BitVec.ofNat 64 48 := (B_ret m).symm
  have hcx : reg m .rcx = eOf m := rfl
  let E := Env.ofMachine m [(B m, 56), (eOf m, 24)] (fun _ => 0) (Host.addrOf (k + 10)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨hpre.eM, hpre.eN⟩] [hBn', eN, be]
  have hm : Match E SE m := by match_with using [SE] [hrsp, hcx] []
  ok_split wE_ok with pu ra sp e14 e15 e12 kp ww rg
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  have hf : SameOutside m.dmem st'.data.dmem (InRange (B m) 48) := by
    have h := hm'.sameOutside_range hwf ww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hBn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hA : AtCall m st'.data := ⟨(reg_of hm' sp).trans (ptr0 rfl), reg_all hm' kp (by simp),
    reg_all hm' kp (by simp), reg_all hm' kp (by simp), hm'.df, hf, hm'.kept hwf⟩
  have hws : WordsAt st'.data.dmem (B m) (ws m) := fun p hp => by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hpw : ∀ q ∈ pushes, word st'.data.dmem (B m + BitVec.ofNat 64 q.2) = reg m q.1 := fun q hq => by
      have h := List.all_eq_true.mp pu q hq
      simp only [beq_iff_eq] at h
      have hle : q.2 + 8 ≤ 56 := by
        simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hm'.word hwf (r := 0) (sz := 56) (by rw [rg]; rfl) rfl hle, h]
      rfl
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpw (.rbx, 8) (by simp [pushes])
    · exact hpw (.r12, 16) (by simp [pushes])
    · exact hpw (.r13, 24) (by simp [pushes])
    · exact hpw (.r14, 32) (by simp [pushes])
    · exact hpw (.r15, 40) (by simp [pushes])
    · show word st'.data.dmem (B m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
      rw [hf.word fun j hj => ?_, B_ret]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
  have h14 : reg st'.data .r14 = word m.dmem (eOf m) :=
    (reg_of hm' e14).trans ((load_eq (r := 1) (off := 0) rfl hpre.eM (by decide)).trans (by rw [BitVec.add_zero]))
  have h15 : reg st'.data .r15 = word m.dmem (eOf m + BitVec.ofNat 64 8) :=
    (reg_of hm' e15).trans (load_eq (r := 1) (off := 8) rfl hpre.eM (by decide))
  have h12 : reg st'.data .r12 = word m.dmem (eOf m + BitVec.ofNat 64 16) :=
    (reg_of hm' e12).trans (load_eq (r := 1) (off := 16) rfl hpre.eM (by decide))
  have hbp : reg st'.data .rbp = reg m .rbp := reg_all hm' kp (by simp)
  refine call_leaf hpc' hs (hpre.st _ hA) fun st2 hpc2 hsp2 hq => ?_
  have hP : P m (reg st2.data .rax) st2.data := by
    obtain ⟨hsv, hc⟩ := hq
    rcases hidx : STStream.idxOf st'.data with _ | i
    · rw [hidx] at hc
      exact missP hpre hA hsv hc h14 h15 h12 hbp hsp2 hws
    · rw [hidx] at hc
      obtain ⟨hrax, hfr, hk, hl⟩ := hc
      exact hitP hpre hA hsv hfr hk hl hidx hrax h14 h15 h12 hbp hsp2 hws
  refine Eventually.mono (tail hp hg hpc2 hP) fun st3 ⟨hpc3, hsp3, hvp, hcs, hko, hdf⟩ => ?_
  refine ⟨hpc3, hsp3, ⟨st'.data, st2.data, hA, hq, hvp, hcs, hko, hdf.trans hpre.stk.df.symm⟩, ?_⟩
  obtain ⟨hsv, hc⟩ := hq
  rcases hidx : STStream.idxOf st'.data with _ | i
  · rw [hidx] at hc
    exact frameMiss hpre hA hsv hc hvp
  · rw [hidx] at hc
    obtain ⟨hrax, hfr, hk, -⟩ := hc
    exact frameHit hpre hA hfr hk hidx hrax hvp

end

end X86.Pilot.STPush
