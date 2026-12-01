module

public import X86.Pilot.MapErrPt
public meta import X86.Code.F.Map_err_1de1bc5b
public meta import X86.Sym

/-!
# `Result::map_err`: the entry, `Ok`'s copy, the error's tags

The entry's environment (`envE`): the frame, the source and the destination, over the entry machine. `wE` copies `Ok`
and returns (`okRet`), or stops at the `BTC` for an error; past it (`btc_ok`), `wB` decides `ProveError`'s variant: the
points at 34, 37, 68 (`keepE`) or a call of `free` on the `UnconstrainedReads` buffer. `entry`: to the return, the
point at 37 (the fault's test) or the point at 68 with every block freed.
-/

namespace X86.Pilot.MapErr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DropKit X86.Pilot.MapErrWalks
  X86.Pilot.BtcKit X86.Code.F.Map_err_1de1bc5b

@[expose] public section

variable [AllocModel] [XHostV]

/-- The entry's environment: the frame, the source, the destination. -/
def envE (m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [(R m, 120), (srcOf m, 120), (outOf m, 120)] (fun _ => 0) ret

theorem envE_ok {m : MachineData} (hpre : Pre m) (ret : BitVec 64) : (envE m ret).WF ∧ Match (envE m ret) SE m := by
  obtain ⟨hR, hW, h0, w0, oN, sN, oW, sW, os, -, -, -⟩ := geo hpre
  obtain ⟨hRm, hRn⟩ := frame_ok hpre
  have hRn' := hRn
  unfold NoWrap at hRn'
  have rs : (R m).toNat + 120 ≤ (srcOf m).toNat ∨ (srcOf m).toNat + 120 ≤ (R m).toNat := by
    omega_only [hR, hW, h0, w0, sW]
  have ro : (R m).toNat + 120 ≤ (outOf m).toNat ∨ (outOf m).toNat + 120 ≤ (R m).toNat := by
    omega_only [hR, hW, h0, w0, oW]
  have so : (srcOf m).toNat + 120 ≤ (outOf m).toNat ∨ (outOf m).toNat + 120 ≤ (srcOf m).toNat := by
    omega_only [os]
  have hrsp : rspOf m = R m + BitVec.ofNat 64 112 := (R_ret m).symm
  have hrsi : reg m .rsi = srcOf m := rfl
  have hrdi : reg m .rdi = outOf m := rfl
  refine ⟨by
    unfold envE
    env_with [⟨hRm, hRn⟩, ⟨hpre.sM, hpre.sN⟩, ⟨hpre.oM, hpre.oN⟩] [rs, ro, so, hRn', sN, oN], ?_⟩
  unfold envE
  match_with using [SE] [hrsp, hrsi, hrdi] []

omit [XHostV] in
theorem loadE {m : MachineData} (hpre : Pre m) (ret : BitVec 64) {o : Nat} (ho : o + 8 ≤ 120) :
    (envE m ret).load 1 o 8 = eAt m o := by
  rw [envE, load_eq (r := 1) rfl hpre.sM ho]
  rfl

/-- **What a point of `wB` keeps** of the entry: nothing freed. -/
theorem keepE {m d : MachineData} (hpre : Pre m) {ret : BitVec 64} {S : SState} (hm' : Match (envE m ret) S d)
    {sp : Int} (hb : bOk S sp = true) : Keep m [] d := by
  obtain ⟨hwf, -⟩ := envE_ok hpre ret
  obtain ⟨hRm, hRn⟩ := frame_ok hpre
  simp only [bOk, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hbx, -⟩, hks⟩, hpu⟩, hcp⟩, hww⟩, hrg⟩ := hb
  obtain ⟨wN, wG⟩ := wNG hpre
  have hf : SameOutside m.dmem d.dmem (InRange (R m) 112) := by
    have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 120) (lo := 0) (hi := 112) rfl (hRn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  refine ⟨(reg_of hm' hbx).trans (ptr0 rfl), reg_all hm' hks (by simp), reg_all hm' hks (by simp),
    reg_all hm' hks (by simp), reg_all hm' hks (by simp), reg_all hm' hks (by simp), ?_, ?_, fun i hi => ?_,
    Eff.none wN wG (hf.mono fun q h => frame_in hpre h) (hm'.kept hwf) hm'.df⟩
  · rw [hm'.word hwf (r := 0) (sz := 120) (by rw [hrg]; rfl) rfl (by decide), hpu]
    rfl
  · have hj : ∀ j < 8, ¬InRange (R m) 112 (R m + BitVec.ofNat 64 112 + BitVec.ofNat 64 j) := fun j hj => by
      have := hRn
      unfold NoWrap at this
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    rw [hf.word hj, R_ret]
  · rw [hm'.copy hcp (bd := R m) (bs := srcOf m) (szd := 120) (szs := 120) rfl (by decide) rfl hi]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hpre.sM (8 + i) (by omega))
    show some ((m.dmem.get? (srcOf m + BitVec.ofNat 64 (8 + i))).getD 0) = _
    rw [hx]
    rfl

theorem ptE {m d : MachineData} (hpre : Pre m) {ret : BitVec 64} {S : SState} (hm' : Match (envE m ret) S d)
    (hb : bOk S 8 = true) : Pt m [] d := by
  have hk := keepE hpre hm' hb
  simp only [bOk, Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨(reg_of hm' hb.1.1.1.1.1.2).trans (eval_ptr rfl 8), hk, ⟨_, rfl⟩⟩

theorem clE {m d : MachineData} (hpre : Pre m) {ret : BitVec 64} {S : SState} (hm' : Match (envE m ret) S d)
    (hb : bOk S 0 = true) {o : Nat} (ho : o + 8 ≤ 120) (hdi : S.reg .rdi = some (.load 1 o 8))
    (hp : ∃ r, blks m = blk m (eAt m o) :: r) : Cl m [] (blk m (eAt m o)) d := by
  have hk := keepE hpre hm' hb
  simp only [bOk, Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨(reg_of hm' hb.1.1.1.1.1.2).trans (ptr0 rfl), (reg_of hm' hdi).trans (loadE hpre ret ho), hk, hp⟩

/-- `Ok`'s copy and the return. -/
theorem okRet {m : MachineData} (hpre : Pre m) (hE : isErr m = false) {ret : BitVec 64} {st : MachineState}
    (hm' : Match (envE m ret) wE.S1 st.data) (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 112 8).eval (envE m ret))) :
    Ret m st := by
  obtain ⟨hwf, -⟩ := envE_ok hpre ret
  obtain ⟨hR, hW, h0, w0, oN, sN, oW, sW, os, oG, wG, b0⟩ := geo hpre
  obtain ⟨hRm, hRn⟩ := frame_ok hpre
  ok_split wE_ok with hks hsp hcp hww hrg
  have hb : blks m = [] := by simp [blks, ptrs, hE]
  have hf : SameOutside m.dmem st.data.dmem (fun q => InRange (W m) (stack + 112) q ∨ InRange (outOf m) 120 q) := by
    refine (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hbr, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [envE, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbr
      obtain ⟨rfl, rfl⟩ := hbr
      left
      rw [inRange_iff (by omega_only [w0])]
      omega_only [hR, hW, h0, w0, h1, h2]
    · simp only [envE, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hbr
      obtain ⟨rfl, rfl⟩ := hbr
      right
      rw [inRange_iff oN]
      omega_only [h1, h2]
  refine ⟨exit_ret (r := 0) rfl hRm (o := 112) (by decide) (by rw [R_ret]) hpc,
    exit_rsp hm' rfl hsp (k := 120) (R_ret8 m), ?_⟩
  unfold Post
  rw [hb]
  refine ⟨fun _ i hi => ?_, fun h => Bool.noConfusion (hE.symm.trans h), fun b hb => absurd hb List.not_mem_nil,
    fun q _ => MallocKit.live_eq hf (fun i hi h => ?_) q, hf.mono fun q h => h.elim (.inr ∘ .inr ∘ .inl)
      (.inr ∘ .inr ∘ .inr), ⟨fun q hq => ?_, fun q _ h => hm'.kept hwf q h, hm'.df⟩⟩
  · have := hm'.copy hcp (bd := outOf m) (bs := srcOf m) (szd := 120) (szs := 120) rfl (by decide) rfl hi
    rw [Nat.zero_add] at this
    rw [this]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hpre.sM i hi)
    show some ((m.dmem.get? (srcOf m + BitVec.ofNat 64 i)).getD 0) = _
    rw [hx]
    rfl
  · have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [b0, hi])
    rcases h with h | h
    · rw [inRange_iff (by omega_only [w0]), e] at h
      omega_only [h, wG, hi]
    · rw [inRange_iff oN, e] at h
      omega_only [h, oG, hi]
  · have hm6 := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
    rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reg_all hm' hks (by simp)

end

end X86.Pilot.MapErr
