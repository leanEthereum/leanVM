module

public import X86.Pilot.FvPHFill
public import X86.Pilot.FvPGOpEnv

/-!
# `leanvm_fv_prove`'s guest: after a push (307 to 169 or 512)

`A307`: a record pushed (the model one record further, the vectors, `HS` with nothing pending, EDI the pc, the index
at 56). `s307`: the index's increment and test (`w307`), to `IHint (j + 1)` or `IHd`, the pending drops from `HS`
(`own_hs`). `HStore`: from the push point to 307; `hPush`: `HPush` from it.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.FvPG (cmpN)
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPHWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **After a push** at 307, record `j` read. -/
structure A307 (k K : Nat) (m : MachineData) (j : Nat) (hd : List Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 307)
  bd : Body K m st
  got : GotG (hintsPre (j + 1)) m fun r rest => r.1 = hd ∧ RdAt m st.data.dmem rest ∧ HdAt m st.data.dmem r.1 ∧
    OpsAt st.data.dmem (fa m 480) r.2.1 ∧ HintsAt st.data.dmem (fa m 6384) r.2.2.2 ∧ lo32 (reg st.data .rdi) = r.2.2.1
  lt : j < hd.getD 2 0
  hs : HS m st.data.dmem []
  p24 : word st.data.dmem (fa m 24) = word st.data.dmem (fa m 6392)
  s56 : wordN st.data.dmem (fa m 56) 4 = BitVec.ofNat 64 j

omit [XHost] [AllocModel] in
theorem add1_eval [Labels] {env : Sym.Env} {j : Nat} (hj : env.load 0 72 4 = BitVec.ofNat 64 j)
    (hj1 : j + 1 < 2 ^ 32) : (Sym.bin .add .W32 (.load 0 72 4) (.lit 1)).eval env = BitVec.ofNat 64 (j + 1) := by
  show BinOp.apply .add .W32 (env.load 0 72 4) (BitVec.ofNat 64 1) = _
  rw [hj]
  simp only [BinOp.apply]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_add, toNat_low, toNat_low, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  show _ = (j + 1) % 2 ^ 64
  simp only [Width.bits]
  omega

omit [XHost] [AllocModel] in
theorem nextS_eval [Labels] {env : Sym.Env} {j n : Nat} (hj : env.load 0 72 4 = BitVec.ofNat 64 j)
    (hn : env.load 0 120 4 = BitVec.ofNat 64 n) (hj1 : j + 1 < 2 ^ 32) (hn32 : n < 2 ^ 32) :
    nextS.eval env = decide (j + 1 ≠ n) := by
  show (!(CmpOp.apply .eq .W32 ((Sym.bin .add .W32 (.load 0 72 4) (.lit 1)).eval env) (env.load 0 120 4))) = _
  rw [add1_eval hj hj1, hn, (cmpN (w := .W32) (by decide) hj1 hn32).1]
  by_cases h : j + 1 = n <;> simp [h]

omit [XHost] [AllocModel] in
theorem tr32_eval [Labels] {env : Sym.Env} {pc : Nat} (h : lo32 (env.regs .rdi) = pc) :
    (Sym.un .trunc .W32 (.reg .rdi)).eval env = BitVec.ofNat 64 pc := by
  apply BitVec.eq_of_toNat_eq
  show (ext .W32 (low .W32 (env.regs .rdi))).toNat = _
  rw [toNat_ext, toNat_low, BitVec.toNat_ofNat]
  unfold lo32 at h
  simp only [Width.bits]
  omega

variable {k K Kn : Nat} {M : Ms} {m : MachineData}

theorem fr_u32 (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) {o : Nat}
    (ho : o + 20 ≤ 19680) : (E m d ret).load 0 (o + 16) 4 = wordN d.dmem (fa m o) 4 := by
  unfold E
  rw [load_eqN rfl (reg0 hpre hk).1 (by omega), ← FvPG.fa_r]

/-- **After a push**: to the next record or 512. -/
theorem s307 (hp : Placed code k) (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {st : MachineState}
    (hA : A307 k K m j hd st) :
    Eventually stepX (fun st' => At k K m 169 (IHint K m (j + 1)) st' ∨ At k K m 512 (IHd K m) st') st := by
  obtain ⟨r, rest, hrun, rfl, hrd, hhd, hops, hhs, hedi⟩ := hA.got
  have hk := hA.bd.kept
  have hwf := E_wf hpre hk (0 : BitVec 64)
  have hm := E_match hA.bd.rsp (0 : BitVec 64)
  have hn32 : r.1.getD 2 0 < 2 ^ 32 := by
    obtain ⟨g1, h1⟩ := FvPHd.hd_run hrun
    exact FvPHd.getD_lt (FvPHd.wordsR_lt h1) 2
  have hlt := hA.lt
  have hj1 : j + 1 < 2 ^ 32 := by omega
  have hl56 : (E m st.data 0).load 0 72 4 = BitVec.ofNat 64 j := (fr_u32 hpre hk 0 (o := 56) (by omega)).trans hA.s56
  have hl104 : (E m st.data 0).load 0 120 4 = BitVec.ofNat 64 (r.1.getD 2 0) :=
    (fr_u32 hpre hk 0 (o := 104) (by omega)).trans hhd.2.2
  have hnH : nH m = r.1.getD 2 0 := nH_eq hrun
  have hT : TP k K m 307 [] [] st := ⟨hA.pc, hA.bd, Own.nil K m st.data, fun _ h => nomatch h⟩
  have hdf : st.data.df = false := hA.bd.df.trans hpre.stk.df
  ok_split f307 with a0 m0 bx r12 r15
  have leaf : ∀ {st1 : MachineState} {lf : Sym.Leaf} {j' : Nat}, lf.Holds (E m st.data 0) k st1 → lf.stop = .at j' →
      lf.S = w307.S0 → TP k K m j' [] [] st1 ∧ st1.data.dmem = st.data.dmem ∧
        reg st1.data .rbx = BitVec.ofNat 64 r.2.2.1 ∧ reg st1.data .r12 = BitVec.ofNat 64 (j + 1) ∧
        reg st1.data .r15 = fa m 10608 := fun {st1} {lf} {j'} hh hst hS => by
    obtain ⟨hT1, hd1⟩ := leafAt hpre hT hh hst (by rw [hS]; exact a0) (by rw [hS]; exact m0)
    refine ⟨hT1, hd1, ?_, ?_, ?_⟩
    · exact (hh.1.regs .rbx _ (by rw [hS]; exact bx)).trans (tr32_eval hedi)
    · exact (hh.1.regs .r12 _ (by rw [hS]; exact r12)).trans (add1_eval hl56 hj1)
    · exact (hh.1.regs .r15 _ (by rw [hS]; exact r15)).trans ((E_base _ _ _ _).trans (fa_ptr m 10608))
  refine walk_then hp w307 hwf (by walk_ret) hA.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · obtain ⟨hT1, hd1, hbx, h12, h15⟩ := leaf hh rfl rfl
    have hc : nextS.eval (E m st.data 0) = true := hh.2.1.1
    rw [nextS_eval hl56 hl104 hj1 hn32, decide_eq_true_eq] at hc
    rw [← hd1] at hrd hhd hops hhs
    have hS1 : HS m st1.data.dmem [] := hd1 ▸ hA.hs
    refine .done _ (.inl ⟨hT1.pc, hT1.bd, ⟨by rw [hnH]; omega, ⟨r, rest, hrun, hrd, hhd, hops, hhs, hbx⟩,
      by rw [hd1]; exact hA.p24, h12, h15, own_hs hpre hT1.bd.kept (hT1.bd.df.trans hpre.stk.df)
        (FvPHd.img_at hpre hT1.bd.fr) hS1 hhs⟩⟩)
  · obtain ⟨hT1, hd1, -, -, -⟩ := leaf hh rfl rfl
    have hc : nextS.eval (E m st.data 0) = false := hh.2.1.1
    rw [nextS_eval hl56 hl104 hj1 hn32, decide_eq_false_iff_not, Classical.not_not] at hc
    rw [← hd1] at hrd hhd hops hhs
    have hS1 : HS m st1.data.dmem [] := hd1 ▸ hA.hs
    refine .done _ (.inr ⟨hT1.pc, hT1.bd, ⟨⟨r, rest, by rw [hnH, ← hc]; exact hrun, hrd, hhd, hops, hhs⟩,
      own_hs hpre hT1.bd.kept (hT1.bd.df.trans hpre.stk.df) (FvPHd.img_at hpre hT1.bd.fr) hS1 hhs⟩⟩)

/-- **The store** (213 to 307): the hint pushed to the last group or a new one. -/
def HStore (M : Ms) (k K Kn Kc : Nat) : Prop := Step M k K Kn Kc fun m => ∀ j hd ops l hs rest pc h rest2 st,
  P213 k K m j hd ops l hs rest pc h rest2 st → Eventually stepX (A307 k K m j hd) st

theorem hPush {Kc : Nat} (hs : HStore M k K Kn Kc) : HPush M k K Kn Kc :=
  fun hp hc m hpre j hd ops l hh rest pc h rest2 st hP =>
    Eventually.bind (hs hp hc m hpre j hd ops l hh rest pc h rest2 st hP) fun _ hA => s307 hp hpre hA

end

end

end X86.Pilot.FvPH
