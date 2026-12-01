module

public import X86.Pilot.NC39DLeaves

/-!
# `eq_sums`' fold block task: a column's turn, into its first term

The leaf of `w135` at 160: the column reaches past `z0` and `cnt` is nonzero; the slots for the call saved, `lo`'s
pointer at 256, the accumulators zero.
-/

namespace X86.Pilot.NC39DTerm

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model
open X86.Pilot.NC39DKit X86.Pilot.NC39DKeep X86.Pilot.NC39DEnv X86.Pilot.NC39DWalks X86.Pilot.NC39DLeaf
open X86.Pilot.NC39DLeaves

@[expose] public section

variable [AllocModel] [XHostV]

theorem termLeaf {k : Nat} {m : MachineData} (hpre : Pre m) {b i h t : Nat} {p : BitVec 64} {st st1 : MachineState}
    (hT : T135 k m b i h t p st) {ret : BitVec 64} {S : SState}
    (hm1 : Match (Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret) S st1.data)
    (hS : (regsAre S ptrs && regsAre S [(.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)),
      (.rax, .lit 0), (.rdx, .lit 0), (.r8, .lit 0), (.r9, .lit 0), (.r10, .lit 0), (.rcx, cntS),
      (.rdi, .bin .add .W64 (.load 0 216 8) (.load 1 0 8)), (.r15, .reg .rbx)] &&
      memIs S 0 (svL ++ [(256, .load 2 8 8)]) && writesWithin S [(0, 224, 264)] &&
      S.regions == [336, 16, 24, 24, 16]) = true)
    (hz : (SBool.cmp .eq .W64 (.bin .and .W64 cntS cntS) (.lit 0)).eval
      (Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret) = false)
    (hs : (SBool.or (.cmp .ult .W64 (.load 1 8 8) (.reg .r9)) (.cmp .eq .W64 (.load 1 8 8) (.reg .r9))).eval
      (Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret) = false)
    (hpc : st1.pc = Host.addrOf (k + 160)) : T160 k m b i h t 0 p st1 := by
  have hcH := hT.tc.hc
  have hK := hcH.rw.bk
  have hTc := hT.tc
  have hb : b ≤ eOf m := Nat.le_of_lt hK.lt
  have ht : t < colL m := Nat.lt_of_lt_of_le hT.t2 (Nat.min_le_left _ _)
  have hh : h < hiL m := Nat.lt_of_lt_of_le hcH.hlt (h1_le m i)
  have hwf := env135 hpre hK.bs.cf.kept ht hh ret
  obtain ⟨l0, l10, l18, l28, l216, -, -, -, -⟩ := ld135 hpre hb hK.bs ht hh ret
  ok_split hS with hpt hrg hmi hww hreg
  rw [skip_eval l18 hTc.r9] at hs
  have hit : z0 m h < clt m t := by
    have := of_decide_eq_false hs
    unfold clt z0
    omega
  have hcn : cntS.eval (Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret) = BitVec.ofNat 64 (cnt m h t) :=
    cnt_eval l18 hTc.r9 l216 hit
  have hc64 : cnt m h t < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (word m.dmem (lP m + BitVec.ofNat 64 16)).isLt
  rw [zero_eval hcn hc64] at hz
  have hj : 0 < cnt m h t := Nat.pos_of_ne_zero (of_decide_eq_false hz)
  have hf := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hrg1 : Rg m st1.data := rg_of hm1 rfl hpt
  have hw : ∀ o, o + 8 ≤ 336 →
      fwd m st1.data o = (loadSym S.mem 0 o 8).eval (Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 336) (by rw [hreg]; rfl) rfl ho
  have rr : ∀ q s, (q, s) ∈ [(Reg64.rbx, Sym.bin .add .W64 (.reg .rbx) (.lit 1)), (.rax, .lit 0), (.rdx, .lit 0),
      (.r8, .lit 0), (.r9, .lit 0), (.r10, .lit 0), (.rcx, cntS),
      (.rdi, .bin .add .W64 (.load 0 216 8) (.load 1 0 8)), (.r15, .reg .rbx)] →
      st1.data.regs.get64 q = s.eval (Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret) :=
    fun q s hq => hm1.regs q s (regs_of hrg hq)
  refine ⟨hpc, hc_keep hpre (lim := [(0, 224, 264)]) (by decide) hf hm1.df hk1 hrg1 hcH, ⟨?_, ?_, ?_, ?_⟩,
    (keep_fr hpre hf (o := 216) (by decide) (by decide)).trans hTc.w216, ?_, hT.t2, hit, hj, ?_,
    (rr .rcx cntS (by simp)).trans hcn, rr .r10 (.lit 0) (by simp), (rr .r15 (.reg .rbx) (by simp)).trans hTc.rbx,
    ?_, rr .rdx (.lit 0) (by simp), rr .r9 (.lit 0) (by simp), rr .rax (.lit 0) (by simp), rr .r8 (.lit 0) (by simp),
    vt_keep hpre (lim := [(0, 224, 264)]) (by decide) hf hK.acc hTc.vals⟩
  · rw [hw 224 (by decide), mem_of hmi (s := .reg .r11) (by simp [svL])]; exact hTc.r11
  · rw [hw 232 (by decide), mem_of hmi (s := .reg .r10) (by simp [svL])]; exact hTc.r10
  · rw [hw 240 (by decide), mem_of hmi (s := .reg .r9) (by simp [svL])]; exact hTc.r9
  · rw [hw 248 (by decide), mem_of hmi (s := .reg .rbp) (by simp [svL])]; exact hTc.rbp
  · rw [hw 256 (by decide), mem_of hmi (s := .load 2 8 8) (by simp [svL])]; exact l28
  · rw [rr .rdi (.bin .add .W64 (.load 0 216 8) (.load 1 0 8)) (by simp)]
    show BinOp.apply .add .W64 ((Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret).load 0 216 8)
      ((Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret).load 1 0 8) = _
    rw [add_eq, l0 216 (by decide), hTc.w216, l10, BitVec.add_comm]
  · rw [rr .rbx (.bin .add .W64 (.reg .rbx) (.lit 1)) (by simp)]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
    rw [hTc.rbx, addN]

/-- `termLeaf`'s walk keeps the registry. -/
theorem term_live {k : Nat} {m : MachineData} (hpre : Pre m) {b i h t : Nat} {p : BitVec 64} {st st1 : MachineState}
    (hT : T135 k m b i h t p st) {ret : BitVec 64} {S : SState}
    (hm1 : Match (Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret) S st1.data)
    (hS : (regsAre S ptrs && regsAre S [(.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)),
      (.rax, .lit 0), (.rdx, .lit 0), (.r8, .lit 0), (.r9, .lit 0), (.r10, .lit 0), (.rcx, cntS),
      (.rdi, .bin .add .W64 (.load 0 216 8) (.load 1 0 8)), (.r15, .reg .rbx)] &&
      memIs S 0 (svL ++ [(256, .load 2 8 8)]) && writesWithin S [(0, 224, 264)] &&
      S.regions == [336, 16, 24, 24, 16]) = true) : ∀ q, live st1.data.dmem q = live st.data.dmem q := by
  have hcH := hT.tc.hc
  have hK := hcH.rw.bk
  have ht : t < colL m := Nat.lt_of_lt_of_le hT.t2 (Nat.min_le_left _ _)
  have hh : h < hiL m := Nat.lt_of_lt_of_le hcH.hlt (h1_le m i)
  have hwf := env135 hpre hK.bs.cf.kept ht hh ret
  ok_split hS with hpt hrg hmi hww hreg
  exact keep_live hpre (lim := [(0, 224, 264)]) (by decide) (frR hm1 hwf hww (r := 0) rfl (by decide))

end

end X86.Pilot.NC39DTerm
