module

public import X86.Pilot.ADGrind7
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: the challenge sampled, the messages' vector

`reserve(1)` on an empty vector in the frame (`rs_pre`, `rs_grows`, `rs_cap`). From the permutation (210): the
challenge's lanes taken, the rate zeroed, nothing pending (the transcript is `gl I n`), the messages' vector `{0, 8, 0}`
reserved (`step210`).
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-! ## `reserve(1)` on an empty vector -/

omit [XHost] [AllocModel] in
theorem rs_grows {d : MachineData} {o : Nat} (hdi : reg d .rdi = fa m o) (hc : word d.dmem (fa m o) = 0)
    (hl : word d.dmem (fa m o + BitVec.ofNat 64 16) = 0) (hsi : reg d .rsi = 1) : Reserve.grows d := by
  unfold Reserve.grows Reserve.addOf Reserve.selfOf
  rw [hdi, hc, hl, hsi]
  decide

omit [XHost] [AllocModel] in
theorem rs_cap {d : MachineData} {o : Nat} (hdi : reg d .rdi = fa m o) (hc : word d.dmem (fa m o) = 0)
    (hl : word d.dmem (fa m o + BitVec.ofNat 64 16) = 0) (hsi : reg d .rsi = 1) :
    Reserve.newCap 16 d = 4 ∧ Reserve.osz 16 d = 0 := by
  have hc0 : Reserve.capOf d = 0 := by unfold Reserve.capOf Reserve.selfOf; rw [hdi, hc]; rfl
  have hl0 : Reserve.lenOf d = 0 := by unfold Reserve.lenOf Reserve.selfOf; rw [hdi, hl]; rfl
  have ha : Reserve.addOf d = 1 := by unfold Reserve.addOf; rw [hsi]; rfl
  refine ⟨?_, ?_⟩
  · unfold Reserve.newCap; rw [hc0, hl0, ha]; decide
  · unfold Reserve.osz; rw [hc0]; rfl

/-- **`reserve(1)` on the empty vector at frame offset `o`.** -/
theorem rs_pre (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (hsp : rspOf d = R0 m) {o : Nat}
    (ho : o + 24 ≤ 1000) (hdi : reg d .rdi = fa m o) (hc : word d.dmem (fa m o) = 0)
    (hl : word d.dmem (fa m o + BitVec.ofNat 64 16) = 0) (hsi : reg d .rsi = 1) : Reserve.PreNN 8 16 d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := o) (n := 24) ho
  have hW : (Reserve.W d).toNat = (R0 m).toNat - (stack + 216) := by
    unfold Reserve.W; rw [hsp, toNat_below (by omega)]
  have hS : Reserve.selfOf d = fa m o := hdi
  have hc0 : Reserve.capOf d = 0 := by unfold Reserve.capOf; rw [hS, hc]; rfl
  have g := hpre.stk.wG
  unfold Apart at g
  have hWp := win_part hpre h.win (b := Reserve.W d) (n := stack + 224) (by omega) (by omega)
  refine ⟨⟨by rw [hc0]; decide, by rw [hsp]; omega, by rw [hsp]; exact hal, hWp.1, hWp.2,
    by unfold Apart; omega, ?_, ?_, ?_, ?_, fun h0 => absurd hc0 h0, h.df⟩, fun _ => ?_⟩
  · rw [hS]; exact (win_part hpre h.win f1 f2).1
  · rw [hS]; exact (win_part hpre h.win f1 f2).2
  · rw [hS]; unfold Apart; omega
  · rw [hS]; unfold Apart; omega
  · rw [(rs_cap hdi hc hl hsi).1]
    unfold Reserve.lenOf Reserve.addOf Reserve.selfOf
    rw [hdi, hl, hsi]
    decide

/-! ## The challenge and the messages -/

/-- After `reserve` (230): the transcript `gl I n`, the challenge's lanes in R13 and RBX, the messages' vector empty
with capacity 4. -/
structure A230 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 230)
  bd : Body K m st
  ws : WordsAt st.data.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsT m)
  hp : Heap K m st.data.dmem [sv m, fa m 232] []
  fs : FsAt m st.data.dmem (gl (inOf m) n).1
  r13 : st.data.regs.get64 .r13 = (lane (permN (f1 (inOf m)) n) 0).toBitVec
  rbx : st.data.regs.get64 .rbx = (lane (permN (f1 (inOf m)) n) 1).toBitVec
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 n
  r15 : st.data.regs.get64 .r15 = 0
  r12 : st.data.regs.get64 .r12 = 8
  r14 : st.data.regs.get64 .r14 = fa m 232
  cap : capAt st.data.dmem (fa m 232) = 4
  len : lenAt st.data.dmem (fa m 232) = 0
  sm : SumsAt m st.data.dmem

end

end

end X86.Pilot.ADGrind
