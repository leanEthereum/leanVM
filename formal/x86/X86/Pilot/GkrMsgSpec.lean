module

public import X86.Pilot.GkrMsgMul
public import X86.Pilot.GkrMsgRed
public import X86.Pilot.GkrMsgEnds

/-!
# Pilot: `gkr::add_message`

`stable_lean_vm_core::gkr::add_message(group, eq, acc)` (`crates/stable_prover/lean_vm_core/src/gkr.rs`): `acc[i] +=
message[i]`, the group's four terms of `eq * prod_c (a_c + s_c X)` by Karatsuba. The entry, the prologue and 22 steps,
each a walk and its call (`stepMul`, `stepRed`, from the walks' decided checks), then the exit (`GkrMsgEnds.exit`).
-/

namespace X86.Pilot.GkrMsgSpec

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal X86.Pilot.GkrMsgModel X86.Pilot.GkrMsgCall
open X86.Pilot.GkrMsgWalks X86.Pilot.GkrMsgWalks2 X86.Pilot.GkrMsgMul X86.Pilot.GkrMsgRed X86.Pilot.GkrMsgEnds

@[expose] public section

section
variable [XHostV]

/-- **`gkr::add_message`'s contract**, `mul_unreduced`'s and `reduce`'s as hypotheses. -/
theorem spec {kk : Nat} (hp : Placed code kk)
    (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) : Spec (Host.addrOf kk) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun s0 ⟨h0, hm0⟩ => ?_
  refine Eventually.bind (stepMul hp hmul hpre wP wP_ok s0 h0 hm0) fun s1 h1 => ?_
  refine Eventually.bind (stepRed hp hred hpre w86 w86_ok s1 h1.start (matchSW hpre h1 (by decide) _))
    fun s2 h2 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w89 w89_ok s2 h2.start (matchSW hpre h2 (by decide) _))
    fun s3 h3 => ?_
  refine Eventually.bind (stepRed hp hred hpre w104 w104_ok s3 h3.start (matchSW hpre h3 (by decide) _))
    fun s4 h4 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w108 w108_ok s4 h4.start (matchSW hpre h4 (by decide) _))
    fun s5 h5 => ?_
  refine Eventually.bind (stepRed hp hred hpre w123 w123_ok s5 h5.start (matchSW hpre h5 (by decide) _))
    fun s6 h6 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w126 w126_ok s6 h6.start (matchSW hpre h6 (by decide) _))
    fun s7 h7 => ?_
  refine Eventually.bind (stepRed hp hred hpre w145 w145_ok s7 h7.start (matchSW hpre h7 (by decide) _))
    fun s8 h8 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w148 w148_ok s8 h8.start (matchSW hpre h8 (by decide) _))
    fun s9 h9 => ?_
  refine Eventually.bind (stepRed hp hred hpre w168 w168_ok s9 h9.start (matchSW hpre h9 (by decide) _))
    fun s10 h10 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w172 w172_ok s10 h10.start (matchSW hpre h10 (by decide) _))
    fun s11 h11 => ?_
  refine Eventually.bind (stepRed hp hred hpre w226 w226_ok s11 h11.start (matchSW hpre h11 (by decide) _))
    fun s12 h12 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w229 w229_ok s12 h12.start (matchSW hpre h12 (by decide) _))
    fun s13 h13 => ?_
  refine Eventually.bind (stepRed hp hred hpre w261 w261_ok s13 h13.start (matchSW hpre h13 (by decide) _))
    fun s14 h14 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w265 w265_ok s14 h14.start (matchSW hpre h14 (by decide) _))
    fun s15 h15 => ?_
  refine Eventually.bind (stepRed hp hred hpre w270 w270_ok s15 h15.start (matchSW hpre h15 (by decide) _))
    fun s16 h16 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w274 w274_ok s16 h16.start (matchSW hpre h16 (by decide) _))
    fun s17 h17 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w320 w320_ok s17 h17.start (matchSW hpre h17 (by decide) _))
    fun s18 h18 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w324 w324_ok s18 h18.start (matchSW hpre h18 (by decide) _))
    fun s19 h19 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w347 w347_ok s19 h19.start (matchSW hpre h19 (by decide) _))
    fun s20 h20 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w370 w370_ok s20 h20.start (matchSW hpre h20 (by decide) _))
    fun s21 h21 => ?_
  refine Eventually.bind (stepMul hp hmul hpre w397 w397_ok s21 h21.start (matchSW hpre h21 (by decide) _))
    fun s22 h22 => ?_
  exact exit hp hpre s22 h22

end

end

end X86.Pilot.GkrMsgSpec
