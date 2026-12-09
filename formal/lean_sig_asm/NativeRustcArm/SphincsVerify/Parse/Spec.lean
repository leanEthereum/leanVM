module

public import NativeRustcArm.SphincsVerify.Parse.Final

/-!
# `ParseSpec`

From the entry to `b36`: the prologue, the 28 openings, the three layers, the assembly.
-/

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

public section

variable [NativeRustcArm.Host]

/-- **`ParseSpec`**: from the entry the machine reaches `b36` with the key, the parsed signature
and the message pointer in the frame. -/
theorem parse_spec : ParseSpec := by
  intro r hp hc hpre m hm
  subst hm
  refine Eventually.bind (prologue_spec r hp hpre) fun st ⟨hpc, h0⟩ ↦ ?_
  obtain ⟨m0, p0⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (open_loop r hp hpre hc.1 h0) fun st ⟨hpc, h1⟩ ↦ ?_
  obtain ⟨m1, p1⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l0a r hp hpre hc.1 h1) fun st ⟨hpc, h2⟩ ↦ ?_
  obtain ⟨m2, p2⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l0b r hp hpre h2) fun st ⟨hpc, h3⟩ ↦ ?_
  obtain ⟨m3, p3⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l0c r hp hpre hc.1 h3) fun st ⟨hpc, h4⟩ ↦ ?_
  obtain ⟨m4, p4⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l0d r hp hpre hc.1 h4) fun st ⟨hpc, h5⟩ ↦ ?_
  obtain ⟨m5, p5⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l0e r hp hpre hc.1 h5) fun st ⟨hpc, h6⟩ ↦ ?_
  obtain ⟨m6, p6⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l1a r hp hpre h6) fun st ⟨hpc, h7⟩ ↦ ?_
  obtain ⟨m7, p7⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l1b r hp hpre h7) fun st ⟨hpc, h8⟩ ↦ ?_
  obtain ⟨m8, p8⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l1c r hp hpre hc.1 h8) fun st ⟨hpc, h9⟩ ↦ ?_
  obtain ⟨m9, p9⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l1d r hp hpre hc.1 h9) fun st ⟨hpc, h10⟩ ↦ ?_
  obtain ⟨m10, p10⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l1e r hp hpre hc.1 h10) fun st ⟨hpc, h11⟩ ↦ ?_
  obtain ⟨m11, p11⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l2a r hp hpre h11) fun st ⟨hpc, h12⟩ ↦ ?_
  obtain ⟨m12, p12⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l2b r hp hpre h12) fun st ⟨hpc, h13⟩ ↦ ?_
  obtain ⟨m13, p13⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l2c r hp hpre hc.1 h13) fun st ⟨hpc, h14⟩ ↦ ?_
  obtain ⟨m14, p14⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l2d r hp hpre hc.1 h14) fun st ⟨hpc, h15⟩ ↦ ?_
  obtain ⟨m15, p15⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (l2e r hp hpre hc.1 h15) fun st ⟨hpc, h16⟩ ↦ ?_
  obtain ⟨m16, p16⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (lf1 r hp hpre hc.1 h16) fun st ⟨hpc, h17⟩ ↦ ?_
  obtain ⟨m17, p17⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (lf2 r hp hpre hc.1 h17) fun st ⟨hpc, h18⟩ ↦ ?_
  obtain ⟨m18, p18⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (lf3 r hp hpre hc.1 h18) fun st ⟨hpc, h19⟩ ↦ ?_
  obtain ⟨m19, p19⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (lf4 r hp hpre hc.1 h19) fun st ⟨hpc, h20⟩ ↦ ?_
  obtain ⟨m20, p20⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.mono (lf5 r hp hpre hc.1 h20) fun st ⟨hpc, h⟩ ↦ ⟨hpc, atDigest_of r h⟩

end

end NativeRustcArm.SphincsVerifyProof.Parse
