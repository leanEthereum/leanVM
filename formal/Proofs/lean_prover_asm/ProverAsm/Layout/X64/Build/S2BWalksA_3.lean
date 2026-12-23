module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 159 to 210; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wA_159_ok : walkOkB (cA 159) (tgtA 159) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_160_ok : walkOkB (cA 160) (tgtA 160) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_161_ok : walkOkB (cA 161) (tgtA 161) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_162_ok : walkOkB (cA 162) (tgtA 162) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_163_ok : walkOkB (cA 163) (tgtA 163) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_164_ok : walkOkB (cA 164) (tgtA 164) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_165_ok : walkOkB (cA 165) (tgtA 165) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_166_ok : walkOkB (cA 166) (tgtA 166) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_167_ok : walkOkB (cA 167) (tgtA 167) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_168_ok : walkOkB (cA 168) (tgtA 168) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_169_ok : walkOkB (cA 169) (tgtA 169) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_170_ok : walkOkB (cA 170) (tgtA 170) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_171_ok : walkOkB (cA 171) (tgtA 171) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_172_ok : walkOkB (cA 172) (tgtA 172) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_173_ok : walkOkB (cA 173) (tgtA 173) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_174_ok : walkOkB (cA 174) (tgtA 174) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_175_ok : walkOkB (cA 175) (tgtA 175) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_176_ok : walkOkB (cA 176) (tgtA 176) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_177_ok : walkOkB (cA 177) (tgtA 177) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_178_ok : walkOkB (cA 178) (tgtA 178) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_179_ok : walkOkB (cA 179) (tgtA 179) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_180_ok : walkOkB (cA 180) (tgtA 180) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_181_ok : walkOkB (cA 181) (tgtA 181) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_182_ok : walkOkB (cA 182) (tgtA 182) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_183_ok : walkOkB (cA 183) (tgtA 183) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_184_ok : walkOkB (cA 184) (tgtA 184) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_185_ok : walkOkB (cA 185) (tgtA 185) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_186_ok : walkOkB (cA 186) (tgtA 186) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_187_ok : walkOkB (cA 187) (tgtA 187) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_188_ok : walkOkB (cA 188) (tgtA 188) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_189_ok : walkOkB (cA 189) (tgtA 189) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_190_ok : walkOkB (cA 190) (tgtA 190) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_191_ok : walkOkB (cA 191) (tgtA 191) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_192_ok : walkOkB (cA 192) (tgtA 192) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_193_ok : walkOkB (cA 193) (tgtA 193) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_194_ok : walkOkB (cA 194) (tgtA 194) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_195_ok : walkOkB (cA 195) (tgtA 195) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_196_ok : walkOkB (cA 196) (tgtA 196) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_197_ok : walkOkB (cA 197) (tgtA 197) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_198_ok : walkOkB (cA 198) (tgtA 198) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_199_ok : walkOkB (cA 199) (tgtA 199) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_200_ok : walkOkB (cA 200) (tgtA 200) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_201_ok : walkOkB (cA 201) (tgtA 201) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_202_ok : walkOkB (cA 202) (tgtA 202) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_203_ok : walkOkB (cA 203) (tgtA 203) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_204_ok : walkOkB (cA 204) (tgtA 204) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_205_ok : walkOkB (cA 205) (tgtA 205) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_206_ok : walkOkB (cA 206) (tgtA 206) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_207_ok : walkOkB (cA 207) (tgtA 207) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_208_ok : walkOkB (cA 208) (tgtA 208) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_209_ok : walkOkB (cA 209) (tgtA 209) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wA_210_ok : walkOkB (cA 210) (tgtA 210) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build
