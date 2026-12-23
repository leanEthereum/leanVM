module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the first block's `malloc`'s returns (`cM1 k`)

The family's members 159 to 209; its check from its members (`all_lt_succ`) is `S2BWalksM1`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1_159_ok : walkOkB (cM1 159) (tgtM1 159) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_160_ok : walkOkB (cM1 160) (tgtM1 160) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_161_ok : walkOkB (cM1 161) (tgtM1 161) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_162_ok : walkOkB (cM1 162) (tgtM1 162) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_163_ok : walkOkB (cM1 163) (tgtM1 163) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_164_ok : walkOkB (cM1 164) (tgtM1 164) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_165_ok : walkOkB (cM1 165) (tgtM1 165) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_166_ok : walkOkB (cM1 166) (tgtM1 166) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_167_ok : walkOkB (cM1 167) (tgtM1 167) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_168_ok : walkOkB (cM1 168) (tgtM1 168) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_169_ok : walkOkB (cM1 169) (tgtM1 169) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_170_ok : walkOkB (cM1 170) (tgtM1 170) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_171_ok : walkOkB (cM1 171) (tgtM1 171) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_172_ok : walkOkB (cM1 172) (tgtM1 172) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_173_ok : walkOkB (cM1 173) (tgtM1 173) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_174_ok : walkOkB (cM1 174) (tgtM1 174) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_175_ok : walkOkB (cM1 175) (tgtM1 175) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_176_ok : walkOkB (cM1 176) (tgtM1 176) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_177_ok : walkOkB (cM1 177) (tgtM1 177) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_178_ok : walkOkB (cM1 178) (tgtM1 178) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_179_ok : walkOkB (cM1 179) (tgtM1 179) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_180_ok : walkOkB (cM1 180) (tgtM1 180) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_181_ok : walkOkB (cM1 181) (tgtM1 181) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_182_ok : walkOkB (cM1 182) (tgtM1 182) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_183_ok : walkOkB (cM1 183) (tgtM1 183) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_184_ok : walkOkB (cM1 184) (tgtM1 184) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_185_ok : walkOkB (cM1 185) (tgtM1 185) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_186_ok : walkOkB (cM1 186) (tgtM1 186) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_187_ok : walkOkB (cM1 187) (tgtM1 187) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_188_ok : walkOkB (cM1 188) (tgtM1 188) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_189_ok : walkOkB (cM1 189) (tgtM1 189) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_190_ok : walkOkB (cM1 190) (tgtM1 190) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_191_ok : walkOkB (cM1 191) (tgtM1 191) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_192_ok : walkOkB (cM1 192) (tgtM1 192) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_193_ok : walkOkB (cM1 193) (tgtM1 193) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_194_ok : walkOkB (cM1 194) (tgtM1 194) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_195_ok : walkOkB (cM1 195) (tgtM1 195) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_196_ok : walkOkB (cM1 196) (tgtM1 196) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_197_ok : walkOkB (cM1 197) (tgtM1 197) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_198_ok : walkOkB (cM1 198) (tgtM1 198) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_199_ok : walkOkB (cM1 199) (tgtM1 199) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_200_ok : walkOkB (cM1 200) (tgtM1 200) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_201_ok : walkOkB (cM1 201) (tgtM1 201) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_202_ok : walkOkB (cM1 202) (tgtM1 202) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_203_ok : walkOkB (cM1 203) (tgtM1 203) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_204_ok : walkOkB (cM1 204) (tgtM1 204) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_205_ok : walkOkB (cM1 205) (tgtM1 205) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_206_ok : walkOkB (cM1 206) (tgtM1 206) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_207_ok : walkOkB (cM1 207) (tgtM1 207) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_208_ok : walkOkB (cM1 208) (tgtM1 208) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1_209_ok : walkOkB (cM1 209) (tgtM1 209) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build
