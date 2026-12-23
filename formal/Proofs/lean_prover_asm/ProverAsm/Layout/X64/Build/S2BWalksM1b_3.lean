module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the first block not null (`cM1b k`)

The family's members 159 to 209; its check from its members (`all_lt_succ`) is `S2BWalksM1b`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1b_159_ok : walkOkB (cM1b 159) (tgtM1b 159) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_160_ok : walkOkB (cM1b 160) (tgtM1b 160) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_161_ok : walkOkB (cM1b 161) (tgtM1b 161) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_162_ok : walkOkB (cM1b 162) (tgtM1b 162) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_163_ok : walkOkB (cM1b 163) (tgtM1b 163) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_164_ok : walkOkB (cM1b 164) (tgtM1b 164) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_165_ok : walkOkB (cM1b 165) (tgtM1b 165) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_166_ok : walkOkB (cM1b 166) (tgtM1b 166) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_167_ok : walkOkB (cM1b 167) (tgtM1b 167) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_168_ok : walkOkB (cM1b 168) (tgtM1b 168) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_169_ok : walkOkB (cM1b 169) (tgtM1b 169) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_170_ok : walkOkB (cM1b 170) (tgtM1b 170) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_171_ok : walkOkB (cM1b 171) (tgtM1b 171) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_172_ok : walkOkB (cM1b 172) (tgtM1b 172) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_173_ok : walkOkB (cM1b 173) (tgtM1b 173) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_174_ok : walkOkB (cM1b 174) (tgtM1b 174) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_175_ok : walkOkB (cM1b 175) (tgtM1b 175) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_176_ok : walkOkB (cM1b 176) (tgtM1b 176) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_177_ok : walkOkB (cM1b 177) (tgtM1b 177) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_178_ok : walkOkB (cM1b 178) (tgtM1b 178) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_179_ok : walkOkB (cM1b 179) (tgtM1b 179) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_180_ok : walkOkB (cM1b 180) (tgtM1b 180) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_181_ok : walkOkB (cM1b 181) (tgtM1b 181) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_182_ok : walkOkB (cM1b 182) (tgtM1b 182) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_183_ok : walkOkB (cM1b 183) (tgtM1b 183) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_184_ok : walkOkB (cM1b 184) (tgtM1b 184) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_185_ok : walkOkB (cM1b 185) (tgtM1b 185) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_186_ok : walkOkB (cM1b 186) (tgtM1b 186) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_187_ok : walkOkB (cM1b 187) (tgtM1b 187) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_188_ok : walkOkB (cM1b 188) (tgtM1b 188) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_189_ok : walkOkB (cM1b 189) (tgtM1b 189) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_190_ok : walkOkB (cM1b 190) (tgtM1b 190) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_191_ok : walkOkB (cM1b 191) (tgtM1b 191) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_192_ok : walkOkB (cM1b 192) (tgtM1b 192) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_193_ok : walkOkB (cM1b 193) (tgtM1b 193) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_194_ok : walkOkB (cM1b 194) (tgtM1b 194) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_195_ok : walkOkB (cM1b 195) (tgtM1b 195) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_196_ok : walkOkB (cM1b 196) (tgtM1b 196) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_197_ok : walkOkB (cM1b 197) (tgtM1b 197) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_198_ok : walkOkB (cM1b 198) (tgtM1b 198) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_199_ok : walkOkB (cM1b 199) (tgtM1b 199) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_200_ok : walkOkB (cM1b 200) (tgtM1b 200) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_201_ok : walkOkB (cM1b 201) (tgtM1b 201) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_202_ok : walkOkB (cM1b 202) (tgtM1b 202) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_203_ok : walkOkB (cM1b 203) (tgtM1b 203) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_204_ok : walkOkB (cM1b 204) (tgtM1b 204) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_205_ok : walkOkB (cM1b 205) (tgtM1b 205) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_206_ok : walkOkB (cM1b 206) (tgtM1b 206) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_207_ok : walkOkB (cM1b 207) (tgtM1b 207) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_208_ok : walkOkB (cM1b 208) (tgtM1b 208) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wM1b_209_ok : walkOkB (cM1b 209) (tgtM1b 209) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build
