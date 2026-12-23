module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the first block not null (`cM1b k`)

The family's members 159 to 209; its check from its members (`all_lt_succ`) is `S2BWalksM1b`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fM1b` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1b_159_ok : walkOkBG (cM1b 159) (tgtM1b 159) (fM1b 159) = true := by
  decide +kernel
theorem wM1b_160_ok : walkOkBG (cM1b 160) (tgtM1b 160) (fM1b 160) = true := by
  decide +kernel
theorem wM1b_161_ok : walkOkBG (cM1b 161) (tgtM1b 161) (fM1b 161) = true := by
  decide +kernel
theorem wM1b_162_ok : walkOkBG (cM1b 162) (tgtM1b 162) (fM1b 162) = true := by
  decide +kernel
theorem wM1b_163_ok : walkOkBG (cM1b 163) (tgtM1b 163) (fM1b 163) = true := by
  decide +kernel
theorem wM1b_164_ok : walkOkBG (cM1b 164) (tgtM1b 164) (fM1b 164) = true := by
  decide +kernel
theorem wM1b_165_ok : walkOkBG (cM1b 165) (tgtM1b 165) (fM1b 165) = true := by
  decide +kernel
theorem wM1b_166_ok : walkOkBG (cM1b 166) (tgtM1b 166) (fM1b 166) = true := by
  decide +kernel
theorem wM1b_167_ok : walkOkBG (cM1b 167) (tgtM1b 167) (fM1b 167) = true := by
  decide +kernel
theorem wM1b_168_ok : walkOkBG (cM1b 168) (tgtM1b 168) (fM1b 168) = true := by
  decide +kernel
theorem wM1b_169_ok : walkOkBG (cM1b 169) (tgtM1b 169) (fM1b 169) = true := by
  decide +kernel
theorem wM1b_170_ok : walkOkBG (cM1b 170) (tgtM1b 170) (fM1b 170) = true := by
  decide +kernel
theorem wM1b_171_ok : walkOkBG (cM1b 171) (tgtM1b 171) (fM1b 171) = true := by
  decide +kernel
theorem wM1b_172_ok : walkOkBG (cM1b 172) (tgtM1b 172) (fM1b 172) = true := by
  decide +kernel
theorem wM1b_173_ok : walkOkBG (cM1b 173) (tgtM1b 173) (fM1b 173) = true := by
  decide +kernel
theorem wM1b_174_ok : walkOkBG (cM1b 174) (tgtM1b 174) (fM1b 174) = true := by
  decide +kernel
theorem wM1b_175_ok : walkOkBG (cM1b 175) (tgtM1b 175) (fM1b 175) = true := by
  decide +kernel
theorem wM1b_176_ok : walkOkBG (cM1b 176) (tgtM1b 176) (fM1b 176) = true := by
  decide +kernel
theorem wM1b_177_ok : walkOkBG (cM1b 177) (tgtM1b 177) (fM1b 177) = true := by
  decide +kernel
theorem wM1b_178_ok : walkOkBG (cM1b 178) (tgtM1b 178) (fM1b 178) = true := by
  decide +kernel
theorem wM1b_179_ok : walkOkBG (cM1b 179) (tgtM1b 179) (fM1b 179) = true := by
  decide +kernel
theorem wM1b_180_ok : walkOkBG (cM1b 180) (tgtM1b 180) (fM1b 180) = true := by
  decide +kernel
theorem wM1b_181_ok : walkOkBG (cM1b 181) (tgtM1b 181) (fM1b 181) = true := by
  decide +kernel
theorem wM1b_182_ok : walkOkBG (cM1b 182) (tgtM1b 182) (fM1b 182) = true := by
  decide +kernel
theorem wM1b_183_ok : walkOkBG (cM1b 183) (tgtM1b 183) (fM1b 183) = true := by
  decide +kernel
theorem wM1b_184_ok : walkOkBG (cM1b 184) (tgtM1b 184) (fM1b 184) = true := by
  decide +kernel
theorem wM1b_185_ok : walkOkBG (cM1b 185) (tgtM1b 185) (fM1b 185) = true := by
  decide +kernel
theorem wM1b_186_ok : walkOkBG (cM1b 186) (tgtM1b 186) (fM1b 186) = true := by
  decide +kernel
theorem wM1b_187_ok : walkOkBG (cM1b 187) (tgtM1b 187) (fM1b 187) = true := by
  decide +kernel
theorem wM1b_188_ok : walkOkBG (cM1b 188) (tgtM1b 188) (fM1b 188) = true := by
  decide +kernel
theorem wM1b_189_ok : walkOkBG (cM1b 189) (tgtM1b 189) (fM1b 189) = true := by
  decide +kernel
theorem wM1b_190_ok : walkOkBG (cM1b 190) (tgtM1b 190) (fM1b 190) = true := by
  decide +kernel
theorem wM1b_191_ok : walkOkBG (cM1b 191) (tgtM1b 191) (fM1b 191) = true := by
  decide +kernel
theorem wM1b_192_ok : walkOkBG (cM1b 192) (tgtM1b 192) (fM1b 192) = true := by
  decide +kernel
theorem wM1b_193_ok : walkOkBG (cM1b 193) (tgtM1b 193) (fM1b 193) = true := by
  decide +kernel
theorem wM1b_194_ok : walkOkBG (cM1b 194) (tgtM1b 194) (fM1b 194) = true := by
  decide +kernel
theorem wM1b_195_ok : walkOkBG (cM1b 195) (tgtM1b 195) (fM1b 195) = true := by
  decide +kernel
theorem wM1b_196_ok : walkOkBG (cM1b 196) (tgtM1b 196) (fM1b 196) = true := by
  decide +kernel
theorem wM1b_197_ok : walkOkBG (cM1b 197) (tgtM1b 197) (fM1b 197) = true := by
  decide +kernel
theorem wM1b_198_ok : walkOkBG (cM1b 198) (tgtM1b 198) (fM1b 198) = true := by
  decide +kernel
theorem wM1b_199_ok : walkOkBG (cM1b 199) (tgtM1b 199) (fM1b 199) = true := by
  decide +kernel
theorem wM1b_200_ok : walkOkBG (cM1b 200) (tgtM1b 200) (fM1b 200) = true := by
  decide +kernel
theorem wM1b_201_ok : walkOkBG (cM1b 201) (tgtM1b 201) (fM1b 201) = true := by
  decide +kernel
theorem wM1b_202_ok : walkOkBG (cM1b 202) (tgtM1b 202) (fM1b 202) = true := by
  decide +kernel
theorem wM1b_203_ok : walkOkBG (cM1b 203) (tgtM1b 203) (fM1b 203) = true := by
  decide +kernel
theorem wM1b_204_ok : walkOkBG (cM1b 204) (tgtM1b 204) (fM1b 204) = true := by
  decide +kernel
theorem wM1b_205_ok : walkOkBG (cM1b 205) (tgtM1b 205) (fM1b 205) = true := by
  decide +kernel
theorem wM1b_206_ok : walkOkBG (cM1b 206) (tgtM1b 206) (fM1b 206) = true := by
  decide +kernel
theorem wM1b_207_ok : walkOkBG (cM1b 207) (tgtM1b 207) (fM1b 207) = true := by
  decide +kernel
theorem wM1b_208_ok : walkOkBG (cM1b 208) (tgtM1b 208) (fM1b 208) = true := by
  decide +kernel
theorem wM1b_209_ok : walkOkBG (cM1b 209) (tgtM1b 209) (fM1b 209) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
