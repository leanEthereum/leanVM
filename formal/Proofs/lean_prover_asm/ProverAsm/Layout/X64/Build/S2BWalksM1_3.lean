module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the first block's `malloc`'s returns (`cM1 k`)

The family's members 159 to 209; its check from its members (`all_lt_succ`) is `S2BWalksM1`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fM1` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wM1_159_ok : walkOkBG (cM1 159) (tgtM1 159) (fM1 159) = true := by
  decide +kernel
theorem wM1_160_ok : walkOkBG (cM1 160) (tgtM1 160) (fM1 160) = true := by
  decide +kernel
theorem wM1_161_ok : walkOkBG (cM1 161) (tgtM1 161) (fM1 161) = true := by
  decide +kernel
theorem wM1_162_ok : walkOkBG (cM1 162) (tgtM1 162) (fM1 162) = true := by
  decide +kernel
theorem wM1_163_ok : walkOkBG (cM1 163) (tgtM1 163) (fM1 163) = true := by
  decide +kernel
theorem wM1_164_ok : walkOkBG (cM1 164) (tgtM1 164) (fM1 164) = true := by
  decide +kernel
theorem wM1_165_ok : walkOkBG (cM1 165) (tgtM1 165) (fM1 165) = true := by
  decide +kernel
theorem wM1_166_ok : walkOkBG (cM1 166) (tgtM1 166) (fM1 166) = true := by
  decide +kernel
theorem wM1_167_ok : walkOkBG (cM1 167) (tgtM1 167) (fM1 167) = true := by
  decide +kernel
theorem wM1_168_ok : walkOkBG (cM1 168) (tgtM1 168) (fM1 168) = true := by
  decide +kernel
theorem wM1_169_ok : walkOkBG (cM1 169) (tgtM1 169) (fM1 169) = true := by
  decide +kernel
theorem wM1_170_ok : walkOkBG (cM1 170) (tgtM1 170) (fM1 170) = true := by
  decide +kernel
theorem wM1_171_ok : walkOkBG (cM1 171) (tgtM1 171) (fM1 171) = true := by
  decide +kernel
theorem wM1_172_ok : walkOkBG (cM1 172) (tgtM1 172) (fM1 172) = true := by
  decide +kernel
theorem wM1_173_ok : walkOkBG (cM1 173) (tgtM1 173) (fM1 173) = true := by
  decide +kernel
theorem wM1_174_ok : walkOkBG (cM1 174) (tgtM1 174) (fM1 174) = true := by
  decide +kernel
theorem wM1_175_ok : walkOkBG (cM1 175) (tgtM1 175) (fM1 175) = true := by
  decide +kernel
theorem wM1_176_ok : walkOkBG (cM1 176) (tgtM1 176) (fM1 176) = true := by
  decide +kernel
theorem wM1_177_ok : walkOkBG (cM1 177) (tgtM1 177) (fM1 177) = true := by
  decide +kernel
theorem wM1_178_ok : walkOkBG (cM1 178) (tgtM1 178) (fM1 178) = true := by
  decide +kernel
theorem wM1_179_ok : walkOkBG (cM1 179) (tgtM1 179) (fM1 179) = true := by
  decide +kernel
theorem wM1_180_ok : walkOkBG (cM1 180) (tgtM1 180) (fM1 180) = true := by
  decide +kernel
theorem wM1_181_ok : walkOkBG (cM1 181) (tgtM1 181) (fM1 181) = true := by
  decide +kernel
theorem wM1_182_ok : walkOkBG (cM1 182) (tgtM1 182) (fM1 182) = true := by
  decide +kernel
theorem wM1_183_ok : walkOkBG (cM1 183) (tgtM1 183) (fM1 183) = true := by
  decide +kernel
theorem wM1_184_ok : walkOkBG (cM1 184) (tgtM1 184) (fM1 184) = true := by
  decide +kernel
theorem wM1_185_ok : walkOkBG (cM1 185) (tgtM1 185) (fM1 185) = true := by
  decide +kernel
theorem wM1_186_ok : walkOkBG (cM1 186) (tgtM1 186) (fM1 186) = true := by
  decide +kernel
theorem wM1_187_ok : walkOkBG (cM1 187) (tgtM1 187) (fM1 187) = true := by
  decide +kernel
theorem wM1_188_ok : walkOkBG (cM1 188) (tgtM1 188) (fM1 188) = true := by
  decide +kernel
theorem wM1_189_ok : walkOkBG (cM1 189) (tgtM1 189) (fM1 189) = true := by
  decide +kernel
theorem wM1_190_ok : walkOkBG (cM1 190) (tgtM1 190) (fM1 190) = true := by
  decide +kernel
theorem wM1_191_ok : walkOkBG (cM1 191) (tgtM1 191) (fM1 191) = true := by
  decide +kernel
theorem wM1_192_ok : walkOkBG (cM1 192) (tgtM1 192) (fM1 192) = true := by
  decide +kernel
theorem wM1_193_ok : walkOkBG (cM1 193) (tgtM1 193) (fM1 193) = true := by
  decide +kernel
theorem wM1_194_ok : walkOkBG (cM1 194) (tgtM1 194) (fM1 194) = true := by
  decide +kernel
theorem wM1_195_ok : walkOkBG (cM1 195) (tgtM1 195) (fM1 195) = true := by
  decide +kernel
theorem wM1_196_ok : walkOkBG (cM1 196) (tgtM1 196) (fM1 196) = true := by
  decide +kernel
theorem wM1_197_ok : walkOkBG (cM1 197) (tgtM1 197) (fM1 197) = true := by
  decide +kernel
theorem wM1_198_ok : walkOkBG (cM1 198) (tgtM1 198) (fM1 198) = true := by
  decide +kernel
theorem wM1_199_ok : walkOkBG (cM1 199) (tgtM1 199) (fM1 199) = true := by
  decide +kernel
theorem wM1_200_ok : walkOkBG (cM1 200) (tgtM1 200) (fM1 200) = true := by
  decide +kernel
theorem wM1_201_ok : walkOkBG (cM1 201) (tgtM1 201) (fM1 201) = true := by
  decide +kernel
theorem wM1_202_ok : walkOkBG (cM1 202) (tgtM1 202) (fM1 202) = true := by
  decide +kernel
theorem wM1_203_ok : walkOkBG (cM1 203) (tgtM1 203) (fM1 203) = true := by
  decide +kernel
theorem wM1_204_ok : walkOkBG (cM1 204) (tgtM1 204) (fM1 204) = true := by
  decide +kernel
theorem wM1_205_ok : walkOkBG (cM1 205) (tgtM1 205) (fM1 205) = true := by
  decide +kernel
theorem wM1_206_ok : walkOkBG (cM1 206) (tgtM1 206) (fM1 206) = true := by
  decide +kernel
theorem wM1_207_ok : walkOkBG (cM1 207) (tgtM1 207) (fM1 207) = true := by
  decide +kernel
theorem wM1_208_ok : walkOkBG (cM1 208) (tgtM1 208) (fM1 208) = true := by
  decide +kernel
theorem wM1_209_ok : walkOkBG (cM1 209) (tgtM1 209) (fM1 209) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
