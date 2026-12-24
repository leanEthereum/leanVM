module

public import ProverAsm.Layout.X64.Build.S2BChkR

/-!
# `split_stack` (S2), its placements' scan: the pairs' `Vec` at `cB k`'s calls of `do_reserve_and_handle`

The family's members 159 to 209; its check from its members (`all_lt_succ`) is `S2BWalksBR`'s. Each member's walk
checked by the kernel for `fBR` (`walkB`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wBR_159_ok : walkB (cB (159 + 1)) fBR = true := by
  decide +kernel
theorem wBR_160_ok : walkB (cB (160 + 1)) fBR = true := by
  decide +kernel
theorem wBR_161_ok : walkB (cB (161 + 1)) fBR = true := by
  decide +kernel
theorem wBR_162_ok : walkB (cB (162 + 1)) fBR = true := by
  decide +kernel
theorem wBR_163_ok : walkB (cB (163 + 1)) fBR = true := by
  decide +kernel
theorem wBR_164_ok : walkB (cB (164 + 1)) fBR = true := by
  decide +kernel
theorem wBR_165_ok : walkB (cB (165 + 1)) fBR = true := by
  decide +kernel
theorem wBR_166_ok : walkB (cB (166 + 1)) fBR = true := by
  decide +kernel
theorem wBR_167_ok : walkB (cB (167 + 1)) fBR = true := by
  decide +kernel
theorem wBR_168_ok : walkB (cB (168 + 1)) fBR = true := by
  decide +kernel
theorem wBR_169_ok : walkB (cB (169 + 1)) fBR = true := by
  decide +kernel
theorem wBR_170_ok : walkB (cB (170 + 1)) fBR = true := by
  decide +kernel
theorem wBR_171_ok : walkB (cB (171 + 1)) fBR = true := by
  decide +kernel
theorem wBR_172_ok : walkB (cB (172 + 1)) fBR = true := by
  decide +kernel
theorem wBR_173_ok : walkB (cB (173 + 1)) fBR = true := by
  decide +kernel
theorem wBR_174_ok : walkB (cB (174 + 1)) fBR = true := by
  decide +kernel
theorem wBR_175_ok : walkB (cB (175 + 1)) fBR = true := by
  decide +kernel
theorem wBR_176_ok : walkB (cB (176 + 1)) fBR = true := by
  decide +kernel
theorem wBR_177_ok : walkB (cB (177 + 1)) fBR = true := by
  decide +kernel
theorem wBR_178_ok : walkB (cB (178 + 1)) fBR = true := by
  decide +kernel
theorem wBR_179_ok : walkB (cB (179 + 1)) fBR = true := by
  decide +kernel
theorem wBR_180_ok : walkB (cB (180 + 1)) fBR = true := by
  decide +kernel
theorem wBR_181_ok : walkB (cB (181 + 1)) fBR = true := by
  decide +kernel
theorem wBR_182_ok : walkB (cB (182 + 1)) fBR = true := by
  decide +kernel
theorem wBR_183_ok : walkB (cB (183 + 1)) fBR = true := by
  decide +kernel
theorem wBR_184_ok : walkB (cB (184 + 1)) fBR = true := by
  decide +kernel
theorem wBR_185_ok : walkB (cB (185 + 1)) fBR = true := by
  decide +kernel
theorem wBR_186_ok : walkB (cB (186 + 1)) fBR = true := by
  decide +kernel
theorem wBR_187_ok : walkB (cB (187 + 1)) fBR = true := by
  decide +kernel
theorem wBR_188_ok : walkB (cB (188 + 1)) fBR = true := by
  decide +kernel
theorem wBR_189_ok : walkB (cB (189 + 1)) fBR = true := by
  decide +kernel
theorem wBR_190_ok : walkB (cB (190 + 1)) fBR = true := by
  decide +kernel
theorem wBR_191_ok : walkB (cB (191 + 1)) fBR = true := by
  decide +kernel
theorem wBR_192_ok : walkB (cB (192 + 1)) fBR = true := by
  decide +kernel
theorem wBR_193_ok : walkB (cB (193 + 1)) fBR = true := by
  decide +kernel
theorem wBR_194_ok : walkB (cB (194 + 1)) fBR = true := by
  decide +kernel
theorem wBR_195_ok : walkB (cB (195 + 1)) fBR = true := by
  decide +kernel
theorem wBR_196_ok : walkB (cB (196 + 1)) fBR = true := by
  decide +kernel
theorem wBR_197_ok : walkB (cB (197 + 1)) fBR = true := by
  decide +kernel
theorem wBR_198_ok : walkB (cB (198 + 1)) fBR = true := by
  decide +kernel
theorem wBR_199_ok : walkB (cB (199 + 1)) fBR = true := by
  decide +kernel
theorem wBR_200_ok : walkB (cB (200 + 1)) fBR = true := by
  decide +kernel
theorem wBR_201_ok : walkB (cB (201 + 1)) fBR = true := by
  decide +kernel
theorem wBR_202_ok : walkB (cB (202 + 1)) fBR = true := by
  decide +kernel
theorem wBR_203_ok : walkB (cB (203 + 1)) fBR = true := by
  decide +kernel
theorem wBR_204_ok : walkB (cB (204 + 1)) fBR = true := by
  decide +kernel
theorem wBR_205_ok : walkB (cB (205 + 1)) fBR = true := by
  decide +kernel
theorem wBR_206_ok : walkB (cB (206 + 1)) fBR = true := by
  decide +kernel
theorem wBR_207_ok : walkB (cB (207 + 1)) fBR = true := by
  decide +kernel
theorem wBR_208_ok : walkB (cB (208 + 1)) fBR = true := by
  decide +kernel
theorem wBR_209_ok : walkB (cB (209 + 1)) fBR = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
