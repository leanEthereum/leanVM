module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the pushes (`cP k`)

The family's members 159 to 209; its check from its members (`all_lt_succ`) is `S2BWalksP`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fP` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wP_159_ok : walkOkBG (cP (159 + 1)) (tgtP (159 + 1)) (fP (159 + 1)) = true := by
  decide +kernel
theorem wP_160_ok : walkOkBG (cP (160 + 1)) (tgtP (160 + 1)) (fP (160 + 1)) = true := by
  decide +kernel
theorem wP_161_ok : walkOkBG (cP (161 + 1)) (tgtP (161 + 1)) (fP (161 + 1)) = true := by
  decide +kernel
theorem wP_162_ok : walkOkBG (cP (162 + 1)) (tgtP (162 + 1)) (fP (162 + 1)) = true := by
  decide +kernel
theorem wP_163_ok : walkOkBG (cP (163 + 1)) (tgtP (163 + 1)) (fP (163 + 1)) = true := by
  decide +kernel
theorem wP_164_ok : walkOkBG (cP (164 + 1)) (tgtP (164 + 1)) (fP (164 + 1)) = true := by
  decide +kernel
theorem wP_165_ok : walkOkBG (cP (165 + 1)) (tgtP (165 + 1)) (fP (165 + 1)) = true := by
  decide +kernel
theorem wP_166_ok : walkOkBG (cP (166 + 1)) (tgtP (166 + 1)) (fP (166 + 1)) = true := by
  decide +kernel
theorem wP_167_ok : walkOkBG (cP (167 + 1)) (tgtP (167 + 1)) (fP (167 + 1)) = true := by
  decide +kernel
theorem wP_168_ok : walkOkBG (cP (168 + 1)) (tgtP (168 + 1)) (fP (168 + 1)) = true := by
  decide +kernel
theorem wP_169_ok : walkOkBG (cP (169 + 1)) (tgtP (169 + 1)) (fP (169 + 1)) = true := by
  decide +kernel
theorem wP_170_ok : walkOkBG (cP (170 + 1)) (tgtP (170 + 1)) (fP (170 + 1)) = true := by
  decide +kernel
theorem wP_171_ok : walkOkBG (cP (171 + 1)) (tgtP (171 + 1)) (fP (171 + 1)) = true := by
  decide +kernel
theorem wP_172_ok : walkOkBG (cP (172 + 1)) (tgtP (172 + 1)) (fP (172 + 1)) = true := by
  decide +kernel
theorem wP_173_ok : walkOkBG (cP (173 + 1)) (tgtP (173 + 1)) (fP (173 + 1)) = true := by
  decide +kernel
theorem wP_174_ok : walkOkBG (cP (174 + 1)) (tgtP (174 + 1)) (fP (174 + 1)) = true := by
  decide +kernel
theorem wP_175_ok : walkOkBG (cP (175 + 1)) (tgtP (175 + 1)) (fP (175 + 1)) = true := by
  decide +kernel
theorem wP_176_ok : walkOkBG (cP (176 + 1)) (tgtP (176 + 1)) (fP (176 + 1)) = true := by
  decide +kernel
theorem wP_177_ok : walkOkBG (cP (177 + 1)) (tgtP (177 + 1)) (fP (177 + 1)) = true := by
  decide +kernel
theorem wP_178_ok : walkOkBG (cP (178 + 1)) (tgtP (178 + 1)) (fP (178 + 1)) = true := by
  decide +kernel
theorem wP_179_ok : walkOkBG (cP (179 + 1)) (tgtP (179 + 1)) (fP (179 + 1)) = true := by
  decide +kernel
theorem wP_180_ok : walkOkBG (cP (180 + 1)) (tgtP (180 + 1)) (fP (180 + 1)) = true := by
  decide +kernel
theorem wP_181_ok : walkOkBG (cP (181 + 1)) (tgtP (181 + 1)) (fP (181 + 1)) = true := by
  decide +kernel
theorem wP_182_ok : walkOkBG (cP (182 + 1)) (tgtP (182 + 1)) (fP (182 + 1)) = true := by
  decide +kernel
theorem wP_183_ok : walkOkBG (cP (183 + 1)) (tgtP (183 + 1)) (fP (183 + 1)) = true := by
  decide +kernel
theorem wP_184_ok : walkOkBG (cP (184 + 1)) (tgtP (184 + 1)) (fP (184 + 1)) = true := by
  decide +kernel
theorem wP_185_ok : walkOkBG (cP (185 + 1)) (tgtP (185 + 1)) (fP (185 + 1)) = true := by
  decide +kernel
theorem wP_186_ok : walkOkBG (cP (186 + 1)) (tgtP (186 + 1)) (fP (186 + 1)) = true := by
  decide +kernel
theorem wP_187_ok : walkOkBG (cP (187 + 1)) (tgtP (187 + 1)) (fP (187 + 1)) = true := by
  decide +kernel
theorem wP_188_ok : walkOkBG (cP (188 + 1)) (tgtP (188 + 1)) (fP (188 + 1)) = true := by
  decide +kernel
theorem wP_189_ok : walkOkBG (cP (189 + 1)) (tgtP (189 + 1)) (fP (189 + 1)) = true := by
  decide +kernel
theorem wP_190_ok : walkOkBG (cP (190 + 1)) (tgtP (190 + 1)) (fP (190 + 1)) = true := by
  decide +kernel
theorem wP_191_ok : walkOkBG (cP (191 + 1)) (tgtP (191 + 1)) (fP (191 + 1)) = true := by
  decide +kernel
theorem wP_192_ok : walkOkBG (cP (192 + 1)) (tgtP (192 + 1)) (fP (192 + 1)) = true := by
  decide +kernel
theorem wP_193_ok : walkOkBG (cP (193 + 1)) (tgtP (193 + 1)) (fP (193 + 1)) = true := by
  decide +kernel
theorem wP_194_ok : walkOkBG (cP (194 + 1)) (tgtP (194 + 1)) (fP (194 + 1)) = true := by
  decide +kernel
theorem wP_195_ok : walkOkBG (cP (195 + 1)) (tgtP (195 + 1)) (fP (195 + 1)) = true := by
  decide +kernel
theorem wP_196_ok : walkOkBG (cP (196 + 1)) (tgtP (196 + 1)) (fP (196 + 1)) = true := by
  decide +kernel
theorem wP_197_ok : walkOkBG (cP (197 + 1)) (tgtP (197 + 1)) (fP (197 + 1)) = true := by
  decide +kernel
theorem wP_198_ok : walkOkBG (cP (198 + 1)) (tgtP (198 + 1)) (fP (198 + 1)) = true := by
  decide +kernel
theorem wP_199_ok : walkOkBG (cP (199 + 1)) (tgtP (199 + 1)) (fP (199 + 1)) = true := by
  decide +kernel
theorem wP_200_ok : walkOkBG (cP (200 + 1)) (tgtP (200 + 1)) (fP (200 + 1)) = true := by
  decide +kernel
theorem wP_201_ok : walkOkBG (cP (201 + 1)) (tgtP (201 + 1)) (fP (201 + 1)) = true := by
  decide +kernel
theorem wP_202_ok : walkOkBG (cP (202 + 1)) (tgtP (202 + 1)) (fP (202 + 1)) = true := by
  decide +kernel
theorem wP_203_ok : walkOkBG (cP (203 + 1)) (tgtP (203 + 1)) (fP (203 + 1)) = true := by
  decide +kernel
theorem wP_204_ok : walkOkBG (cP (204 + 1)) (tgtP (204 + 1)) (fP (204 + 1)) = true := by
  decide +kernel
theorem wP_205_ok : walkOkBG (cP (205 + 1)) (tgtP (205 + 1)) (fP (205 + 1)) = true := by
  decide +kernel
theorem wP_206_ok : walkOkBG (cP (206 + 1)) (tgtP (206 + 1)) (fP (206 + 1)) = true := by
  decide +kernel
theorem wP_207_ok : walkOkBG (cP (207 + 1)) (tgtP (207 + 1)) (fP (207 + 1)) = true := by
  decide +kernel
theorem wP_208_ok : walkOkBG (cP (208 + 1)) (tgtP (208 + 1)) (fP (208 + 1)) = true := by
  decide +kernel
theorem wP_209_ok : walkOkBG (cP (209 + 1)) (tgtP (209 + 1)) (fP (209 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
