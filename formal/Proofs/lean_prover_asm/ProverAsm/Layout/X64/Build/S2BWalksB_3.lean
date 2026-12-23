module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

The family's members 159 to 209; its check from its members (`all_lt_succ`) is `S2BWalksB`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fB` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_159_ok : walkOkBG (cB (159 + 1)) (tgtB (159 + 1)) (fB (159 + 1)) = true := by
  decide +kernel
theorem wB_160_ok : walkOkBG (cB (160 + 1)) (tgtB (160 + 1)) (fB (160 + 1)) = true := by
  decide +kernel
theorem wB_161_ok : walkOkBG (cB (161 + 1)) (tgtB (161 + 1)) (fB (161 + 1)) = true := by
  decide +kernel
theorem wB_162_ok : walkOkBG (cB (162 + 1)) (tgtB (162 + 1)) (fB (162 + 1)) = true := by
  decide +kernel
theorem wB_163_ok : walkOkBG (cB (163 + 1)) (tgtB (163 + 1)) (fB (163 + 1)) = true := by
  decide +kernel
theorem wB_164_ok : walkOkBG (cB (164 + 1)) (tgtB (164 + 1)) (fB (164 + 1)) = true := by
  decide +kernel
theorem wB_165_ok : walkOkBG (cB (165 + 1)) (tgtB (165 + 1)) (fB (165 + 1)) = true := by
  decide +kernel
theorem wB_166_ok : walkOkBG (cB (166 + 1)) (tgtB (166 + 1)) (fB (166 + 1)) = true := by
  decide +kernel
theorem wB_167_ok : walkOkBG (cB (167 + 1)) (tgtB (167 + 1)) (fB (167 + 1)) = true := by
  decide +kernel
theorem wB_168_ok : walkOkBG (cB (168 + 1)) (tgtB (168 + 1)) (fB (168 + 1)) = true := by
  decide +kernel
theorem wB_169_ok : walkOkBG (cB (169 + 1)) (tgtB (169 + 1)) (fB (169 + 1)) = true := by
  decide +kernel
theorem wB_170_ok : walkOkBG (cB (170 + 1)) (tgtB (170 + 1)) (fB (170 + 1)) = true := by
  decide +kernel
theorem wB_171_ok : walkOkBG (cB (171 + 1)) (tgtB (171 + 1)) (fB (171 + 1)) = true := by
  decide +kernel
theorem wB_172_ok : walkOkBG (cB (172 + 1)) (tgtB (172 + 1)) (fB (172 + 1)) = true := by
  decide +kernel
theorem wB_173_ok : walkOkBG (cB (173 + 1)) (tgtB (173 + 1)) (fB (173 + 1)) = true := by
  decide +kernel
theorem wB_174_ok : walkOkBG (cB (174 + 1)) (tgtB (174 + 1)) (fB (174 + 1)) = true := by
  decide +kernel
theorem wB_175_ok : walkOkBG (cB (175 + 1)) (tgtB (175 + 1)) (fB (175 + 1)) = true := by
  decide +kernel
theorem wB_176_ok : walkOkBG (cB (176 + 1)) (tgtB (176 + 1)) (fB (176 + 1)) = true := by
  decide +kernel
theorem wB_177_ok : walkOkBG (cB (177 + 1)) (tgtB (177 + 1)) (fB (177 + 1)) = true := by
  decide +kernel
theorem wB_178_ok : walkOkBG (cB (178 + 1)) (tgtB (178 + 1)) (fB (178 + 1)) = true := by
  decide +kernel
theorem wB_179_ok : walkOkBG (cB (179 + 1)) (tgtB (179 + 1)) (fB (179 + 1)) = true := by
  decide +kernel
theorem wB_180_ok : walkOkBG (cB (180 + 1)) (tgtB (180 + 1)) (fB (180 + 1)) = true := by
  decide +kernel
theorem wB_181_ok : walkOkBG (cB (181 + 1)) (tgtB (181 + 1)) (fB (181 + 1)) = true := by
  decide +kernel
theorem wB_182_ok : walkOkBG (cB (182 + 1)) (tgtB (182 + 1)) (fB (182 + 1)) = true := by
  decide +kernel
theorem wB_183_ok : walkOkBG (cB (183 + 1)) (tgtB (183 + 1)) (fB (183 + 1)) = true := by
  decide +kernel
theorem wB_184_ok : walkOkBG (cB (184 + 1)) (tgtB (184 + 1)) (fB (184 + 1)) = true := by
  decide +kernel
theorem wB_185_ok : walkOkBG (cB (185 + 1)) (tgtB (185 + 1)) (fB (185 + 1)) = true := by
  decide +kernel
theorem wB_186_ok : walkOkBG (cB (186 + 1)) (tgtB (186 + 1)) (fB (186 + 1)) = true := by
  decide +kernel
theorem wB_187_ok : walkOkBG (cB (187 + 1)) (tgtB (187 + 1)) (fB (187 + 1)) = true := by
  decide +kernel
theorem wB_188_ok : walkOkBG (cB (188 + 1)) (tgtB (188 + 1)) (fB (188 + 1)) = true := by
  decide +kernel
theorem wB_189_ok : walkOkBG (cB (189 + 1)) (tgtB (189 + 1)) (fB (189 + 1)) = true := by
  decide +kernel
theorem wB_190_ok : walkOkBG (cB (190 + 1)) (tgtB (190 + 1)) (fB (190 + 1)) = true := by
  decide +kernel
theorem wB_191_ok : walkOkBG (cB (191 + 1)) (tgtB (191 + 1)) (fB (191 + 1)) = true := by
  decide +kernel
theorem wB_192_ok : walkOkBG (cB (192 + 1)) (tgtB (192 + 1)) (fB (192 + 1)) = true := by
  decide +kernel
theorem wB_193_ok : walkOkBG (cB (193 + 1)) (tgtB (193 + 1)) (fB (193 + 1)) = true := by
  decide +kernel
theorem wB_194_ok : walkOkBG (cB (194 + 1)) (tgtB (194 + 1)) (fB (194 + 1)) = true := by
  decide +kernel
theorem wB_195_ok : walkOkBG (cB (195 + 1)) (tgtB (195 + 1)) (fB (195 + 1)) = true := by
  decide +kernel
theorem wB_196_ok : walkOkBG (cB (196 + 1)) (tgtB (196 + 1)) (fB (196 + 1)) = true := by
  decide +kernel
theorem wB_197_ok : walkOkBG (cB (197 + 1)) (tgtB (197 + 1)) (fB (197 + 1)) = true := by
  decide +kernel
theorem wB_198_ok : walkOkBG (cB (198 + 1)) (tgtB (198 + 1)) (fB (198 + 1)) = true := by
  decide +kernel
theorem wB_199_ok : walkOkBG (cB (199 + 1)) (tgtB (199 + 1)) (fB (199 + 1)) = true := by
  decide +kernel
theorem wB_200_ok : walkOkBG (cB (200 + 1)) (tgtB (200 + 1)) (fB (200 + 1)) = true := by
  decide +kernel
theorem wB_201_ok : walkOkBG (cB (201 + 1)) (tgtB (201 + 1)) (fB (201 + 1)) = true := by
  decide +kernel
theorem wB_202_ok : walkOkBG (cB (202 + 1)) (tgtB (202 + 1)) (fB (202 + 1)) = true := by
  decide +kernel
theorem wB_203_ok : walkOkBG (cB (203 + 1)) (tgtB (203 + 1)) (fB (203 + 1)) = true := by
  decide +kernel
theorem wB_204_ok : walkOkBG (cB (204 + 1)) (tgtB (204 + 1)) (fB (204 + 1)) = true := by
  decide +kernel
theorem wB_205_ok : walkOkBG (cB (205 + 1)) (tgtB (205 + 1)) (fB (205 + 1)) = true := by
  decide +kernel
theorem wB_206_ok : walkOkBG (cB (206 + 1)) (tgtB (206 + 1)) (fB (206 + 1)) = true := by
  decide +kernel
theorem wB_207_ok : walkOkBG (cB (207 + 1)) (tgtB (207 + 1)) (fB (207 + 1)) = true := by
  decide +kernel
theorem wB_208_ok : walkOkBG (cB (208 + 1)) (tgtB (208 + 1)) (fB (208 + 1)) = true := by
  decide +kernel
theorem wB_209_ok : walkOkBG (cB (209 + 1)) (tgtB (209 + 1)) (fB (209 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
