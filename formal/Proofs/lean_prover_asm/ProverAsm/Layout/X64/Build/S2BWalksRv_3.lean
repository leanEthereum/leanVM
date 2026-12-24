module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the growths' returns (`cRv k`)

The family's members 159 to 209; its check from its members (`all_lt_succ`) is `S2BWalksRv`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fRv` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wRv_159_ok : walkOkBG (cRv (159 + 1)) (tgtRv (159 + 1)) (fRv (159 + 1)) = true := by
  decide +kernel
theorem wRv_160_ok : walkOkBG (cRv (160 + 1)) (tgtRv (160 + 1)) (fRv (160 + 1)) = true := by
  decide +kernel
theorem wRv_161_ok : walkOkBG (cRv (161 + 1)) (tgtRv (161 + 1)) (fRv (161 + 1)) = true := by
  decide +kernel
theorem wRv_162_ok : walkOkBG (cRv (162 + 1)) (tgtRv (162 + 1)) (fRv (162 + 1)) = true := by
  decide +kernel
theorem wRv_163_ok : walkOkBG (cRv (163 + 1)) (tgtRv (163 + 1)) (fRv (163 + 1)) = true := by
  decide +kernel
theorem wRv_164_ok : walkOkBG (cRv (164 + 1)) (tgtRv (164 + 1)) (fRv (164 + 1)) = true := by
  decide +kernel
theorem wRv_165_ok : walkOkBG (cRv (165 + 1)) (tgtRv (165 + 1)) (fRv (165 + 1)) = true := by
  decide +kernel
theorem wRv_166_ok : walkOkBG (cRv (166 + 1)) (tgtRv (166 + 1)) (fRv (166 + 1)) = true := by
  decide +kernel
theorem wRv_167_ok : walkOkBG (cRv (167 + 1)) (tgtRv (167 + 1)) (fRv (167 + 1)) = true := by
  decide +kernel
theorem wRv_168_ok : walkOkBG (cRv (168 + 1)) (tgtRv (168 + 1)) (fRv (168 + 1)) = true := by
  decide +kernel
theorem wRv_169_ok : walkOkBG (cRv (169 + 1)) (tgtRv (169 + 1)) (fRv (169 + 1)) = true := by
  decide +kernel
theorem wRv_170_ok : walkOkBG (cRv (170 + 1)) (tgtRv (170 + 1)) (fRv (170 + 1)) = true := by
  decide +kernel
theorem wRv_171_ok : walkOkBG (cRv (171 + 1)) (tgtRv (171 + 1)) (fRv (171 + 1)) = true := by
  decide +kernel
theorem wRv_172_ok : walkOkBG (cRv (172 + 1)) (tgtRv (172 + 1)) (fRv (172 + 1)) = true := by
  decide +kernel
theorem wRv_173_ok : walkOkBG (cRv (173 + 1)) (tgtRv (173 + 1)) (fRv (173 + 1)) = true := by
  decide +kernel
theorem wRv_174_ok : walkOkBG (cRv (174 + 1)) (tgtRv (174 + 1)) (fRv (174 + 1)) = true := by
  decide +kernel
theorem wRv_175_ok : walkOkBG (cRv (175 + 1)) (tgtRv (175 + 1)) (fRv (175 + 1)) = true := by
  decide +kernel
theorem wRv_176_ok : walkOkBG (cRv (176 + 1)) (tgtRv (176 + 1)) (fRv (176 + 1)) = true := by
  decide +kernel
theorem wRv_177_ok : walkOkBG (cRv (177 + 1)) (tgtRv (177 + 1)) (fRv (177 + 1)) = true := by
  decide +kernel
theorem wRv_178_ok : walkOkBG (cRv (178 + 1)) (tgtRv (178 + 1)) (fRv (178 + 1)) = true := by
  decide +kernel
theorem wRv_179_ok : walkOkBG (cRv (179 + 1)) (tgtRv (179 + 1)) (fRv (179 + 1)) = true := by
  decide +kernel
theorem wRv_180_ok : walkOkBG (cRv (180 + 1)) (tgtRv (180 + 1)) (fRv (180 + 1)) = true := by
  decide +kernel
theorem wRv_181_ok : walkOkBG (cRv (181 + 1)) (tgtRv (181 + 1)) (fRv (181 + 1)) = true := by
  decide +kernel
theorem wRv_182_ok : walkOkBG (cRv (182 + 1)) (tgtRv (182 + 1)) (fRv (182 + 1)) = true := by
  decide +kernel
theorem wRv_183_ok : walkOkBG (cRv (183 + 1)) (tgtRv (183 + 1)) (fRv (183 + 1)) = true := by
  decide +kernel
theorem wRv_184_ok : walkOkBG (cRv (184 + 1)) (tgtRv (184 + 1)) (fRv (184 + 1)) = true := by
  decide +kernel
theorem wRv_185_ok : walkOkBG (cRv (185 + 1)) (tgtRv (185 + 1)) (fRv (185 + 1)) = true := by
  decide +kernel
theorem wRv_186_ok : walkOkBG (cRv (186 + 1)) (tgtRv (186 + 1)) (fRv (186 + 1)) = true := by
  decide +kernel
theorem wRv_187_ok : walkOkBG (cRv (187 + 1)) (tgtRv (187 + 1)) (fRv (187 + 1)) = true := by
  decide +kernel
theorem wRv_188_ok : walkOkBG (cRv (188 + 1)) (tgtRv (188 + 1)) (fRv (188 + 1)) = true := by
  decide +kernel
theorem wRv_189_ok : walkOkBG (cRv (189 + 1)) (tgtRv (189 + 1)) (fRv (189 + 1)) = true := by
  decide +kernel
theorem wRv_190_ok : walkOkBG (cRv (190 + 1)) (tgtRv (190 + 1)) (fRv (190 + 1)) = true := by
  decide +kernel
theorem wRv_191_ok : walkOkBG (cRv (191 + 1)) (tgtRv (191 + 1)) (fRv (191 + 1)) = true := by
  decide +kernel
theorem wRv_192_ok : walkOkBG (cRv (192 + 1)) (tgtRv (192 + 1)) (fRv (192 + 1)) = true := by
  decide +kernel
theorem wRv_193_ok : walkOkBG (cRv (193 + 1)) (tgtRv (193 + 1)) (fRv (193 + 1)) = true := by
  decide +kernel
theorem wRv_194_ok : walkOkBG (cRv (194 + 1)) (tgtRv (194 + 1)) (fRv (194 + 1)) = true := by
  decide +kernel
theorem wRv_195_ok : walkOkBG (cRv (195 + 1)) (tgtRv (195 + 1)) (fRv (195 + 1)) = true := by
  decide +kernel
theorem wRv_196_ok : walkOkBG (cRv (196 + 1)) (tgtRv (196 + 1)) (fRv (196 + 1)) = true := by
  decide +kernel
theorem wRv_197_ok : walkOkBG (cRv (197 + 1)) (tgtRv (197 + 1)) (fRv (197 + 1)) = true := by
  decide +kernel
theorem wRv_198_ok : walkOkBG (cRv (198 + 1)) (tgtRv (198 + 1)) (fRv (198 + 1)) = true := by
  decide +kernel
theorem wRv_199_ok : walkOkBG (cRv (199 + 1)) (tgtRv (199 + 1)) (fRv (199 + 1)) = true := by
  decide +kernel
theorem wRv_200_ok : walkOkBG (cRv (200 + 1)) (tgtRv (200 + 1)) (fRv (200 + 1)) = true := by
  decide +kernel
theorem wRv_201_ok : walkOkBG (cRv (201 + 1)) (tgtRv (201 + 1)) (fRv (201 + 1)) = true := by
  decide +kernel
theorem wRv_202_ok : walkOkBG (cRv (202 + 1)) (tgtRv (202 + 1)) (fRv (202 + 1)) = true := by
  decide +kernel
theorem wRv_203_ok : walkOkBG (cRv (203 + 1)) (tgtRv (203 + 1)) (fRv (203 + 1)) = true := by
  decide +kernel
theorem wRv_204_ok : walkOkBG (cRv (204 + 1)) (tgtRv (204 + 1)) (fRv (204 + 1)) = true := by
  decide +kernel
theorem wRv_205_ok : walkOkBG (cRv (205 + 1)) (tgtRv (205 + 1)) (fRv (205 + 1)) = true := by
  decide +kernel
theorem wRv_206_ok : walkOkBG (cRv (206 + 1)) (tgtRv (206 + 1)) (fRv (206 + 1)) = true := by
  decide +kernel
theorem wRv_207_ok : walkOkBG (cRv (207 + 1)) (tgtRv (207 + 1)) (fRv (207 + 1)) = true := by
  decide +kernel
theorem wRv_208_ok : walkOkBG (cRv (208 + 1)) (tgtRv (208 + 1)) (fRv (208 + 1)) = true := by
  decide +kernel
theorem wRv_209_ok : walkOkBG (cRv (209 + 1)) (tgtRv (209 + 1)) (fRv (209 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
