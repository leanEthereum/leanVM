module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the growths' returns (`cRv k`)

The family's members 159 to 209; its check from its members (`all_lt_succ`) is `S2BWalksRv`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wRv_159_ok : walkOkB (cRv (159 + 1)) (tgtRv (159 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_160_ok : walkOkB (cRv (160 + 1)) (tgtRv (160 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_161_ok : walkOkB (cRv (161 + 1)) (tgtRv (161 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_162_ok : walkOkB (cRv (162 + 1)) (tgtRv (162 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_163_ok : walkOkB (cRv (163 + 1)) (tgtRv (163 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_164_ok : walkOkB (cRv (164 + 1)) (tgtRv (164 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_165_ok : walkOkB (cRv (165 + 1)) (tgtRv (165 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_166_ok : walkOkB (cRv (166 + 1)) (tgtRv (166 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_167_ok : walkOkB (cRv (167 + 1)) (tgtRv (167 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_168_ok : walkOkB (cRv (168 + 1)) (tgtRv (168 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_169_ok : walkOkB (cRv (169 + 1)) (tgtRv (169 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_170_ok : walkOkB (cRv (170 + 1)) (tgtRv (170 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_171_ok : walkOkB (cRv (171 + 1)) (tgtRv (171 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_172_ok : walkOkB (cRv (172 + 1)) (tgtRv (172 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_173_ok : walkOkB (cRv (173 + 1)) (tgtRv (173 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_174_ok : walkOkB (cRv (174 + 1)) (tgtRv (174 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_175_ok : walkOkB (cRv (175 + 1)) (tgtRv (175 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_176_ok : walkOkB (cRv (176 + 1)) (tgtRv (176 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_177_ok : walkOkB (cRv (177 + 1)) (tgtRv (177 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_178_ok : walkOkB (cRv (178 + 1)) (tgtRv (178 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_179_ok : walkOkB (cRv (179 + 1)) (tgtRv (179 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_180_ok : walkOkB (cRv (180 + 1)) (tgtRv (180 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_181_ok : walkOkB (cRv (181 + 1)) (tgtRv (181 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_182_ok : walkOkB (cRv (182 + 1)) (tgtRv (182 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_183_ok : walkOkB (cRv (183 + 1)) (tgtRv (183 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_184_ok : walkOkB (cRv (184 + 1)) (tgtRv (184 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_185_ok : walkOkB (cRv (185 + 1)) (tgtRv (185 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_186_ok : walkOkB (cRv (186 + 1)) (tgtRv (186 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_187_ok : walkOkB (cRv (187 + 1)) (tgtRv (187 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_188_ok : walkOkB (cRv (188 + 1)) (tgtRv (188 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_189_ok : walkOkB (cRv (189 + 1)) (tgtRv (189 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_190_ok : walkOkB (cRv (190 + 1)) (tgtRv (190 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_191_ok : walkOkB (cRv (191 + 1)) (tgtRv (191 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_192_ok : walkOkB (cRv (192 + 1)) (tgtRv (192 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_193_ok : walkOkB (cRv (193 + 1)) (tgtRv (193 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_194_ok : walkOkB (cRv (194 + 1)) (tgtRv (194 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_195_ok : walkOkB (cRv (195 + 1)) (tgtRv (195 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_196_ok : walkOkB (cRv (196 + 1)) (tgtRv (196 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_197_ok : walkOkB (cRv (197 + 1)) (tgtRv (197 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_198_ok : walkOkB (cRv (198 + 1)) (tgtRv (198 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_199_ok : walkOkB (cRv (199 + 1)) (tgtRv (199 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_200_ok : walkOkB (cRv (200 + 1)) (tgtRv (200 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_201_ok : walkOkB (cRv (201 + 1)) (tgtRv (201 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_202_ok : walkOkB (cRv (202 + 1)) (tgtRv (202 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_203_ok : walkOkB (cRv (203 + 1)) (tgtRv (203 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_204_ok : walkOkB (cRv (204 + 1)) (tgtRv (204 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_205_ok : walkOkB (cRv (205 + 1)) (tgtRv (205 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_206_ok : walkOkB (cRv (206 + 1)) (tgtRv (206 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_207_ok : walkOkB (cRv (207 + 1)) (tgtRv (207 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_208_ok : walkOkB (cRv (208 + 1)) (tgtRv (208 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wRv_209_ok : walkOkB (cRv (209 + 1)) (tgtRv (209 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build
