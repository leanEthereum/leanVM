module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the pushes (`cP k`)

The family's members 159 to 209; its check from its members (`all_lt_succ`) is `S2BWalksP`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wP_159_ok : walkOkB (cP (159 + 1)) (tgtP (159 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_160_ok : walkOkB (cP (160 + 1)) (tgtP (160 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_161_ok : walkOkB (cP (161 + 1)) (tgtP (161 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_162_ok : walkOkB (cP (162 + 1)) (tgtP (162 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_163_ok : walkOkB (cP (163 + 1)) (tgtP (163 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_164_ok : walkOkB (cP (164 + 1)) (tgtP (164 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_165_ok : walkOkB (cP (165 + 1)) (tgtP (165 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_166_ok : walkOkB (cP (166 + 1)) (tgtP (166 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_167_ok : walkOkB (cP (167 + 1)) (tgtP (167 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_168_ok : walkOkB (cP (168 + 1)) (tgtP (168 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_169_ok : walkOkB (cP (169 + 1)) (tgtP (169 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_170_ok : walkOkB (cP (170 + 1)) (tgtP (170 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_171_ok : walkOkB (cP (171 + 1)) (tgtP (171 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_172_ok : walkOkB (cP (172 + 1)) (tgtP (172 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_173_ok : walkOkB (cP (173 + 1)) (tgtP (173 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_174_ok : walkOkB (cP (174 + 1)) (tgtP (174 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_175_ok : walkOkB (cP (175 + 1)) (tgtP (175 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_176_ok : walkOkB (cP (176 + 1)) (tgtP (176 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_177_ok : walkOkB (cP (177 + 1)) (tgtP (177 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_178_ok : walkOkB (cP (178 + 1)) (tgtP (178 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_179_ok : walkOkB (cP (179 + 1)) (tgtP (179 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_180_ok : walkOkB (cP (180 + 1)) (tgtP (180 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_181_ok : walkOkB (cP (181 + 1)) (tgtP (181 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_182_ok : walkOkB (cP (182 + 1)) (tgtP (182 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_183_ok : walkOkB (cP (183 + 1)) (tgtP (183 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_184_ok : walkOkB (cP (184 + 1)) (tgtP (184 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_185_ok : walkOkB (cP (185 + 1)) (tgtP (185 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_186_ok : walkOkB (cP (186 + 1)) (tgtP (186 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_187_ok : walkOkB (cP (187 + 1)) (tgtP (187 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_188_ok : walkOkB (cP (188 + 1)) (tgtP (188 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_189_ok : walkOkB (cP (189 + 1)) (tgtP (189 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_190_ok : walkOkB (cP (190 + 1)) (tgtP (190 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_191_ok : walkOkB (cP (191 + 1)) (tgtP (191 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_192_ok : walkOkB (cP (192 + 1)) (tgtP (192 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_193_ok : walkOkB (cP (193 + 1)) (tgtP (193 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_194_ok : walkOkB (cP (194 + 1)) (tgtP (194 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_195_ok : walkOkB (cP (195 + 1)) (tgtP (195 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_196_ok : walkOkB (cP (196 + 1)) (tgtP (196 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_197_ok : walkOkB (cP (197 + 1)) (tgtP (197 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_198_ok : walkOkB (cP (198 + 1)) (tgtP (198 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_199_ok : walkOkB (cP (199 + 1)) (tgtP (199 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_200_ok : walkOkB (cP (200 + 1)) (tgtP (200 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_201_ok : walkOkB (cP (201 + 1)) (tgtP (201 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_202_ok : walkOkB (cP (202 + 1)) (tgtP (202 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_203_ok : walkOkB (cP (203 + 1)) (tgtP (203 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_204_ok : walkOkB (cP (204 + 1)) (tgtP (204 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_205_ok : walkOkB (cP (205 + 1)) (tgtP (205 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_206_ok : walkOkB (cP (206 + 1)) (tgtP (206 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_207_ok : walkOkB (cP (207 + 1)) (tgtP (207 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_208_ok : walkOkB (cP (208 + 1)) (tgtP (208 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wP_209_ok : walkOkB (cP (209 + 1)) (tgtP (209 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build
