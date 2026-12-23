module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

The family's members 159 to 209; its check from its members (`all_lt_succ`) is `S2BWalksB`'s.

Each walk's leaves edges (`leafOkB`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkB_of_F`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_159_ok : walkOkB (cB (159 + 1)) (tgtB (159 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_160_ok : walkOkB (cB (160 + 1)) (tgtB (160 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_161_ok : walkOkB (cB (161 + 1)) (tgtB (161 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_162_ok : walkOkB (cB (162 + 1)) (tgtB (162 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_163_ok : walkOkB (cB (163 + 1)) (tgtB (163 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_164_ok : walkOkB (cB (164 + 1)) (tgtB (164 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_165_ok : walkOkB (cB (165 + 1)) (tgtB (165 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_166_ok : walkOkB (cB (166 + 1)) (tgtB (166 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_167_ok : walkOkB (cB (167 + 1)) (tgtB (167 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_168_ok : walkOkB (cB (168 + 1)) (tgtB (168 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_169_ok : walkOkB (cB (169 + 1)) (tgtB (169 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_170_ok : walkOkB (cB (170 + 1)) (tgtB (170 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_171_ok : walkOkB (cB (171 + 1)) (tgtB (171 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_172_ok : walkOkB (cB (172 + 1)) (tgtB (172 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_173_ok : walkOkB (cB (173 + 1)) (tgtB (173 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_174_ok : walkOkB (cB (174 + 1)) (tgtB (174 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_175_ok : walkOkB (cB (175 + 1)) (tgtB (175 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_176_ok : walkOkB (cB (176 + 1)) (tgtB (176 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_177_ok : walkOkB (cB (177 + 1)) (tgtB (177 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_178_ok : walkOkB (cB (178 + 1)) (tgtB (178 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_179_ok : walkOkB (cB (179 + 1)) (tgtB (179 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_180_ok : walkOkB (cB (180 + 1)) (tgtB (180 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_181_ok : walkOkB (cB (181 + 1)) (tgtB (181 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_182_ok : walkOkB (cB (182 + 1)) (tgtB (182 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_183_ok : walkOkB (cB (183 + 1)) (tgtB (183 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_184_ok : walkOkB (cB (184 + 1)) (tgtB (184 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_185_ok : walkOkB (cB (185 + 1)) (tgtB (185 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_186_ok : walkOkB (cB (186 + 1)) (tgtB (186 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_187_ok : walkOkB (cB (187 + 1)) (tgtB (187 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_188_ok : walkOkB (cB (188 + 1)) (tgtB (188 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_189_ok : walkOkB (cB (189 + 1)) (tgtB (189 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_190_ok : walkOkB (cB (190 + 1)) (tgtB (190 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_191_ok : walkOkB (cB (191 + 1)) (tgtB (191 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_192_ok : walkOkB (cB (192 + 1)) (tgtB (192 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_193_ok : walkOkB (cB (193 + 1)) (tgtB (193 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_194_ok : walkOkB (cB (194 + 1)) (tgtB (194 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_195_ok : walkOkB (cB (195 + 1)) (tgtB (195 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_196_ok : walkOkB (cB (196 + 1)) (tgtB (196 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_197_ok : walkOkB (cB (197 + 1)) (tgtB (197 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_198_ok : walkOkB (cB (198 + 1)) (tgtB (198 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_199_ok : walkOkB (cB (199 + 1)) (tgtB (199 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_200_ok : walkOkB (cB (200 + 1)) (tgtB (200 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_201_ok : walkOkB (cB (201 + 1)) (tgtB (201 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_202_ok : walkOkB (cB (202 + 1)) (tgtB (202 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_203_ok : walkOkB (cB (203 + 1)) (tgtB (203 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_204_ok : walkOkB (cB (204 + 1)) (tgtB (204 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_205_ok : walkOkB (cB (205 + 1)) (tgtB (205 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_206_ok : walkOkB (cB (206 + 1)) (tgtB (206 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_207_ok : walkOkB (cB (207 + 1)) (tgtB (207 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_208_ok : walkOkB (cB (208 + 1)) (tgtB (208 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)
theorem wB_209_ok : walkOkB (cB (209 + 1)) (tgtB (209 + 1)) = true :=
  walkOkB_of_F (by decide +kernel)

end

end ProverAsm.Layout.X64.Build
