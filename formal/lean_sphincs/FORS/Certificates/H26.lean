module

public import FORS.Certificates.Build

@[expose] public section

/-! Certificates for the proved FORS lifetime at total height 26, the layered key (10 + 8 + 8) with FORS of
28 trees of height 10 and hash values of 18 bytes (generated, checked by the kernel with `decide +kernel`, exact
rational arithmetic, kernel reduction only): a Poisson table, the small-route option at baseline `ρ / 2^144`,
the near certificate and `checkSmallF` at `qh ≈ 2^(144 + lx)`, and a cover of every larger budget up to `2^143`
at the survival-weighted baseline, its chain checked with the keygen credit `K = 296961`. The tables, the options and
the near certificates are rebuilt from their scalars (`poisOf`, `buildOpt`, `buildOptN`) and pass their checkers by
construction (`checkPT_poisOf`, `checkOptB_build`, `checkOptN_build`, `Build.lean`); an option of the split by big
indices (`.J`, `CoverBound/HTermOptionJ.lean`) stores its scalars and its bound and is checked directly
(`checkOptJ`); a cover is checked from its options and its table (`checkCoverW_of_pt`). -/

namespace FORS.Security.H0

/-- Poisson table of the small route, height 26, layered (10 + 8 + 8), 28 FORS trees of height 10, 1,182,000,000 signatures. -/
def tab_h26_L : PoisT := poisOf 324905686008222608494 220 136 150
    37782910279176766573781157676974790604884372749845252299666

theorem tab_h26_L_ok : checkPT tab_h26_L = true := checkPT_poisOf (by decide +kernel)

theorem rate_h26_L_ok : checkRate 26 26 1182000000 33586377597498128606890559402490816626688 tab_h26_L = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^144`. -/
def small_h26_L : Opt := .J ⟨15274855 / 187072209578355573530071658587684226515959365500928,
    [267996683505649920798218151406492355705962496, 182659459273284817087596979082714547962773504, 25235602188771966078870822937130805789458432],
    518157040485 / 6129982163463555433433388108601236734474956488734408704, 17, 55, [55, 56, 57, 58, 59], 8,
    460105930475 / 1606938044258990275541962092341162602522202993782792835301376⟩

theorem small_h26_L_ok : checkOpt 26 26 28 10 tab_h26_L small_h26_L = true :=
    by decide +kernel

/-- The near certificate. -/
def near_h26_L : OptN := buildOptN 26 26 28 10 tab_h26_L

theorem near_h26_L_ok : checkOptN 26 28 10 tab_h26_L near_h26_L = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho_h26_L : ℚ := 518157040485 / 274877906944

theorem check_h26_L_ok : ForsPotential.checkSmallF 26 26 10 1182000000 33586377597498128606890559402490816626688 rho_h26_L small_h26_L.cthr small_h26_L.B
    ((2 ^ 26 * near_h26_L.En : ℚ) / 2) = true := by decide +kernel

/-- Poisson table of cover 0 (budgets up to 11150372599265311570767859136324180752990208). -/
def tabc_h26_L_0 : PoisT := poisOf 324905686282685906945 220 136 150
    37782909717016741925618980164848531175510383394297811006873

theorem tabc_h26_L_0_ok : checkPT tabc_h26_L_0 = true := checkPT_poisOf (by decide +kernel)

/-- Option 0 of cover 0. -/
def large_h26_L_0_0 : Opt := .J ⟨23047275 / 374144419156711147060143317175368453031918731001856,
    [408782589779238992471059735867125843980451840, 275395655686091211395841970105010936782782464, 29490300166691991813215287976433894855540736],
    100373014599 / 1532495540865888858358347027150309183618739122183602176, 17, 54, [54, 55, 56, 57, 58], 8,
    38859811315685 / 102844034832575377634685573909834406561420991602098741459288064⟩

/-- Its threshold and its bound. -/
def large_h26_L_0_0_cB : ℚ × ℚ :=
    (100373014599 / 1532495540865888858358347027150309183618739122183602176,
     38859811315685 / 102844034832575377634685573909834406561420991602098741459288064)

theorem large_h26_L_0_0_ok : checkOptB 26 26 28 10 tabc_h26_L_0 large_h26_L_0_0 large_h26_L_0_0_cB = true :=
    by decide +kernel

/-- Option 1 of cover 0. -/
def large_h26_L_0_1 : Opt := .J ⟨15213983 / 374144419156711147060143317175368453031918731001856,
    [392238848002516469047667221507572959503450112, 279514231412646891250389974974691896601870336, 30952373866831643748288847321932777629155328],
    274877906669 / 6129982163463555433433388108601236734474956488734408704, 16, 54, [54, 55, 56, 57, 58], 8,
    79109106961853 / 102844034832575377634685573909834406561420991602098741459288064⟩

/-- Its threshold and its bound. -/
def large_h26_L_0_1_cB : ℚ × ℚ :=
    (274877906669 / 6129982163463555433433388108601236734474956488734408704,
     79109106961853 / 102844034832575377634685573909834406561420991602098741459288064)

theorem large_h26_L_0_1_ok : checkOptB 26 26 28 10 tabc_h26_L_0 large_h26_L_0_1 large_h26_L_0_1_cB = true :=
    by decide +kernel

/-- Cover 0: every budget from 33586377597498128606890559402490816626689 to 11150372599265311570767859136324180752990208. -/
def cover_h26_L_0 : CoverW where
  qtop := 11150372599265311570767859136324180752990208
  tab := tabc_h26_L_0
  opts := [large_h26_L_0_0, large_h26_L_0_1]
  entries := [
    (33586377597498128606890559402490816626689, 5998030110846387461013078721971141386174464, 0),
    (5998030110846387461013078721971141386174465, 11150372599265311570767859136324180752990208, 1)]

theorem cover_h26_L_0_ok : checkCoverW 26 26 28 10 296961 1182000000 33586377597498128606890559402490816626689 cover_h26_L_0 = true :=
  checkCoverW_of_pt [large_h26_L_0_0_cB, large_h26_L_0_1_cB]
    (.cons large_h26_L_0_0_ok <| .cons large_h26_L_0_1_ok <| .nil)
    tabc_h26_L_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^143`. -/
theorem covers_h26_L_ok : checkCovers 26 26 28 10 296961 1182000000 33586377597498128606890559402490816626689 [cover_h26_L_0] = true := by
  simp only [checkCovers, Bool.and_eq_true]
  exact ⟨cover_h26_L_0_ok, by decide +kernel⟩

end FORS.Security.H0
