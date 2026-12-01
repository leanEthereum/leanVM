module

public import X86.Auto.ViewContract
public import X86.Auto.LMADefs
public import X86.Pilot.FieldDot
public import X86.Pilot.HashScalars
public import X86.Pilot.LanesCount
public import X86.Pilot.FieldPowers
public import X86.Pilot.VecClone
public import X86.Pilot.GPow
public import X86.Pilot.FromElemF128Defs
public import X86.Pilot.New3Defs
public import X86.Pilot.LayerRead
public import X86.Pilot.SkipScalars
public import X86.Pilot.HasherUpdate
public import X86.Pilot.MemCell
public import X86.Pilot.BasisEqDefs
public import X86.Pilot.SampleVec

/-!
# View contracts of the most-called classic callees (`view_contract`)

`N.PreV` (one `Sep` over the cells of the classic `Pre`'s `Mapped` fields, the inputs and tables read-only, plus the
fields `pre_c` cannot derive), `N.PostV` (`PostN`/`Eff` over the classic frame, plus the semantic conjuncts),
`N.specV` (the classic program theorem as a view-native one). Caller side: build `N.PreV` from the caller's views
(`Sep.pieces`/`Sep.sub`, or `pre_c` on the classic `Pre` directly), take `N.PostV`'s `post` by `Views.callN`.
-/

namespace X86.Auto.VC

open X86 X86.Pilot X86.Auto

@[expose] public section

-- `keccak_gkr::layer::mul_add` (`Layer_mul_add_db2c0601`).
view_contract MulAdd from LMA.Pre LMA.Post ro [aMap, bMap, tMap]
-- `field::dot` (`Field_dot_132b9ce2`).
view_contract Dot from FieldDot.Pre FieldDot.Post ro [aMap, bMap, tMap]
-- `merkle::hash_to_scalars` (`Merkle_hash_to_scalars_729d8cd6`).
view_contract HashScalarsV from HashScalars.Pre HashScalars.Post ro [hMap]
-- `lanes::count` (`Count_549ee9b3`).
view_contract Count from LanesCount.Pre LanesCount.Post ro [sMap]
-- `field::powers` (`Field_powers_c14b1e57`).
view_contract Powers from FieldPowers.Pre FieldPowers.Post ro [tMap]
-- `Vec::clone` (`Clone_07e8bec9`).
view_contract Clone from VecClone.Pre VecClone.Post ro [sMap]
-- `field::g_pow` (`Field_g_pow_4c6df8db`).
view_contract GPowV from GPow.Pre GPow.Post ro [lMap, hMap]
-- `vec![x; n]` of `F128` (`From_elem_7ea7f35c`).
-- view_contract FromElem from FromElemF128.Pre FromElemF128.Post ro []
-- `New_308451b4`.
view_contract New3V from New3.Pre New3.Post ro [sMap]
-- `layer::read` (`Read_c1934bed`).
view_contract Read from LayerRead.Pre LayerRead.Post ro [iMap, lMap]
-- `skip_scalars` (`Skip_scalars_b37c0158`).
view_contract Skip from SkipScalars.Pre SkipScalars.Post ro [pMap]
-- `Hasher::update` (`Update_26e13f78`).
view_contract Update from HasherUpdate.Pre HasherUpdate.Post ro [dMap]
-- `Mem::cell` (`Cell_9a8a1c51`).
view_contract Cell from MemCell.Pre MemCell.Post ro [sMap]
-- `basis::eq_part` (`Basis_eq_part_396ddf76`).
view_contract EqPart from BasisEq.Pre BasisEq.Post ro [tMap]
-- `sample_vec` (`Sample_vec_3beaba58`).
view_contract SampleVecV from SampleVec.Pre SampleVec.Post ro []

end

end X86.Auto.VC
