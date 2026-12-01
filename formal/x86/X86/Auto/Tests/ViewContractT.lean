module

public import X86.Auto.ViewContract
public import X86.Auto.LMADefs

/-! # Test: `view_contract` on `mul_add`'s classic contract -/

namespace X86.Auto.Tests.ViewContractT

open X86 X86.Sym X86.Auto.V

view_contract? Lma from LMA.Pre LMA.Post ro [aMap, bMap, tMap]

end X86.Auto.Tests.ViewContractT
