module

public import X86.Pilot.NC7Iota
public meta import X86.Code.F.New_call_7
public meta import X86.Pilot.NC7Walks
public meta import X86.Pilot.NC7Iota
public meta import X86.Sym

/-! # `New_call_7`'s ι, rounds 13 to 18 -/

namespace X86.Pilot.NC7Iota

public theorem i_ok3 : (List.range 6).all (fun r => iOk (r + 13)) = true := by decide +kernel

end X86.Pilot.NC7Iota
