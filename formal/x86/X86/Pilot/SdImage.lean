module

public import X86.Code.Image
public import X86.Pilot.DaDigest

/-!
# `statement_digest`'s data from the image

Keccak-256's zero state (200 zero bytes) and `da::digest`'s label, decided against the program's data.
-/

namespace X86.Pilot.SdImage

open X86 X86.Code

@[expose] public section

/-- The zero state's item: 200 zero bytes. -/
theorem zb : (image.find ".Lanon.d12256a0162cfca439d7922472b72cd2.1").bind (constBytes ·.1) =
    some (List.replicate 200 0) := by
  decide +kernel

/-- `da::digest`'s label. -/
theorem lb : (image.find DaDigest.labL).bind (constBytes ·.1) = some DaDigestModel.label := by decide +kernel

end

end X86.Pilot.SdImage
