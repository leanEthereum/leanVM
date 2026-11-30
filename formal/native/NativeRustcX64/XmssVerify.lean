module

public import NativeRustcX64.Code.Common.Finalize.Names
public import NativeRustcX64.Code.Common.Memcpy.Names
public import NativeRustcX64.Code.Common.Memset.Names
public import NativeRustcX64.Code.Common.Update.Names
public import NativeRustcX64.Code.Xmss.LayerRead.Names
public import NativeRustcX64.Code.Xmss.WotsLeaf.Names
public import NativeRustcX64.Code.Xmss.XmssVerify.Names

public import NativeRustcX64.XmssVerify.ParseRun
public import NativeRustcX64.XmssVerify.Layers

/-!
# `xmss_verify` meets its contract (x86-64)

`xmssVerify_spec`: `xmss_verify`, placed anywhere in a program whose callees meet their contracts,
meets `XmssVerifyPre`/`XmssVerifyPost` (`NativeRustcX64.Spec.XmssVerify`): the prologue, the key's
copy and the parsing of the two layers from the caller's signature bytes (`parse`), the bottom and
top layers and the comparison with the key's root (`layers`). The entry's `GotAt` contract
supplies precisely the `memcpy` and `memset` slots read by the raw blocks and their callees, apart
from the stack only; the three inputs are read in place and may overlap one another.
-/

namespace NativeRustcX64.Xmss.XmssVerify

/-- **`xmss_verify` meets its contract.** -/
public theorem xmssVerify_spec [ElfHost] {sec k : Nat} (hp : PlacedIn code sec k)
    {pk msg sig : List UInt8}
    (hset : ElfSpec (label NativeRustcX64.Common.Memset.entryLabel) MemsetPre MemsetPost)
    (hcpy : ElfSpec (label NativeRustcX64.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hupd : ElfSpec (label NativeRustcX64.Common.Update.entryLabel) UpdatePre UpdatePost)
    (hfin : ElfSpec (label NativeRustcX64.Common.Finalize.entryLabel) FinalizePre FinalizePost)
    (hwots : ElfSpec (label NativeRustcX64.Xmss.WotsLeaf.entryLabel) WotsLeafPre WotsLeafPost)
    (hfb : ElfSpec (label NativeRustcX64.Xmss.LayerRead.entryLabel) LayerReadPre LayerReadPost) :
    ElfSpec (label NativeRustcX64.Xmss.XmssVerify.entryLabel) (XmssVerifyPre pk msg sig)
      (XmssVerifyPost pk msg sig) := by
  intro m₀ hpre
  have P : Pre ⟨pk, msg, sig⟩ m₀ := pre_of hpre
  rw [hp.label NativeRustcX64.Xmss.XmssVerify.entry_at, NativeRustcX64.Xmss.XmssVerify.entryOffset, Nat.add_zero]
  exact parse hp hfb P fun _ hpc h =>
    Eventually.mono_elf (layers hp hset hcpy hupd hfin hwots P hpc h)
      fun _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩

end NativeRustcX64.Xmss.XmssVerify
